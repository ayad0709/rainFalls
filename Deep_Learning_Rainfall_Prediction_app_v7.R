# ==============================================================================
# Deep Learning Rainfall Prediction System v7 — Neural Forecasting & Paper Analysis Laboratory
# ==============================================================================
# Design goals
#   * Strict temporal validation: no target/test leakage.
#   * Deep-only application interface with seasonal naive as the minimum benchmark.
#   * Scenario-safe future external predictors for recursive neural forecasting.
#   * Scalable SVG architecture viewers with true zoom, drag panning and export.
#   * Two-part neural objective for wet/dry occurrence and positive rainfall amount.
#   * Mini-batch AdamW, Huber loss, temporal attention and deep rolling-origin CV.
#   * Direct-forward calls, safe tensor extraction and robust deep-results tables.
#   * Rolling-origin cross-validation for classical benchmark models.
#   * Validation-only ensemble weighting / stacking (never test-set weighting).
#   * Rainfall-appropriate accuracy metrics: RMSE, MAE, MASE, RMSSE, sMAPE, WAPE.
#   * Interval diagnostics: empirical coverage, mean width, Winkler score.
#   * Statistical diagnostics: STL strength, ADF/KPSS, seasonal differencing,
#     Friedman/Kendall-W seasonality, Kruskal-Wallis sensitivity analysis,
#     monotonic annual trend, residual whiteness.
#   * Dynamic conclusions that avoid overclaiming from a single holdout split.
#   * Table-first audit trail: records, schema, quality, climatology, extremes,
#     regressors, model scorecards, diagnostics and forecasts are exportable/searchable.
#
# Recommended in 2026:
#   Current forecast/DT releases are recommended, but the app is intentionally
#   backward-compatible with forecast 8.x. On forecast 9.x it uses rw_model();
#   on older forecast versions it automatically falls back to snaive().
#   Optional modules: prophet and torch. The readxl package is optional and is
#   required only when importing Excel .xlsx/.xls workbooks.
# Prophet is optional. The fable/tidyverts ecosystem is also an excellent choice
# for a full tidy-time-series rewrite; the forecast package is retained here because it
# integrates cleanly with the existing Shiny/Prophet/torch architecture.
#
# IMPORTANT DATA ASSUMPTIONS
#   * Target is NUMERIC, non-negative monthly rainfall amount.
#   * Date column is coercible to Date and observations are monthly and regular.
#   * External regressors are NUMERIC.
#   * Target-derived lag/rolling features are diagnostic only in this app.
#     They are deliberately NOT passed as future xreg values, preventing leakage.
# ==============================================================================

required_pkgs <- c(
  "shiny", "ggplot2", "dplyr", "tidyr", "purrr", "forecast", "DT"
)
APP_VERSION <- "7"

missing_pkgs <- required_pkgs[
  !vapply(required_pkgs, requireNamespace, quietly = TRUE, FUN.VALUE = logical(1))
]
if (length(missing_pkgs)) {
  stop(
    "Missing required package(s): ", paste(missing_pkgs, collapse = ", "),
    "\nInstall with: install.packages(c(",
    paste(sprintf('"%s"', missing_pkgs), collapse = ", "), "))"
  )
}

suppressPackageStartupMessages({
  library(shiny)
  library(ggplot2)
  library(dplyr)
  library(tidyr)
  library(purrr)
  library(forecast)
  library(DT)
})

# Package age is not a launch blocker. Version-specific functionality is
# feature-detected so forecast 8.x and 9.x can both run this application.
FORECAST_VERSION <- utils::packageVersion("forecast")
DT_VERSION <- utils::packageVersion("DT")

HAS_RW_MODEL <- exists(
  "rw_model",
  envir = asNamespace("forecast"),
  inherits = FALSE
)

if (FORECAST_VERSION < "8.0.0") {
  warning(
    "forecast ", as.character(FORECAST_VERSION),
    " is old. Compatibility mode will be attempted; updating is recommended."
  )
}

if (DT_VERSION < "0.20.0") {
  warning(
    "DT ", as.character(DT_VERSION),
    " is old. Interactive-table functionality may be reduced."
  )
}

HAS_PROPHET <- requireNamespace("prophet", quietly = TRUE)
HAS_TORCH   <- requireNamespace("torch", quietly = TRUE)
HAS_TSERIES <- requireNamespace("tseries", quietly = TRUE)
HAS_READXL  <- requireNamespace("readxl", quietly = TRUE)

TORCH_VERSION <- if (HAS_TORCH) {
  utils::packageVersion("torch")
} else {
  numeric_version("0.0.0")
}
TORCH_MIN_VERSION <- numeric_version("0.10.0")

# ------------------------------------------------------------------------------
# General utilities
# ------------------------------------------------------------------------------

`%||%` <- function(x, y) if (is.null(x) || length(x) == 0) y else x

fmt <- function(x, d = 2) {
  ifelse(is.finite(x), format(round(x, d), nsmall = d, trim = TRUE), "NA")
}
pct <- function(x, d = 1) {
  ifelse(is.finite(x), paste0(round(x, d), "%"), "NA")
}
clip_nonnegative <- function(x) pmax(as.numeric(x), 0)

pkg_version_or_na <- function(pkg) {
  if (!requireNamespace(pkg, quietly = TRUE)) return("not installed")
  as.character(utils::packageVersion(pkg))
}

safe_sd <- function(x) {
  s <- stats::sd(x, na.rm = TRUE)
  if (!is.finite(s) || s < 1e-12) 1 else s
}

finite_mean <- function(x) {
  x <- x[is.finite(x)]
  if (!length(x)) NA_real_ else mean(x)
}

month_start <- function(x) {
  as.Date(format(as.Date(x), "%Y-%m-01"))
}

parse_date_safely <- function(x) {
  if (inherits(x, "Date")) return(month_start(x))
  if (inherits(x, "POSIXt")) return(month_start(as.Date(x)))

  # Numeric date support is intentionally explicit rather than silently guessing.
  if (is.numeric(x)) {
    finite_x <- x[is.finite(x)]

    # YYYYMM, e.g. 202601.
    if (length(finite_x) && all(finite_x >= 190001 & finite_x <= 220012)) {
      yy <- floor(x / 100)
      mm <- x %% 100
      out <- suppressWarnings(as.Date(sprintf("%04d-%02d-01", yy, mm)))
      return(month_start(out))
    }

    # Common Excel serial-date range.
    if (length(finite_x) && all(finite_x >= 15000 & finite_x <= 100000)) {
      out <- suppressWarnings(as.Date(x, origin = "1899-12-30"))
      return(month_start(out))
    }
  }

  x <- trimws(as.character(x))

  # Explicit year-month support.
  ym <- grepl("^\\d{4}[-/]\\d{1,2}$", x)
  x2 <- x
  x2[ym] <- paste0(gsub("/", "-", x[ym]), "-01")

  fmts <- c(
    "%Y-%m-%d", "%Y/%m/%d", "%d-%m-%Y", "%d/%m/%Y",
    "%m/%d/%Y", "%Y%m%d", "%b %Y", "%B %Y"
  )

  best <- rep(as.Date(NA), length(x2))
  best_n <- 0L

  for (f in fmts) {
    z <- suppressWarnings(as.Date(x2, format = f))
    n_ok <- sum(!is.na(z))
    if (n_ok > best_n) {
      best <- z
      best_n <- n_ok
    }
  }

  if (best_n < max(1, floor(0.8 * length(x2)))) {
    z <- suppressWarnings(as.Date(x2))
    if (sum(!is.na(z)) > best_n) best <- z
  }

  month_start(best)
}

validate_monthly_data <- function(df, target, external = character()) {
  problems <- character()

  if (!inherits(df$date, "Date") || anyNA(df$date)) {
    problems <- c(problems, "Date parsing failed for one or more rows.")
  }
  if (!is.numeric(df[[target]])) {
    problems <- c(problems, "Target must be numeric.")
  }
  if (any(!is.finite(df[[target]]))) {
    problems <- c(problems, "Target contains missing/non-finite values.")
  }
  if (any(df[[target]] < 0, na.rm = TRUE)) {
    problems <- c(problems, "Rainfall target contains negative values.")
  }
  if (
    is.numeric(df[[target]]) &&
    all(is.finite(df[[target]])) &&
    (length(unique(df[[target]])) < 3L || safe_sd(df[[target]]) < 1e-10)
  ) {
    problems <- c(
      problems,
      "Target has insufficient variation for meaningful forecasting."
    )
  }

  if (length(external)) {
    bad_num <- external[!vapply(df[external], is.numeric, logical(1))]
    if (length(bad_num)) {
      problems <- c(
        problems,
        paste0("External regressors must be numeric: ", paste(bad_num, collapse = ", "))
      )
    }
    if (any(!complete.cases(df[external]))) {
      problems <- c(problems, "External regressors contain missing values.")
    }

    constant_x <- external[vapply(
      df[external],
      constant_or_near_constant,
      logical(1)
    )]

    if (length(constant_x)) {
      problems <- c(
        problems,
        paste0(
          "Remove constant/near-constant external regressor(s): ",
          paste(constant_x, collapse = ", "),
          "."
        )
      )
    }
  }

  if (!anyNA(df$date)) {
    if (anyDuplicated(df$date)) {
      problems <- c(problems, "Duplicate months detected. Aggregate to one row per month first.")
    } else if (nrow(df) >= 2) {
      expected <- seq(min(df$date), max(df$date), by = "month")
      missing_months <- setdiff(expected, df$date)
      if (length(missing_months)) {
        problems <- c(
          problems,
          paste0(
            "Monthly series has ", length(missing_months),
            " gap(s). Impute/resolve gaps before modelling."
          )
        )
      }
    }
  }

  list(ok = length(problems) == 0, problems = problems)
}

make_ts <- function(df, target) {
  y0 <- as.integer(format(df$date[1], "%Y"))
  m0 <- as.integer(format(df$date[1], "%m"))
  stats::ts(df[[target]], start = c(y0, m0), frequency = 12)
}

future_months <- function(last_date, h) {
  seq(month_start(last_date), by = "month", length.out = h + 1L)[-1L]
}

deep_future_plot_frame <- function(deep_result, observed_dates) {
  safe_numeric <- function(x) {
    tryCatch(
      suppressWarnings(as.numeric(x)),
      error = function(e) numeric()
    )
  }

  if (is.null(deep_result) || !is.list(deep_result)) {
    stop("Train the neural rainfall model before requesting its future plot.")
  }

  pred <- safe_numeric(deep_result$pred_future)
  h <- length(pred)
  if (h < 1L) stop("Future neural forecasts are unavailable.")

  numeric_h <- function(x) {
    z <- safe_numeric(x)
    if (length(z) < h) z <- c(z, rep(NA_real_, h - length(z)))
    z[seq_len(h)]
  }

  dates <- tryCatch(
    suppressWarnings(as.Date(observed_dates)),
    error = function(e) as.Date(character())
  )
  dates <- dates[!is.na(dates)]
  if (!length(dates)) {
    stop("The last observed month is unavailable; the future plot cannot be dated.")
  }

  ci <- deep_result$ci_future
  lower_raw <- if (is.list(ci)) ci$lower else NULL
  upper_raw <- if (is.list(ci)) ci$upper else NULL

  d <- data.frame(
    Date = future_months(max(dates), h),
    Forecast = numeric_h(pred),
    Lower = numeric_h(lower_raw),
    Upper = numeric_h(upper_raw),
    stringsAsFactors = FALSE
  )

  if (!any(is.finite(d$Forecast))) {
    stop("Finite future neural forecasts are unavailable.")
  }

  interval_ok <- is.finite(d$Lower) & is.finite(d$Upper)
  if (any(interval_ok)) {
    lower <- pmin(d$Lower[interval_ok], d$Upper[interval_ok])
    upper <- pmax(d$Lower[interval_ok], d$Upper[interval_ok])
    d$Lower[interval_ok] <- pmax(0, lower)
    d$Upper[interval_ok] <- pmax(d$Lower[interval_ok], upper)
  }

  d
}

draw_deep_future_plot_message <- function(message_text) {
  graphics::plot.new()
  graphics::plot.window(xlim = c(0, 1), ylim = c(0, 1))
  graphics::rect(
    0.03, 0.18, 0.97, 0.82,
    col = "#fff7ed", border = "#fdba74", lwd = 1.5
  )
  graphics::text(
    0.5, 0.62, "Future forecast plot unavailable",
    font = 2, cex = 1.05, col = "#9a3412"
  )
  wrapped <- paste(strwrap(as.character(message_text)[1], width = 68), collapse = "\n")
  graphics::text(0.5, 0.43, wrapped, cex = 0.85, col = "#7c2d12")
  graphics::box(col = "#fed7aa")
  invisible(NULL)
}

draw_deep_future_plot <- function(d, target_name, objective = "hurdle") {
  finite_forecast <- is.finite(d$Forecast) & !is.na(d$Date)
  if (!any(finite_forecast)) stop("Finite dated forecasts are unavailable.")

  interval_ok <- finite_forecast & is.finite(d$Lower) & is.finite(d$Upper)
  y_values <- c(d$Forecast[finite_forecast], d$Lower[interval_ok], d$Upper[interval_ok])
  y_limits <- range(y_values, finite = TRUE)
  if (!all(is.finite(y_limits))) stop("A finite plot range could not be calculated.")
  if (diff(y_limits) < 1e-10) {
    padding <- max(1, abs(y_limits[1]) * 0.08)
    y_limits <- y_limits + c(-padding, padding)
  } else {
    padding <- diff(y_limits) * 0.08
    y_limits <- y_limits + c(-padding, padding)
  }
  y_limits[1] <- min(0, y_limits[1])

  subtitle <- if (identical(objective, "hurdle")) {
    "Point forecast = wet-event probability × conditional positive amount"
  } else {
    "Continuous non-negative rainfall amount forecast"
  }

  graphics::par(mar = c(4.2, 4.6, 4.5, 1.2), las = 1)
  graphics::plot(
    d$Date[finite_forecast], d$Forecast[finite_forecast],
    type = "n", ylim = y_limits,
    xlab = "", ylab = as.character(target_name)[1],
    main = "Future deep-learning forecast",
    col.axis = "#475569", col.lab = "#334155", col.main = "#0f172a",
    bty = "l"
  )
  graphics::grid(col = "#e2e8f0", lty = 1)

  interval_index <- which(interval_ok)
  if (length(interval_index) >= 2L) {
    run_id <- cumsum(c(TRUE, diff(interval_index) != 1L))
    for (idx in split(interval_index, run_id)) {
      if (length(idx) < 2L) next
      graphics::polygon(
        x = c(as.numeric(d$Date[idx]), rev(as.numeric(d$Date[idx]))),
        y = c(d$Lower[idx], rev(d$Upper[idx])),
        col = grDevices::adjustcolor("#94a3b8", alpha.f = 0.32),
        border = NA
      )
    }
  }

  graphics::lines(
    d$Date[finite_forecast], d$Forecast[finite_forecast],
    col = "#0f9fa8", lwd = 2.2
  )
  graphics::points(
    d$Date[finite_forecast], d$Forecast[finite_forecast],
    col = "#0f766e", bg = "white", pch = 21, cex = 1.15, lwd = 1.3
  )
  graphics::mtext(subtitle, side = 3, line = 0.45, cex = 0.78, col = "#64748b")
  graphics::legend(
    "topleft",
    legend = c("Neural point forecast", "Validation-calibrated interval"),
    col = c("#0f9fa8", grDevices::adjustcolor("#94a3b8", alpha.f = 0.65)),
    lty = c(1, NA), lwd = c(2.2, NA), pch = c(21, 15),
    pt.bg = c("white", grDevices::adjustcolor("#94a3b8", alpha.f = 0.32)),
    bty = "n", cex = 0.78
  )
  invisible(NULL)
}


# ------------------------------------------------------------------------------
# Data-role detection, coercion and external-regressor management
# ------------------------------------------------------------------------------
source_file_extension <- function(file_info) {
  if (
    is.null(file_info) ||
    is.null(file_info$name) ||
    !nzchar(file_info$name)
  ) {
    return("")
  }

  tolower(tools::file_ext(file_info$name))
}

source_file_type <- function(file_info) {
  ext <- source_file_extension(file_info)

  if (ext == "csv") return("CSV")
  if (ext %in% c("xlsx", "xls")) return("Excel")
  if (!nzchar(ext)) return("Unknown")
  paste0("Unsupported (.", ext, ")")
}

excel_sheet_names <- function(file_info) {
  if (
    is.null(file_info) ||
    !(source_file_extension(file_info) %in% c("xlsx", "xls"))
  ) {
    return(character())
  }

  if (!HAS_READXL) return(character())

  tryCatch(
    readxl::excel_sheets(file_info$datapath),
    error = function(e) character()
  )
}

read_uploaded_source <- function(
    file_info,
    csv_separator = ",",
    csv_decimal = ".",
    excel_sheet = NULL
) {
  if (is.null(file_info)) {
    stop("No uploaded file is available.")
  }

  ext <- source_file_extension(file_info)

  if (identical(ext, "csv")) {
    sep_value <- if (identical(csv_separator, "\\t")) {
      "\t"
    } else {
      csv_separator
    }

    return(
      read.table(
        file_info$datapath,
        header = TRUE,
        sep = sep_value,
        dec = csv_decimal,
        quote = "\"",
        comment.char = "",
        fill = TRUE,
        stringsAsFactors = FALSE,
        check.names = FALSE,
        na.strings = c("", "NA", "NaN", "NULL")
      )
    )
  }

  if (ext %in% c("xlsx", "xls")) {
    if (!HAS_READXL) {
      stop(
        "Excel import requires package 'readxl'. ",
        "Install it with install.packages(\"readxl\"), then restart the app."
      )
    }

    sheets <- readxl::excel_sheets(
      file_info$datapath
    )

    if (!length(sheets)) {
      stop("No readable worksheet was found in the Excel workbook.")
    }

    sheet <- excel_sheet

    if (
      is.null(sheet) ||
      !nzchar(sheet) ||
      !(sheet %in% sheets)
    ) {
      sheet <- sheets[1]
    }

    out <- readxl::read_excel(
      path = file_info$datapath,
      sheet = sheet,
      na = c("", "NA", "NaN", "NULL"),
      .name_repair = "minimal"
    )

    return(
      as.data.frame(
        out,
        stringsAsFactors = FALSE,
        check.names = FALSE
      )
    )
  }

  stop(
    "Unsupported source file type. Upload .csv, .xlsx, or .xls."
  )
}


numeric_coercion <- function(x) {
  if (is.numeric(x)) return(as.numeric(x))

  z <- trimws(as.character(x))
  z[z %in% c("", "NA", "NaN", "NULL", "null", ".", "-")] <- NA_character_
  suppressWarnings(as.numeric(z))
}

numeric_coercion_rate <- function(x) {
  if (is.numeric(x)) return(1)

  raw <- trimws(as.character(x))
  present <- !is.na(raw) & nzchar(raw) &
    !(raw %in% c("NA", "NaN", "NULL", "null", ".", "-"))

  if (!any(present)) return(0)

  z <- suppressWarnings(as.numeric(raw[present]))
  mean(is.finite(z))
}

date_coercion_rate <- function(x) {
  z <- tryCatch(parse_date_safely(x), error = function(e) rep(as.Date(NA), length(x)))
  mean(!is.na(z))
}

column_profile_table <- function(df) {
  if (is.null(df) || !ncol(df)) return(data.frame())

  bind_rows(lapply(names(df), function(nm) {
    x <- df[[nm]]
    num_rate <- numeric_coercion_rate(x)
    date_rate <- date_coercion_rate(x)

    suggested <- if (date_rate >= 0.95 && num_rate < 0.95) {
      "Date candidate"
    } else if (num_rate >= 0.95) {
      "Numeric candidate"
    } else {
      "Other / review"
    }

    data.frame(
      Variable = nm,
      Imported_class = paste(class(x), collapse = "/"),
      Missing_n = sum(is.na(x) | (is.character(x) & trimws(x) == "")),
      Unique_n = length(unique(x[!is.na(x)])),
      Numeric_coercible_pct = 100 * num_rate,
      Date_parseable_pct = 100 * date_rate,
      Suggested_role = suggested,
      stringsAsFactors = FALSE
    )
  }))
}

numeric_candidate_names <- function(df, threshold = 0.95) {
  if (is.null(df)) return(character())
  names(df)[vapply(
    df,
    function(x) numeric_coercion_rate(x) >= threshold,
    logical(1)
  )]
}

guess_date_column <- function(df) {
  if (is.null(df) || !ncol(df)) return(NULL)

  nms <- names(df)
  preferred <- which(tolower(nms) %in% c("date", "ds", "month", "time", "timestamp"))

  if (length(preferred)) {
    for (j in preferred) {
      if (date_coercion_rate(df[[j]]) >= 0.80) return(nms[j])
    }
  }

  rates <- vapply(df, date_coercion_rate, numeric(1))
  if (any(rates >= 0.95)) return(nms[which.max(rates)])

  nms[1]
}

constant_or_near_constant <- function(x) {
  x <- numeric_coercion(x)
  x <- x[is.finite(x)]
  if (length(x) < 2L) return(TRUE)
  length(unique(x)) <= 1L || safe_sd(x) < 1e-10
}

regressor_selection_audit <- function(
    source_df,
    target,
    selected,
    date_col = "date",
    fallback_strategy = "climatology"
) {
  if (is.null(source_df)) return(data.frame())

  candidates <- setdiff(
    numeric_candidate_names(source_df),
    c(date_col, target)
  )

  if (!length(candidates)) {
    return(data.frame(
      Variable = "None",
      Selected = "No",
      Status = "No eligible numeric regressor candidates",
      stringsAsFactors = FALSE
    ))
  }

  bind_rows(lapply(candidates, function(nm) {
    x <- source_df[[nm]]
    z <- numeric_coercion(x)
    finite <- is.finite(z)
    miss_n <- sum(!finite)

    status <- if (constant_or_near_constant(x)) {
      "WARN: constant / near-constant"
    } else if (miss_n > 0) {
      "WARN: missing/non-numeric values"
    } else {
      "PASS"
    }

    data.frame(
      Variable = nm,
      Selected = ifelse(nm %in% selected, "Yes", "No"),
      Imported_class = paste(class(x), collapse = "/"),
      Numeric_coercible_pct = 100 * numeric_coercion_rate(x),
      Missing_or_nonfinite_n = miss_n,
      Unique_numeric_n = length(unique(z[finite])),
      SD = if (sum(finite) >= 2L) sd(z[finite]) else NA_real_,
      Status = status,
      Future_fallback = ifelse(nm %in% selected, fallback_strategy, ""),
      stringsAsFactors = FALSE
    )
  }))
}

fallback_xreg_values <- function(
    history_df,
    dates,
    external,
    strategy = c("climatology", "seasonal_last", "last", "mean")
) {
  strategy <- match.arg(strategy)
  h <- length(dates)

  if (!length(external)) return(NULL)

  out <- as.data.frame(lapply(external, function(nm) {
    x <- as.numeric(history_df[[nm]])

    if (strategy == "seasonal_last") {
      return(repeat_last_season(x, h, 12))
    }

    if (strategy == "last") {
      last_finite <- tail(x[is.finite(x)], 1)
      if (!length(last_finite)) return(rep(NA_real_, h))
      return(rep(last_finite, h))
    }

    if (strategy == "mean") {
      return(rep(mean(x, na.rm = TRUE), h))
    }

    # Monthly climatology: average each calendar month over all historical years.
    hist_month <- as.integer(format(history_df$date, "%m"))
    fut_month <- as.integer(format(dates, "%m"))

    month_mean <- vapply(1:12, function(m) {
      z <- x[hist_month == m]
      if (any(is.finite(z))) mean(z, na.rm = TRUE) else NA_real_
    }, numeric(1))

    vals <- month_mean[fut_month]

    # Defensive fallback for months with no usable historical value.
    vals[!is.finite(vals)] <- mean(x, na.rm = TRUE)
    vals
  }))

  names(out) <- external
  out
}

fallback_strategy_label <- function(x) {
  switch(
    x,
    climatology = "Historical monthly climatology",
    seasonal_last = "Repeat the most recent 12 months",
    last = "Carry the last observed value forward",
    mean = "Historical mean",
    x
  )
}

external_set_risk <- function(df, target, external, train_n = nrow(df)) {
  if (!length(external)) {
    return(list(
      high_dimensional = FALSE,
      max_abs_pairwise_r = NA_real_,
      severe_pair = NULL,
      message = "No external regressors selected."
    ))
  }

  high_dimensional <- length(external) > max(3L, floor(train_n / 10))

  max_r <- NA_real_
  severe_pair <- NULL

  if (length(external) >= 2L) {
    cm <- abs(cor(df[external], use = "pairwise.complete.obs"))
    diag(cm) <- NA_real_

    if (any(is.finite(cm))) {
      idx <- which(cm == max(cm, na.rm = TRUE), arr.ind = TRUE)[1, ]
      max_r <- cm[idx[1], idx[2]]
      severe_pair <- c(
        rownames(cm)[idx[1]],
        colnames(cm)[idx[2]]
      )
    }
  }

  msg <- character()

  if (high_dimensional) {
    msg <- c(
      msg,
      paste0(
        length(external), " regressors for ", train_n,
        " training months is relatively high-dimensional."
      )
    )
  }

  if (is.finite(max_r) && max_r >= 0.90) {
    msg <- c(
      msg,
      paste0(
        "Strong pairwise correlation detected: ",
        paste(severe_pair, collapse = " vs "),
        " (|r| = ", round(max_r, 3), ")."
      )
    )
  }

  list(
    high_dimensional = high_dimensional,
    max_abs_pairwise_r = max_r,
    severe_pair = severe_pair,
    message = if (length(msg)) paste(msg, collapse = " ") else
      "No major dimensionality/pairwise-correlation warning detected."
  )
}

# ------------------------------------------------------------------------------
# Leakage-safe feature engineering
# ------------------------------------------------------------------------------

lag_vec <- function(x, k = 1L) {
  k <- as.integer(k)
  if (k <= 0) return(x)
  c(rep(NA_real_, k), head(x, -k))
}

rolling_previous <- function(x, window, fun = mean) {
  # Feature at t uses x[t-window : t-1], never x[t].
  n <- length(x)
  out <- rep(NA_real_, n)
  if (window < 1L) return(out)
  for (i in seq_len(n)) {
    lo <- i - window
    hi <- i - 1L
    if (lo >= 1L) out[i] <- fun(x[lo:hi], na.rm = TRUE)
  }
  out
}

engineer_diagnostic_features <- function(df, target) {
  y <- df[[target]]

  df |>
    mutate(
      month = as.integer(format(date, "%m")),
      year = as.integer(format(date, "%Y")),
      month_sin = sin(2 * pi * month / 12),
      month_cos = cos(2 * pi * month / 12),
      lag_1 = lag_vec(y, 1),
      lag_3 = lag_vec(y, 3),
      lag_6 = lag_vec(y, 6),
      lag_12 = lag_vec(y, 12),
      roll_mean_3 = rolling_previous(y, 3, mean),
      roll_sd_3 = rolling_previous(y, 3, sd),
      roll_mean_6 = rolling_previous(y, 6, mean),
      roll_sd_6 = rolling_previous(y, 6, sd),
      roll_mean_12 = rolling_previous(y, 12, mean),
      roll_sd_12 = rolling_previous(y, 12, sd),
      diff_1_lagged = lag_vec(y, 1) - lag_vec(y, 2),
      diff_12_lagged = lag_vec(y, 1) - lag_vec(y, 13)
    )
}

# ------------------------------------------------------------------------------
# Accuracy metrics
# ------------------------------------------------------------------------------

seasonal_scale <- function(train, m = 12L) {
  train <- as.numeric(train)
  if (length(train) <= m) return(list(mae = NA_real_, mse = NA_real_))
  d <- train[(m + 1L):length(train)] - train[1:(length(train) - m)]
  list(
    mae = mean(abs(d), na.rm = TRUE),
    mse = mean(d^2, na.rm = TRUE)
  )
}

calc_metrics <- function(actual, pred, train_ref, m = 12L) {
  n <- min(length(actual), length(pred))
  actual <- as.numeric(actual)[seq_len(n)]
  pred <- as.numeric(pred)[seq_len(n)]

  ok <- is.finite(actual) & is.finite(pred)
  actual <- actual[ok]
  pred <- pred[ok]

  if (!length(actual)) {
    return(data.frame(
      N = 0, RMSE = NA, MAE = NA, MASE = NA, RMSSE = NA,
      sMAPE = NA, WAPE = NA, MAPE_nonzero = NA, R2 = NA,
      Bias = NA, MaxAE = NA
    ))
  }

  e <- pred - actual
  scale <- seasonal_scale(train_ref, m)

  smape_denom <- abs(actual) + abs(pred)
  smape <- if (any(smape_denom > 1e-12)) {
    mean(200 * abs(e[smape_denom > 1e-12]) / smape_denom[smape_denom > 1e-12])
  } else 0

  nz <- abs(actual) > 1e-12
  mape_nz <- if (any(nz)) mean(abs(e[nz] / actual[nz])) * 100 else NA_real_

  wape <- if (sum(abs(actual)) > 1e-12) {
    sum(abs(e)) / sum(abs(actual)) * 100
  } else NA_real_

  sst <- sum((actual - mean(actual))^2)
  r2 <- if (sst > 1e-12) 1 - sum(e^2) / sst else NA_real_

  data.frame(
    N = length(actual),
    RMSE = sqrt(mean(e^2)),
    MAE = mean(abs(e)),
    MASE = if (is.finite(scale$mae) && scale$mae > 1e-12) mean(abs(e)) / scale$mae else NA_real_,
    RMSSE = if (is.finite(scale$mse) && scale$mse > 1e-12) sqrt(mean(e^2) / scale$mse) else NA_real_,
    sMAPE = smape,
    WAPE = wape,
    MAPE_nonzero = mape_nz,
    R2 = r2,
    Bias = mean(e),      # positive = overprediction
    MaxAE = max(abs(e))
  )
}

interval_metrics <- function(actual, lower, upper, level = 0.95) {
  n <- min(length(actual), length(lower), length(upper))
  if (n < 1L) {
    return(data.frame(Coverage = NA, Width = NA, Winkler = NA))
  }

  actual <- as.numeric(actual)[seq_len(n)]
  lower <- as.numeric(lower)[seq_len(n)]
  upper <- as.numeric(upper)[seq_len(n)]

  ok <- is.finite(actual) & is.finite(lower) & is.finite(upper)
  actual <- actual[ok]
  lower <- lower[ok]
  upper <- upper[ok]

  if (!length(actual)) {
    return(data.frame(Coverage = NA, Width = NA, Winkler = NA))
  }

  alpha <- 1 - level
  width <- upper - lower
  score <- width +
    (2 / alpha) * (lower - actual) * (actual < lower) +
    (2 / alpha) * (actual - upper) * (actual > upper)

  data.frame(
    Coverage = mean(actual >= lower & actual <= upper) * 100,
    Width = mean(width),
    Winkler = mean(score)
  )
}

conformal_interval <- function(pred, calibration_errors, level = 0.95) {
  e <- abs(as.numeric(calibration_errors))
  e <- e[is.finite(e)]

  if (length(e) < 4L) {
    return(data.frame(
      forecast = as.numeric(pred),
      lower = NA_real_,
      upper = NA_real_
    ))
  }

  # Finite-sample split-conformal quantile. For time series this is best viewed
  # as a calibration heuristic unless exchangeability is plausible.
  p <- min(1, ceiling((length(e) + 1) * level) / length(e))
  q <- as.numeric(stats::quantile(e, probs = p, type = 1, names = FALSE))

  data.frame(
    forecast = as.numeric(pred),
    lower = clip_nonnegative(as.numeric(pred) - q),
    upper = as.numeric(pred) + q
  )
}

# ------------------------------------------------------------------------------
# Forecast object helpers
# ------------------------------------------------------------------------------

extract_forecast <- function(fc, h = NULL, level_col = NULL) {
  mean_fc <- as.numeric(fc$mean)
  if (!is.null(h)) mean_fc <- tail(mean_fc, h)

  lo <- hi <- rep(NA_real_, length(mean_fc))

  if (!is.null(fc$lower) && !is.null(fc$upper)) {
    if (is.matrix(fc$lower)) {
      j <- level_col %||% ncol(fc$lower)
      lo <- tail(as.numeric(fc$lower[, j]), length(mean_fc))
      hi <- tail(as.numeric(fc$upper[, j]), length(mean_fc))
    } else {
      lo <- tail(as.numeric(fc$lower), length(mean_fc))
      hi <- tail(as.numeric(fc$upper), length(mean_fc))
    }
  }

  data.frame(
    forecast = clip_nonnegative(mean_fc),
    lower = clip_nonnegative(lo),
    upper = hi
  )
}

# ------------------------------------------------------------------------------
# Exogenous regressor handling
# ------------------------------------------------------------------------------

calendar_xreg <- function(dates) {
  m <- as.integer(format(dates, "%m"))
  data.frame(
    month_sin = sin(2 * pi * m / 12),
    month_cos = cos(2 * pi * m / 12)
  )
}

repeat_last_season <- function(x, h, m = 12L) {
  x <- as.numeric(x)
  if (!length(x)) return(rep(NA_real_, h))
  k <- min(m, length(x))
  base <- tail(x, k)
  rep(base, length.out = h)
}

historical_xreg <- function(df, external, include_calendar = FALSE) {
  pieces <- list()
  if (length(external)) pieces[[1]] <- as.data.frame(df[external])
  if (include_calendar) pieces[[length(pieces) + 1L]] <- calendar_xreg(df$date)
  if (!length(pieces)) return(NULL)
  as.matrix(do.call(cbind, pieces))
}

future_xreg <- function(
    history_df,
    dates,
    external,
    include_calendar = FALSE,
    observed_df = NULL,
    use_observed = FALSE,
    uploaded_scenario = NULL,
    fallback_strategy = "climatology"
) {
  pieces <- list()

  if (length(external)) {
    if (!is.null(uploaded_scenario)) {
      if (!all(external %in% names(uploaded_scenario))) {
        stop("Future scenario is missing one or more external regressor columns.")
      }

      if (".scenario_date" %in% names(uploaded_scenario)) {
        key <- match(month_start(dates), uploaded_scenario$.scenario_date)

        if (anyNA(key)) {
          missing_dates <- format(
            month_start(dates)[is.na(key)],
            "%Y-%m"
          )
          stop(
            "Future scenario is missing forecast month(s): ",
            paste(missing_dates, collapse = ", ")
          )
        }

        ext <- uploaded_scenario[key, external, drop = FALSE]
      } else {
        if (nrow(uploaded_scenario) < length(dates)) {
          stop("Future scenario has fewer rows than the forecast horizon.")
        }
        ext <- uploaded_scenario[seq_along(dates), external, drop = FALSE]
      }
    } else if (use_observed && !is.null(observed_df)) {
      ext <- observed_df[seq_along(dates), external, drop = FALSE]
    } else {
      ext <- fallback_xreg_values(
        history_df = history_df,
        dates = dates,
        external = external,
        strategy = fallback_strategy
      )
    }
    pieces[[length(pieces) + 1L]] <- ext
  }

  if (include_calendar) {
    pieces[[length(pieces) + 1L]] <- calendar_xreg(dates)
  }

  if (!length(pieces)) return(NULL)
  as.matrix(do.call(cbind, pieces))
}

read_future_scenario <- function(fileinfo, external) {
  if (is.null(fileinfo) || !length(external)) return(NULL)

  x <- read.csv(
    fileinfo$datapath,
    stringsAsFactors = FALSE,
    check.names = FALSE
  )

  if (!all(external %in% names(x))) {
    stop(
      "Future scenario CSV must contain: ",
      paste(external, collapse = ", ")
    )
  }

  x[external] <- lapply(
    x[external],
    function(z) suppressWarnings(as.numeric(z))
  )

  if (any(!complete.cases(x[external]))) {
    stop("Future scenario contains missing/non-numeric external values.")
  }

  # If a date-like key is supplied, retain a normalized monthly key and use it
  # for exact forecast-horizon alignment. Otherwise row order is used.
  date_candidates <- intersect(
    c("date", "Date", "ds", "month", "Month"),
    names(x)
  )

  if (length(date_candidates)) {
    dc <- date_candidates[1]
    z <- parse_date_safely(x[[dc]])

    if (anyNA(z)) {
      stop(
        "The future scenario date column '", dc,
        "' could not be parsed completely."
      )
    }
    if (anyDuplicated(z)) {
      stop("Future scenario contains duplicate months.")
    }

    x$.scenario_date <- z
    x <- x[order(x$.scenario_date), , drop = FALSE]
  }

  x
}


# ------------------------------------------------------------------------------
# Advanced statistical diagnostics
# ------------------------------------------------------------------------------

complete_year_matrix <- function(df, target) {
  d <- df |>
    transmute(
      year = as.integer(format(date, "%Y")),
      month = as.integer(format(date, "%m")),
      value = .data[[target]]
    )

  good_years <- d |>
    group_by(year) |>
    summarise(
      n = n(),
      months = n_distinct(month),
      complete = n == 12L && months == 12L,
      .groups = "drop"
    ) |>
    filter(complete) |>
    pull(year)

  if (!length(good_years)) {
    return(matrix(numeric(), nrow = 0, ncol = 12))
  }

  w <- d |>
    filter(year %in% good_years) |>
    select(year, month, value) |>
    tidyr::pivot_wider(names_from = month, values_from = value) |>
    arrange(year)

  month_cols <- as.character(1:12)
  missing_cols <- setdiff(month_cols, names(w))
  for (nm in missing_cols) w[[nm]] <- NA_real_

  w <- w[, c("year", month_cols), drop = FALSE]
  m <- as.matrix(w[, -1, drop = FALSE])
  storage.mode(m) <- "double"
  rownames(m) <- w$year
  colnames(m) <- month.abb
  m
}

matched_rank_biserial <- function(d) {
  d <- as.numeric(d)
  d <- d[is.finite(d) & abs(d) > 1e-12]
  if (!length(d)) return(NA_real_)

  r <- rank(abs(d), ties.method = "average")
  sum(sign(d) * r) / sum(r)
}

monthly_block_bootstrap <- function(
    df, target, B = 500L, conf = 0.95, seed = 2026L
) {
  B <- max(100L, as.integer(B))
  alpha <- 1 - conf
  mat <- complete_year_matrix(df, target)

  full <- df |>
    mutate(
      Month_n = as.integer(format(date, "%m")),
      Month = factor(month.abb[Month_n], levels = month.abb)
    ) |>
    group_by(Month_n, Month) |>
    summarise(
      N_all = n(),
      Mean = mean(.data[[target]]),
      Median = median(.data[[target]]),
      SD = sd(.data[[target]]),
      P10 = unname(quantile(.data[[target]], 0.10)),
      P90 = unname(quantile(.data[[target]], 0.90)),
      Zero_pct = 100 * mean(.data[[target]] <= 1e-12),
      .groups = "drop"
    ) |>
    arrange(Month_n)

  full$Complete_years <- nrow(mat)
  full$Mean_CI_Lo <- NA_real_
  full$Mean_CI_Hi <- NA_real_

  if (nrow(mat) >= 4L) {
    set.seed(seed)

    boot_means <- replicate(
      B,
      {
        idx <- sample(seq_len(nrow(mat)), nrow(mat), replace = TRUE)
        colMeans(mat[idx, , drop = FALSE], na.rm = TRUE)
      }
    )

    if (is.vector(boot_means)) {
      boot_means <- matrix(boot_means, nrow = 12)
    }

    full$Mean_CI_Lo <- apply(
      boot_means, 1,
      stats::quantile,
      probs = alpha / 2,
      na.rm = TRUE,
      names = FALSE
    )
    full$Mean_CI_Hi <- apply(
      boot_means, 1,
      stats::quantile,
      probs = 1 - alpha / 2,
      na.rm = TRUE,
      names = FALSE
    )
  }

  full$Mean_rank <- rank(-full$Mean, ties.method = "min")
  full |>
    select(
      Month, N_all, Complete_years, Mean, Mean_CI_Lo, Mean_CI_Hi,
      Median, SD, P10, P90, Zero_pct, Mean_rank
    )
}

season_pairwise_tests <- function(df, target, alpha = 0.05) {
  mat <- complete_year_matrix(df, target)

  if (nrow(mat) < 4L) {
    return(data.frame(
      Month_1 = character(),
      Month_2 = character(),
      Complete_years = integer(),
      Median_difference = numeric(),
      Rank_biserial = numeric(),
      p_raw = numeric(),
      p_Holm = numeric(),
      Significant = character()
    ))
  }

  pairs <- combn(seq_len(12), 2, simplify = FALSE)

  out <- bind_rows(lapply(pairs, function(ix) {
    x <- mat[, ix[1]]
    y <- mat[, ix[2]]
    d <- x - y

    tst <- tryCatch(
      suppressWarnings(
        stats::wilcox.test(
          x, y,
          paired = TRUE,
          exact = FALSE,
          correct = TRUE
        )
      ),
      error = function(e) NULL
    )

    data.frame(
      Month_1 = month.abb[ix[1]],
      Month_2 = month.abb[ix[2]],
      Complete_years = sum(is.finite(d)),
      Median_difference = median(d, na.rm = TRUE),
      Rank_biserial = matched_rank_biserial(d),
      p_raw = if (is.null(tst)) NA_real_ else tst$p.value,
      stringsAsFactors = FALSE
    )
  }))

  out$p_Holm <- stats::p.adjust(out$p_raw, method = "holm")
  out$Significant <- ifelse(
    is.finite(out$p_Holm) & out$p_Holm < alpha,
    "Yes", "No"
  )

  out |>
    arrange(p_Holm, desc(abs(Rank_biserial)))
}

theil_sen_slope <- function(x, y) {
  x <- as.numeric(x)
  y <- as.numeric(y)
  ok <- is.finite(x) & is.finite(y)
  x <- x[ok]
  y <- y[ok]

  if (length(x) < 3L) return(NA_real_)

  slopes <- unlist(lapply(seq_len(length(x) - 1L), function(i) {
    dx <- x[(i + 1L):length(x)] - x[i]
    dy <- y[(i + 1L):length(y)] - y[i]
    z <- dy[abs(dx) > 1e-12] / dx[abs(dx) > 1e-12]
    z[is.finite(z)]
  }))

  if (!length(slopes)) NA_real_ else median(slopes)
}

newey_west_slope <- function(x, y, lag = NULL, conf = 0.95) {
  x <- as.numeric(x)
  y <- as.numeric(y)
  ok <- is.finite(x) & is.finite(y)
  x <- x[ok]
  y <- y[ok]
  n <- length(y)

  if (n < 6L) {
    return(data.frame(
      Slope = NA_real_, SE_HAC = NA_real_, CI_Lo = NA_real_,
      CI_Hi = NA_real_, p_HAC = NA_real_, HAC_lag = NA_integer_
    ))
  }

  X <- cbind(Intercept = 1, x = x)
  xtx_inv <- tryCatch(
    solve(crossprod(X)),
    error = function(e) NULL
  )

  if (is.null(xtx_inv)) {
    return(data.frame(
      Slope = NA_real_, SE_HAC = NA_real_, CI_Lo = NA_real_,
      CI_Hi = NA_real_, p_HAC = NA_real_, HAC_lag = NA_integer_
    ))
  }

  beta <- as.numeric(xtx_inv %*% crossprod(X, y))
  e <- y - as.numeric(X %*% beta)
  k <- ncol(X)

  if (is.null(lag)) {
    lag <- floor(4 * (n / 100)^(2 / 9))
  }
  lag <- max(0L, min(as.integer(lag), n - 2L))

  meat <- matrix(0, k, k)

  for (t in seq_len(n)) {
    meat <- meat + e[t]^2 * tcrossprod(X[t, ])
  }

  if (lag > 0L) {
    for (ell in seq_len(lag)) {
      weight <- 1 - ell / (lag + 1)

      for (t in (ell + 1L):n) {
        cross <- e[t] * e[t - ell] *
          tcrossprod(X[t, ], X[t - ell, ])

        meat <- meat + weight * (cross + t(cross))
      }
    }
  }

  vcov_hac <- xtx_inv %*% meat %*% xtx_inv

  if (n > k) {
    vcov_hac <- vcov_hac * n / (n - k)
  }

  se <- sqrt(pmax(diag(vcov_hac), 0))
  slope_se <- se[2]
  df <- max(1, n - k)
  tval <- beta[2] / slope_se
  pval <- if (is.finite(tval)) {
    2 * stats::pt(abs(tval), df = df, lower.tail = FALSE)
  } else NA_real_

  crit <- stats::qt(1 - (1 - conf) / 2, df = df)

  data.frame(
    Slope = beta[2],
    SE_HAC = slope_se,
    CI_Lo = beta[2] - crit * slope_se,
    CI_Hi = beta[2] + crit * slope_se,
    p_HAC = pval,
    HAC_lag = lag
  )
}

pettitt_test <- function(x) {
  x <- as.numeric(x)
  x <- x[is.finite(x)]
  n <- length(x)

  if (n < 6L) {
    return(list(
      K = NA_real_,
      p_value = NA_real_,
      change_index = NA_integer_
    ))
  }

  U <- numeric(n - 1L)

  for (t in seq_len(n - 1L)) {
    left <- x[seq_len(t)]
    right <- x[(t + 1L):n]
    U[t] <- sum(outer(left, right, FUN = "-") |> sign())
  }

  idx <- which.max(abs(U))
  K <- abs(U[idx])

  p <- min(
    1,
    2 * exp((-6 * K^2) / (n^3 + n^2))
  )

  list(
    K = K,
    p_value = p,
    change_index = idx,
    U = U
  )
}

annual_trend_diagnostics <- function(df, target, alpha = 0.05) {
  annual_all <- df |>
    mutate(year = as.integer(format(date, "%Y"))) |>
    group_by(year) |>
    summarise(
      months = n(),
      total = sum(.data[[target]], na.rm = TRUE),
      mean_month = mean(.data[[target]], na.rm = TRUE),
      .groups = "drop"
    )

  annual <- annual_all |>
    filter(months == 12L)

  if (nrow(annual) < 3L) {
    return(list(
      annual = annual,
      table = data.frame(
        Diagnostic = "Complete annual series",
        Estimate = nrow(annual),
        p_value = NA_real_,
        CI_Lo = NA_real_,
        CI_Hi = NA_real_,
        Interpretation = "Too few complete years for annual trend inference."
      ),
      pettitt = NULL
    ))
  }

  sp <- if (nrow(annual) >= 5L) {
    tryCatch(
      suppressWarnings(
        stats::cor.test(
          annual$year,
          annual$total,
          method = "spearman",
          exact = FALSE
        )
      ),
      error = function(e) NULL
    )
  } else NULL

  lm_fit <- stats::lm(total ~ year, data = annual)
  lm_ci <- tryCatch(
    stats::confint(lm_fit, "year", level = 1 - alpha),
    error = function(e) c(NA_real_, NA_real_)
  )

  hac <- newey_west_slope(
    annual$year,
    annual$total,
    conf = 1 - alpha
  )

  sen <- theil_sen_slope(annual$year, annual$total)
  pt <- pettitt_test(annual$total)

  cp_year <- if (
    !is.null(pt) &&
    is.finite(pt$change_index) &&
    pt$change_index >= 1L &&
    pt$change_index < nrow(annual)
  ) {
    annual$year[pt$change_index]
  } else NA_integer_

  baseline <- mean(annual$total, na.rm = TRUE)
  sen_decade_pct <- if (
    is.finite(sen) &&
    is.finite(baseline) &&
    abs(baseline) > 1e-12
  ) {
    100 * (10 * sen) / baseline
  } else NA_real_

  tab <- bind_rows(
    data.frame(
      Diagnostic = "Complete years used",
      Estimate = nrow(annual),
      p_value = NA_real_,
      CI_Lo = NA_real_,
      CI_Hi = NA_real_,
      Interpretation = "Partial first/last years are excluded from annual trend inference."
    ),
    data.frame(
      Diagnostic = "Spearman monotonic trend (rho)",
      Estimate = if (is.null(sp)) NA_real_ else unname(sp$estimate),
      p_value = if (is.null(sp)) NA_real_ else sp$p.value,
      CI_Lo = NA_real_,
      CI_Hi = NA_real_,
      Interpretation = "Nonparametric monotonic association between calendar year and annual total."
    ),
    data.frame(
      Diagnostic = "OLS annual slope",
      Estimate = unname(stats::coef(lm_fit)["year"]),
      p_value = summary(lm_fit)$coefficients["year", "Pr(>|t|)"],
      CI_Lo = lm_ci[1],
      CI_Hi = lm_ci[2],
      Interpretation = "Linear slope; classical inference assumes independent homoskedastic residuals."
    ),
    data.frame(
      Diagnostic = "HAC-robust annual slope",
      Estimate = hac$Slope,
      p_value = hac$p_HAC,
      CI_Lo = hac$CI_Lo,
      CI_Hi = hac$CI_Hi,
      Interpretation = paste0(
        "Newey-West-style HAC inference with lag ",
        hac$HAC_lag,
        "; useful as a serial-correlation/heteroskedasticity sensitivity check."
      )
    ),
    data.frame(
      Diagnostic = "Theil-Sen slope",
      Estimate = sen,
      p_value = NA_real_,
      CI_Lo = NA_real_,
      CI_Hi = NA_real_,
      Interpretation = "Robust median pairwise slope; descriptive effect magnitude."
    ),
    data.frame(
      Diagnostic = "Theil-Sen change per decade (%)",
      Estimate = sen_decade_pct,
      p_value = NA_real_,
      CI_Lo = NA_real_,
      CI_Hi = NA_real_,
      Interpretation = "Ten-year Sen slope relative to the mean complete-year total."
    ),
    data.frame(
      Diagnostic = "Pettitt change-point year",
      Estimate = cp_year,
      p_value = if (is.null(pt)) NA_real_ else pt$p_value,
      CI_Lo = NA_real_,
      CI_Hi = NA_real_,
      Interpretation = "Exploratory single abrupt location-shift screen; serial dependence can affect its nominal p-value."
    )
  )

  list(
    annual = annual,
    annual_all = annual_all,
    lm_fit = lm_fit,
    hac = hac,
    sen_slope = sen,
    pettitt = pt,
    change_year = cp_year,
    table = tab
  )
}

run_tseries_test <- function(x, test = c("ADF", "KPSS", "PP")) {
  test <- match.arg(test)
  x <- as.numeric(x)
  x <- x[is.finite(x)]

  if (!HAS_TSERIES || length(x) < 16L) {
    return(c(statistic = NA_real_, p_value = NA_real_))
  }

  obj <- tryCatch(
    switch(
      test,
      ADF = tseries::adf.test(x, alternative = "stationary"),
      KPSS = tseries::kpss.test(x, null = "Level"),
      PP = tseries::pp.test(x, alternative = "stationary")
    ),
    error = function(e) NULL
  )

  if (is.null(obj)) {
    return(c(statistic = NA_real_, p_value = NA_real_))
  }

  c(
    statistic = unname(obj$statistic[1]),
    p_value = obj$p.value
  )
}

stationarity_diagnostics <- function(yts, alpha = 0.05) {
  raw <- as.numeric(yts)

  transformations <- list(
    Raw = raw,
    `First difference` = if (length(raw) > 1L) diff(raw) else numeric(),
    `Seasonal difference (12)` = if (length(raw) > 12L) diff(raw, lag = 12) else numeric(),
    `First + seasonal difference` = if (length(raw) > 13L) diff(diff(raw, lag = 12)) else numeric()
  )

  tests <- c("ADF", "KPSS", "PP")

  tab <- bind_rows(lapply(names(transformations), function(tr_name) {
    z <- transformations[[tr_name]]

    bind_rows(lapply(tests, function(tt) {
      r <- run_tseries_test(z, tt)
      null <- if (tt == "KPSS") "Level stationarity" else "Unit root / non-stationarity"

      decision <- if (!is.finite(r["p_value"])) {
        "Unavailable"
      } else if (tt == "KPSS") {
        if (r["p_value"] < alpha) {
          "Reject stationarity null"
        } else {
          "Do not reject stationarity null"
        }
      } else {
        if (r["p_value"] < alpha) {
          "Reject unit-root null"
        } else {
          "Do not reject unit-root null"
        }
      }

      data.frame(
        Transformation = tr_name,
        Test = tt,
        Null = null,
        Statistic = r["statistic"],
        p_value = r["p_value"],
        Decision = decision,
        stringsAsFactors = FALSE
      )
    }))
  }))

  nd <- bind_rows(lapply(c("kpss", "adf", "pp"), function(tt) {
    val <- tryCatch(
      forecast::ndiffs(yts, alpha = alpha, test = tt),
      error = function(e) NA_integer_
    )

    data.frame(
      Type = "Regular differences",
      Method = toupper(tt),
      Suggested = val,
      stringsAsFactors = FALSE
    )
  }))

  ns_methods <- c("seas", "ocsb")
  ns <- bind_rows(lapply(ns_methods, function(tt) {
    val <- tryCatch(
      forecast::nsdiffs(yts, alpha = alpha, test = tt),
      error = function(e) NA_integer_
    )

    data.frame(
      Type = "Seasonal differences",
      Method = toupper(tt),
      Suggested = val,
      stringsAsFactors = FALSE
    )
  }))

  list(
    tests = tab,
    differencing = bind_rows(nd, ns)
  )
}

dependence_diagnostics <- function(yts, max_lag = 36L) {
  y <- as.numeric(yts)
  n <- length(y)
  max_lag <- max(1L, min(as.integer(max_lag), n - 1L))

  a <- stats::acf(yts, lag.max = max_lag, plot = FALSE)
  p <- stats::pacf(yts, lag.max = max_lag, plot = FALSE)

  acf_vals <- as.numeric(a$acf)[-1]
  acf_lags <- seq_along(acf_vals)
  pacf_vals <- as.numeric(p$acf)
  pacf_lags <- seq_along(pacf_vals)

  lag_set <- unique(
    pmin(
      c(1, 2, 3, 6, 12, 18, 24, 36),
      max_lag
    )
  )

  lag_tab <- data.frame(
    Lag = lag_set,
    ACF = acf_vals[lag_set],
    PACF = pacf_vals[lag_set],
    Approx_95_bound = 1.96 / sqrt(n),
    stringsAsFactors = FALSE
  )

  seasonal_diff <- if (n > 12L) diff(y, lag = 12) else numeric()

  stl_rem <- tryCatch(
    {
      fit <- stats::stl(yts, s.window = "periodic", robust = TRUE)
      as.numeric(fit$time.series[, "remainder"])
    },
    error = function(e) numeric()
  )

  lb_one <- function(z, label) {
    z <- z[is.finite(z)]
    lag <- if (length(z) >= 8L) {
      max(1L, min(24L, floor(length(z) / 5L)))
    } else 1L

    bt <- if (length(z) > lag + 2L) {
      tryCatch(
        stats::Box.test(z, lag = lag, type = "Ljung-Box"),
        error = function(e) NULL
      )
    } else NULL

    data.frame(
      Series = label,
      N = length(z),
      LjungBox_lag = lag,
      LjungBox_stat = if (is.null(bt)) NA_real_ else unname(bt$statistic),
      p_value = if (is.null(bt)) NA_real_ else bt$p.value,
      stringsAsFactors = FALSE
    )
  }

  lb <- bind_rows(
    lb_one(y, "Raw"),
    lb_one(seasonal_diff, "Seasonally differenced"),
    lb_one(stl_rem, "STL remainder")
  )

  spec <- tryCatch(
    stats::spectrum(
      yts,
      plot = FALSE,
      detrend = TRUE,
      demean = TRUE,
      spans = c(3, 3)
    ),
    error = function(e) NULL
  )

  dominant_frequency <- dominant_period_months <- NA_real_

  if (!is.null(spec) && length(spec$freq)) {
    good <- is.finite(spec$freq) & is.finite(spec$spec) & spec$freq > 0
    if (any(good)) {
      j <- which.max(spec$spec[good])
      ff <- spec$freq[good][j]
      dominant_frequency <- ff
      dominant_period_months <- if (ff > 0) 12 / ff else NA_real_
    }
  }

  list(
    lag_table = lag_tab,
    ljung_box = lb,
    acf = data.frame(Lag = acf_lags, Value = acf_vals, Type = "ACF"),
    pacf = data.frame(Lag = pacf_lags, Value = pacf_vals, Type = "PACF"),
    spectrum = spec,
    dominant_frequency = dominant_frequency,
    dominant_period_months = dominant_period_months
  )
}

distribution_diagnostics <- function(df, target) {
  y <- as.numeric(df[[target]])
  y <- y[is.finite(y)]

  q <- stats::quantile(
    y,
    probs = c(.01, .05, .10, .25, .50, .75, .90, .95, .99),
    names = FALSE
  )

  dispersion <- if (mean(y) > 1e-12) stats::var(y) / mean(y) else NA_real_

  data.frame(
    Diagnostic = c(
      "N", "Mean", "Median", "SD", "CV (%)", "Variance / mean",
      "Skewness", "Excess kurtosis", "Zero months (%)",
      "P01", "P05", "P10", "P25", "P50", "P75", "P90", "P95", "P99",
      "Maximum", "log1p skewness"
    ),
    Value = c(
      length(y), mean(y), median(y), sd(y),
      if (mean(y) > 1e-12) 100 * sd(y) / mean(y) else NA_real_,
      dispersion,
      safe_skewness(y),
      safe_excess_kurtosis(y),
      100 * mean(y <= 1e-12),
      q,
      max(y),
      safe_skewness(log1p(y))
    ),
    stringsAsFactors = FALSE
  )
}

extreme_threshold_diagnostics <- function(
    df, target, selected_prob = 0.95
) {
  probs <- sort(unique(c(0.90, 0.95, 0.99, selected_prob)))
  y <- as.numeric(df[[target]])

  bind_rows(lapply(probs, function(pr) {
    thr <- unname(stats::quantile(y, pr, na.rm = TRUE))
    idx <- which(y > thr)
    exc <- y[idx] - thr
    gaps <- if (length(idx) >= 2L) diff(idx) else numeric()

    data.frame(
      Quantile = pr,
      Threshold = thr,
      Exceedances = length(idx),
      Exceedance_pct = 100 * length(idx) / length(y),
      Mean_excess = if (length(exc)) mean(exc) else NA_real_,
      Median_excess = if (length(exc)) median(exc) else NA_real_,
      Max_value = if (length(idx)) max(y[idx]) else NA_real_,
      Median_gap_months = if (length(gaps)) median(gaps) else NA_real_,
      stringsAsFactors = FALSE
    )
  }))
}

lagged_correlation <- function(x, y, lag) {
  x <- as.numeric(x)
  y <- as.numeric(y)
  n <- min(length(x), length(y))
  x <- x[seq_len(n)]
  y <- y[seq_len(n)]

  if (lag > 0L) {
    xx <- x[seq_len(n - lag)]
    yy <- y[(lag + 1L):n]
  } else if (lag < 0L) {
    k <- abs(lag)
    xx <- x[(k + 1L):n]
    yy <- y[seq_len(n - k)]
  } else {
    xx <- x
    yy <- y
  }

  ok <- is.finite(xx) & is.finite(yy)
  sx <- if (sum(ok) >= 2L) stats::sd(xx[ok]) else NA_real_
  sy <- if (sum(ok) >= 2L) stats::sd(yy[ok]) else NA_real_

  if (
    sum(ok) < 5L ||
    !is.finite(sx) || !is.finite(sy) ||
    sx <= 1e-12 || sy <= 1e-12
  ) {
    return(NA_real_)
  }

  stats::cor(xx[ok], yy[ok])
}

external_association_statistics <- function(
    df, target, external, max_lag = 12L, alpha = 0.05
) {
  if (!length(external)) {
    return(list(
      table = data.frame(
        Note = "No external regressors are selected."
      ),
      lag_curves = data.frame()
    ))
  }

  y <- df[[target]]
  month <- factor(format(df$date, "%m"))
  time_index <- seq_len(nrow(df))

  y_adj <- tryCatch(
    stats::residuals(stats::lm(y ~ month + time_index)),
    error = function(e) y - mean(y)
  )

  rows <- list()
  lag_rows <- list()

  for (nm in external) {
    x <- df[[nm]]

    x_adj <- tryCatch(
      stats::residuals(stats::lm(x ~ month + time_index)),
      error = function(e) x - mean(x)
    )

    pear <- tryCatch(
      stats::cor.test(x, y, method = "pearson"),
      error = function(e) NULL
    )

    spear <- tryCatch(
      suppressWarnings(
        stats::cor.test(x, y, method = "spearman", exact = FALSE)
      ),
      error = function(e) NULL
    )

    adj_pear <- tryCatch(
      stats::cor.test(x_adj, y_adj, method = "pearson"),
      error = function(e) NULL
    )

    adj_spear <- tryCatch(
      suppressWarnings(
        stats::cor.test(
          x_adj, y_adj,
          method = "spearman",
          exact = FALSE
        )
      ),
      error = function(e) NULL
    )

    lags <- -as.integer(max_lag):as.integer(max_lag)
    rr <- vapply(
      lags,
      function(lg) lagged_correlation(x_adj, y_adj, lg),
      numeric(1)
    )

    best_j <- if (any(is.finite(rr))) {
      which.max(abs(replace(rr, !is.finite(rr), -Inf)))
    } else NA_integer_

    rows[[nm]] <- data.frame(
      Regressor = nm,
      Pearson_r = if (is.null(pear)) NA_real_ else unname(pear$estimate),
      Pearson_p = if (is.null(pear)) NA_real_ else pear$p.value,
      Spearman_rho = if (is.null(spear)) NA_real_ else unname(spear$estimate),
      Spearman_p = if (is.null(spear)) NA_real_ else spear$p.value,
      Adjusted_Pearson_r = if (is.null(adj_pear)) NA_real_ else unname(adj_pear$estimate),
      Adjusted_Pearson_p = if (is.null(adj_pear)) NA_real_ else adj_pear$p.value,
      Adjusted_Spearman_rho = if (is.null(adj_spear)) NA_real_ else unname(adj_spear$estimate),
      Adjusted_Spearman_p = if (is.null(adj_spear)) NA_real_ else adj_spear$p.value,
      Best_lead_lag_months = if (is.finite(best_j)) lags[best_j] else NA_integer_,
      Best_adjusted_lag_r = if (is.finite(best_j)) rr[best_j] else NA_real_,
      stringsAsFactors = FALSE
    )

    lag_rows[[nm]] <- data.frame(
      Regressor = nm,
      Lag = lags,
      Correlation = rr,
      stringsAsFactors = FALSE
    )
  }

  tab <- bind_rows(rows)

  for (pc in c(
    "Pearson_p", "Spearman_p",
    "Adjusted_Pearson_p", "Adjusted_Spearman_p"
  )) {
    tab[[paste0(pc, "_Holm")]] <- stats::p.adjust(
      tab[[pc]],
      method = "holm"
    )
  }

  tab$Adjusted_Spearman_significant <- ifelse(
    is.finite(tab$Adjusted_Spearman_p_Holm) &
      tab$Adjusted_Spearman_p_Holm < alpha,
    "Yes", "No"
  )

  list(
    table = tab,
    lag_curves = bind_rows(lag_rows)
  )
}

comprehensive_statistics <- function(
    df, target, external = character(),
    alpha = 0.05, bootstrap_reps = 500L,
    max_lag = 36L, extreme_prob = 0.95
) {
  yts <- make_ts(df, target)

  list(
    alpha = alpha,
    bootstrap_reps = bootstrap_reps,
    max_lag = max_lag,
    extreme_prob = extreme_prob,
    monthly = monthly_block_bootstrap(
      df, target,
      B = bootstrap_reps,
      conf = 1 - alpha
    ),
    pairwise_months = season_pairwise_tests(
      df, target,
      alpha = alpha
    ),
    annual_trend = annual_trend_diagnostics(
      df, target,
      alpha = alpha
    ),
    stationarity = stationarity_diagnostics(
      yts,
      alpha = alpha
    ),
    dependence = dependence_diagnostics(
      yts,
      max_lag = max_lag
    ),
    distribution = distribution_diagnostics(
      df, target
    ),
    extremes = extreme_threshold_diagnostics(
      df, target,
      selected_prob = extreme_prob
    ),
    external = external_association_statistics(
      df, target, external,
      max_lag = min(12L, max_lag),
      alpha = alpha
    )
  )
}

# ------------------------------------------------------------------------------
# Statistical series diagnostics
# ------------------------------------------------------------------------------

series_diagnostics <- function(df, target) {
  y <- df[[target]]
  yts <- make_ts(df, target)
  n <- length(y)

  stl_fit <- tryCatch(
    stats::stl(yts, s.window = "periodic", robust = TRUE),
    error = function(e) NULL
  )

  season_strength <- trend_strength <- NA_real_
  if (!is.null(stl_fit)) {
    z <- stl_fit$time.series
    rem <- z[, "remainder"]
    seas <- z[, "seasonal"]
    tr <- z[, "trend"]

    vr1 <- stats::var(rem, na.rm = TRUE)
    season_strength <- max(
      0, min(1, 1 - vr1 / stats::var(rem + seas, na.rm = TRUE))
    )
    trend_strength <- max(
      0, min(1, 1 - vr1 / stats::var(rem + tr, na.rm = TRUE))
    )
  }

  month_factor <- factor(format(df$date, "%m"))
  kw <- tryCatch(stats::kruskal.test(y ~ month_factor), error = function(e) NULL)
  kw_h <- if (is.null(kw)) NA_real_ else unname(kw$statistic)
  kw_p <- if (is.null(kw)) NA_real_ else kw$p.value
  k <- length(unique(month_factor))
  kw_eps2 <- if (is.finite(kw_h) && n > k) max(0, (kw_h - k + 1) / (n - k)) else NA_real_

  # Friedman test treats year as a block, which is more appropriate than an
  # unblocked month comparison when complete years are available.
  fr_wide <- df |>
    transmute(
      year = as.integer(format(date, "%Y")),
      month = as.integer(format(date, "%m")),
      value = .data[[target]]
    ) |>
    tidyr::pivot_wider(names_from = month, values_from = value) |>
    filter(if_all(-year, ~ !is.na(.x)))

  fr <- if (nrow(fr_wide) >= 4L && ncol(fr_wide) == 13L) {
    tryCatch(
      stats::friedman.test(as.matrix(fr_wide[, -1, drop = FALSE])),
      error = function(e) NULL
    )
  } else NULL

  fr_chi <- if (is.null(fr)) NA_real_ else unname(fr$statistic)
  fr_p <- if (is.null(fr)) NA_real_ else fr$p.value
  fr_w <- if (is.finite(fr_chi) && nrow(fr_wide) > 0) {
    fr_chi / (nrow(fr_wide) * 11)
  } else NA_real_

  annual <- df |>
    mutate(year = as.integer(format(date, "%Y"))) |>
    group_by(year) |>
    summarise(
      months = n(),
      total = sum(.data[[target]], na.rm = TRUE),
      .groups = "drop"
    ) |>
    filter(months == 12L)

  tr_test <- if (nrow(annual) >= 5L) {
    suppressWarnings(stats::cor.test(
      annual$year, annual$total, method = "spearman", exact = FALSE
    ))
  } else NULL

  annual_lm <- if (nrow(annual) >= 3L) stats::lm(total ~ year, data = annual) else NULL

  nd <- tryCatch(forecast::ndiffs(yts), error = function(e) NA_integer_)
  nsd <- tryCatch(forecast::nsdiffs(yts), error = function(e) NA_integer_)

  adf_p <- kpss_p <- NA_real_
  if (HAS_TSERIES && length(yts) >= 24L) {
    z <- if (length(yts) > 12L) diff(yts, lag = 12) else yts
    adf_p <- tryCatch(
      tseries::adf.test(z, alternative = "stationary")$p.value,
      error = function(e) NA_real_
    )
    kpss_p <- tryCatch(
      tseries::kpss.test(z, null = "Level")$p.value,
      error = function(e) NA_real_
    )
  }

  q <- stats::quantile(y, c(.25, .75, .95, .99), na.rm = TRUE, names = FALSE)
  iqr <- q[2] - q[1]
  outlier_n <- sum(y < q[1] - 2.5 * iqr | y > q[2] + 2.5 * iqr, na.rm = TRUE)

  acf12 <- tryCatch(
    as.numeric(stats::acf(yts, lag.max = 12, plot = FALSE)$acf[13]),
    error = function(e) NA_real_
  )

  data.frame(
    N = n,
    Mean = mean(y),
    SD = stats::sd(y),
    CV_pct = if (mean(y) > 1e-12) stats::sd(y) / mean(y) * 100 else NA_real_,
    Zero_pct = mean(y <= 1e-12) * 100,
    P95 = q[3],
    P99 = q[4],
    Extreme_IQR_n = outlier_n,
    ACF12 = acf12,
    Season_strength = season_strength,
    Trend_strength = trend_strength,
    Kruskal_H = kw_h,
    Kruskal_p = kw_p,
    Kruskal_epsilon2 = kw_eps2,
    Friedman_chi2 = fr_chi,
    Friedman_p = fr_p,
    Friedman_KendallW = fr_w,
    Annual_Spearman_rho = if (is.null(tr_test)) NA_real_ else unname(tr_test$estimate),
    Annual_trend_p = if (is.null(tr_test)) NA_real_ else tr_test$p.value,
    Annual_slope = if (is.null(annual_lm)) NA_real_ else unname(coef(annual_lm)["year"]),
    ndiffs = nd,
    nsdiffs = nsd,
    ADF_seasdiff_p = adf_p,
    KPSS_seasdiff_p = kpss_p
  )
}

# ------------------------------------------------------------------------------
# Classical benchmark models
# ------------------------------------------------------------------------------

fit_univariate_fc <- function(kind, y, h, bootstrap = FALSE) {
  if (!is.ts(y) || stats::frequency(y) != 12) {
    y <- stats::ts(as.numeric(y), frequency = 12)
  }

  if (kind == "SNaive") {
    if (HAS_RW_MODEL) {
      # forecast 9.x: modern random-walk model interface.
      fit <- forecast::rw_model(y, lag = 12, drift = FALSE)

      fc <- tryCatch(
        forecast::forecast(
          fit,
          h = h,
          level = 95,
          bootstrap = bootstrap,
          npaths = 2000
        ),
        error = function(e) {
          warning(
            "Seasonal-naive bootstrap interval unavailable; ",
            "using the standard model-based interval."
          )
          forecast::forecast(fit, h = h, level = 95)
        }
      )

      return(list(
        fit = fit,
        fc = fc,
        backend = "forecast::rw_model"
      ))
    }

    # forecast 8.x compatibility mode. snaive() implements the same seasonal
    # naive model and directly returns forecasts plus prediction intervals.
    fc <- forecast::snaive(
      y,
      h = h,
      level = 95
    )

    return(list(
      fit = fc,
      fc = fc,
      backend = "forecast::snaive"
    ))
  }

  if (kind == "ETS") {
    fit <- forecast::ets(y)

    fc <- tryCatch(
      forecast::forecast(
        fit,
        h = h,
        level = 95,
        bootstrap = bootstrap,
        npaths = 2000
      ),
      error = function(e) {
        warning(
          "ETS bootstrap interval unavailable in this forecast version; ",
          "using the standard model-based interval."
        )
        forecast::forecast(fit, h = h, level = 95)
      }
    )

    return(list(fit = fit, fc = fc))
  }

  if (kind == "Theta") {
    fc <- forecast::thetaf(y, h = h, level = 95)
    return(list(fit = fc$model, fc = fc))
  }

  if (kind == "AutoARIMA") {
    fit <- forecast::auto.arima(
      y,
      seasonal = TRUE,
      stepwise = TRUE,
      approximation = FALSE
    )

    fc <- tryCatch(
      forecast::forecast(
        fit,
        h = h,
        level = 95,
        bootstrap = bootstrap,
        npaths = 2000
      ),
      error = function(e) {
        warning(
          "ARIMA bootstrap interval unavailable in this forecast version; ",
          "using the standard model-based interval."
        )
        forecast::forecast(fit, h = h, level = 95)
      }
    )

    return(list(fit = fit, fc = fc))
  }

  stop("Unknown model: ", kind)
}

fit_benchmark_result <- function(
    kind, train_df, test_df, full_df, target, val_n, future_h, bootstrap = FALSE
) {
  y_train <- make_ts(train_df, target)
  y_full <- make_ts(full_df, target)

  val_n <- min(val_n, max(3L, nrow(train_df) - 24L))
  cut <- nrow(train_df) - val_n

  val_fit_df <- train_df[seq_len(cut), , drop = FALSE]
  val_actual <- tail(train_df[[target]], val_n)

  val_obj <- fit_univariate_fc(kind, make_ts(val_fit_df, target), val_n, bootstrap)
  val_pred <- extract_forecast(val_obj$fc, val_n)$forecast

  test_obj <- fit_univariate_fc(kind, y_train, nrow(test_df), bootstrap)
  test_fc <- extract_forecast(test_obj$fc, nrow(test_df))

  future_obj <- fit_univariate_fc(kind, y_full, future_h, bootstrap)
  future_fc <- extract_forecast(future_obj$fc, future_h)

  metrics <- calc_metrics(test_df[[target]], test_fc$forecast, train_df[[target]])
  int_metrics <- interval_metrics(
    test_df[[target]], test_fc$lower, test_fc$upper, 0.95
  )

  fit_resid <- tryCatch(as.numeric(stats::residuals(test_obj$fit)), error = function(e) numeric())
  fit_resid <- fit_resid[is.finite(fit_resid)]

  list(
    name = kind,
    family = "Benchmark",
    model = test_obj$fit,
    future_model = future_obj$fit,
    pred_test = test_fc$forecast,
    test_ci = test_fc,
    pred_future = future_fc$forecast,
    ci_future = future_fc,
    residuals = test_df[[target]] - test_fc$forecast,
    fit_residuals = fit_resid,
    metrics = metrics,
    interval_metrics = int_metrics,
    val_pred = val_pred,
    val_actual = val_actual,
    val_rmse = sqrt(mean((val_pred - val_actual)^2)),
    use_xreg = FALSE,
    future_xreg_path = NULL,
    bootstrap_requested = isTRUE(bootstrap),
    notes = "Univariate benchmark; no external regressors."
  )
}

# ------------------------------------------------------------------------------
# SARIMA/SARIMAX
# ------------------------------------------------------------------------------

fit_arima_once <- function(
    df,
    target,
    external,
    future_dates,
    future_x,
    use_xreg,
    auto = TRUE,
    order = c(1, 0, 1),
    seasonal_order = c(1, 1, 1),
    exhaustive = FALSE,
    bootstrap = TRUE
) {
  y <- make_ts(df, target)
  xr <- if (use_xreg) historical_xreg(df, external, include_calendar = FALSE) else NULL

  if (auto) {
    fit <- forecast::auto.arima(
      y,
      xreg = xr,
      seasonal = TRUE,
      stepwise = !exhaustive,
      approximation = FALSE
    )
  } else {
    fit <- forecast::Arima(
      y,
      order = order,
      seasonal = list(order = seasonal_order, period = 12),
      xreg = xr,
      include.mean = TRUE
    )
  }

  forecast_args <- list(
    object = fit,
    h = length(future_dates),
    level = 95
  )

  if (use_xreg) {
    forecast_args$xreg <- future_x
  }

  if (isTRUE(bootstrap)) {
    forecast_args$bootstrap <- TRUE
    forecast_args$npaths <- 3000
  }

  fc <- tryCatch(
    do.call(forecast::forecast, forecast_args),
    error = function(e) {
      if (isTRUE(bootstrap)) {
        warning(
          "SARIMA/SARIMAX bootstrap interval unavailable in this forecast version; ",
          "retrying with the standard model-based interval."
        )
        forecast_args$bootstrap <- NULL
        forecast_args$npaths <- NULL
        do.call(forecast::forecast, forecast_args)
      } else {
        stop(e)
      }
    }
  )

  list(fit = fit, fc = fc)
}

fit_sarimax_result <- function(
    train_df, test_df, full_df, target, external, val_n, future_h,
    use_xreg, auto, order, seasonal_order, exhaustive, bootstrap,
    observed_holdout = FALSE, future_scenario = NULL,
    xreg_fallback = "climatology"
) {
  use_xreg <- isTRUE(use_xreg) && length(external) > 0

  val_n <- min(val_n, max(3L, nrow(train_df) - 24L))
  cut <- nrow(train_df) - val_n
  pre_val <- train_df[seq_len(cut), , drop = FALSE]
  val_df <- train_df[(cut + 1L):nrow(train_df), , drop = FALSE]

  vx <- if (use_xreg) {
    future_xreg(
      pre_val, val_df$date, external,
      observed_df = val_df,
      use_observed = observed_holdout,
      fallback_strategy = xreg_fallback
    )
  } else NULL

  val_obj <- fit_arima_once(
    pre_val, target, external, val_df$date, vx, use_xreg,
    auto, order, seasonal_order, exhaustive, bootstrap
  )
  val_pred <- extract_forecast(val_obj$fc, val_n)$forecast

  tx <- if (use_xreg) {
    future_xreg(
      train_df, test_df$date, external,
      observed_df = test_df,
      use_observed = observed_holdout,
      fallback_strategy = xreg_fallback
    )
  } else NULL

  test_obj <- fit_arima_once(
    train_df, target, external, test_df$date, tx, use_xreg,
    auto, order, seasonal_order, exhaustive, bootstrap
  )
  test_fc <- extract_forecast(test_obj$fc, nrow(test_df))

  fdates <- future_months(max(full_df$date), future_h)
  fx <- if (use_xreg) {
    future_xreg(
      full_df, fdates, external,
      uploaded_scenario = future_scenario,
      fallback_strategy = xreg_fallback
    )
  } else NULL

  future_obj <- fit_arima_once(
    full_df, target, external, fdates, fx, use_xreg,
    auto, order, seasonal_order, exhaustive, bootstrap
  )
  future_fc <- extract_forecast(future_obj$fc, future_h)

  fit_resid <- tryCatch(
    as.numeric(stats::residuals(test_obj$fit)),
    error = function(e) numeric()
  )
  fit_resid <- fit_resid[is.finite(fit_resid)]

  list(
    name = if (use_xreg) "SARIMAX" else "SARIMA",
    family = "ARIMA",
    model = test_obj$fit,
    future_model = future_obj$fit,
    pred_test = test_fc$forecast,
    test_ci = test_fc,
    pred_future = future_fc$forecast,
    ci_future = future_fc,
    residuals = test_df[[target]] - test_fc$forecast,
    fit_residuals = fit_resid,
    metrics = calc_metrics(test_df[[target]], test_fc$forecast, train_df[[target]]),
    interval_metrics = interval_metrics(
      test_df[[target]], test_fc$lower, test_fc$upper, 0.95
    ),
    val_pred = val_pred,
    val_actual = val_df[[target]],
    val_rmse = sqrt(mean((val_pred - val_df[[target]])^2)),
    use_xreg = use_xreg,
    observed_holdout = observed_holdout,
    future_xreg_path = fx,
    xreg_fallback = xreg_fallback,
    future_scenario_used = !is.null(future_scenario),
    bootstrap_requested = isTRUE(bootstrap),
    notes = if (use_xreg) {
      if (observed_holdout) {
        "Conditional holdout evaluation uses observed test regressors."
      } else {
        paste0("Operational holdout evaluation uses ", fallback_strategy_label(xreg_fallback), " for external regressors.")
      }
    } else "Univariate seasonal ARIMA."
  )
}

# ------------------------------------------------------------------------------
# Prophet
# ------------------------------------------------------------------------------

fit_prophet_once <- function(
    train_df, target, external, future_dates, future_x,
    use_xreg, growth = "linear", cp_prior = 0.05, season_prior = 10
) {
  if (!HAS_PROPHET) stop("prophet is not installed.")

  dat <- data.frame(ds = train_df$date, y = train_df[[target]])

  m <- prophet::prophet(
    growth = growth,
    yearly.seasonality = TRUE,
    weekly.seasonality = FALSE,
    daily.seasonality = FALSE,
    changepoint.prior.scale = cp_prior,
    seasonality.prior.scale = season_prior,
    interval.width = 0.95,
    uncertainty.samples = 1000
  )

  if (use_xreg) {
    for (j in seq_along(external)) {
      nm <- external[j]
      m <- prophet::add_regressor(m, nm)
      dat[[nm]] <- train_df[[nm]]
    }
  }

  m <- prophet::fit.prophet(m, dat)

  fut <- data.frame(ds = c(train_df$date, future_dates))

  if (use_xreg) {
    hist_x <- as.matrix(train_df[external])
    all_x <- rbind(hist_x, future_x)
    for (j in seq_along(external)) fut[[external[j]]] <- all_x[, j]
  }

  fc <- predict(m, fut)
  list(model = m, fc = tail(fc, length(future_dates)))
}

fit_prophet_result <- function(
    train_df, test_df, full_df, target, external, val_n, future_h,
    use_xreg, growth, cp_prior, season_prior,
    observed_holdout = FALSE, future_scenario = NULL,
    xreg_fallback = "climatology"
) {
  if (!HAS_PROPHET) stop("prophet is not installed.")
  use_xreg <- isTRUE(use_xreg) && length(external) > 0

  val_n <- min(val_n, max(3L, nrow(train_df) - 24L))
  cut <- nrow(train_df) - val_n
  pre_val <- train_df[seq_len(cut), , drop = FALSE]
  val_df <- train_df[(cut + 1L):nrow(train_df), , drop = FALSE]

  vx <- if (use_xreg) {
    future_xreg(
      pre_val, val_df$date, external,
      observed_df = val_df, use_observed = observed_holdout,
      fallback_strategy = xreg_fallback
    )
  } else NULL

  v <- fit_prophet_once(
    pre_val, target, external, val_df$date, vx,
    use_xreg, growth, cp_prior, season_prior
  )
  val_pred <- clip_nonnegative(v$fc$yhat)

  tx <- if (use_xreg) {
    future_xreg(
      train_df, test_df$date, external,
      observed_df = test_df, use_observed = observed_holdout,
      fallback_strategy = xreg_fallback
    )
  } else NULL

  t <- fit_prophet_once(
    train_df, target, external, test_df$date, tx,
    use_xreg, growth, cp_prior, season_prior
  )

  test_ci <- data.frame(
    forecast = clip_nonnegative(t$fc$yhat),
    lower = clip_nonnegative(t$fc$yhat_lower),
    upper = t$fc$yhat_upper
  )

  fdates <- future_months(max(full_df$date), future_h)
  fx <- if (use_xreg) {
    future_xreg(
      full_df, fdates, external,
      uploaded_scenario = future_scenario,
      fallback_strategy = xreg_fallback
    )
  } else NULL

  f <- fit_prophet_once(
    full_df, target, external, fdates, fx,
    use_xreg, growth, cp_prior, season_prior
  )

  future_ci <- data.frame(
    forecast = clip_nonnegative(f$fc$yhat),
    lower = clip_nonnegative(f$fc$yhat_lower),
    upper = f$fc$yhat_upper
  )

  list(
    name = "Prophet",
    family = "Prophet",
    model = t$model,
    future_model = f$model,
    future_components = f$fc,
    pred_test = test_ci$forecast,
    test_ci = test_ci,
    pred_future = future_ci$forecast,
    ci_future = future_ci,
    residuals = test_df[[target]] - test_ci$forecast,
    fit_residuals = val_df[[target]] - val_pred,
    metrics = calc_metrics(test_df[[target]], test_ci$forecast, train_df[[target]]),
    interval_metrics = interval_metrics(
      test_df[[target]], test_ci$lower, test_ci$upper, 0.95
    ),
    val_pred = val_pred,
    val_actual = val_df[[target]],
    val_rmse = sqrt(mean((val_pred - val_df[[target]])^2)),
    growth = growth,
    cp_prior = cp_prior,
    season_prior = season_prior,
    use_xreg = use_xreg,
    observed_holdout = observed_holdout,
    future_xreg_path = fx,
    xreg_fallback = xreg_fallback,
    future_scenario_used = !is.null(future_scenario),
    bootstrap_requested = FALSE,
    notes = paste(
      "Prophet uncertainty uses its default simulated uncertainty mechanism;",
      "this is not full Bayesian posterior sampling unless mcmc.samples > 0."
    )
  )
}

# ------------------------------------------------------------------------------
# torch deep-learning backend
# ------------------------------------------------------------------------------

rain_event_metrics <- function(
    actual, pred, probability = NULL, wet_threshold = 1
) {
  n <- min(length(actual), length(pred))
  actual <- as.numeric(actual)[seq_len(n)]
  pred <- as.numeric(pred)[seq_len(n)]

  if (is.null(probability)) {
    probability <- rep(NA_real_, n)
  } else {
    probability <- as.numeric(probability)[seq_len(min(n, length(probability)))]
    if (length(probability) < n) {
      probability <- c(probability, rep(NA_real_, n - length(probability)))
    }
  }

  ok <- is.finite(actual) & is.finite(pred)
  actual <- actual[ok]
  pred <- pred[ok]
  probability <- probability[ok]

  if (!length(actual)) {
    return(data.frame(
      N = 0L, Wet_threshold = wet_threshold, Wet_rate_pct = NA_real_,
      Accuracy_pct = NA_real_, Balanced_accuracy_pct = NA_real_,
      Precision_pct = NA_real_, Recall_pct = NA_real_, Specificity_pct = NA_real_,
      F1_pct = NA_real_, Brier = NA_real_, AUC = NA_real_,
      Wet_month_MAE = NA_real_, Dry_month_false_alarm_pct = NA_real_
    ))
  }

  observed_wet <- actual >= wet_threshold
  predicted_wet <- ifelse(
    is.finite(probability),
    probability >= 0.5,
    pred >= wet_threshold
  )

  tp <- sum(predicted_wet & observed_wet)
  tn <- sum(!predicted_wet & !observed_wet)
  fp <- sum(predicted_wet & !observed_wet)
  false_negative_n <- sum(!predicted_wet & observed_wet)

  safe_ratio <- function(a, b) if (b > 0) a / b else NA_real_
  precision <- safe_ratio(tp, tp + fp)
  recall <- safe_ratio(tp, tp + false_negative_n)
  specificity <- safe_ratio(tn, tn + fp)
  balanced_accuracy <- if (
    is.finite(recall) && is.finite(specificity)
  ) {
    mean(c(recall, specificity))
  } else {
    NA_real_
  }
  f1 <- if (is.finite(precision) && is.finite(recall) && precision + recall > 0) {
    2 * precision * recall / (precision + recall)
  } else {
    NA_real_
  }

  prob_ok <- is.finite(probability)
  brier <- if (any(prob_ok)) {
    mean((probability[prob_ok] - as.numeric(observed_wet[prob_ok]))^2)
  } else {
    NA_real_
  }

  auc <- NA_real_
  if (sum(prob_ok) >= 4L) {
    yy <- observed_wet[prob_ok]
    pp <- probability[prob_ok]
    n_pos <- sum(yy)
    n_neg <- sum(!yy)
    if (n_pos > 0L && n_neg > 0L) {
      auc <- (
        sum(rank(pp, ties.method = "average")[yy]) - n_pos * (n_pos + 1) / 2
      ) / (n_pos * n_neg)
    }
  }

  data.frame(
    N = length(actual),
    Wet_threshold = wet_threshold,
    Wet_rate_pct = mean(observed_wet) * 100,
    Accuracy_pct = safe_ratio(tp + tn, length(actual)) * 100,
    Balanced_accuracy_pct = balanced_accuracy * 100,
    Precision_pct = precision * 100,
    Recall_pct = recall * 100,
    Specificity_pct = specificity * 100,
    F1_pct = f1 * 100,
    Brier = brier,
    AUC = auc,
    Wet_month_MAE = if (any(observed_wet)) {
      mean(abs(pred[observed_wet] - actual[observed_wet]))
    } else {
      NA_real_
    },
    Dry_month_false_alarm_pct = safe_ratio(fp, fp + tn) * 100
  )
}

deep_parameter_estimate <- function(
    input_size, cell, hidden, layers, bidirectional = FALSE,
    attention = FALSE, objective = "amount"
) {
  gates <- switch(toupper(cell), LSTM = 4, GRU = 3, RNN = 1, 1)
  directions <- if (isTRUE(bidirectional)) 2L else 1L
  total <- 0
  layer_input <- as.integer(input_size)

  for (layer in seq_len(as.integer(layers))) {
    per_direction <- gates * hidden * layer_input +
      gates * hidden * hidden +
      2 * gates * hidden
    total <- total + directions * per_direction
    layer_input <- hidden * directions
  }

  readout <- hidden * directions
  if (isTRUE(attention)) total <- total + readout + 1L
  head_input <- readout + max(0L, as.integer(input_size) - 1L)
  total <- total + head_input + 1L
  if (identical(objective, "hurdle")) total <- total + head_input + 1L
  as.numeric(total)
}

torch_parameter_count <- function(model) {
  if (is.null(model)) return(NA_real_)
  state <- tryCatch(model$state_dict(), error = function(e) NULL)
  if (is.null(state) || !length(state)) return(NA_real_)
  sum(vapply(
    state,
    function(z) tryCatch(as.numeric(z$numel()), error = function(e) 0),
    numeric(1)
  ))
}

torch_stage <- function(stage, expr) {
  tryCatch(
    expr,
    error = function(e) {
      previous_path <- if (inherits(e, "rain_torch_stage_error")) {
        e$stage_path %||% character()
      } else {
        character()
      }
      root_message <- if (inherits(e, "rain_torch_stage_error")) {
        e$root_message %||% conditionMessage(e)
      } else {
        conditionMessage(e)
      }
      stage_path <- c(stage, previous_path)
      condition <- structure(
        list(
          message = paste0(
            "torch stage [", paste(stage_path, collapse = " -> "),
            "] failed: ", root_message
          ),
          call = NULL,
          stage_path = stage_path,
          root_message = root_message,
          parent = e
        ),
        class = c("rain_torch_stage_error", "error", "condition")
      )
      stop(condition)
    }
  )
}

torch_scalar_value <- function(x, label = "tensor scalar") {
  item_error <- NULL
  value <- tryCatch(
    as.numeric(x$item())[1L],
    error = function(e) {
      item_error <<- conditionMessage(e)
      NA_real_
    }
  )
  if (length(value) && is.finite(value)) return(value)

  array_error <- NULL
  value <- tryCatch(
    as.numeric(torch::as_array(x))[1L],
    error = function(e) {
      array_error <<- conditionMessage(e)
      NA_real_
    }
  )
  if (length(value) && is.finite(value)) return(value)

  stop(
    "Unable to extract ", label, ". item(): ", item_error %||% "not finite",
    "; as_array(): ", array_error %||% "not finite",
    call. = FALSE
  )
}

torch_vector_value <- function(x) {
  tryCatch(
    as.numeric(torch::as_array(x)),
    error = function(e) numeric()
  )
}

format_torch_user_error <- function(e) {
  msg <- conditionMessage(e)
  is_fn_dispatch_error <-
    grepl("\\bfn\\b", msg, ignore.case = TRUE) &&
      grepl("function|fonction", msg, ignore.case = TRUE)

  guidance <- if (is_fn_dispatch_error) {
    paste0(
      " The installed torch callable/device dispatcher is inconsistent. ",
      "Close the app, restart R/RStudio, run this v", APP_VERSION,
      " file, and keep Safe automatic (CPU) selected. If it persists, run ",
      "install.packages('torch'); torch::install_torch(); restart R."
    )
  } else {
    ""
  }

  paste0(
    msg,
    guidance,
    " [app v", APP_VERSION,
    "; torch ", as.character(TORCH_VERSION), "]"
  )
}

if (HAS_TORCH) {
  RainRNN <- torch::nn_module(
    "RainRNN",

    initialize = function(cell = "LSTM", input_size = 1L, hidden_size = 32L,
                          num_layers = 1L, dropout = 0,
                          bidirectional = FALSE, attention = TRUE,
                          objective = "amount", future_size = 0L) {
      self$cell_name <- cell
      self$objective <- objective
      self$use_attention <- isTRUE(attention)
      self$bidirectional <- isTRUE(bidirectional)
      do <- if (num_layers > 1L) dropout else 0

      self$rnn <- switch(
        cell,
        RNN = torch::nn_rnn(
          input_size = input_size,
          hidden_size = hidden_size,
          num_layers = num_layers,
          batch_first = TRUE,
          dropout = do,
          bidirectional = bidirectional
        ),
        GRU = torch::nn_gru(
          input_size = input_size,
          hidden_size = hidden_size,
          num_layers = num_layers,
          batch_first = TRUE,
          dropout = do,
          bidirectional = bidirectional
        ),
        LSTM = torch::nn_lstm(
          input_size = input_size,
          hidden_size = hidden_size,
          num_layers = num_layers,
          batch_first = TRUE,
          dropout = do,
          bidirectional = bidirectional
        ),
        stop("Unknown cell type.")
      )

      readout_size <- hidden_size * if (bidirectional) 2L else 1L
      self$drop <- torch::nn_dropout(p = dropout)
      self$attention <- if (attention) {
        torch::nn_linear(readout_size, 1)
      } else {
        NULL
      }
      head_input_size <- readout_size + as.integer(future_size)
      self$amount_head <- torch::nn_linear(head_input_size, 1)
      self$wet_head <- if (identical(objective, "hurdle")) {
        torch::nn_linear(head_input_size, 1)
      } else {
        NULL
      }
    },

    forward = function(x, future_x = NULL) {
      # Direct $forward() calls bypass the callable-module dispatcher used by
      # some torch releases. That dispatcher can fail with an unresolved `fn`
      # callback on otherwise valid RNN/LSTM/GRU models.
      out <- self$rnn$forward(x)
      seq_out <- out[[1]]

      if (self$use_attention) {
        scores <- torch::torch_squeeze(
          self$attention$forward(seq_out),
          dim = 3
        )
        weights <- torch::nnf_softmax(scores, dim = 2)
        context <- torch::torch_sum(
          seq_out * torch::torch_unsqueeze(weights, dim = 3),
          dim = 2
        )
      } else {
        weights <- NULL
        context <- seq_out$select(dim = 2, index = seq_out$size(2))
      }

      context <- self$drop$forward(context)
      if (!is.null(future_x)) {
        context <- torch::torch_cat(list(context, future_x), dim = 2)
      }

      list(
        amount = self$amount_head$forward(context),
        wet_logit = if (identical(self$objective, "hurdle")) {
          self$wet_head$forward(context)
        } else {
          NULL
        },
        attention = weights
      )
    }
  )
}

fit_standardizer <- function(x) {
  x <- as.matrix(x)
  mu <- colMeans(x)
  sc <- apply(x, 2, safe_sd)
  list(mu = mu, sd = sc)
}

apply_standardizer <- function(x, s) {
  x <- as.matrix(x)
  sweep(sweep(x, 2, s$mu, "-"), 2, s$sd, "/")
}

make_sequences <- function(
    feature_matrix, future_exog_matrix, y_scaled, y_wet, lookback
) {
  n <- nrow(feature_matrix)
  ns <- n - lookback
  if (ns < 4L) stop("Not enough observations for the selected lookback.")

  X <- array(
    0,
    dim = c(ns, lookback, ncol(feature_matrix))
  )
  Y <- matrix(0, nrow = ns, ncol = 1)
  Y_wet <- matrix(0, nrow = ns, ncol = 1)
  F <- matrix(0, nrow = ns, ncol = ncol(future_exog_matrix))

  for (i in seq_len(ns)) {
    X[i, , ] <- feature_matrix[i:(i + lookback - 1L), , drop = FALSE]
    Y[i, 1] <- y_scaled[i + lookback]
    Y_wet[i, 1] <- y_wet[i + lookback]
    F[i, ] <- future_exog_matrix[i + lookback, ]
  }

  list(X = X, F = F, Y = Y, Y_wet = Y_wet)
}

torch_train_model <- function(
    X, F, Y, Y_wet, cell, hidden, layers, dropout, epochs, lr, patience, seed,
    batch_size = 16L, loss_name = "huber", weight_decay = 1e-3,
    gradient_clip = 1, validation_fraction = 0.15,
    bidirectional = FALSE, attention = TRUE, objective = "amount",
    occurrence_weight = 0.5, device_preference = "auto",
    progress = NULL
) {
  if (!HAS_TORCH) stop("torch is not installed.")
  if (TORCH_VERSION < TORCH_MIN_VERSION) {
    stop(
      "torch ", as.character(TORCH_VERSION),
      " is too old for this deep-learning workflow. Install a current torch ",
      "release, restart R, and try again."
    )
  }

  set.seed(as.integer(seed))
  torch::torch_manual_seed(as.integer(seed))

  cuda_available <- if (identical(device_preference, "cuda")) {
    tryCatch(torch::cuda_is_available(), error = function(e) FALSE)
  } else {
    FALSE
  }

  if (identical(device_preference, "cuda") && !cuda_available) {
    stop("CUDA was requested, but no CUDA device is available to torch.")
  }

  # "auto" deliberately resolves to CPU. The monthly rainfall workloads are
  # small, while explicit CUDA transfer in mismatched torch/runtime installs
  # can expose the unresolved internal `fn` dispatcher. CUDA remains available
  # as an explicit, advanced opt-in.
  requested_cuda <- identical(device_preference, "cuda")
  use_cuda <- requested_cuda
  cuda_fallback_reason <- NULL
  device <- torch::torch_device(if (use_cuda) "cuda" else "cpu")

  n <- dim(X)[1]
  nv <- max(3L, floor(n * validation_fraction))
  nv <- min(nv, n - 3L)
  cut <- n - nv
  batch_size <- max(1L, min(as.integer(batch_size), cut))

  Xtr <- X[seq_len(cut), , , drop = FALSE]
  Ftr <- F[seq_len(cut), , drop = FALSE]
  Ytr <- Y[seq_len(cut), , drop = FALSE]
  Wtr <- Y_wet[seq_len(cut), , drop = FALSE]
  Xv <- X[(cut + 1L):n, , , drop = FALSE]
  Fv <- F[(cut + 1L):n, , drop = FALSE]
  Yv <- Y[(cut + 1L):n, , drop = FALSE]
  Wv <- Y_wet[(cut + 1L):n, , drop = FALSE]

  build_model <- function() {
    RainRNN(
      cell = cell,
      input_size = dim(X)[3],
      hidden_size = as.integer(hidden),
      num_layers = as.integer(layers),
      dropout = dropout,
      bidirectional = bidirectional,
      attention = attention,
      objective = objective,
      future_size = ncol(F)
    )
  }

  model <- torch_stage("model construction", build_model())

  # RNN device transfer invokes torch's internal .apply(fn). If the installed
  # R package and torch runtime disagree, that callback may be unavailable.
  # In automatic mode, rebuild safely on CPU instead of aborting the analysis.
  if (use_cuda) {
    transfer_error <- tryCatch(
      {
        model$to(device = device)
        NULL
      },
      error = function(e) e
    )

    if (!is.null(transfer_error)) {
      if (identical(device_preference, "cuda")) {
        stop(
          "torch stage [CUDA model transfer] failed: ",
          conditionMessage(transfer_error),
          ". Select CPU/Auto or update torch and reinstall its runtime.",
          call. = FALSE
        )
      }

      cuda_fallback_reason <- conditionMessage(transfer_error)
      use_cuda <- FALSE
      device <- torch::torch_device("cpu")
      torch::torch_manual_seed(as.integer(seed))
      model <- torch_stage("CPU fallback model construction", build_model())
    }
  }

  xv <- torch_stage(
    "validation tensor construction",
    torch::torch_tensor(Xv, dtype = torch::torch_float(), device = device)
  )
  fv <- torch::torch_tensor(Fv, dtype = torch::torch_float(), device = device)
  yv <- torch::torch_tensor(Yv, dtype = torch::torch_float(), device = device)
  wv <- torch::torch_tensor(Wv, dtype = torch::torch_float(), device = device)

  optimizer <- torch_stage(
    "AdamW optimizer construction",
    torch::optim_adamw(
      model$parameters,
      lr = lr,
      weight_decay = weight_decay
    )
  )

  amount_loss_values <- function(pred, actual) {
    delta <- pred - actual
    if (identical(loss_name, "mse")) return(delta$pow(2))
    if (identical(loss_name, "mae")) return(delta$abs())

    # Huber / smooth-L1 with delta = 1 on the standardized target scale.
    absolute <- delta$abs()
    quadratic <- 0.5 * absolute$pow(2)
    linear <- absolute - 0.5
    torch::torch_where(absolute < 1, quadratic, linear)
  }

  combined_loss <- function(output, amount_target, wet_target) {
    amount_values <- amount_loss_values(output$amount, amount_target)

    if (identical(objective, "hurdle")) {
      positive_weight <- wet_target
      amount_loss <- (amount_values * positive_weight)$sum() /
        (positive_weight$sum() + 1e-8)
      wet_loss <- torch::nnf_binary_cross_entropy_with_logits(
        output$wet_logit,
        wet_target
      )
      amount_loss + occurrence_weight * wet_loss
    } else {
      amount_values$mean()
    }
  }

  best <- Inf
  best_state <- NULL
  best_epoch <- 1L
  wait <- 0L
  train_loss <- val_loss <- numeric()
  started <- proc.time()[[3]]

  for (ep in seq_len(epochs)) {
    torch_stage("training-mode activation", model$train())
    order <- sample.int(cut)
    batch_id <- ceiling(seq_along(order) / batch_size)
    batches <- split(order, batch_id)
    epoch_total <- 0

    for (idx in batches) {
      xb <- torch::torch_tensor(
        Xtr[idx, , , drop = FALSE],
        dtype = torch::torch_float(),
        device = device
      )
      yb <- torch::torch_tensor(
        Ytr[idx, , drop = FALSE],
        dtype = torch::torch_float(),
        device = device
      )
      wb <- torch::torch_tensor(
        Wtr[idx, , drop = FALSE],
        dtype = torch::torch_float(),
        device = device
      )
      fb <- torch::torch_tensor(
        Ftr[idx, , drop = FALSE],
        dtype = torch::torch_float(),
        device = device
      )

      optimizer$zero_grad()
      output <- torch_stage(
        "training forward pass",
        model$forward(xb, fb)
      )
      loss <- torch_stage(
        "training loss evaluation",
        combined_loss(output, yb, wb)
      )
      torch_stage(
        "backpropagation",
        loss$backward()
      )
      torch_stage(
        "gradient clipping",
        torch::nn_utils_clip_grad_norm_(
          model$parameters,
          max_norm = gradient_clip
        )
      )
      torch_stage(
        "optimizer step",
        optimizer$step()
      )
      epoch_total <- epoch_total + as.numeric(loss$item()) * length(idx)
    }

    torch_stage("validation-mode activation", model$eval())
    validation_output <- torch_stage(
      "validation forward pass",
      model$forward(xv, fv)
    )
    validation_loss <- torch_stage(
      "validation loss evaluation",
      combined_loss(validation_output, yv, wv)
    )
    vl <- as.numeric(validation_loss$item())
    tl <- epoch_total / cut

    train_loss[ep] <- tl
    val_loss[ep] <- vl

    if (vl < best - 1e-7) {
      best <- vl
      best_epoch <- ep
      best_state <- lapply(model$state_dict(), function(z) z$clone())
      wait <- 0L
    } else {
      wait <- wait + 1L
    }

    if (!is.null(progress) && (ep == 1L || ep %% 5L == 0L)) {
      progress(
        ep / epochs,
        paste(
          "Epoch", ep,
          "| train", signif(tl, 4),
          "| validation", signif(vl, 4)
        )
      )
    }

    if (wait >= patience) break
  }

  if (!is.null(best_state)) {
    torch_stage(
      "best-state restoration",
      model$load_state_dict(best_state)
    )
  }
  torch_stage("final evaluation-mode activation", model$eval())

  list(
    model = model,
    device = device,
    best_epoch = best_epoch,
    stopped_epoch = length(train_loss),
    best_validation_loss = best,
    best_training_loss = train_loss[best_epoch],
    train_loss = train_loss,
    val_loss = val_loss,
    train_sequences = cut,
    validation_sequences = nv,
    batch_size = batch_size,
    training_seconds = proc.time()[[3]] - started,
    cuda_fallback_reason = cuda_fallback_reason,
    parameter_count = torch_parameter_count(model)
  )
}

deep_prepare <- function(
    df, target, external, lookback, log_target = TRUE,
    wet_threshold = 1, objective = "amount",
    validation_fraction = 0.15
) {
  y_raw <- df[[target]]
  y_trans <- if (log_target) log1p(y_raw) else y_raw
  y_wet <- as.numeric(y_raw >= wet_threshold)

  sequence_n <- nrow(df) - lookback
  if (sequence_n < 6L) {
    stop("Need at least six sequences beyond the selected lookback for training and internal validation.")
  }
  validation_n <- max(3L, floor(sequence_n * validation_fraction))
  validation_n <- min(validation_n, sequence_n - 3L)
  training_sequence_n <- sequence_n - validation_n
  scaler_fit_n <- lookback + training_sequence_n

  # Internal-validation observations are excluded from all fitted scaling
  # parameters. They are transformed only after the training-only scalers are
  # frozen, keeping early-stopping validation leakage-safe.
  y_mu <- mean(y_trans[seq_len(scaler_fit_n)])
  y_sd <- safe_sd(y_trans[seq_len(scaler_fit_n)])
  y_scaled <- (y_trans - y_mu) / y_sd

  cal <- calendar_xreg(df$date)
  ex <- if (length(external)) {
    cbind(as.data.frame(df[external]), cal)
  } else cal

  ex_scaler <- fit_standardizer(ex[seq_len(scaler_fit_n), , drop = FALSE])
  ex_scaled <- apply_standardizer(ex, ex_scaler)

  feature_matrix <- cbind(target_history = y_scaled, ex_scaled)
  seqs <- make_sequences(
    feature_matrix,
    future_exog_matrix = ex_scaled,
    y_scaled = y_scaled,
    y_wet = y_wet,
    lookback = lookback
  )

  list(
    X = seqs$X,
    F = seqs$F,
    Y = seqs$Y,
    Y_wet = seqs$Y_wet,
    y_mu = y_mu,
    y_sd = y_sd,
    ex_scaler = ex_scaler,
    last_features = tail(feature_matrix, lookback),
    feature_names = colnames(feature_matrix),
    future_feature_names = colnames(ex_scaled),
    input_size = ncol(feature_matrix),
    sequence_count = dim(seqs$X)[1],
    scaler_fit_n = scaler_fit_n,
    lookback = lookback,
    log_target = log_target,
    wet_threshold = wet_threshold,
    objective = objective
  )
}

deep_inverse_target <- function(z, prep) {
  y_t <- z * prep$y_sd + prep$y_mu
  y <- if (prep$log_target) expm1(y_t) else y_t
  clip_nonnegative(y)
}

deep_future_exog_scaled <- function(
    history_df, future_dates, external, prep,
    observed_df = NULL, use_observed = FALSE, uploaded_scenario = NULL,
    fallback_strategy = "climatology"
) {
  raw_ext <- future_xreg(
    history_df,
    future_dates,
    external,
    include_calendar = TRUE,
    observed_df = observed_df,
    use_observed = use_observed,
    uploaded_scenario = uploaded_scenario,
    fallback_strategy = fallback_strategy
  )
  apply_standardizer(raw_ext, prep$ex_scaler)
}

deep_recursive_forecast <- function(fit, prep, future_ex_scaled) {
  model <- fit$model
  device <- fit$device
  window <- prep$last_features
  h <- nrow(future_ex_scaled)
  out <- numeric(h)
  wet_probability <- rep(NA_real_, h)
  attention_matrix <- if (isTRUE(model$use_attention)) {
    matrix(NA_real_, nrow = h, ncol = nrow(window))
  } else {
    NULL
  }

  for (i in seq_len(h)) {
    xarr <- array(
      window,
      dim = c(1L, nrow(window), ncol(window))
    )
    xt <- torch_stage(
      "recursive history-tensor construction",
      torch::torch_tensor(
        xarr, dtype = torch::torch_float(), device = device
      )
    )
    ft <- torch_stage(
      "recursive predictor-tensor construction",
      torch::torch_tensor(
        matrix(future_ex_scaled[i, ], nrow = 1L),
        dtype = torch::torch_float(),
        device = device
      )
    )

    neural_output <- torch_stage(
      "recursive forecast forward pass",
      model$forward(xt, ft)
    )
    yz_amount <- torch_stage(
      "recursive amount extraction",
      torch_scalar_value(neural_output$amount, "recursive rainfall amount")
    )
    conditional_amount <- deep_inverse_target(yz_amount, prep)

    if (identical(prep$objective, "hurdle")) {
      wet_tensor <- torch_stage(
        "recursive wet-probability transform",
        torch::torch_sigmoid(neural_output$wet_logit)
      )
      wet_probability[i] <- torch_stage(
        "recursive wet-probability extraction",
        torch_scalar_value(wet_tensor, "recursive wet probability")
      )
      out[i] <- wet_probability[i] * conditional_amount
    } else {
      out[i] <- conditional_amount
    }

    if (!is.null(attention_matrix) && !is.null(neural_output$attention)) {
      # Attention weights are explanatory diagnostics, not a prerequisite for
      # producing the rainfall forecast. A tensor-conversion problem must not
      # discard otherwise valid point forecasts and wet probabilities.
      attention_values <- torch_vector_value(neural_output$attention)
      if (length(attention_values) == ncol(attention_matrix)) {
        attention_matrix[i, ] <- attention_values
      }
    }

    next_target_transformed <- if (prep$log_target) {
      log1p(out[i])
    } else {
      out[i]
    }
    next_target_scaled <- (
      next_target_transformed - prep$y_mu
    ) / prep$y_sd

    next_row <- c(next_target_scaled, future_ex_scaled[i, ])
    window <- rbind(window[-1, , drop = FALSE], next_row)
  }

  list(
    pred = out,
    wet_probability = wet_probability,
    attention = attention_matrix
  )
}

fit_deep_once <- function(
    history_df, target, external, future_dates, future_external,
    cell, lookback, hidden, layers, dropout, epochs, lr, patience, seed,
    log_target, objective = "amount", wet_threshold = 1,
    occurrence_weight = 0.5, attention = TRUE, bidirectional = FALSE,
    batch_size = 16L, loss_name = "huber", weight_decay = 1e-3,
    gradient_clip = 1, validation_fraction = 0.15,
    device_preference = "auto", progress = NULL
) {
  prep <- torch_stage(
    "deep data preparation",
    deep_prepare(
      history_df, target, external, lookback, log_target,
      wet_threshold = wet_threshold,
      objective = objective,
      validation_fraction = validation_fraction
    )
  )

  fit <- torch_stage(
    "deep model training",
    torch_train_model(
      prep$X, prep$F, prep$Y, prep$Y_wet,
      cell = cell, hidden = hidden, layers = layers, dropout = dropout,
      epochs = epochs, lr = lr, patience = patience, seed = seed,
      batch_size = batch_size,
      loss_name = loss_name,
      weight_decay = weight_decay,
      gradient_clip = gradient_clip,
      validation_fraction = validation_fraction,
      bidirectional = bidirectional,
      attention = attention,
      objective = objective,
      occurrence_weight = occurrence_weight,
      device_preference = device_preference,
      progress = progress
    )
  )

  fut_x <- torch_stage(
    "future-predictor preparation",
    deep_future_exog_scaled(
      history_df,
      future_dates,
      external,
      prep,
      observed_df = future_external$observed %||% NULL,
      use_observed = future_external$use_observed %||% FALSE,
      uploaded_scenario = future_external$uploaded %||% NULL,
      fallback_strategy = future_external$fallback_strategy %||% "climatology"
    )
  )

  forecast_result <- torch_stage(
    "deep recursive forecast",
    deep_recursive_forecast(fit, prep, fut_x)
  )

  list(
    fit = fit,
    prep = prep,
    pred = forecast_result$pred,
    wet_probability = forecast_result$wet_probability,
    attention = forecast_result$attention
  )
}

fit_deep_result <- function(
    train_df, test_df, full_df, target, external, val_n, future_h,
    cell, lookback, hidden, layers, dropout, epochs, lr, patience, seed,
    log_target = TRUE, observed_holdout = FALSE, future_scenario = NULL,
    xreg_fallback = "climatology", objective = "amount",
    wet_threshold = 1, occurrence_weight = 0.5,
    attention = TRUE, bidirectional = FALSE,
    batch_size = 16L, loss_name = "huber", weight_decay = 1e-3,
    gradient_clip = 1, validation_fraction = 0.15,
    device_preference = "auto", progress = NULL
) {
  if (!HAS_TORCH) stop("torch is not installed.")

  val_n <- min(val_n, max(3L, nrow(train_df) - max(24L, lookback + 8L)))
  cut <- nrow(train_df) - val_n
  pre_val <- train_df[seq_len(cut), , drop = FALSE]
  val_df <- train_df[(cut + 1L):nrow(train_df), , drop = FALSE]

  pv <- fit_deep_once(
    pre_val, target, external, val_df$date,
    list(observed = val_df, use_observed = observed_holdout, fallback_strategy = xreg_fallback),
    cell, lookback, hidden, layers, dropout, epochs, lr, patience, seed,
    log_target, objective, wet_threshold, occurrence_weight,
    attention, bidirectional, batch_size, loss_name, weight_decay,
    gradient_clip, validation_fraction, device_preference,
    progress = function(v, msg) if (!is.null(progress)) progress(v * 0.30, paste("Validation model:", msg))
  )

  pt <- fit_deep_once(
    train_df, target, external, test_df$date,
    list(observed = test_df, use_observed = observed_holdout, fallback_strategy = xreg_fallback),
    cell, lookback, hidden, layers, dropout, epochs, lr, patience, seed + 1L,
    log_target, objective, wet_threshold, occurrence_weight,
    attention, bidirectional, batch_size, loss_name, weight_decay,
    gradient_clip, validation_fraction, device_preference,
    progress = function(v, msg) if (!is.null(progress)) progress(0.30 + v * 0.35, paste("Test model:", msg))
  )

  fdates <- future_months(max(full_df$date), future_h)

  deep_future_xreg_path <- if (length(external)) {
    future_xreg(
      history_df = full_df,
      dates = fdates,
      external = external,
      uploaded_scenario = future_scenario,
      fallback_strategy = xreg_fallback
    )
  } else {
    NULL
  }

  pf <- fit_deep_once(
    full_df, target, external, fdates,
    list(uploaded = future_scenario, use_observed = FALSE, fallback_strategy = xreg_fallback),
    cell, lookback, hidden, layers, dropout, epochs, lr, patience, seed + 2L,
    log_target, objective, wet_threshold, occurrence_weight,
    attention, bidirectional, batch_size, loss_name, weight_decay,
    gradient_clip, validation_fraction, device_preference,
    progress = function(v, msg) if (!is.null(progress)) progress(0.65 + v * 0.35, paste("Future model:", msg))
  )

  val_errors <- val_df[[target]] - pv$pred
  test_ci <- conformal_interval(pt$pred, val_errors, 0.95)
  future_ci <- conformal_interval(pf$pred, val_errors, 0.95)

  list(
    name = paste0(
      "Torch-", cell,
      if (identical(objective, "hurdle")) "-Hurdle" else ""
    ),
    family = "Deep learning",
    model = pt$fit$model,
    future_model = pf$fit$model,
    future_prep = pf$prep,
    pred_test = pt$pred,
    test_ci = test_ci,
    pred_future = pf$pred,
    ci_future = future_ci,
    residuals = test_df[[target]] - pt$pred,
    fit_residuals = val_errors,
    metrics = calc_metrics(test_df[[target]], pt$pred, train_df[[target]]),
    interval_metrics = interval_metrics(
      test_df[[target]], test_ci$lower, test_ci$upper, 0.95
    ),
    val_pred = pv$pred,
    val_actual = val_df[[target]],
    val_rmse = sqrt(mean((pv$pred - val_df[[target]])^2)),
    event_metrics = rain_event_metrics(
      test_df[[target]], pt$pred, pt$wet_probability, wet_threshold
    ),
    validation_event_metrics = rain_event_metrics(
      val_df[[target]], pv$pred, pv$wet_probability, wet_threshold
    ),
    wet_probability_test = pt$wet_probability,
    wet_probability_future = pf$wet_probability,
    attention_test = pt$attention,
    attention_future = pf$attention,
    cell = cell,
    lookback = lookback,
    log_target = isTRUE(log_target),
    objective = objective,
    wet_threshold = wet_threshold,
    occurrence_weight = occurrence_weight,
    hidden = hidden,
    layers = layers,
    dropout = dropout,
    attention = isTRUE(attention),
    bidirectional = isTRUE(bidirectional),
    batch_size = pt$fit$batch_size,
    loss_name = loss_name,
    learning_rate = lr,
    weight_decay = weight_decay,
    gradient_clip = gradient_clip,
    validation_fraction = validation_fraction,
    device = tryCatch(as.character(pt$fit$device), error = function(e) "unknown"),
    cuda_fallback_reason = pt$fit$cuda_fallback_reason %||% NULL,
    best_epoch = pt$fit$best_epoch,
    stopped_epoch = pt$fit$stopped_epoch,
    best_validation_loss = pt$fit$best_validation_loss,
    best_training_loss = pt$fit$best_training_loss,
    train_loss = pt$fit$train_loss,
    val_loss = pt$fit$val_loss,
    train_sequences = pt$fit$train_sequences,
    internal_validation_sequences = pt$fit$validation_sequences,
    training_seconds = pt$fit$training_seconds,
    parameter_count = pt$fit$parameter_count,
    input_size = pt$prep$input_size,
    future_input_size = ncol(pt$prep$F),
    feature_names = pt$prep$feature_names,
    future_feature_names = pt$prep$future_feature_names,
    use_xreg = length(external) > 0,
    observed_holdout = observed_holdout,
    future_xreg_path = deep_future_xreg_path,
    xreg_fallback = xreg_fallback,
    future_scenario_used = !is.null(future_scenario),
    bootstrap_requested = FALSE,
    notes = paste(
      if (identical(objective, "hurdle")) {
        "Rainfall-aware two-part wet/dry occurrence plus positive-amount objective."
      } else {
        "Continuous rainfall-amount objective."
      },
      paste0(
        "torch mini-batch AdamW with ", toupper(loss_name),
        " loss, gradient clipping, early stopping",
        if (isTRUE(attention)) " and temporal attention." else "."
      ),
      "Intervals are validation-calibrated split-conformal-style intervals."
    )
  )
}

rolling_cv_deep <- function(
    train_df, target, external, folds = 4L, horizon = 3L, initial = 60L,
    cell, lookback, hidden, layers, dropout, epochs, lr, patience, seed,
    log_target = TRUE, objective = "amount", wet_threshold = 1,
    occurrence_weight = 0.5, attention = TRUE, bidirectional = FALSE,
    batch_size = 16L, loss_name = "huber", weight_decay = 1e-3,
    gradient_clip = 1, validation_fraction = 0.15,
    device_preference = "auto", observed_holdout = FALSE,
    xreg_fallback = "climatology", progress = NULL
) {
  if (!HAS_TORCH) stop("torch is not installed.")

  n <- nrow(train_df)
  minimum_initial <- max(36L, lookback + 24L)
  initial <- max(minimum_initial, min(as.integer(initial), n - horizon - 1L))
  possible <- seq(initial, n - horizon)
  if (!length(possible)) {
    stop("Not enough training data for the selected deep rolling-CV design.")
  }

  origins <- tail(possible, min(length(possible), as.integer(folds)))
  rows <- vector("list", length(origins))

  for (i in seq_along(origins)) {
    origin <- origins[i]
    history <- train_df[seq_len(origin), , drop = FALSE]
    assessment <- train_df[(origin + 1L):(origin + horizon), , drop = FALSE]

    fitted <- fit_deep_once(
      history, target, external, assessment$date,
      list(
        observed = assessment,
        use_observed = observed_holdout,
        fallback_strategy = xreg_fallback
      ),
      cell, lookback, hidden, layers, dropout, epochs, lr, patience,
      seed + i - 1L,
      log_target, objective, wet_threshold, occurrence_weight,
      attention, bidirectional, batch_size, loss_name, weight_decay,
      gradient_clip, validation_fraction, device_preference,
      progress = NULL
    )

    baseline_pred <- repeat_last_season(
      history[[target]],
      nrow(assessment),
      m = 12L
    )

    rows[[i]] <- data.frame(
      fold = i,
      origin = history$date[nrow(history)],
      horizon = seq_len(nrow(assessment)),
      date = assessment$date,
      actual = assessment[[target]],
      pred = fitted$pred,
      wet_probability = fitted$wet_probability,
      error = assessment[[target]] - fitted$pred,
      snaive_pred = baseline_pred,
      snaive_error = assessment[[target]] - baseline_pred,
      stringsAsFactors = FALSE
    )

    if (!is.null(progress)) {
      progress(i / length(origins), paste("Deep CV fold", i, "of", length(origins)))
    }
  }

  errors <- bind_rows(rows)
  overall <- calc_metrics(errors$actual, errors$pred, train_df[[target]])
  baseline <- calc_metrics(
    errors$actual,
    errors$snaive_pred,
    train_df[[target]]
  )
  events <- rain_event_metrics(
    errors$actual, errors$pred, errors$wet_probability, wet_threshold
  )

  by_horizon <- errors |>
    group_by(horizon) |>
    summarise(
      N = n(),
      Deep_RMSE = sqrt(mean(error^2)),
      SNaive_RMSE = sqrt(mean(snaive_error^2)),
      RMSE_skill_vs_SNaive_pct = 100 * (1 - Deep_RMSE / SNaive_RMSE),
      Deep_MAE = mean(abs(error)),
      Bias = mean(pred - actual),
      .groups = "drop"
    )

  list(
    name = paste0("Torch-", cell, " deep rolling CV"),
    errors = errors,
    by_horizon = by_horizon,
    summary = cbind(
      data.frame(Folds = length(origins), Horizon = horizon),
      overall[c("RMSE", "MAE", "MASE", "RMSSE", "sMAPE", "WAPE", "Bias")],
      data.frame(
        SNaive_RMSE = baseline$RMSE,
        RMSE_skill_vs_SNaive_pct = 100 * (1 - overall$RMSE / baseline$RMSE)
      ),
      events[c("Accuracy_pct", "Balanced_accuracy_pct", "F1_pct", "Brier", "AUC")]
    )
  )
}

# ------------------------------------------------------------------------------
# Validation-only ensemble
# ------------------------------------------------------------------------------

softmax <- function(z) {
  ez <- exp(z - max(z))
  ez / sum(ez)
}

ensemble_weights <- function(models, method = "stack") {
  k <- length(models)
  if (k < 2L) return(NULL)

  val_lengths <- vapply(models, function(x) length(x$val_pred), integer(1))
  n <- min(val_lengths)
  if (n < 3L) return(NULL)

  P <- do.call(cbind, lapply(models, function(x) tail(x$val_pred, n)))
  y <- tail(models[[1]]$val_actual, n)
  colnames(P) <- names(models)

  if (method == "equal") {
    w <- rep(1 / k, k)
    names(w) <- names(models)
    return(list(weights = w, validation_pred = as.numeric(P %*% w), actual = y))
  }

  if (method == "irmse") {
    r <- sqrt(colMeans((P - y)^2))
    r <- pmax(r, 1e-6)
    w <- (1 / r) / sum(1 / r)
    names(w) <- names(models)
    return(list(weights = w, validation_pred = as.numeric(P %*% w), actual = y))
  }

  # Non-negative simplex stacking through a softmax parameterization.
  # Small shrinkage penalty discourages pathological single-model concentration.
  objective <- function(z) {
    w <- softmax(z)
    pred <- as.numeric(P %*% w)
    mean((y - pred)^2) + 0.01 * sum((w - 1 / k)^2)
  }

  opt <- stats::optim(rep(0, k), objective, method = "BFGS")
  w <- softmax(opt$par)
  names(w) <- names(models)

  list(weights = w, validation_pred = as.numeric(P %*% w), actual = y)
}

build_ensemble <- function(models, method, actual_test, train_ref) {
  ew <- ensemble_weights(models, method)
  if (is.null(ew)) return(NULL)

  w <- ew$weights
  models <- models[names(w)]

  nt <- min(vapply(models, function(x) length(x$pred_test), integer(1)))
  nf <- min(vapply(models, function(x) length(x$pred_future), integer(1)))

  ptest <- Reduce(
    `+`,
    Map(function(m, wi) m$pred_test[seq_len(nt)] * wi, models, w)
  )
  pfut <- Reduce(
    `+`,
    Map(function(m, wi) m$pred_future[seq_len(nf)] * wi, models, w)
  )

  cal_err <- ew$actual - ew$validation_pred
  test_ci <- conformal_interval(ptest, cal_err, 0.95)
  future_ci <- conformal_interval(pfut, cal_err, 0.95)

  actual_test <- actual_test[seq_len(nt)]

  list(
    name = "Ensemble",
    family = "Ensemble",
    pred_test = ptest,
    test_ci = test_ci,
    pred_future = pfut,
    ci_future = future_ci,
    residuals = actual_test - ptest,
    fit_residuals = cal_err,
    metrics = calc_metrics(actual_test, ptest, train_ref),
    interval_metrics = interval_metrics(actual_test, test_ci$lower, test_ci$upper, 0.95),
    val_pred = ew$validation_pred,
    val_actual = ew$actual,
    val_rmse = sqrt(mean(cal_err^2)),
    weights = w,
    use_xreg = any(vapply(models, function(x) isTRUE(x$use_xreg), logical(1))),
    bootstrap_requested = FALSE,
    notes = paste(
      "Weights estimated exclusively on the training-validation window.",
      "The held-out test period is never used to estimate weights."
    )
  )
}

# ------------------------------------------------------------------------------
# Rolling-origin cross-validation
# ------------------------------------------------------------------------------

rolling_cv_benchmarks <- function(y, folds = 12L, horizon = 6L, initial = 60L) {
  y <- as.numeric(y)
  n <- length(y)
  initial <- max(36L, min(initial, n - horizon - 1L))

  possible <- seq(initial, n - horizon)
  if (!length(possible)) stop("Not enough data for rolling-origin validation.")

  origins <- tail(possible, min(length(possible), folds))
  kinds <- c("SNaive", "ETS", "Theta", "AutoARIMA")

  rows <- vector("list", length(origins) * length(kinds))
  z <- 0L

  for (origin in origins) {
    tr <- stats::ts(y[seq_len(origin)], frequency = 12)
    actual <- y[(origin + 1L):(origin + horizon)]

    for (kind in kinds) {
      z <- z + 1L
      fit <- fit_univariate_fc(kind, tr, horizon, bootstrap = FALSE)
      pred <- extract_forecast(fit$fc, horizon)$forecast

      rows[[z]] <- data.frame(
        origin = origin,
        model = kind,
        horizon = seq_len(horizon),
        actual = actual,
        pred = pred,
        error = pred - actual
      )
    }
  }

  d <- bind_rows(rows)

  summary <- d |>
    group_by(model) |>
    summarise(
      RMSE = sqrt(mean(error^2)),
      MAE = mean(abs(error)),
      sMAPE = mean(
        ifelse(
          abs(actual) + abs(pred) > 1e-12,
          200 * abs(error) / (abs(actual) + abs(pred)),
          0
        )
      ),
      .groups = "drop"
    ) |>
    arrange(RMSE)

  by_h <- d |>
    group_by(model, horizon) |>
    summarise(
      RMSE = sqrt(mean(error^2)),
      MAE = mean(abs(error)),
      .groups = "drop"
    )

  dm <- list()
  base <- d |> filter(model == "SNaive", horizon == 1) |> arrange(origin)

  if (nrow(base) >= 8L) {
    for (kind in setdiff(kinds, "SNaive")) {
      x <- d |> filter(model == kind, horizon == 1) |> arrange(origin)
      common <- intersect(base$origin, x$origin)

      if (length(common) >= 8L) {
        e1 <- x$error[match(common, x$origin)]
        e0 <- base$error[match(common, base$origin)]

        tt <- tryCatch(
          forecast::dm.test(e1, e0, h = 1, power = 2, alternative = "two.sided"),
          error = function(e) NULL
        )

        dm[[kind]] <- data.frame(
          Model = kind,
          Compared_with = "SNaive",
          DM_stat = if (is.null(tt)) NA_real_ else unname(tt$statistic),
          p_value = if (is.null(tt)) NA_real_ else tt$p.value
        )
      }
    }
  }

  list(
    raw = d,
    summary = summary,
    by_horizon = by_h,
    dm = if (length(dm)) bind_rows(dm) else data.frame(),
    origins = origins,
    horizon = horizon
  )
}

# ------------------------------------------------------------------------------
# Advanced model / residual diagnostics
# ------------------------------------------------------------------------------

model_residual_frame <- function(model_result, train_df = NULL) {
  # Prefer genuine model-fit residuals when available. Prophet / torch /
  # ensemble objects expose validation errors instead; those are labelled
  # explicitly so they are not confused with in-sample innovations.
  r_fit <- as.numeric(model_result$fit_residuals %||% numeric())
  r_fit <- r_fit[is.finite(r_fit)]

  source <- "Model-fit residuals"
  r <- r_fit
  fitted_vals <- actual_vals <- numeric()
  dates <- as.Date(character())

  # For models whose supplied fit_residuals are validation errors, use the
  # corresponding validation predictions/actuals so residual-vs-fitted plots
  # are internally aligned.
  uses_validation_errors <- model_result$family %in%
    c("Prophet", "Deep learning", "Ensemble")

  if (
    uses_validation_errors &&
    !is.null(model_result$val_pred) &&
    !is.null(model_result$val_actual)
  ) {
    n <- min(
      length(model_result$val_pred),
      length(model_result$val_actual)
    )

    if (n > 0L) {
      fitted_vals <- as.numeric(model_result$val_pred[seq_len(n)])
      actual_vals <- as.numeric(model_result$val_actual[seq_len(n)])
      r <- actual_vals - fitted_vals
      source <- "Training-validation forecast errors"

      if (!is.null(train_df) && nrow(train_df) >= n) {
        dates <- tail(train_df$date, n)
      }
    }
  } else if (length(r)) {
    # Classical model residuals can often be paired with fitted values.
    fitted_try <- tryCatch(
      as.numeric(stats::fitted(model_result$model)),
      error = function(e) numeric()
    )

    if (length(fitted_try)) {
      n <- min(length(r), length(fitted_try))
      fitted_vals <- tail(fitted_try[is.finite(fitted_try)], n)
      r <- tail(r, length(fitted_vals))
    }

    if (!is.null(train_df) && nrow(train_df) >= length(r)) {
      dates <- tail(train_df$date, length(r))
      actual_vals <- tail(train_df[[setdiff(
        names(train_df),
        c("date")
      )[1]]], length(r))
    }
  }

  # Defensive alignment.
  n <- length(r)
  if (length(fitted_vals) != n) fitted_vals <- rep(NA_real_, n)
  if (length(actual_vals) != n) actual_vals <- rep(NA_real_, n)
  if (length(dates) != n) dates <- rep(as.Date(NA), n)

  data.frame(
    Index = seq_len(n),
    Date = dates,
    Actual = actual_vals,
    Fitted = fitted_vals,
    Residual = r,
    AbsResidual = abs(r),
    SqResidual = r^2,
    Source = source,
    stringsAsFactors = FALSE
  )
}

model_residual_fitdf <- function(model_result) {
  mdl <- model_result$model

  if (is.null(mdl)) return(0L)

  # For ARIMA, Box.test(fitdf=...) should account for fitted AR/MA terms.
  if (inherits(mdl, "Arima") || inherits(mdl, "arima")) {
    ord <- tryCatch(
      forecast::arimaorder(mdl),
      error = function(e) NULL
    )

    if (!is.null(ord)) {
      needed <- intersect(c("p", "q", "P", "Q"), names(ord))
      if (length(needed)) {
        return(as.integer(sum(ord[needed], na.rm = TRUE)))
      }
    }
  }

  0L
}

diagnostic_lag <- function(n, fitdf = 0L, max_lag = 24L) {
  if (n < 5L) return(1L)

  # Seasonal monthly default follows the common idea of testing up to about
  # two seasonal cycles, while avoiding an excessive lag relative to sample N.
  candidate <- min(
    as.integer(max_lag),
    24L,
    max(1L, floor(n / 5L))
  )

  max(
    1L,
    min(
      n - 2L,
      max(candidate, fitdf + 3L)
    )
  )
}

hac_mean_test <- function(x, lag = NULL, mu = 0, conf = 0.95) {
  x <- as.numeric(x)
  x <- x[is.finite(x)]
  n <- length(x)

  if (n < 6L) {
    return(data.frame(
      Mean = if (n) mean(x) else NA_real_,
      SE_HAC = NA_real_,
      CI_Lo = NA_real_,
      CI_Hi = NA_real_,
      z = NA_real_,
      p_value = NA_real_,
      HAC_lag = NA_integer_
    ))
  }

  xc <- x - mean(x)

  if (is.null(lag)) {
    lag <- floor(4 * (n / 100)^(2 / 9))
  }
  lag <- max(0L, min(as.integer(lag), n - 2L))

  gamma0 <- mean(xc^2)
  lrv <- gamma0

  if (lag > 0L) {
    for (ell in seq_len(lag)) {
      w <- 1 - ell / (lag + 1)
      gamma_l <- mean(
        xc[(ell + 1L):n] *
          xc[seq_len(n - ell)]
      )
      lrv <- lrv + 2 * w * gamma_l
    }
  }

  lrv <- max(lrv, 0)
  se <- sqrt(lrv / n)
  t_stat <- if (se > 0) (mean(x) - mu) / se else NA_real_
  df <- max(1L, n - 1L)

  p <- if (is.finite(t_stat)) {
    2 * stats::pt(
      abs(t_stat),
      df = df,
      lower.tail = FALSE
    )
  } else NA_real_

  crit <- stats::qt(
    1 - (1 - conf) / 2,
    df = df
  )

  data.frame(
    Mean = mean(x),
    SE_HAC = se,
    CI_Lo = mean(x) - crit * se,
    CI_Hi = mean(x) + crit * se,
    z = t_stat,
    p_value = p,
    HAC_lag = lag
  )
}

jarque_bera_test <- function(x) {
  x <- as.numeric(x)
  x <- x[is.finite(x)]
  n <- length(x)

  if (n < 8L) {
    return(data.frame(
      Statistic = NA_real_,
      p_value = NA_real_,
      Skewness = NA_real_,
      Excess_kurtosis = NA_real_
    ))
  }

  sk <- safe_skewness(x)
  ku <- safe_excess_kurtosis(x)
  jb <- n / 6 * (sk^2 + ku^2 / 4)

  data.frame(
    Statistic = jb,
    p_value = stats::pchisq(jb, df = 2, lower.tail = FALSE),
    Skewness = sk,
    Excess_kurtosis = ku
  )
}

shapiro_safe <- function(x) {
  x <- as.numeric(x)
  x <- x[is.finite(x)]
  n <- length(x)

  if (n < 3L || n > 5000L || length(unique(x)) < 3L) {
    return(data.frame(
      Statistic = NA_real_,
      p_value = NA_real_
    ))
  }

  out <- tryCatch(
    stats::shapiro.test(x),
    error = function(e) NULL
  )

  data.frame(
    Statistic = if (is.null(out)) NA_real_ else unname(out$statistic),
    p_value = if (is.null(out)) NA_real_ else out$p.value
  )
}

arch_lm_test <- function(x, lags = 6L) {
  x <- as.numeric(x)
  x <- x[is.finite(x)]
  n <- length(x)

  lags <- max(1L, min(as.integer(lags), floor((n - 2L) / 3L)))

  if (n < max(12L, 3L * lags + 2L)) {
    return(data.frame(
      Lags = lags,
      Statistic = NA_real_,
      p_value = NA_real_,
      R2 = NA_real_
    ))
  }

  z <- x^2
  emb <- stats::embed(z, lags + 1L)
  response <- emb[, 1]
  predictors <- emb[, -1, drop = FALSE]

  fit <- tryCatch(
    stats::lm(response ~ predictors),
    error = function(e) NULL
  )

  if (is.null(fit)) {
    return(data.frame(
      Lags = lags,
      Statistic = NA_real_,
      p_value = NA_real_,
      R2 = NA_real_
    ))
  }

  r2 <- summary(fit)$r.squared
  stat <- nrow(emb) * r2

  data.frame(
    Lags = lags,
    Statistic = stat,
    p_value = stats::pchisq(
      stat,
      df = lags,
      lower.tail = FALSE
    ),
    R2 = r2
  )
}

runs_sign_test <- function(x) {
  x <- as.numeric(x)
  x <- x[is.finite(x)]
  x <- x[abs(x) > 1e-12]

  signs <- x > 0
  n1 <- sum(signs)
  n0 <- sum(!signs)
  n <- n1 + n0

  if (n < 10L || n1 == 0L || n0 == 0L) {
    return(data.frame(
      Runs = NA_real_,
      Expected = NA_real_,
      z = NA_real_,
      p_value = NA_real_
    ))
  }

  runs <- 1 + sum(signs[-1] != signs[-length(signs)])
  expected <- 1 + 2 * n1 * n0 / n
  variance <- (
    2 * n1 * n0 * (2 * n1 * n0 - n)
  ) / (
    n^2 * (n - 1)
  )

  z <- if (variance > 0) {
    (runs - expected) / sqrt(variance)
  } else NA_real_

  data.frame(
    Runs = runs,
    Expected = expected,
    z = z,
    p_value = if (is.finite(z)) {
      2 * stats::pnorm(abs(z), lower.tail = FALSE)
    } else NA_real_
  )
}

residual_month_test <- function(frame) {
  if (
    !nrow(frame) ||
    all(is.na(frame$Date)) ||
    sum(is.finite(frame$Residual)) < 24L
  ) {
    return(data.frame(
      Statistic = NA_real_,
      df = NA_real_,
      p_value = NA_real_
    ))
  }

  d <- frame |>
    filter(
      !is.na(Date),
      is.finite(Residual)
    ) |>
    mutate(
      Month = factor(
        format(Date, "%m"),
        levels = sprintf("%02d", 1:12)
      )
    )

  if (n_distinct(d$Month) < 6L) {
    return(data.frame(
      Statistic = NA_real_,
      df = NA_real_,
      p_value = NA_real_
    ))
  }

  kt <- tryCatch(
    stats::kruskal.test(Residual ~ Month, data = d),
    error = function(e) NULL
  )

  data.frame(
    Statistic = if (is.null(kt)) NA_real_ else unname(kt$statistic),
    df = if (is.null(kt)) NA_real_ else unname(kt$parameter),
    p_value = if (is.null(kt)) NA_real_ else kt$p.value
  )
}

residual_scale_test <- function(frame) {
  # A BP-style auxiliary regression of squared residuals on fitted level.
  # This is presented explicitly as a scale-vs-fitted diagnostic rather than
  # a full predictor-level Breusch-Pagan test.
  d <- frame |>
    filter(
      is.finite(Residual),
      is.finite(Fitted)
    )

  fitted_sd <- if (nrow(d) >= 2L) stats::sd(d$Fitted) else NA_real_

  if (
    nrow(d) < 12L ||
    !is.finite(fitted_sd) ||
    fitted_sd <= 1e-12
  ) {
    return(data.frame(
      Statistic = NA_real_,
      p_value = NA_real_,
      R2 = NA_real_
    ))
  }

  z <- d$Residual^2
  f <- stats::lm(z ~ Fitted, data = d)
  r2 <- summary(f)$r.squared
  stat <- nrow(d) * r2

  data.frame(
    Statistic = stat,
    p_value = stats::pchisq(stat, df = 1, lower.tail = FALSE),
    R2 = r2
  )
}

residual_diagnostic_bundle <- function(
    model_result,
    train_df = NULL,
    alpha = 0.05,
    max_lag = 24L,
    arch_lag = 6L
) {
  frame <- model_residual_frame(
    model_result,
    train_df = train_df
  )

  r <- frame$Residual
  r <- r[is.finite(r)]
  n <- length(r)
  fitdf <- model_residual_fitdf(model_result)

  if (n < 5L) {
    summary <- data.frame(
      Model = model_result$name,
      Family = model_result$family,
      Residual_Source = if (nrow(frame)) unique(frame$Source)[1] else "Unavailable",
      Residual_N = n,
      Mean = NA_real_,
      SD = NA_real_,
      MAE = NA_real_,
      MaxAbs = NA_real_,
      Outlier3SD_n = NA_integer_,
      LjungBox_p = NA_real_,
      SqResidual_LjungBox_p = NA_real_,
      ARCH_LM_p = NA_real_,
      Scale_Fitted_p = NA_real_,
      JB_p = NA_real_,
      Shapiro_p = NA_real_,
      HAC_Mean_p = NA_real_,
      Residual_ADF_p = NA_real_,
      Residual_KPSS_p = NA_real_,
      Runs_p = NA_real_,
      Residual_Trend_p = NA_real_,
      Residual_Month_p = NA_real_,
      Overall = "Insufficient residuals",
      stringsAsFactors = FALSE
    )

    return(list(
      frame = frame,
      summary = summary,
      tests = data.frame(),
      acf = data.frame(),
      pacf = data.frame()
    ))
  }

  lag <- diagnostic_lag(
    n,
    fitdf = fitdf,
    max_lag = max_lag
  )

  lb <- tryCatch(
    stats::Box.test(
      r,
      lag = lag,
      type = "Ljung-Box",
      fitdf = min(fitdf, lag - 1L)
    ),
    error = function(e) NULL
  )

  lb2 <- tryCatch(
    stats::Box.test(
      r^2,
      lag = lag,
      type = "Ljung-Box"
    ),
    error = function(e) NULL
  )

  mean_hac <- hac_mean_test(
    r,
    conf = 1 - alpha
  )
  jb <- jarque_bera_test(r)
  sw <- shapiro_safe(r)
  arch <- arch_lm_test(r, lags = arch_lag)
  runs <- runs_sign_test(r)
  month_test <- residual_month_test(frame)
  scale_test <- residual_scale_test(frame)

  resid_adf <- if (n >= 16L) {
    run_tseries_test(r, "ADF")
  } else {
    c(statistic = NA_real_, p_value = NA_real_)
  }

  resid_kpss <- if (n >= 16L) {
    run_tseries_test(r, "KPSS")
  } else {
    c(statistic = NA_real_, p_value = NA_real_)
  }

  # Drift in residual location over time.
  trend_test <- if (n >= 8L) {
    tryCatch(
      suppressWarnings(
        stats::cor.test(
          seq_len(n),
          r,
          method = "spearman",
          exact = FALSE
        )
      ),
      error = function(e) NULL
    )
  } else NULL

  sd_r <- stats::sd(r)
  z <- if (is.finite(sd_r) && sd_r > 1e-12) {
    (r - mean(r)) / sd_r
  } else rep(NA_real_, n)

  outlier_n <- sum(abs(z) > 3, na.rm = TRUE)

  ac <- stats::acf(
    r,
    lag.max = min(max_lag, n - 1L),
    plot = FALSE
  )

  pc <- stats::pacf(
    r,
    lag.max = min(max_lag, n - 1L),
    plot = FALSE
  )

  tests <- bind_rows(
    data.frame(
      Domain = "Location",
      Test = "HAC mean = 0 (t approximation)",
      Statistic = mean_hac$z,
      DF_or_lag = mean_hac$HAC_lag,
      p_value = mean_hac$p_value,
      Null = "Mean residual equals zero",
      Interpretation = ifelse(
        is.finite(mean_hac$p_value) & mean_hac$p_value < alpha,
        "Systematic bias detected after allowing for serial dependence.",
        "No statistically detectable mean bias at the selected alpha."
      )
    ),
    data.frame(
      Domain = "Serial dependence",
      Test = "Ljung-Box residuals",
      Statistic = if (is.null(lb)) NA_real_ else unname(lb$statistic),
      DF_or_lag = lag,
      p_value = if (is.null(lb)) NA_real_ else lb$p.value,
      Null = paste0(
        "No residual autocorrelation through tested lags; fitdf = ",
        min(fitdf, lag - 1L)
      ),
      Interpretation = ifelse(
        !is.null(lb) && is.finite(lb$p.value) && lb$p.value < alpha,
        "Residual autocorrelation remains; temporal structure is not fully captured.",
        "No residual autocorrelation is detected at the tested lags."
      )
    ),
    data.frame(
      Domain = "Variance dependence",
      Test = "Ljung-Box squared residuals",
      Statistic = if (is.null(lb2)) NA_real_ else unname(lb2$statistic),
      DF_or_lag = lag,
      p_value = if (is.null(lb2)) NA_real_ else lb2$p.value,
      Null = "No serial dependence in squared residuals",
      Interpretation = ifelse(
        !is.null(lb2) && is.finite(lb2$p.value) && lb2$p.value < alpha,
        "Error magnitude is serially dependent; volatility clustering is plausible.",
        "No serial dependence in squared residuals is detected."
      )
    ),
    data.frame(
      Domain = "Conditional variance",
      Test = "ARCH-LM",
      Statistic = arch$Statistic,
      DF_or_lag = arch$Lags,
      p_value = arch$p_value,
      Null = "No ARCH effect through selected lags",
      Interpretation = ifelse(
        is.finite(arch$p_value) && arch$p_value < alpha,
        "ARCH-type conditional heteroskedasticity is detected.",
        "No ARCH effect is detected at the selected lag order."
      )
    ),
    data.frame(
      Domain = "Scale",
      Test = "Scale-vs-fitted LM",
      Statistic = scale_test$Statistic,
      DF_or_lag = 1,
      p_value = scale_test$p_value,
      Null = "Residual variance is unrelated to fitted level",
      Interpretation = ifelse(
        is.finite(scale_test$p_value) && scale_test$p_value < alpha,
        "Residual variance changes with fitted magnitude; consider transformation/distributional modelling.",
        "No fitted-level variance pattern is detected."
      )
    ),
    data.frame(
      Domain = "Distribution",
      Test = "Jarque-Bera normality",
      Statistic = jb$Statistic,
      DF_or_lag = 2,
      p_value = jb$p_value,
      Null = "Residual skewness and kurtosis match a normal distribution",
      Interpretation = ifelse(
        is.finite(jb$p_value) && jb$p_value < alpha,
        "Residual shape departs from normality.",
        "No skewness/kurtosis departure from normality is detected."
      )
    ),
    data.frame(
      Domain = "Distribution",
      Test = "Shapiro-Wilk normality",
      Statistic = sw$Statistic,
      DF_or_lag = NA_real_,
      p_value = sw$p_value,
      Null = "Residual distribution is normal",
      Interpretation = ifelse(
        is.finite(sw$p_value) && sw$p_value < alpha,
        "Normality is rejected; inspect the Q-Q plot and tail behaviour.",
        "Normality is not rejected; this does not prove Gaussian residuals."
      )
    ),
    data.frame(
      Domain = "Residual stationarity",
      Test = "ADF residual stationarity",
      Statistic = unname(resid_adf["statistic"]),
      DF_or_lag = NA_real_,
      p_value = unname(resid_adf["p_value"]),
      Null = "Residual process has a unit root / is non-stationary",
      Interpretation = ifelse(
        is.finite(resid_adf["p_value"]) && resid_adf["p_value"] < alpha,
        "ADF rejects the unit-root null; this supports residual stationarity.",
        "ADF does not reject the unit-root null; residual non-stationarity cannot be ruled out."
      )
    ),
    data.frame(
      Domain = "Residual stationarity",
      Test = "KPSS residual stationarity",
      Statistic = unname(resid_kpss["statistic"]),
      DF_or_lag = NA_real_,
      p_value = unname(resid_kpss["p_value"]),
      Null = "Residual process is level-stationary",
      Interpretation = ifelse(
        is.finite(resid_kpss["p_value"]) && resid_kpss["p_value"] < alpha,
        "KPSS rejects level stationarity; residual non-stationarity is a concern.",
        "KPSS does not reject level stationarity; this supports residual stationarity."
      )
    ),
    data.frame(
      Domain = "Sign randomness",
      Test = "Wald-Wolfowitz runs",
      Statistic = runs$z,
      DF_or_lag = NA_real_,
      p_value = runs$p_value,
      Null = "Positive/negative residual signs occur in random runs",
      Interpretation = ifelse(
        is.finite(runs$p_value) && runs$p_value < alpha,
        "Residual signs are clustered/non-random, indicating persistent over/underprediction episodes.",
        "No non-random sign-run pattern is detected."
      )
    ),
    data.frame(
      Domain = "Drift",
      Test = "Spearman residual-time trend",
      Statistic = if (is.null(trend_test)) NA_real_ else unname(trend_test$estimate),
      DF_or_lag = NA_real_,
      p_value = if (is.null(trend_test)) NA_real_ else trend_test$p.value,
      Null = "No monotonic residual drift over time",
      Interpretation = ifelse(
        !is.null(trend_test) &&
          is.finite(trend_test$p.value) &&
          trend_test$p.value < alpha,
        "Residuals drift over time; calibration may be changing.",
        "No monotonic residual drift is detected."
      )
    ),
    data.frame(
      Domain = "Remaining seasonality",
      Test = "Kruskal-Wallis residual month effect",
      Statistic = month_test$Statistic,
      DF_or_lag = month_test$df,
      p_value = month_test$p_value,
      Null = "Residual location is the same across calendar months",
      Interpretation = ifelse(
        is.finite(month_test$p_value) && month_test$p_value < alpha,
        "Calendar-month structure remains in residuals.",
        "No calendar-month residual-location effect is detected."
      )
    )
  )

  unavailable <- !is.finite(tests$p_value)

  tests$Interpretation[unavailable] <- vapply(
    tests$Test[unavailable],
    function(tt) {
      if (
        grepl("ADF|KPSS", tt) &&
        !HAS_TSERIES
      ) {
        "Unavailable because optional package 'tseries' is not installed."
      } else {
        "Unavailable or underpowered for the available residual sample."
      }
    },
    character(1)
  )

  primary_p <- c(
    if (is.null(lb)) NA_real_ else lb$p.value,
    arch$p_value,
    mean_hac$p_value
  )

  primary_available <- primary_p[is.finite(primary_p)]
  overall <- if (!length(primary_available)) {
    "Limited diagnostics"
  } else if (any(primary_available < alpha)) {
    "Review / revise model"
  } else {
    "No primary residual failure detected"
  }

  summary <- data.frame(
    Model = model_result$name,
    Family = model_result$family,
    Residual_Source = unique(frame$Source)[1],
    Residual_N = n,
    Mean = mean(r),
    SD = sd_r,
    MAE = mean(abs(r)),
    MaxAbs = max(abs(r)),
    Outlier3SD_n = outlier_n,
    LjungBox_p = if (is.null(lb)) NA_real_ else lb$p.value,
    SqResidual_LjungBox_p = if (is.null(lb2)) NA_real_ else lb2$p.value,
    ARCH_LM_p = arch$p_value,
    Scale_Fitted_p = scale_test$p_value,
    JB_p = jb$p_value,
    Shapiro_p = sw$p_value,
    HAC_Mean_p = mean_hac$p_value,
    Residual_ADF_p = unname(resid_adf["p_value"]),
    Residual_KPSS_p = unname(resid_kpss["p_value"]),
    Runs_p = runs$p_value,
    Residual_Trend_p = if (is.null(trend_test)) NA_real_ else trend_test$p.value,
    Residual_Month_p = month_test$p_value,
    Overall = overall,
    stringsAsFactors = FALSE
  )

  list(
    frame = frame,
    summary = summary,
    tests = tests,
    mean_hac = mean_hac,
    jarque_bera = jb,
    shapiro = sw,
    arch = arch,
    runs = runs,
    scale_test = scale_test,
    residual_adf = resid_adf,
    residual_kpss = resid_kpss,
    month_test = month_test,
    acf = data.frame(
      Lag = as.numeric(ac$lag[-1]),
      ACF = as.numeric(ac$acf[-1])
    ),
    pacf = data.frame(
      Lag = seq_along(as.numeric(pc$acf)),
      PACF = as.numeric(pc$acf)
    ),
    fitdf = fitdf,
    diagnostic_lag = lag
  )
}

holdout_diagnostic_bundle <- function(
    model_result,
    test_df,
    target,
    alpha = 0.05
) {
  n <- min(
    nrow(test_df),
    length(model_result$pred_test)
  )

  if (n < 1L) {
    return(list(
      frame = data.frame(),
      summary = data.frame()
    ))
  }

  actual <- as.numeric(test_df[[target]][seq_len(n)])
  pred <- as.numeric(model_result$pred_test[seq_len(n)])
  err <- actual - pred

  lo <- hi <- rep(NA_real_, n)

  if (!is.null(model_result$test_ci)) {
    k <- min(
      n,
      length(model_result$test_ci$lower),
      length(model_result$test_ci$upper)
    )

    if (k > 0L) {
      lo[seq_len(k)] <- model_result$test_ci$lower[seq_len(k)]
      hi[seq_len(k)] <- model_result$test_ci$upper[seq_len(k)]
    }
  }

  covered <- is.finite(lo) &
    is.finite(hi) &
    actual >= lo &
    actual <= hi

  below <- is.finite(lo) & actual < lo
  above <- is.finite(hi) & actual > hi

  mean_test <- hac_mean_test(
    err,
    conf = 1 - alpha
  )

  pred_sd <- if (n >= 2L) stats::sd(pred) else NA_real_
  abs_err_sd <- if (n >= 2L) stats::sd(abs(err)) else NA_real_

  mag_cor <- if (
    n >= 6L &&
    is.finite(pred_sd) &&
    is.finite(abs_err_sd) &&
    pred_sd > 1e-12 &&
    abs_err_sd > 1e-12
  ) {
    tryCatch(
      suppressWarnings(
        stats::cor.test(
          pred,
          abs(err),
          method = "spearman",
          exact = FALSE
        )
      ),
      error = function(e) NULL
    )
  } else NULL

  frame <- data.frame(
    Date = test_df$date[seq_len(n)],
    Actual = actual,
    Predicted = pred,
    Error = err,
    AbsError = abs(err),
    Lo95 = lo,
    Hi95 = hi,
    Covered95 = ifelse(is.finite(lo) & is.finite(hi), covered, NA),
    stringsAsFactors = FALSE
  )

  int_ok <- is.finite(lo) & is.finite(hi)
  int_n <- sum(int_ok)

  coverage_test <- if (int_n > 0L) {
    tryCatch(
      stats::binom.test(
        x = sum(covered[int_ok]),
        n = int_n,
        p = 0.95,
        alternative = "two.sided",
        conf.level = 0.95
      ),
      error = function(e) NULL
    )
  } else NULL

  coverage_ci <- if (is.null(coverage_test)) {
    c(NA_real_, NA_real_)
  } else {
    as.numeric(coverage_test$conf.int[1:2]) * 100
  }

  summary <- data.frame(
    Model = model_result$name,
    Holdout_N = n,
    Mean_Error = mean(err),
    HAC_Bias_p = mean_test$p_value,
    MAE = mean(abs(err)),
    RMSE = sqrt(mean(err^2)),
    Error_SD = if (n >= 2L) sd(err) else NA_real_,
    Coverage95 = if (int_n) 100 * mean(covered[int_ok]) else NA_real_,
    Coverage_CI_Lo = coverage_ci[1],
    Coverage_CI_Hi = coverage_ci[2],
    Coverage_Binom_p = if (is.null(coverage_test)) NA_real_ else coverage_test$p.value,
    Below_Lower_pct = if (int_n) 100 * mean(below[int_ok]) else NA_real_,
    Above_Upper_pct = if (int_n) 100 * mean(above[int_ok]) else NA_real_,
    Mean_PI_Width = if (int_n) mean((hi - lo)[int_ok]) else NA_real_,
    ErrorMagnitude_vs_Pred_rho = if (is.null(mag_cor)) NA_real_ else unname(mag_cor$estimate),
    ErrorMagnitude_vs_Pred_p = if (is.null(mag_cor)) NA_real_ else mag_cor$p.value,
    stringsAsFactors = FALSE
  )

  list(
    frame = frame,
    summary = summary,
    mean_test = mean_test,
    magnitude_test = mag_cor,
    coverage_test = coverage_test
  )
}

model_diagnostic_row <- function(
    model_result,
    train_df = NULL,
    alpha = 0.05,
    max_lag = 24L,
    arch_lag = 6L
) {
  residual_diagnostic_bundle(
    model_result,
    train_df = train_df,
    alpha = alpha,
    max_lag = max_lag,
    arch_lag = arch_lag
  )$summary
}

diagnostic_interpretation <- function(bundle, holdout, alpha = 0.05) {
  if (is.null(bundle) || !nrow(bundle$summary)) {
    return(list(
      status = "Insufficient diagnostics",
      class = "warn",
      paragraphs = "Residual diagnostics are unavailable."
    ))
  }

  s <- bundle$summary[1, ]

  whiteness <- if (!is.finite(s$LjungBox_p)) {
    "Whiteness could not be tested reliably."
  } else if (s$LjungBox_p < alpha) {
    paste0(
      "Residual autocorrelation remains (Ljung-Box p = ",
      signif(s$LjungBox_p, 3),
      "). The model is leaving temporal structure unexplained."
    )
  } else {
    paste0(
      "No residual autocorrelation is detected through the tested lag window (Ljung-Box p = ",
      signif(s$LjungBox_p, 3),
      "). This supports, but does not prove, residual whiteness."
    )
  }

  variance <- if (
    is.finite(s$ARCH_LM_p) &&
    s$ARCH_LM_p < alpha
  ) {
    paste0(
      "ARCH-LM detects conditional variance dependence (p = ",
      signif(s$ARCH_LM_p, 3),
      "); interval width may need a time-varying variance model or robust calibration."
    )
  } else if (
    is.finite(s$SqResidual_LjungBox_p) &&
    s$SqResidual_LjungBox_p < alpha
  ) {
    paste0(
      "Squared residuals are serially dependent (p = ",
      signif(s$SqResidual_LjungBox_p, 3),
      "), although the ARCH-LM evidence is weaker or unavailable."
    )
  } else {
    "No strong volatility-clustering signal is detected by the available squared-residual/ARCH diagnostics."
  }

  bias <- if (
    is.finite(s$HAC_Mean_p) &&
    s$HAC_Mean_p < alpha
  ) {
    paste0(
      "The HAC mean-residual test indicates systematic residual bias (p = ",
      signif(s$HAC_Mean_p, 3),
      ")."
    )
  } else {
    "No statistically detectable mean residual bias is found after allowing for short-range serial dependence."
  }

  distribution <- if (
    is.finite(s$JB_p) &&
    s$JB_p < alpha
  ) {
    paste0(
      "Jarque-Bera rejects Gaussian residual shape (p = ",
      signif(s$JB_p, 3),
      "). Normality is not required for good point forecasts, but it matters when analytic Gaussian uncertainty assumptions are used; inspect the Q-Q plot."
    )
  } else {
    "No skewness/kurtosis departure from normality is detected by Jarque-Bera; this should not be interpreted as proof of normality."
  }

  stationarity <- if (
    is.finite(s$Residual_ADF_p) &&
    is.finite(s$Residual_KPSS_p)
  ) {
    if (
      s$Residual_ADF_p < alpha &&
      s$Residual_KPSS_p >= alpha
    ) {
      paste0(
        "ADF (p = ", signif(s$Residual_ADF_p, 3),
        ") and KPSS (p = ", signif(s$Residual_KPSS_p, 3),
        ") are jointly consistent with a stationary residual process."
      )
    } else if (
      s$Residual_ADF_p >= alpha &&
      s$Residual_KPSS_p < alpha
    ) {
      paste0(
        "ADF/KPSS jointly raise concern about residual non-stationarity (ADF p = ",
        signif(s$Residual_ADF_p, 3),
        ", KPSS p = ", signif(s$Residual_KPSS_p, 3), ")."
      )
    } else {
      paste0(
        "ADF/KPSS give mixed residual-stationarity evidence (ADF p = ",
        signif(s$Residual_ADF_p, 3),
        ", KPSS p = ", signif(s$Residual_KPSS_p, 3),
        "); inspect drift and ACF diagnostics jointly."
      )
    }
  } else {
    "Residual ADF/KPSS evidence is unavailable or the residual series is too short."
  }

  structure <- c()

  if (
    is.finite(s$Residual_Trend_p) &&
    s$Residual_Trend_p < alpha
  ) {
    structure <- c(
      structure,
      paste0(
        "Residual drift is detected (Spearman time-trend p = ",
        signif(s$Residual_Trend_p, 3),
        ")."
      )
    )
  }

  if (
    is.finite(s$Residual_Month_p) &&
    s$Residual_Month_p < alpha
  ) {
    structure <- c(
      structure,
      paste0(
        "A calendar-month residual effect remains (p = ",
        signif(s$Residual_Month_p, 3),
        "), indicating incomplete seasonal adjustment."
      )
    )
  }

  if (
    is.finite(s$Runs_p) &&
    s$Runs_p < alpha
  ) {
    structure <- c(
      structure,
      paste0(
        "Residual signs occur in non-random runs (p = ",
        signif(s$Runs_p, 3),
        "), suggesting persistent episodes of over- or underprediction."
      )
    )
  }

  if (!length(structure)) {
    structure <- "No residual drift, month effect or sign-run abnormality is detected by the available tests."
  } else {
    structure <- paste(structure, collapse = " ")
  }

  calibration <- if (
    !is.null(holdout) &&
    nrow(holdout$summary)
  ) {
    h <- holdout$summary[1, ]

    paste0(
      "On the untouched holdout, mean error = ",
      fmt(h$Mean_Error, 2),
      ", RMSE = ",
      fmt(h$RMSE, 2),
      ", and empirical 95% interval coverage = ",
      fmt(h$Coverage95, 1),
      "% (exact binomial 95% CI ",
      fmt(h$Coverage_CI_Lo, 1), "% to ",
      fmt(h$Coverage_CI_Hi, 1), "%; calibration-test p = ",
      signif(h$Coverage_Binom_p, 3), "). ",
      if (is.finite(h$Coverage95) && h$Coverage95 < 85) {
        "The observed interval is materially under-covering."
      } else if (is.finite(h$Coverage95) && h$Coverage95 > 99) {
        "The observed interval appears very conservative."
      } else {
        "Coverage should be interpreted cautiously because a single holdout contains limited observations and the exact interval can be wide."
      }
    )
  } else {
    "Holdout calibration diagnostics are unavailable."
  }

  primary_fail <- c(
    is.finite(s$LjungBox_p) && s$LjungBox_p < alpha,
    is.finite(s$ARCH_LM_p) && s$ARCH_LM_p < alpha,
    is.finite(s$HAC_Mean_p) && s$HAC_Mean_p < alpha
  )

  status <- if (any(primary_fail)) {
    "Residual adequacy concerns detected"
  } else {
    "No primary residual failure detected"
  }

  list(
    status = status,
    class = if (any(primary_fail)) "warn" else "good",
    paragraphs = c(
      whiteness,
      variance,
      bias,
      distribution,
      stationarity,
      structure,
      calibration
    )
  )
}


# ------------------------------------------------------------------------------
# Forecast decision-support helpers
# ------------------------------------------------------------------------------

forecast_interval_method_label <- function(
    model_result,
    bootstrap_requested = FALSE
) {
  if (identical(model_result$name, "Ensemble")) {
    return("Validation-calibrated conformal-style 95% interval")
  }

  if (identical(model_result$family, "Deep learning")) {
    return("Validation-calibrated conformal-style 95% interval")
  }

  if (identical(model_result$family, "Prophet")) {
    return("Prophet simulated 95% uncertainty interval")
  }

  if (isTRUE(bootstrap_requested)) {
    return(
      paste(
        "95% forecast interval;",
        "bootstrap requested where supported, otherwise model-based fallback"
      )
    )
  }

  "Model-based 95% forecast interval"
}

historical_month_context <- function(
    df,
    target,
    future_dates,
    forecast_values
) {
  hist_month <- as.integer(format(df$date, "%m"))
  fut_month <- as.integer(format(future_dates, "%m"))
  y <- as.numeric(df[[target]])

  out <- lapply(seq_along(future_dates), function(i) {
    m <- fut_month[i]
    z <- y[hist_month == m]
    z <- z[is.finite(z)]

    if (!length(z)) {
      return(data.frame(
        Historical_N = 0L,
        Historical_Mean = NA_real_,
        Historical_Median = NA_real_,
        Historical_P10 = NA_real_,
        Historical_P90 = NA_real_,
        Historical_P95 = NA_real_,
        Forecast_Historical_Percentile = NA_real_
      ))
    }

    f <- forecast_values[i]

    data.frame(
      Historical_N = length(z),
      Historical_Mean = mean(z),
      Historical_Median = median(z),
      Historical_P10 = unname(quantile(z, 0.10)),
      Historical_P90 = unname(quantile(z, 0.90)),
      Historical_P95 = unname(quantile(z, 0.95)),
      Forecast_Historical_Percentile = if (is.finite(f)) {
        100 * mean(z <= f)
      } else NA_real_
    )
  })

  bind_rows(out)
}

selected_forecast_frame <- function(
    model_result,
    full_df,
    target,
    horizon = NULL
) {
  n <- length(model_result$pred_future)

  if (!is.null(horizon)) {
    n <- min(n, max(1L, as.integer(horizon)))
  }

  if (n < 1L) return(data.frame())

  dates <- future_months(max(full_df$date), n)
  pred <- as.numeric(model_result$pred_future[seq_len(n)])

  lo <- hi <- rep(NA_real_, n)

  if (!is.null(model_result$ci_future)) {
    k <- min(
      n,
      length(model_result$ci_future$lower),
      length(model_result$ci_future$upper)
    )

    if (k > 0L) {
      lo[seq_len(k)] <- as.numeric(
        model_result$ci_future$lower[seq_len(k)]
      )
      hi[seq_len(k)] <- as.numeric(
        model_result$ci_future$upper[seq_len(k)]
      )
    }
  }

  ctx <- historical_month_context(
    full_df,
    target,
    dates,
    pred
  )

  out <- data.frame(
    Horizon = seq_len(n),
    Date = dates,
    Year = as.integer(format(dates, "%Y")),
    Month = factor(
      month.abb[as.integer(format(dates, "%m"))],
      levels = month.abb
    ),
    Forecast = pred,
    Lo95 = lo,
    Hi95 = hi,
    PI_Width = hi - lo,
    stringsAsFactors = FALSE
  )

  out <- bind_cols(out, ctx)

  out$Climatology_Anomaly <-
    out$Forecast - out$Historical_Mean

  out$Climatology_Anomaly_pct <- ifelse(
    is.finite(out$Historical_Mean) &
      abs(out$Historical_Mean) > 1e-12,
    100 * out$Climatology_Anomaly /
      abs(out$Historical_Mean),
    NA_real_
  )

  out$Relative_PI_Width_pct <- ifelse(
    is.finite(out$PI_Width),
    100 * out$PI_Width /
      pmax(abs(out$Forecast), 1),
    NA_real_
  )

  out$Cumulative_Point_Forecast <- cumsum(
    replace(out$Forecast, !is.finite(out$Forecast), 0)
  )

  out
}

forecast_period_summary <- function(forecast_frame) {
  if (!nrow(forecast_frame)) return(data.frame())

  forecast_frame |>
    group_by(Year) |>
    summarise(
      Start = min(Date),
      End = max(Date),
      Months = n(),
      Coverage = ifelse(Months == 12L, "Full forecast year", "Partial forecast year"),
      Point_Total = sum(Forecast, na.rm = TRUE),
      Mean_Monthly = mean(Forecast, na.rm = TRUE),
      Minimum_Monthly = min(Forecast, na.rm = TRUE),
      Maximum_Monthly = max(Forecast, na.rm = TRUE),
      Mean_PI_Width = finite_mean(PI_Width),
      Mean_Climatology_Anomaly = finite_mean(Climatology_Anomaly),
      .groups = "drop"
    )
}

forecast_consensus_frame <- function(
    models,
    full_df,
    horizon = NULL
) {
  if (!length(models)) return(data.frame())

  lengths <- vapply(
    models,
    function(x) length(x$pred_future),
    integer(1)
  )

  n <- min(lengths)

  if (!is.null(horizon)) {
    n <- min(n, max(1L, as.integer(horizon)))
  }

  if (n < 1L) return(data.frame())

  dates <- future_months(max(full_df$date), n)

  long <- bind_rows(lapply(
    models,
    function(x) {
      data.frame(
        Horizon = seq_len(n),
        Date = dates,
        Model = x$name,
        Family = x$family,
        Forecast = as.numeric(
          x$pred_future[seq_len(n)]
        ),
        stringsAsFactors = FALSE
      )
    }
  ))

  summary <- long |>
    group_by(Horizon, Date) |>
    summarise(
      Models = n(),
      Mean = mean(Forecast, na.rm = TRUE),
      Median = median(Forecast, na.rm = TRUE),
      SD = sd(Forecast, na.rm = TRUE),
      P25 = unname(quantile(Forecast, 0.25, na.rm = TRUE)),
      P75 = unname(quantile(Forecast, 0.75, na.rm = TRUE)),
      Minimum = min(Forecast, na.rm = TRUE),
      Model_Minimum = Model[which.min(Forecast)][1],
      Maximum = max(Forecast, na.rm = TRUE),
      Model_Maximum = Model[which.max(Forecast)][1],
      Range = Maximum - Minimum,
      .groups = "drop"
    )

  summary$IQR <- summary$P75 - summary$P25

  summary$Range_vs_Median_pct <- ifelse(
    is.finite(summary$Median),
    100 * summary$Range /
      pmax(abs(summary$Median), 1),
    NA_real_
  )

  summary$Disagreement <- ifelse(
    !is.finite(summary$Range_vs_Median_pct),
    "Unavailable",
    ifelse(
      summary$Range_vs_Median_pct <= 20,
      "Low",
      ifelse(
        summary$Range_vs_Median_pct <= 50,
        "Moderate",
        "High"
      )
    )
  )

  list(
    long = long,
    summary = summary
  )
}

forecast_threshold_frame <- function(
    forecast_frame,
    historical_y,
    probability = 0.95
) {
  if (!nrow(forecast_frame)) return(data.frame())

  historical_y <- historical_y[is.finite(historical_y)]
  threshold <- unname(
    quantile(
      historical_y,
      probability,
      na.rm = TRUE
    )
  )

  d <- forecast_frame
  d$Threshold_Probability <- probability
  d$Historical_Threshold <- threshold
  d$Point_Above_Threshold <-
    is.finite(d$Forecast) &
    d$Forecast > threshold

  d$PI_Reaches_Threshold <-
    is.finite(d$Hi95) &
    d$Hi95 > threshold

  d$PI_Entirely_Above_Threshold <-
    is.finite(d$Lo95) &
    d$Lo95 > threshold

  d$Threshold_Status <- ifelse(
    d$PI_Entirely_Above_Threshold,
    "Entire 95% PI above threshold",
    ifelse(
      d$Point_Above_Threshold,
      "Point forecast above threshold",
      ifelse(
        d$PI_Reaches_Threshold,
        "95% PI reaches threshold",
        "Below threshold"
      )
    )
  )

  d
}

forecast_model_xreg_exposure <- function(
    model_result,
    all_models_list
) {
  if (identical(model_result$name, "Ensemble")) {
    w <- model_result$weights %||% numeric()

    if (!length(w)) {
      return(list(
        uses = FALSE,
        weight = 0,
        models = character()
      ))
    }

    members <- all_models_list[names(w)]

    uses <- vapply(
      members,
      function(x) isTRUE(x$use_xreg),
      logical(1)
    )

    return(list(
      uses = any(uses),
      weight = sum(w[uses]),
      models = names(w)[uses]
    ))
  }

  list(
    uses = isTRUE(model_result$use_xreg),
    weight = if (isTRUE(model_result$use_xreg)) 1 else 0,
    models = if (isTRUE(model_result$use_xreg)) model_result$name else character()
  )
}

forecast_model_stored_xreg <- function(
    model_result,
    all_models_list,
    horizon = NULL
) {
  if (!identical(model_result$name, "Ensemble")) {
    x <- model_result$future_xreg_path %||% NULL

    if (is.null(x)) return(NULL)

    x <- as.data.frame(x)

    if (!is.null(horizon)) {
      x <- head(
        x,
        min(nrow(x), as.integer(horizon))
      )
    }

    return(x)
  }

  w <- model_result$weights %||% numeric()
  if (!length(w)) return(NULL)

  member_names <- names(w)[
    vapply(
      all_models_list[names(w)],
      function(x) isTRUE(x$use_xreg),
      logical(1)
    )
  ]

  if (!length(member_names)) return(NULL)

  # Global Data-section regressor selection means exogenous members use the
  # same future path. Use the highest-weight exogenous member as the audit copy.
  exog_weights <- w[member_names]
  chosen <- member_names[which.max(exog_weights)]

  x <- all_models_list[[chosen]]$future_xreg_path %||% NULL
  if (is.null(x)) return(NULL)

  x <- as.data.frame(x)

  if (!is.null(horizon)) {
    x <- head(
      x,
      min(nrow(x), as.integer(horizon))
    )
  }

  attr(x, "ensemble_source_model") <- chosen
  x
}

forecast_model_stored_xreg_source <- function(
    model_result,
    all_models_list
) {
  if (!identical(model_result$name, "Ensemble")) {
    if (!isTRUE(model_result$use_xreg)) return("Not applicable")

    if (isTRUE(model_result$future_scenario_used)) {
      return("Uploaded future-regressor scenario used at fit time")
    }

    return(
      paste0(
        "Fit-time fallback: ",
        fallback_strategy_label(
          model_result$xreg_fallback %||% "climatology"
        )
      )
    )
  }

  w <- model_result$weights %||% numeric()
  if (!length(w)) return("Not applicable")

  member_names <- names(w)[
    vapply(
      all_models_list[names(w)],
      function(x) isTRUE(x$use_xreg),
      logical(1)
    )
  ]

  if (!length(member_names)) return("Not applicable")

  chosen <- member_names[
    which.max(w[member_names])
  ]

  member <- all_models_list[[chosen]]

  paste0(
    "Ensemble audit path from ",
    chosen,
    ": ",
    if (isTRUE(member$future_scenario_used)) {
      "uploaded fit-time scenario"
    } else {
      paste0(
        "fit-time fallback ",
        fallback_strategy_label(
          member$xreg_fallback %||% "climatology"
        )
      )
    }
  )
}



# ------------------------------------------------------------------------------
# MathJax model-equation helpers
# ------------------------------------------------------------------------------

arima_order_safe <- function(model_result) {
  mdl <- model_result$future_model %||%
    model_result$model %||%
    NULL

  if (is.null(mdl)) return(NULL)

  ord <- tryCatch(
    forecast::arimaorder(mdl),
    error = function(e) NULL
  )

  if (is.null(ord)) return(NULL)

  get_one <- function(nm, fallback = NA_integer_) {
    if (nm %in% names(ord)) {
      as.integer(ord[[nm]])
    } else {
      fallback
    }
  }

  freq <- if ("Frequency" %in% names(ord)) {
    as.integer(ord[["Frequency"]])
  } else if ("m" %in% names(ord)) {
    as.integer(ord[["m"]])
  } else {
    12L
  }

  list(
    p = get_one("p", 0L),
    d = get_one("d", 0L),
    q = get_one("q", 0L),
    P = get_one("P", 0L),
    D = get_one("D", 0L),
    Q = get_one("Q", 0L),
    m = if (is.finite(freq) && freq > 0L) freq else 12L
  )
}


latex_number <- function(x, digits = 5L) {
  x <- as.numeric(x)[1]

  if (!is.finite(x)) return("\\mathrm{NA}")
  if (abs(x) < 5e-13) return("0")

  ax <- abs(x)

  if (ax >= 1e5 || ax < 1e-4) {
    z <- format(
      x,
      scientific = TRUE,
      digits = digits,
      trim = TRUE
    )

    parts <- strsplit(
      z,
      "e",
      fixed = TRUE
    )[[1]]

    exponent <- as.integer(parts[2])

    return(
      paste0(
        parts[1],
        "\\times 10^{",
        exponent,
        "}"
      )
    )
  }

  format(
    signif(x, digits),
    scientific = FALSE,
    trim = TRUE
  )
}

latex_signed_term <- function(
    coefficient,
    term,
    digits = 5L,
    first = FALSE
) {
  coefficient <- as.numeric(coefficient)[1]

  if (!is.finite(coefficient) || abs(coefficient) < 5e-13) {
    return("")
  }

  mag <- latex_number(
    abs(coefficient),
    digits = digits
  )

  body <- if (nzchar(term)) {
    paste0(mag, "\\,", term)
  } else {
    mag
  }

  if (first) {
    if (coefficient < 0) {
      paste0("-", body)
    } else {
      body
    }
  } else {
    if (coefficient < 0) {
      paste0("-", body)
    } else {
      paste0("+", body)
    }
  }
}

latex_safe_name <- function(x) {
  x <- as.character(x)
  x <- gsub("[^A-Za-z0-9]+", "-", x)
  x <- gsub("-+", "-", x)
  x <- gsub("^-|-$", "", x)

  if (!nzchar(x)) x <- "x"

  paste0(
    "\\operatorname{",
    x,
    "}"
  )
}

compact_numeric_text <- function(
    x,
    digits = 5L,
    max_n = 8L
) {
  x <- as.numeric(x)
  x <- x[is.finite(x)]

  if (!length(x)) return("NA")

  shown <- head(x, max_n)

  out <- paste(
    vapply(
      shown,
      function(z) latex_number(z, digits),
      character(1)
    ),
    collapse = ",\\;"
  )

  if (length(x) > max_n) {
    paste0(
      out,
      ",\\;\\ldots"
    )
  } else {
    out
  }
}

numeric_parameter_table_html <- function(x) {
  if (
    is.null(x) ||
    !is.data.frame(x) ||
    !nrow(x)
  ) {
    return(NULL)
  }

  display <- x

  for (nm in names(display)) {
    if (is.numeric(display[[nm]])) {
      display[[nm]] <- vapply(
        display[[nm]],
        function(z) {
          if (!is.finite(z)) {
            "NA"
          } else {
            format(
              signif(z, 6),
              scientific = abs(z) >= 1e6 ||
                (abs(z) > 0 && abs(z) < 1e-5),
              trim = TRUE
            )
          }
        },
        character(1)
      )
    }
  }

  tags$div(
    class = "model-parameter-table-wrap",
    tags$table(
      class = "table table-condensed table-striped model-parameter-table",
      tags$thead(
        tags$tr(
          lapply(
            names(display),
            tags$th
          )
        )
      ),
      tags$tbody(
        lapply(
          seq_len(nrow(display)),
          function(i) {
            tags$tr(
              lapply(
                display[i, , drop = TRUE],
                function(value) {
                  tags$td(
                    as.character(value)
                  )
                }
              )
            )
          }
        )
      )
    )
  )
}

arima_numeric_spec <- function(
    model_result,
    external_names = character()
) {
  mdl <- model_result$future_model %||%
    model_result$model %||%
    NULL

  if (is.null(mdl)) {
    return(
      list(
        title = "Fitted numerical ARIMA equation",
        equations = character(),
        table = data.frame(),
        notes = "The fitted ARIMA object is unavailable."
      )
    )
  }

  cf <- tryCatch(
    stats::coef(mdl),
    error = function(e) numeric()
  )

  if (!length(cf)) {
    return(
      list(
        title = "Fitted numerical ARIMA equation",
        equations = character(),
        table = data.frame(),
        notes = "No fitted coefficient vector could be extracted."
      )
    )
  }

  if (is.null(names(cf))) {
    names(cf) <- paste0(
      "coef",
      seq_along(cf)
    )
  }

  ord <- arima_order_safe(model_result)

  get_coef_group <- function(pattern) {
    idx <- grep(
      pattern,
      names(cf),
      perl = TRUE
    )

    list(
      names = names(cf)[idx],
      values = as.numeric(cf[idx])
    )
  }

  ar <- get_coef_group("^ar[0-9]+$")
  ma <- get_coef_group("^ma[0-9]+$")
  sar <- get_coef_group("^sar[0-9]+$")
  sma <- get_coef_group("^sma[0-9]+$")

  polynomial <- function(
      group,
      seasonal = FALSE,
      ar_side = TRUE
  ) {
    if (!length(group$values)) {
      return("1")
    }

    terms <- "1"

    for (i in seq_along(group$values)) {
      idx <- as.integer(
        gsub(
          "[^0-9]",
          "",
          group$names[i]
        )
      )

      power <- if (seasonal) {
        12L * idx
      } else {
        idx
      }

      sign_multiplier <- if (ar_side) -1 else 1

      term <- paste0(
        "B^{",
        power,
        "}"
      )

      terms <- paste0(
        terms,
        latex_signed_term(
          sign_multiplier *
            group$values[i],
          term,
          first = FALSE
        )
      )
    }

    paste0(
      "\\left(",
      terms,
      "\\right)"
    )
  }

  ar_poly <- polynomial(
    ar,
    seasonal = FALSE,
    ar_side = TRUE
  )

  sar_poly <- polynomial(
    sar,
    seasonal = TRUE,
    ar_side = TRUE
  )

  ma_poly <- polynomial(
    ma,
    seasonal = FALSE,
    ar_side = FALSE
  )

  sma_poly <- polynomial(
    sma,
    seasonal = TRUE,
    ar_side = FALSE
  )

  d <- if (is.null(ord)) 0L else ord$d
  D <- if (is.null(ord)) 0L else ord$D
  m <- if (is.null(ord)) 12L else ord$m

  diff_part <- paste0(
    if (d > 0L) {
      paste0(
        "(1-B)^{",
        d,
        "}"
      )
    } else "",
    if (D > 0L) {
      paste0(
        "(1-B^{",
        m,
        "})^{",
        D,
        "}"
      )
    } else ""
  )

  if (!nzchar(diff_part)) {
    diff_part <- "1"
  }

  reserved <- grepl(
    "^(ar|ma|sar|sma)[0-9]+$|^(intercept|drift)$",
    names(cf),
    perl = TRUE
  )

  x_idx <- which(!reserved)

  rhs_terms <- character()

  intercept_idx <- which(
    names(cf) == "intercept"
  )
  if (length(intercept_idx)) {
    rhs_terms <- c(
      rhs_terms,
      latex_signed_term(
        cf[intercept_idx[1]],
        "",
        first = length(rhs_terms) == 0L
      )
    )
  }

  drift_idx <- which(
    names(cf) == "drift"
  )
  if (length(drift_idx)) {
    rhs_terms <- c(
      rhs_terms,
      latex_signed_term(
        cf[drift_idx[1]],
        "t",
        first = length(rhs_terms) == 0L
      )
    )
  }

  if (length(x_idx)) {
    for (j in x_idx) {
      rhs_terms <- c(
        rhs_terms,
        latex_signed_term(
          cf[j],
          paste0(
            latex_safe_name(
              names(cf)[j]
            ),
            "_t"
          ),
          first = length(rhs_terms) == 0L
        )
      )
    }
  }

  deterministic <- paste0(
    rhs_terms,
    collapse = ""
  )

  if (!nzchar(deterministic)) {
    deterministic <- "0"
  }

  numeric_eq <- paste0(
    sar_poly,
    ar_poly,
    diff_part,
    "y_t=",
    deterministic,
    "+",
    sma_poly,
    ma_poly,
    "\\varepsilon_t"
  )

  role <- ifelse(
    grepl("^ar[0-9]+$", names(cf)),
    "AR",
    ifelse(
      grepl("^ma[0-9]+$", names(cf)),
      "MA",
      ifelse(
        grepl("^sar[0-9]+$", names(cf)),
        "Seasonal AR",
        ifelse(
          grepl("^sma[0-9]+$", names(cf)),
          "Seasonal MA",
          ifelse(
            names(cf) == "intercept",
            "Intercept",
            ifelse(
              names(cf) == "drift",
              "Drift",
              "External regressor"
            )
          )
        )
      )
    )
  )

  tbl <- data.frame(
    Parameter = names(cf),
    Estimate = as.numeric(cf),
    Role = role,
    stringsAsFactors = FALSE
  )

  list(
    title = "Fitted numerical equation",
    equations = c(numeric_eq),
    table = tbl,
    notes = paste(
      "Numerical coefficients come from the full-data refit used for future forecasting.",
      "AR terms use the forecast/Arima convention",
      "\\(1-\\phi_i B^i\\); MA terms use \\(1+\\theta_i B^i\\)."
    )
  )
}

ets_numeric_spec <- function(model_result) {
  mdl <- model_result$future_model %||%
    model_result$model %||%
    NULL

  if (is.null(mdl)) {
    return(
      list(
        title = "Fitted ETS parameters",
        equations = character(),
        table = data.frame(),
        notes = "The fitted ETS object is unavailable."
      )
    )
  }

  par <- tryCatch(
    mdl$par,
    error = function(e) NULL
  )

  if (is.null(par)) par <- numeric()
  par <- as.numeric(par)
  par_names <- tryCatch(
    names(mdl$par),
    error = function(e) NULL
  )

  if (
    length(par) &&
    (is.null(par_names) ||
      length(par_names) != length(par))
  ) {
    par_names <- paste0(
      "par",
      seq_along(par)
    )
  }

  init <- tryCatch(
    as.numeric(mdl$initstate),
    error = function(e) numeric()
  )

  init_names <- tryCatch(
    names(mdl$initstate),
    error = function(e) NULL
  )

  if (
    length(init) &&
    (is.null(init_names) ||
      length(init_names) != length(init))
  ) {
    init_names <- paste0(
      "state0_",
      seq_along(init)
    )
  }

  theta_eq <- if (length(par)) {
    paste0(
      "\\widehat{\\boldsymbol{\\theta}}_{\\mathrm{ETS}}=",
      "\\left(",
      paste(
        paste0(
          latex_safe_name(par_names),
          "=",
          vapply(
            par,
            latex_number,
            character(1)
          )
        ),
        collapse = ",\\;"
      ),
      "\\right)"
    )
  } else {
    "\\widehat{\\boldsymbol{\\theta}}_{\\mathrm{ETS}}=\\mathrm{unavailable}"
  }

  state_eq <- if (length(init)) {
    paste0(
      "\\widehat{\\mathbf{x}}_0=",
      "\\left[",
      compact_numeric_text(
        init,
        max_n = 12L
      ),
      "\\right]^{\\top}"
    )
  } else {
    ""
  }

  rows <- list()

  if (length(par)) {
    rows[[length(rows) + 1L]] <- data.frame(
      Parameter = par_names,
      Estimate = par,
      Role = "Smoothing / damping parameter",
      stringsAsFactors = FALSE
    )
  }

  if (length(init)) {
    rows[[length(rows) + 1L]] <- data.frame(
      Parameter = init_names,
      Estimate = init,
      Role = "Initial state",
      stringsAsFactors = FALSE
    )
  }

  tbl <- if (length(rows)) {
    bind_rows(rows)
  } else {
    data.frame()
  }

  method <- tryCatch(
    as.character(mdl$method),
    error = function(e) ""
  )

  list(
    title = "Fitted numerical ETS parameters",
    equations = c(
      theta_eq,
      state_eq[nzchar(state_eq)]
    ),
    table = tbl,
    notes = paste0(
      "Fitted ETS form: ",
      if (
        length(method) &&
        nzchar(method[1])
      ) {
        method[1]
      } else {
        "automatic ETS"
      },
      ". The exact state recursion is determined by the selected error/trend/seasonal form."
    )
  )
}

theta_numeric_spec <- function(model_result) {
  mdl <- model_result$future_model %||%
    model_result$model %||%
    NULL

  rows <- list(
    data.frame(
      Parameter = "theta",
      Estimate = 2,
      Role = "Classical Theta curvature parameter",
      stringsAsFactors = FALSE
    )
  )

  if (!is.null(mdl)) {
    candidates <- c(
      "alpha",
      "drift",
      "level",
      "mean"
    )

    for (nm in candidates) {
      z <- tryCatch(
        mdl[[nm]],
        error = function(e) NULL
      )

      if (
        is.numeric(z) &&
        length(z) == 1L &&
        is.finite(z)
      ) {
        rows[[length(rows) + 1L]] <- data.frame(
          Parameter = nm,
          Estimate = as.numeric(z),
          Role = "Stored theta-model parameter",
          stringsAsFactors = FALSE
        )
      }
    }

    par <- tryCatch(
      mdl$par,
      error = function(e) NULL
    )

    if (
      is.numeric(par) &&
      length(par)
    ) {
      pnames <- names(par)

      if (is.null(pnames)) {
        pnames <- paste0(
          "par",
          seq_along(par)
        )
      }

      rows[[length(rows) + 1L]] <- data.frame(
        Parameter = pnames,
        Estimate = as.numeric(par),
        Role = "Stored theta-model parameter",
        stringsAsFactors = FALSE
      )
    }
  }

  tbl <- bind_rows(rows) |>
    distinct(
      Parameter,
      .keep_all = TRUE
    )

  eq <- paste0(
    "\\widehat{\\theta}=2",
    if (nrow(tbl) > 1L) {
      paste0(
        ",\\qquad ",
        paste(
          paste0(
            latex_safe_name(
              tbl$Parameter[-1]
            ),
            "=",
            vapply(
              tbl$Estimate[-1],
              latex_number,
              character(1)
            )
          ),
          collapse = ",\\;"
        )
      )
    } else {
      ""
    }
  )

  list(
    title = "Fitted / derived Theta parameters",
    equations = c(eq),
    table = tbl,
    notes = paste(
      "The classical Theta method fixes the curvature parameter at 2.",
      "Additional values are shown when forecast::thetaf stores them in the fitted object."
    )
  )
}

prophet_parameter_mean <- function(x) {
  if (is.null(x)) return(numeric())

  d <- dim(x)

  if (is.null(d)) {
    return(as.numeric(x))
  }

  if (length(d) == 1L) {
    return(as.numeric(x))
  }

  if (length(d) == 2L) {
    if (d[1] == 1L) {
      return(as.numeric(x[1, ]))
    }

    return(
      as.numeric(
        colMeans(x)
      )
    )
  }

  # Prophet parameter arrays use the first dimension for posterior/optimizer
  # draws. Average over all dimensions except the final parameter dimension.
  margin <- length(d)

  as.numeric(
    apply(
      x,
      margin,
      mean
    )
  )
}

prophet_numeric_spec <- function(
    model_result,
    external_names = character()
) {
  mdl <- model_result$future_model %||%
    model_result$model %||%
    NULL

  if (is.null(mdl)) {
    return(
      list(
        title = "Fitted Prophet parameters",
        equations = character(),
        table = data.frame(),
        notes = "The fitted full-data Prophet object is unavailable."
      )
    )
  }

  params <- tryCatch(
    mdl$params,
    error = function(e) NULL
  )

  if (is.null(params)) {
    return(
      list(
        title = "Fitted Prophet parameters",
        equations = character(),
        table = data.frame(),
        notes = "Prophet's internal fitted parameter list could not be extracted."
      )
    )
  }

  k <- prophet_parameter_mean(
    params$k
  )
  m0 <- prophet_parameter_mean(
    params$m
  )
  sigma <- prophet_parameter_mean(
    params$sigma_obs
  )
  delta <- prophet_parameter_mean(
    params$delta
  )
  beta <- prophet_parameter_mean(
    params$beta
  )

  scalar_rows <- data.frame(
    Parameter = c(
      "k",
      "m",
      "sigma_obs"
    ),
    Estimate = c(
      if (length(k)) k[1] else NA_real_,
      if (length(m0)) m0[1] else NA_real_,
      if (length(sigma)) sigma[1] else NA_real_
    ),
    Role = c(
      "Internal trend rate",
      "Internal trend offset",
      "Internal observation scale"
    ),
    stringsAsFactors = FALSE
  )

  rows <- list(scalar_rows)

  if (length(delta)) {
    rows[[length(rows) + 1L]] <- data.frame(
      Parameter = paste0(
        "delta[",
        seq_along(delta),
        "]"
      ),
      Estimate = delta,
      Role = "Changepoint rate adjustment",
      stringsAsFactors = FALSE
    )
  }

  if (length(beta)) {
    rows[[length(rows) + 1L]] <- data.frame(
      Parameter = paste0(
        "beta_internal[",
        seq_along(beta),
        "]"
      ),
      Estimate = beta,
      Role = "Seasonality/regressor coefficient on Prophet internal scale",
      stringsAsFactors = FALSE
    )
  }

  # Derive original-scale coefficients for explicitly selected external
  # regressors when Prophet's component-column mapping is available.
  reg_rows <- list()

  component_cols <- tryCatch(
    mdl$train.component.cols,
    error = function(e) NULL
  )

  y_scale <- tryCatch(
    as.numeric(mdl$y.scale),
    error = function(e) NA_real_
  )

  extra_reg <- tryCatch(
    mdl$extra_regressors,
    error = function(e) NULL
  )

  if (
    length(external_names) &&
    is.data.frame(component_cols) &&
    length(beta)
  ) {
    for (reg in external_names) {
      if (!(reg %in% names(component_cols))) {
        next
      }

      idx <- which(
        component_cols[[reg]] == 1
      )

      if (!length(idx)) next

      j <- idx[1]

      if (j > length(beta)) next

      sd_reg <- 1
      mu_reg <- 0

      if (
        !is.null(extra_reg) &&
        !is.null(extra_reg[[reg]])
      ) {
        sd_try <- suppressWarnings(
          as.numeric(
            extra_reg[[reg]]$std %||% 1
          )
        )

        mu_try <- suppressWarnings(
          as.numeric(
            extra_reg[[reg]]$mu %||% 0
          )
        )

        if (
          length(sd_try) &&
          is.finite(sd_try[1]) &&
          abs(sd_try[1]) > 1e-12
        ) {
          sd_reg <- sd_try[1]
        }

        if (
          length(mu_try) &&
          is.finite(mu_try[1])
        ) {
          mu_reg <- mu_try[1]
        }
      }

      original_beta <- if (
        is.finite(y_scale)
      ) {
        beta[j] *
          y_scale /
          sd_reg
      } else {
        NA_real_
      }

      reg_rows[[length(reg_rows) + 1L]] <- data.frame(
        Parameter = paste0(
          "beta_original[",
          reg,
          "]"
        ),
        Estimate = original_beta,
        Role = paste0(
          "Derived additive effect per original-unit ",
          reg,
          " (internal centering mu=",
          signif(mu_reg, 5),
          ", sd=",
          signif(sd_reg, 5),
          ")"
        ),
        stringsAsFactors = FALSE
      )
    }
  }

  if (length(reg_rows)) {
    rows <- c(
      rows,
      reg_rows
    )
  }

  tbl <- bind_rows(rows)

  eqs <- c(
    paste0(
      "\\widehat{k}=",
      if (length(k)) {
        latex_number(k[1])
      } else {
        "\\mathrm{NA}"
      },
      ",\\qquad ",
      "\\widehat{m}=",
      if (length(m0)) {
        latex_number(m0[1])
      } else {
        "\\mathrm{NA}"
      },
      ",\\qquad ",
      "\\widehat{\\sigma}_{\\mathrm{obs}}=",
      if (length(sigma)) {
        latex_number(sigma[1])
      } else {
        "\\mathrm{NA}"
      }
    )
  )

  if (length(delta)) {
    eqs <- c(
      eqs,
      paste0(
        "\\widehat{\\boldsymbol{\\delta}}=",
        "\\left[",
        compact_numeric_text(
          delta,
          max_n = 10L
        ),
        "\\right]^{\\top}"
      )
    )
  }

  if (length(beta)) {
    eqs <- c(
      eqs,
      paste0(
        "\\widehat{\\boldsymbol{\\beta}}_{\\mathrm{internal}}=",
        "\\left[",
        compact_numeric_text(
          beta,
          max_n = 10L
        ),
        "\\right]^{\\top}"
      )
    )
  }

  if (length(reg_rows)) {
    reg_tbl <- bind_rows(reg_rows)

    eqs <- c(
      eqs,
      paste0(
        "\\widehat{y}(t)=g(t)+s_{\\mathrm{year}}(t)",
        paste0(
          vapply(
            seq_len(nrow(reg_tbl)),
            function(i) {
              reg_name <- sub(
                "^beta_original\\[|\\]$",
                "",
                reg_tbl$Parameter[i]
              )

              latex_signed_term(
                reg_tbl$Estimate[i],
                paste0(
                  latex_safe_name(reg_name),
                  "_t"
                ),
                first = FALSE
              )
            },
            character(1)
          ),
          collapse = ""
        )
      )
    )
  }

  list(
    title = "Fitted numerical Prophet parameters",
    equations = eqs,
    table = tbl,
    notes = paste(
      "Values come from the full-data Prophet fit.",
      "k, m, delta and beta are Prophet-internal scaled parameters.",
      "When the regressor mapping is available, beta_original is additionally derived",
      "back onto the original additive response/regressor scale.",
      "With the app's default mcmc.samples = 0, these are optimized parameter values",
      "(or means across stored parameter rows when more than one row is present)."
    )
  )
}

torch_tensor_summary <- function(
    tensor,
    name
) {
  arr <- tryCatch(
    torch::as_array(tensor),
    error = function(e) NULL
  )

  if (is.null(arr)) {
    return(
      data.frame(
        Parameter = name,
        Dimensions = "unavailable",
        N = NA_integer_,
        Mean = NA_real_,
        SD = NA_real_,
        Minimum = NA_real_,
        Maximum = NA_real_,
        L2_norm = NA_real_,
        First_values = "unavailable",
        stringsAsFactors = FALSE
      )
    )
  }

  vals <- as.numeric(arr)
  vals <- vals[is.finite(vals)]

  dims <- dim(arr)

  data.frame(
    Parameter = name,
    Dimensions = if (length(dims)) {
      paste(
        dims,
        collapse = " × "
      )
    } else {
      as.character(length(vals))
    },
    N = length(vals),
    Mean = if (length(vals)) mean(vals) else NA_real_,
    SD = if (length(vals) >= 2L) sd(vals) else NA_real_,
    Minimum = if (length(vals)) min(vals) else NA_real_,
    Maximum = if (length(vals)) max(vals) else NA_real_,
    L2_norm = if (length(vals)) {
      sqrt(sum(vals^2))
    } else {
      NA_real_
    },
    First_values = if (length(vals)) {
      paste(
        format(
          signif(
            head(vals, 6L),
            5
          ),
          trim = TRUE
        ),
        collapse = ", "
      )
    } else {
      "NA"
    },
    stringsAsFactors = FALSE
  )
}

torch_named_numeric <- function(
    model,
    pattern
) {
  if (is.null(model)) return(numeric())

  sdct <- tryCatch(
    model$state_dict(),
    error = function(e) NULL
  )

  if (
    is.null(sdct) ||
    !length(sdct)
  ) {
    return(numeric())
  }

  nms <- names(sdct)
  idx <- grep(
    pattern,
    nms,
    perl = TRUE
  )

  if (!length(idx)) {
    return(numeric())
  }

  tensor <- sdct[[idx[1]]]

  arr <- tryCatch(
    torch::as_array(tensor),
    error = function(e) NULL
  )

  if (is.null(arr)) {
    return(numeric())
  }

  as.numeric(arr)
}

deep_numeric_spec <- function(
    model_result,
    external_names = character()
) {
  mdl <- model_result$future_model %||%
    model_result$model %||%
    NULL

  prep <- model_result$future_prep %||%
    NULL

  if (is.null(mdl)) {
    return(
      list(
        title = "Fitted neural-network parameters",
        equations = character(),
        table = data.frame(),
        notes = "The fitted full-data neural-network object is unavailable."
      )
    )
  }

  state <- tryCatch(
    mdl$state_dict(),
    error = function(e) NULL
  )

  tensor_tbl <- if (
    is.null(state) ||
    !length(state)
  ) {
    data.frame()
  } else {
    bind_rows(
      Map(
        function(tensor, nm) {
          torch_tensor_summary(
            tensor,
            nm
          )
        },
        state,
        names(state)
      )
    )
  }

  y_mu <- if (!is.null(prep)) {
    prep$y_mu
  } else {
    NA_real_
  }

  y_sd <- if (!is.null(prep)) {
    prep$y_sd
  } else {
    NA_real_
  }

  head_w <- torch_named_numeric(
    mdl,
    "amount_head.*weight$"
  )

  head_b <- torch_named_numeric(
    mdl,
    "amount_head.*bias$"
  )

  wet_w <- torch_named_numeric(
    mdl,
    "wet_head.*weight$"
  )

  wet_b <- torch_named_numeric(
    mdl,
    "wet_head.*bias$"
  )

  eqs <- character()

  if (
    is.finite(y_mu) &&
    is.finite(y_sd)
  ) {
    if (isTRUE(model_result$log_target)) {
      eqs <- c(
        eqs,
        paste0(
          "z_t=\\frac{\\log(1+y_t)-",
          latex_number(y_mu),
          "}{",
          latex_number(y_sd),
          "}"
        )
      )
    } else {
      eqs <- c(
        eqs,
        paste0(
          "z_t=\\frac{y_t-",
          latex_number(y_mu),
          "}{",
          latex_number(y_sd),
          "}"
        )
      )
    }
  }

  if (length(head_w)) {
    eqs <- c(
      eqs,
      paste0(
        "\\widehat{z}_{t+1}=",
        "\\left[",
        compact_numeric_text(
          head_w,
          max_n = 12L
        ),
        "\\right]",
        "[\\mathbf{h}_t;\\mathbf{u}_{t+1}]",
        if (length(head_b)) {
          latex_signed_term(
            head_b[1],
            "",
            first = FALSE
          )
        } else {
          ""
        }
      )
    )
  }

  if (
    is.finite(y_mu) &&
    is.finite(y_sd)
  ) {
    if (isTRUE(model_result$log_target)) {
      eqs <- c(
        eqs,
        paste0(
          if (identical(model_result$objective, "hurdle")) {
            "\\widehat{y}^{+}_{t+1}="
          } else {
            "\\widehat{y}_{t+1}="
          },
          "\\max\\left\\{0,\\exp\\left(",
          latex_number(y_sd),
          "\\widehat{z}_{t+1}+",
          latex_number(y_mu),
          "\\right)-1\\right\\}"
        )
      )
    } else {
      eqs <- c(
        eqs,
        paste0(
          if (identical(model_result$objective, "hurdle")) {
            "\\widehat{y}^{+}_{t+1}="
          } else {
            "\\widehat{y}_{t+1}="
          },
          "\\max\\left\\{0,",
          latex_number(y_sd),
          "\\widehat{z}_{t+1}+",
          latex_number(y_mu),
          "\\right\\}"
        )
      )
    }
  }

  if (
    identical(model_result$objective, "hurdle") &&
    length(wet_w)
  ) {
    eqs <- c(
      eqs,
      paste0(
        "\\widehat{p}_{t+1}=\\sigma\\!\\left(",
        "\\left[",
        compact_numeric_text(wet_w, max_n = 12L),
        "\\right][\\mathbf{h}_t;\\mathbf{u}_{t+1}]",
        if (length(wet_b)) {
          latex_signed_term(wet_b[1], "", first = FALSE)
        } else {
          ""
        },
        "\\right)"
      ),
      "\\widehat{y}_{t+1}=\\widehat{p}_{t+1}\\,\\widehat{y}^{+}_{t+1}"
    )
  }

  scaler_tbl <- data.frame()

  if (
    !is.null(prep) &&
    !is.null(prep$ex_scaler)
  ) {
    mu <- prep$ex_scaler$mu
    sc <- prep$ex_scaler$sd
    nms <- names(mu)

    if (is.null(nms)) {
      nms <- paste0(
        "feature_",
        seq_along(mu)
      )
    }

    scaler_tbl <- data.frame(
      Parameter = paste0(
        "scaler[",
        nms,
        "]"
      ),
      Dimensions = "1",
      N = 1L,
      Mean = as.numeric(mu),
      SD = as.numeric(sc),
      Minimum = NA_real_,
      Maximum = NA_real_,
      L2_norm = NA_real_,
      First_values = paste0(
        "center=",
        signif(
          as.numeric(mu),
          5
        ),
        "; scale=",
        signif(
          as.numeric(sc),
          5
        )
      ),
      stringsAsFactors = FALSE
    )
  }

  tbl <- bind_rows(
    tensor_tbl,
    scaler_tbl
  )

  list(
    title = "Fitted numerical neural-network form",
    equations = eqs,
    table = tbl,
    notes = paste(
      "The output-layer equation substitutes the learned full-data head weights",
      "(truncated in MathJax when the hidden dimension is large).",
      "The parameter table includes every learned tensor with its dimensions,",
      "mean, SD, range, L2 norm and first values, plus the full-data feature-scaler parameters.",
      "A recurrent LSTM/GRU can contain thousands of coefficients, so expanding every matrix element",
      "into one MathJax line would be unreadable; the complete tensors remain in the fitted torch model."
    )
  )
}

ensemble_numeric_spec <- function(model_result) {
  w <- model_result$weights %||%
    numeric()

  if (!length(w)) {
    return(
      list(
        title = "Fitted numerical ensemble",
        equations = character(),
        table = data.frame(),
        notes = "Ensemble weights are unavailable."
      )
    )
  }

  terms <- character()

  for (i in seq_along(w)) {
    terms <- c(
      terms,
      paste0(
        if (i > 1L) "+" else "",
        latex_number(w[i]),
        "\\,",
        "\\widehat{y}^{(",
        latex_safe_name(
          names(w)[i]
        ),
        ")}_{t+h\\mid t}"
      )
    )
  }

  eq <- paste0(
    "\\widehat{y}^{\\mathrm{ens}}_{t+h\\mid t}=",
    paste0(
      terms,
      collapse = ""
    )
  )

  tbl <- data.frame(
    Model = names(w),
    Weight = as.numeric(w),
    Percent = 100 *
      as.numeric(w),
    stringsAsFactors = FALSE
  )

  list(
    title = "Fitted numerical ensemble equation",
    equations = c(eq),
    table = tbl,
    notes = paste0(
      "Weights sum to ",
      signif(
        sum(w),
        8
      ),
      " and were estimated only from the training-validation window."
    )
  )
}

model_numeric_equation_spec <- function(
    model_result,
    external_names = character(),
    ensemble_models = NULL
) {
  if (is.null(model_result)) {
    return(
      list(
        title = "Fitted numerical form",
        equations = character(),
        table = data.frame(),
        notes = "Fit a model to display estimated numerical parameters."
      )
    )
  }

  nm <- model_result$name %||%
    "Model"

  fam <- model_result$family %||%
    ""

  if (identical(nm, "SNaive")) {
    return(
      list(
        title = "Numerical seasonal-naïve equation",
        equations = c(
          "\\widehat{y}_{t+h\\mid t}=y_{t+h-12(k+1)},\\qquad s=12"
        ),
        table = data.frame(
          Parameter = "Seasonal period s",
          Estimate = 12,
          Role = "Monthly seasonal lag",
          stringsAsFactors = FALSE
        ),
        notes = "Seasonal naïve has no estimated regression coefficients; the numerical structural parameter is the monthly seasonal period 12."
      )
    )
  }

  if (identical(nm, "ETS")) {
    return(
      ets_numeric_spec(
        model_result
      )
    )
  }

  if (identical(nm, "Theta")) {
    return(
      theta_numeric_spec(
        model_result
      )
    )
  }

  if (
    identical(nm, "AutoARIMA") ||
    identical(fam, "ARIMA") ||
    nm %in% c(
      "SARIMA",
      "SARIMAX"
    )
  ) {
    return(
      arima_numeric_spec(
        model_result,
        external_names = external_names
      )
    )
  }

  if (
    identical(fam, "Prophet") ||
    identical(nm, "Prophet")
  ) {
    return(
      prophet_numeric_spec(
        model_result,
        external_names = external_names
      )
    )
  }

  if (identical(fam, "Deep learning")) {
    return(
      deep_numeric_spec(
        model_result,
        external_names = external_names
      )
    )
  }

  if (
    identical(fam, "Ensemble") ||
    identical(nm, "Ensemble")
  ) {
    return(
      ensemble_numeric_spec(
        model_result
      )
    )
  }

  mdl <- model_result$future_model %||%
    model_result$model %||%
    NULL

  cf <- tryCatch(
    stats::coef(mdl),
    error = function(e) numeric()
  )

  if (length(cf)) {
    if (is.null(names(cf))) {
      names(cf) <- paste0(
        "coef",
        seq_along(cf)
      )
    }

    return(
      list(
        title = "Fitted numerical parameters",
        equations = c(
          paste0(
            "\\widehat{\\boldsymbol{\\theta}}=",
            "\\left[",
            compact_numeric_text(cf),
            "\\right]^{\\top}"
          )
        ),
        table = data.frame(
          Parameter = names(cf),
          Estimate = as.numeric(cf),
          stringsAsFactors = FALSE
        ),
        notes = "Generic coefficient extraction from the full-data fitted object."
      )
    )
  }

  list(
    title = "Fitted numerical parameters",
    equations = character(),
    table = data.frame(),
    notes = "No compact numerical parameterization could be extracted for this fitted model."
  )
}

model_equation_spec <- function(
    model_result,
    external_names = character(),
    ensemble_models = NULL
) {
  if (is.null(model_result)) {
    return(
      list(
        title = "Model equation",
        equations = character(),
        notes = "Fit a model to display its mathematical form."
      )
    )
  }

  nm <- model_result$name %||% "Model"
  fam <- model_result$family %||% ""
  use_xreg <- isTRUE(model_result$use_xreg)

  # --------------------------------------------------------------------------
  # Seasonal naïve benchmark
  # --------------------------------------------------------------------------
  if (identical(nm, "SNaive")) {
    return(
      list(
        title = "Seasonal-naïve model",
        equations = c(
          "\\hat{y}_{t+h\\mid t}=y_{t+h-12(k+1)},\\qquad k=\\left\\lfloor\\frac{h-1}{12}\\right\\rfloor"
        ),
        notes = paste(
          "For monthly data, each forecast repeats the most recent observation",
          "from the same season. This is the minimum seasonal benchmark."
        )
      )
    )
  }

  # --------------------------------------------------------------------------
  # Theta benchmark
  # --------------------------------------------------------------------------
  if (identical(nm, "Theta")) {
    return(
      list(
        title = "Theta-method representation",
        equations = c(
          "\\Delta^2 Z_t(\\theta)=\\theta\\,\\Delta^2 y_t",
          "\\hat{y}_{t+h\\mid t}\\approx\\frac{1}{2}\\left\\{\\hat{Z}_{t+h\\mid t}(0)+\\hat{Z}_{t+h\\mid t}(2)\\right\\}"
        ),
        notes = paste(
          "The classical Theta representation combines a long-term trend-like",
          "theta line with a curvature-amplified theta line; forecast::thetaf()",
          "implements the corresponding forecasting procedure."
        )
      )
    )
  }

  # --------------------------------------------------------------------------
  # ETS benchmark: exact component equations depend on the automatically
  # selected E/T/S form, so show the innovations state-space form and method.
  # --------------------------------------------------------------------------
  if (identical(nm, "ETS")) {
    mdl <- model_result$future_model %||%
      model_result$model %||%
      NULL

    method <- tryCatch(
      as.character(mdl$method),
      error = function(e) NA_character_
    )

    return(
      list(
        title = "ETS innovations state-space model",
        equations = c(
          "y_t=\\mu_t+r_t",
          "\\mu_t=\\mathcal{F}_{E,T,S}\\!\\left(\\ell_{t-1},b_{t-1},s_{t-12}\\right),\\qquad \\mathbf{x}_t=\\mathcal{G}_{E,T,S}\\!\\left(\\mathbf{x}_{t-1},r_t\\right)"
        ),
        notes = paste0(
          "The exact observation/state equations depend on the automatically ",
          "selected error, trend and seasonal components",
          if (length(method) && !is.na(method) && nzchar(method)) {
            paste0(" (fitted form: ", method, ").")
          } else {
            "."
          }
        )
      )
    )
  }

  # --------------------------------------------------------------------------
  # ARIMA / SARIMA / SARIMAX / AutoARIMA
  # --------------------------------------------------------------------------
  if (
    identical(nm, "AutoARIMA") ||
    identical(fam, "ARIMA") ||
    nm %in% c("SARIMA", "SARIMAX")
  ) {
    ord <- arima_order_safe(model_result)

    order_equation <- if (!is.null(ord)) {
      paste0(
        "\\operatorname{ARIMA}(",
        ord$p, ",", ord$d, ",", ord$q,
        ")(",
        ord$P, ",", ord$D, ",", ord$Q,
        ")_{", ord$m, "}"
      )
    } else {
      "\\operatorname{ARIMA}(p,d,q)(P,D,Q)_{12}"
    }

    core <- if (use_xreg) {
      paste0(
        "\\Phi_P(B^{12})\\,\\phi_p(B)",
        "(1-B)^d(1-B^{12})^D y_t",
        "=c+\\boldsymbol{\\beta}^{\\top}\\mathbf{x}_t",
        "+\\Theta_Q(B^{12})\\,\\theta_q(B)\\varepsilon_t"
      )
    } else {
      paste0(
        "\\Phi_P(B^{12})\\,\\phi_p(B)",
        "(1-B)^d(1-B^{12})^D y_t",
        "=c+\\Theta_Q(B^{12})\\,\\theta_q(B)\\varepsilon_t"
      )
    }

    xreg_note <- if (use_xreg) {
      paste0(
        " The exogenous vector \\(\\mathbf{x}_t\\) contains the selected external regressors",
        if (length(external_names)) {
          paste0(" (", paste(external_names, collapse = ", "), ").")
        } else {
          "."
        }
      )
    } else {
      ""
    }

    return(
      list(
        title = paste0(nm, " equation"),
        equations = c(
          order_equation,
          core
        ),
        notes = paste0(
          "Here \\(B\\) is the backshift operator, ",
          "\\(\\phi_p\\) and \\(\\theta_q\\) are non-seasonal AR/MA polynomials, ",
          "and \\(\\Phi_P\\) and \\(\\Theta_Q\\) are seasonal AR/MA polynomials.",
          xreg_note,
          " The displayed fitted order uses the full-data refit when it is stored."
        )
      )
    )
  }

  # --------------------------------------------------------------------------
  # Prophet
  # --------------------------------------------------------------------------
  if (identical(fam, "Prophet") || identical(nm, "Prophet")) {
    component_equation <- if (use_xreg) {
      "\\hat{y}(t)=g(t)+s_{\\mathrm{year}}(t)+\\sum_{j=1}^{J}\\beta_j x_j(t)"
    } else {
      "\\hat{y}(t)=g(t)+s_{\\mathrm{year}}(t)"
    }

    return(
      list(
        title = "Prophet additive model",
        equations = c(
          component_equation,
          "s_{\\mathrm{year}}(t)=\\sum_{n=1}^{N}\\left[a_n\\cos\\!\\left(\\frac{2\\pi nt}{T}\\right)+b_n\\sin\\!\\left(\\frac{2\\pi nt}{T}\\right)\\right]"
        ),
        notes = paste0(
          "The fitted growth component is ",
          model_result$growth %||% "linear",
          ". Prophet represents yearly seasonality with a Fourier basis",
          if (use_xreg) {
            paste0(
              " and adds linear effects for ",
              max(1L, length(external_names)),
              " selected external regressor(s)."
            )
          } else {
            "."
          }
        )
      )
    )
  }

  # --------------------------------------------------------------------------
  # Recurrent neural networks
  # --------------------------------------------------------------------------
  if (identical(fam, "Deep learning")) {
    cell <- toupper(
      model_result$cell %||%
        sub("^Torch-", "", nm)
    )

    output_eq <- "\\hat{z}_{t+1}=\\mathbf{w}_y^{\\top}[\\mathbf{h}_t;\\mathbf{u}_{t+1}]+b_y"

    feature_eq <- if (isTRUE(model_result$log_target)) {
      "\\mathbf{x}_t=\\left[\\log(1+y_t),\\;\\mathbf{u}_t,\\;\\sin(2\\pi m_t/12),\\;\\cos(2\\pi m_t/12)\\right]^{\\top}"
    } else {
      "\\mathbf{x}_t=\\left[y_t,\\;\\mathbf{u}_t,\\;\\sin(2\\pi m_t/12),\\;\\cos(2\\pi m_t/12)\\right]^{\\top}"
    }

    if (identical(cell, "LSTM")) {
      equations <- c(
        feature_eq,
        "\\mathbf{i}_t=\\sigma(W_i\\mathbf{x}_t+U_i\\mathbf{h}_{t-1}+\\mathbf{b}_i),\\quad \\mathbf{f}_t=\\sigma(W_f\\mathbf{x}_t+U_f\\mathbf{h}_{t-1}+\\mathbf{b}_f)",
        "\\mathbf{o}_t=\\sigma(W_o\\mathbf{x}_t+U_o\\mathbf{h}_{t-1}+\\mathbf{b}_o),\\quad \\tilde{\\mathbf{c}}_t=\\tanh(W_c\\mathbf{x}_t+U_c\\mathbf{h}_{t-1}+\\mathbf{b}_c)",
        "\\mathbf{c}_t=\\mathbf{f}_t\\odot\\mathbf{c}_{t-1}+\\mathbf{i}_t\\odot\\tilde{\\mathbf{c}}_t,\\qquad \\mathbf{h}_t=\\mathbf{o}_t\\odot\\tanh(\\mathbf{c}_t)",
        output_eq
      )
    } else if (identical(cell, "GRU")) {
      equations <- c(
        feature_eq,
        "\\mathbf{z}_t=\\sigma(W_z\\mathbf{x}_t+U_z\\mathbf{h}_{t-1}+\\mathbf{b}_z),\\quad \\mathbf{r}_t=\\sigma(W_r\\mathbf{x}_t+U_r\\mathbf{h}_{t-1}+\\mathbf{b}_r)",
        "\\tilde{\\mathbf{h}}_t=\\tanh\\!\\left(W_h\\mathbf{x}_t+U_h(\\mathbf{r}_t\\odot\\mathbf{h}_{t-1})+\\mathbf{b}_h\\right)",
        "\\mathbf{h}_t=(1-\\mathbf{z}_t)\\odot\\mathbf{h}_{t-1}+\\mathbf{z}_t\\odot\\tilde{\\mathbf{h}}_t",
        output_eq
      )
    } else {
      equations <- c(
        feature_eq,
        "\\mathbf{h}_t=\\tanh(W_x\\mathbf{x}_t+U_h\\mathbf{h}_{t-1}+\\mathbf{b}_h)",
        output_eq
      )
    }

    if (identical(model_result$objective, "hurdle")) {
      equations <- c(
        equations,
        "\\hat{p}_{t+1}=\\sigma(\\mathbf{w}_p^{\\top}[\\mathbf{h}_t;\\mathbf{u}_{t+1}]+b_p)",
        "\\hat{y}^{+}_{t+1}=\\operatorname{InvScale}(\\hat{z}_{t+1}),\\qquad \\hat{y}_{t+1}=\\hat{p}_{t+1}\\hat{y}^{+}_{t+1}"
      )
    }

    inverse_note <- if (identical(model_result$objective, "hurdle")) {
      paste0(
        " The occurrence head is trained with binary cross-entropy at the wet threshold ",
        model_result$wet_threshold %||% 1,
        "; the amount head is trained on wet months only, and the point forecast is their expected-value product."
      )
    } else if (isTRUE(model_result$log_target)) {
      " The network predicts on the transformed scale and the rainfall forecast is obtained with \\(\\hat{y}_{t+1}=\\max\\{0,\\exp(\\hat{z}_{t+1})-1\\}\\)."
    } else {
      " The rainfall point forecast is clipped at zero after inverse scaling."
    }

    return(
      list(
        title = paste0(cell, " recurrent-network equations"),
        equations = equations,
        notes = paste0(
          "\\(\\mathbf{u}_t\\) denotes scaled calendar terms and selected external regressors. The target-month vector \\(\\mathbf{u}_{t+1}\\) is supplied directly to the output head. ",
          "The fitted network uses a lookback of ",
          model_result$lookback %||% NA_integer_,
          " months, ",
          model_result$hidden %||% NA_integer_,
          " hidden units and ",
          model_result$layers %||% NA_integer_,
          " recurrent layer(s)",
          if (isTRUE(model_result$bidirectional)) " with bidirectional encoding" else "",
          if (isTRUE(model_result$attention)) " and temporal attention" else "",
          ".",
          inverse_note
        )
      )
    )
  }

  # --------------------------------------------------------------------------
  # Validation-weighted ensemble
  # --------------------------------------------------------------------------
  if (identical(fam, "Ensemble") || identical(nm, "Ensemble")) {
    w <- model_result$weights %||% numeric()

    weight_note <- if (length(w)) {
      paste(
        paste0(
          names(w),
          "=",
          sprintf("%.3f", as.numeric(w))
        ),
        collapse = "; "
      )
    } else {
      "Weights unavailable."
    }

    return(
      list(
        title = "Validation-weighted ensemble",
        equations = c(
          "\\hat{y}^{\\mathrm{ens}}_{t+h\\mid t}=\\sum_{m=1}^{M}w_m\\hat{y}^{(m)}_{t+h\\mid t}",
          "w_m\\ge 0,\\qquad \\sum_{m=1}^{M}w_m=1"
        ),
        notes = paste0(
          "Weights are estimated only on the training-validation window. ",
          "Current fitted weights: ",
          weight_note
        )
      )
    )
  }

  list(
    title = paste0(nm, " model"),
    equations = c(
      "\\hat{y}_{t+h\\mid t}=f_{\\widehat{\\theta}}\\!\\left(\\mathcal{I}_t,h\\right)"
    ),
    notes = paste(
      "Generic forecast representation: the fitted parameter vector",
      "maps information available at forecast origin t to the h-step forecast."
    )
  )
}

mathjax_equation_card <- function(
    spec,
    card_class = "model-equation-card"
) {
  equations <- spec$equations %||%
    character()

  eq_tags <- lapply(
    equations,
    function(eq) {
      tags$div(
        class = "model-equation-display",
        HTML(
          paste0(
            "$$",
            eq,
            "$$"
          )
        )
      )
    }
  )

  shiny::withMathJax(
    tags$div(
      class = card_class,
      tags$h4(
        icon("superscript"),
        paste0(
          " ",
          spec$title
        )
      ),
      eq_tags,
      if (
        !is.null(spec$notes) &&
        nzchar(spec$notes)
      ) {
        tags$p(
          class = "model-equation-note",
          HTML(spec$notes)
        )
      },
      numeric_parameter_table_html(
        spec$table %||%
          data.frame()
      )
    )
  )
}

render_model_equation_ui <- function(
    model_result,
    external_names = character(),
    ensemble_models = NULL
) {
  symbolic <- model_equation_spec(
    model_result,
    external_names = external_names,
    ensemble_models = ensemble_models
  )

  numerical <- model_numeric_equation_spec(
    model_result,
    external_names = external_names,
    ensemble_models = ensemble_models
  )

  tags$div(
    mathjax_equation_card(
      symbolic,
      card_class = "model-equation-card"
    ),
    mathjax_equation_card(
      numerical,
      card_class = "model-equation-card model-equation-card-numeric"
    )
  )
}

# ------------------------------------------------------------------------------
# Synthetic data
# ------------------------------------------------------------------------------

generate_sample_data <- function(
    years = 18L, seed = 42L,
    climate = c("temperate", "tropical", "arid", "monsoon"),
    external = TRUE
) {
  climate <- match.arg(climate)
  set.seed(seed)

  n <- years * 12L
  t <- seq_len(n)
  month <- ((t - 1L) %% 12L) + 1L

  pars <- switch(
    climate,
    temperate = list(base = 78, a1 = 45, a2 = 13, phase = 3, trend = 0.08, noise = 15),
    tropical  = list(base = 132, a1 = 78, a2 = 27, phase = 1, trend = 0.05, noise = 23),
    arid      = list(base = 20, a1 = 16, a2 = 7, phase = 4, trend = 0.02, noise = 7),
    monsoon   = list(base = 90, a1 = 108, a2 = 35, phase = 6, trend = 0.12, noise = 27)
  )

  # Climate drivers are generated BEFORE rainfall. This avoids the v4 sample-data
  # artefact where some "external" variables were partially functions of rainfall.
  enso <- as.numeric(arima.sim(list(ar = 0.85), n = n, sd = 0.20))
  nao  <- as.numeric(arima.sim(list(ar = 0.65), n = n, sd = 0.25))

  temperature <- 16 +
    9 * sin(2 * pi * (t - 6) / 12) +
    0.35 * enso + rnorm(n, 0, 1.25)

  pressure <- 1013 +
    5 * cos(2 * pi * t / 12) -
    0.8 * nao + rnorm(n, 0, 1.8)

  humidity_proxy <- 0.55 +
    0.20 * sin(2 * pi * (t - pars$phase) / 12) -
    0.025 * (temperature - mean(temperature)) +
    0.03 * enso + rnorm(n, 0, 0.04)

  humidity_proxy <- pmin(pmax(humidity_proxy, 0.15), 0.98)

  seasonal_signal <- pars$base +
    pars$a1 * sin(2 * pi * (t - pars$phase) / 12) +
    pars$a2 * sin(4 * pi * t / 12) +
    pars$trend * t

  # Exogenous effects are modest relative to seasonality/noise; the simulated
  # series therefore remains a non-trivial forecasting problem.
  climate_effect <- 18 * enso - 7 * nao +
    70 * (humidity_proxy - mean(humidity_proxy)) -
    0.7 * (pressure - mean(pressure))

  y <- seasonal_signal + climate_effect + rnorm(n, sd = pars$noise)

  # Occasional heavy-rain shocks create realistic positive-tail behaviour.
  shock_n <- max(2L, floor(n / 40L))
  idx <- sample(seq_len(n), shock_n)
  y[idx] <- y[idx] + rexp(shock_n, rate = 1 / 45)

  y <- round(clip_nonnegative(y), 1)

  df <- data.frame(
    date = seq(as.Date("2008-01-01"), by = "month", length.out = n),
    rainfall = y
  )

  if (external) {
    df$temperature <- round(temperature, 2)
    df$pressure <- round(pressure, 2)
    df$humidity_proxy <- round(humidity_proxy, 3)
    df$enso_index <- round(enso, 3)
    df$nao_index <- round(nao, 3)
  }

  df
}

# ------------------------------------------------------------------------------
# Detailed table-first audit helpers
# ------------------------------------------------------------------------------

safe_skewness <- function(x) {
  x <- x[is.finite(x)]
  n <- length(x)
  if (n < 3L) return(NA_real_)
  z <- (x - mean(x)) / safe_sd(x)
  n / ((n - 1) * (n - 2)) * sum(z^3)
}

safe_excess_kurtosis <- function(x) {
  x <- x[is.finite(x)]
  n <- length(x)
  if (n < 4L) return(NA_real_)
  z <- (x - mean(x)) / safe_sd(x)
  a <- n * (n + 1) / ((n - 1) * (n - 2) * (n - 3))
  b <- 3 * (n - 1)^2 / ((n - 2) * (n - 3))
  a * sum(z^4) - b
}

fmt_num_df <- function(x, digits = 3) {
  x <- as.data.frame(x)
  x[] <- lapply(x, function(z) {
    if (is.numeric(z)) round(z, digits) else z
  })
  x
}

dt_table <- function(
    x, page_length = 12L, filter = "top",
    buttons = TRUE, scroll_x = TRUE, caption = NULL
) {
  x <- as.data.frame(x)

  exts <- if (buttons) "Buttons" else NULL
  opts <- list(
    pageLength = page_length,
    lengthMenu = c(5, 10, 12, 25, 50, 100),
    scrollX = scroll_x,
    autoWidth = TRUE,
    deferRender = TRUE
  )

  if (buttons) {
    opts$dom <- "Bfrtip"
    opts$buttons <- c("copy", "csv")
  }

  DT::datatable(
    x,
    rownames = FALSE,
    filter = filter,
    extensions = exts,
    caption = caption,
    options = opts,
    class = "compact stripe hover"
  )
}

data_dictionary_table <- function(df, target, external) {
  role <- ifelse(
    names(df) == "date", "Time index",
    ifelse(names(df) == target, "Forecast target",
           ifelse(names(df) %in% external, "External regressor", "Other"))
  )

  rows <- lapply(seq_along(df), function(j) {
    x <- df[[j]]
    is_num <- is.numeric(x)
    is_date <- inherits(x, "Date")

    data.frame(
      Variable = names(df)[j],
      Role = role[j],
      Class = paste(class(x), collapse = "/"),
      Missing_n = sum(is.na(x)),
      Missing_pct = 100 * mean(is.na(x)),
      Unique_n = length(unique(x[!is.na(x)])),
      Min = if (is_num) min(x, na.rm = TRUE) else if (is_date) as.character(min(x, na.rm = TRUE)) else NA,
      Q1 = if (is_num) unname(quantile(x, 0.25, na.rm = TRUE)) else NA,
      Median = if (is_num) median(x, na.rm = TRUE) else NA,
      Mean = if (is_num) mean(x, na.rm = TRUE) else NA,
      Q3 = if (is_num) unname(quantile(x, 0.75, na.rm = TRUE)) else NA,
      Max = if (is_num) max(x, na.rm = TRUE) else if (is_date) as.character(max(x, na.rm = TRUE)) else NA,
      SD = if (is_num) sd(x, na.rm = TRUE) else NA,
      stringsAsFactors = FALSE
    )
  })

  bind_rows(rows)
}

data_quality_table <- function(df, target, external) {
  expected <- if (nrow(df)) seq(min(df$date), max(df$date), by = "month") else as.Date(character())
  gaps <- if (length(expected)) setdiff(expected, df$date) else as.Date(character())
  complete_year_counts <- table(format(df$date, "%Y"))
  complete_years <- sum(complete_year_counts == 12)

  checks <- data.frame(
    Check = c(
      "Observations", "Columns", "Start month", "End month",
      "Expected monthly observations", "Missing calendar months",
      "Duplicate months", "Target missing values", "Target non-finite values",
      "Negative target values", "Zero-rainfall months",
      "External-regressor missing cells", "Complete calendar years"
    ),
    Result = c(
      nrow(df),
      ncol(df),
      as.character(min(df$date)),
      as.character(max(df$date)),
      length(expected),
      length(gaps),
      sum(duplicated(df$date)),
      sum(is.na(df[[target]])),
      sum(!is.finite(df[[target]])),
      sum(df[[target]] < 0, na.rm = TRUE),
      sum(df[[target]] <= 1e-12, na.rm = TRUE),
      if (length(external)) sum(is.na(as.matrix(df[external]))) else 0,
      complete_years
    ),
    stringsAsFactors = FALSE
  )

  checks$Status <- c(
    "INFO", "INFO", "INFO", "INFO", "INFO",
    if (length(gaps) == 0) "PASS" else "FAIL",
    if (!anyDuplicated(df$date)) "PASS" else "FAIL",
    if (!anyNA(df[[target]])) "PASS" else "FAIL",
    if (all(is.finite(df[[target]]))) "PASS" else "FAIL",
    if (!any(df[[target]] < 0, na.rm = TRUE)) "PASS" else "FAIL",
    "INFO",
    if (!length(external) || !anyNA(df[external])) "PASS" else "FAIL",
    if (complete_years >= 3) "PASS" else "WARN"
  )

  checks$Interpretation <- c(
    "Number of monthly records.",
    "Number of variables after mapping.",
    "First month in analysis.",
    "Last month in analysis.",
    "Count implied by a gap-free monthly sequence.",
    "Forecasting assumes a regular monthly index.",
    "There must be one observation per month.",
    "Target missingness is not silently imputed.",
    "NaN/Inf values are not allowed in the target.",
    "Rainfall amounts are assumed non-negative.",
    "Important for metric choice; MAPE can be unstable with zeros.",
    "External regressors must be complete for the fitted history.",
    "Needed for stronger year-blocked seasonal diagnostics."
  )

  checks
}

split_summary_table <- function(train_df, test_df, target) {
  one <- function(d, nm) {
    y <- d[[target]]
    data.frame(
      Partition = nm,
      Start = as.character(min(d$date)),
      End = as.character(max(d$date)),
      Months = nrow(d),
      Total = sum(y),
      Mean = mean(y),
      Median = median(y),
      SD = sd(y),
      Min = min(y),
      Max = max(y),
      Zero_pct = 100 * mean(y <= 1e-12)
    )
  }

  bind_rows(one(train_df, "Training"), one(test_df, "Final holdout"))
}

target_descriptive_table <- function(df, target) {
  y <- df[[target]]
  qs <- quantile(y, c(.01, .05, .10, .25, .50, .75, .90, .95, .99), na.rm = TRUE)

  data.frame(
    Statistic = c(
      "N", "Mean", "SD", "CV (%)", "Minimum",
      "P01", "P05", "P10", "P25", "Median", "P75", "P90", "P95", "P99",
      "Maximum", "IQR", "Skewness", "Excess kurtosis",
      "Zero months (%)", "Total rainfall"
    ),
    Value = c(
      length(y),
      mean(y),
      sd(y),
      if (mean(y) > 1e-12) 100 * sd(y) / mean(y) else NA_real_,
      min(y),
      qs[c("1%", "5%", "10%", "25%", "50%", "75%", "90%", "95%", "99%")],
      max(y),
      IQR(y),
      safe_skewness(y),
      safe_excess_kurtosis(y),
      100 * mean(y <= 1e-12),
      sum(y)
    ),
    stringsAsFactors = FALSE
  )
}

monthly_climatology_table <- function(df, target) {
  df |>
    mutate(
      Month_n = as.integer(format(date, "%m")),
      Month = factor(month.abb[Month_n], levels = month.abb)
    ) |>
    group_by(Month_n, Month) |>
    summarise(
      N = n(),
      Total = sum(.data[[target]]),
      Mean = mean(.data[[target]]),
      Median = median(.data[[target]]),
      SD = sd(.data[[target]]),
      CV_pct = ifelse(Mean > 1e-12, 100 * SD / Mean, NA_real_),
      P10 = unname(quantile(.data[[target]], .10)),
      P25 = unname(quantile(.data[[target]], .25)),
      P75 = unname(quantile(.data[[target]], .75)),
      P90 = unname(quantile(.data[[target]], .90)),
      Min = min(.data[[target]]),
      Max = max(.data[[target]]),
      Zero_pct = 100 * mean(.data[[target]] <= 1e-12),
      .groups = "drop"
    ) |>
    arrange(Month_n) |>
    select(-Month_n)
}

annual_summary_table <- function(df, target) {
  annual <- df |>
    mutate(Year = as.integer(format(date, "%Y"))) |>
    group_by(Year) |>
    summarise(
      Months = n(),
      Total = sum(.data[[target]]),
      Mean_month = mean(.data[[target]]),
      Median_month = median(.data[[target]]),
      SD_month = sd(.data[[target]]),
      Wet_months = sum(.data[[target]] > 0),
      Zero_months = sum(.data[[target]] <= 1e-12),
      Maximum_month = max(.data[[target]]),
      Minimum_month = min(.data[[target]]),
      .groups = "drop"
    )

  full_year_mean <- mean(annual$Total[annual$Months == 12], na.rm = TRUE)
  annual$Total_anomaly <- annual$Total - full_year_mean
  annual$Total_anomaly_pct <- if (is.finite(full_year_mean) && full_year_mean > 1e-12) {
    100 * annual$Total_anomaly / full_year_mean
  } else NA_real_

  annual
}

external_regressor_table <- function(df, target, external) {
  if (!length(external)) {
    return(data.frame(Note = "No external regressors are selected."))
  }

  y <- df[[target]]

  vif_for <- function(nm) {
    others <- setdiff(external, nm)
    if (!length(others)) return(1)
    dat <- df[c(nm, others)]
    f <- reformulate(others, response = nm)
    fit <- tryCatch(lm(f, data = dat), error = function(e) NULL)
    if (is.null(fit)) return(NA_real_)
    r2 <- summary(fit)$r.squared
    if (!is.finite(r2) || r2 >= 0.999999) return(Inf)
    1 / (1 - r2)
  }

  bind_rows(lapply(external, function(nm) {
    x <- df[[nm]]

    pear <- tryCatch(
      cor.test(x, y, method = "pearson"),
      error = function(e) NULL
    )
    spear <- tryCatch(
      suppressWarnings(cor.test(x, y, method = "spearman", exact = FALSE)),
      error = function(e) NULL
    )

    lag_x <- lag_vec(x, 1)
    ok <- is.finite(lag_x) & is.finite(y)
    lag_r <- if (sum(ok) >= 5L) cor(lag_x[ok], y[ok]) else NA_real_

    data.frame(
      Regressor = nm,
      Mean = mean(x),
      SD = sd(x),
      Min = min(x),
      Max = max(x),
      Missing_n = sum(is.na(x)),
      Pearson_r = if (is.null(pear)) NA_real_ else unname(pear$estimate),
      Pearson_p = if (is.null(pear)) NA_real_ else pear$p.value,
      Spearman_rho = if (is.null(spear)) NA_real_ else unname(spear$estimate),
      Spearman_p = if (is.null(spear)) NA_real_ else spear$p.value,
      Lag1_r_with_target = lag_r,
      VIF = vif_for(nm),
      stringsAsFactors = FALSE
    )
  }))
}

extreme_events_table <- function(df, target, n_top = 20L) {
  d <- df |>
    mutate(
      Month = factor(format(date, "%b"), levels = month.abb),
      Month_n = as.integer(format(date, "%m")),
      Previous = lag_vec(.data[[target]], 1)
    )

  month_ref <- d |>
    group_by(Month_n) |>
    summarise(
      Month_median = median(.data[[target]]),
      Month_MAD = mad(.data[[target]], constant = 1),
      .groups = "drop"
    )

  d <- left_join(d, month_ref, by = "Month_n")
  mad_safe <- ifelse(d$Month_MAD > 1e-12, d$Month_MAD, NA_real_)

  d |>
    mutate(
      Percentile = 100 * rank(.data[[target]], ties.method = "average") / n(),
      Seasonal_anomaly = .data[[target]] - Month_median,
      Robust_z = Seasonal_anomaly / mad_safe
    ) |>
    arrange(desc(.data[[target]])) |>
    transmute(
      Rank = row_number(),
      Date = date,
      Month,
      Value = .data[[target]],
      Percentile,
      Month_median,
      Seasonal_anomaly,
      Robust_z,
      Previous_month = Previous
    ) |>
    slice_head(n = n_top)
}

package_table <- function() {
  pkgs <- c("shiny", "DT", "dplyr", "tidyr", "purrr", "ggplot2",
            "forecast", "readxl", "prophet", "torch", "tseries")

  data.frame(
    Package = pkgs,
    Installed = vapply(pkgs, requireNamespace, quietly = TRUE, FUN.VALUE = logical(1)),
    Version = vapply(pkgs, pkg_version_or_na, FUN.VALUE = character(1)),
    Role = c(
      "Application framework", "Interactive tables", "Data manipulation",
      "Data reshaping", "Functional programming", "Graphics",
      "Statistical forecasting", "Excel workbook import",
      "Optional additive forecasting", "Rainfall-aware recurrent deep learning",
      "Optional ADF/KPSS tests"
    ),
    stringsAsFactors = FALSE
  ) |>
    mutate(
      Compatibility = case_when(
        Package == "forecast" & HAS_RW_MODEL ~
          "Modern seasonal-naive backend: rw_model()",
        Package == "forecast" & !HAS_RW_MODEL ~
          "Compatibility seasonal-naive backend: snaive()",
        Package == "DT" ~
          "Interactive table backend",
        Package == "readxl" & HAS_READXL ~
          "Excel .xlsx/.xls import available",
        Package == "readxl" & !HAS_READXL ~
          "Install only if Excel import is needed",
        TRUE ~ ""
      )
    )
}

xml_escape <- function(x) {
  x <- gsub("&", "&amp;", as.character(x), fixed = TRUE)
  x <- gsub("<", "&lt;", x, fixed = TRUE)
  x <- gsub(">", "&gt;", x, fixed = TRUE)
  x <- gsub('"', "&quot;", x, fixed = TRUE)
  x
}

svg_box <- function(
    x, y, width, height, title, lines = character(),
    fill = "#ffffff", accent = "#0f766e"
) {
  title <- xml_escape(title)
  lines <- xml_escape(lines)
  text_lines <- if (length(lines)) {
    paste0(
      sprintf(
        '<text x="%s" y="%s" class="box-line">%s</text>',
        x + 18, y + 54 + (seq_along(lines) - 1L) * 22, lines
      ),
      collapse = ""
    )
  } else {
    ""
  }

  paste0(
    '<g class="node">',
    '<rect x="', x, '" y="', y, '" width="', width, '" height="', height,
    '" rx="13" fill="', fill, '" stroke="#cbd5e1" stroke-width="1.5"/>',
    '<rect x="', x, '" y="', y, '" width="7" height="', height,
    '" rx="4" fill="', accent, '"/>',
    '<text x="', x + 18, '" y="', y + 29,
    '" class="box-title">', title, '</text>',
    text_lines,
    '</g>'
  )
}

svg_arrow <- function(x1, y1, x2, y2, label = NULL) {
  label_svg <- if (!is.null(label) && nzchar(label)) {
    paste0(
      '<text x="', (x1 + x2) / 2 + 8, '" y="', (y1 + y2) / 2 - 7,
      '" class="arrow-label">', xml_escape(label), '</text>'
    )
  } else {
    ""
  }

  paste0(
    '<line x1="', x1, '" y1="', y1, '" x2="', x2, '" y2="', y2,
    '" class="arrow" marker-end="url(#deepArrow)"/>',
    label_svg
  )
}

svg_path_arrow <- function(path, label = NULL, label_x = NULL, label_y = NULL) {
  label_svg <- if (
    !is.null(label) && nzchar(label) &&
      !is.null(label_x) && !is.null(label_y)
  ) {
    paste0(
      '<text x="', label_x, '" y="', label_y,
      '" class="arrow-label">', xml_escape(label), '</text>'
    )
  } else {
    ""
  }

  paste0(
    '<path d="', path,
    '" class="arrow" marker-end="url(#deepArrow)"/>',
    label_svg
  )
}

svg_lane_label <- function(x, y, label, colour = "#0f766e") {
  paste0(
    '<rect x="', x, '" y="', y - 25,
    '" width="220" height="34" rx="17" fill="', colour,
    '" opacity="0.10"/>',
    '<text x="', x + 15, '" y="', y - 3,
    '" class="lane-label" fill="', colour, '">',
    xml_escape(label), '</text>'
  )
}

svg_document <- function(
    body, title, height = 1000, width = 1000, id_suffix = "diagram"
) {
  safe_suffix <- gsub("[^A-Za-z0-9_-]", "", as.character(id_suffix)[1])
  if (!nzchar(safe_suffix)) safe_suffix <- "diagram"
  shadow_id <- paste0("deepShadow_", safe_suffix)
  arrow_id <- paste0("deepArrow_", safe_suffix)
  body <- gsub("deepShadow", shadow_id, body, fixed = TRUE)
  body <- gsub("deepArrow", arrow_id, body, fixed = TRUE)

  paste0(
    '<div class="deep-diagram-shell">',
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ', width, ' ', height,
    '" preserveAspectRatio="xMidYMin meet" role="img" aria-label="',
    xml_escape(title), '">',
    '<defs>',
    '<filter id="', shadow_id, '" x="-20%" y="-20%" width="140%" height="140%" color-interpolation-filters="sRGB">',
    '<feGaussianBlur in="SourceAlpha" stdDeviation="5" result="blur"/>',
    '<feOffset in="blur" dx="0" dy="4" result="offsetBlur"/>',
    '<feFlood flood-color="#0f172a" flood-opacity="0.11" result="shadowColour"/>',
    '<feComposite in="shadowColour" in2="offsetBlur" operator="in" result="shadow"/>',
    '<feMerge><feMergeNode in="shadow"/><feMergeNode in="SourceGraphic"/></feMerge>',
    '</filter>',
    '<marker id="', arrow_id, '" markerWidth="10" markerHeight="10" refX="8" refY="3" orient="auto" markerUnits="strokeWidth">',
    '<path d="M0,0 L0,6 L9,3 z" fill="#64748b"/></marker>',
    '<style>',
    '.node{filter:url(#', shadow_id, ')}',
    '.box-title{font:700 21px system-ui,-apple-system,Segoe UI,sans-serif;fill:#0f172a}',
    '.box-line{font:16px system-ui,-apple-system,Segoe UI,sans-serif;fill:#475569}',
    '.arrow{stroke:#64748b;stroke-width:2.2;fill:none}',
    '.arrow-label{font:600 14px system-ui,-apple-system,Segoe UI,sans-serif;fill:#475569}',
    '.lane-label{font:750 16px system-ui,-apple-system,Segoe UI,sans-serif;letter-spacing:.04em}',
    '.diagram-title{font:750 30px system-ui,-apple-system,Segoe UI,sans-serif;fill:#123b55}',
    '.diagram-subtitle{font:17px system-ui,-apple-system,Segoe UI,sans-serif;fill:#64748b}',
    '</style></defs>',
    '<rect width="100%" height="100%" fill="#f8fafc"/>',
    '<text x="50" y="43" class="diagram-title">', xml_escape(title), '</text>',
    body,
    '</svg></div>'
  )
}

deep_diagram_viewer <- function(
    svg_markup, viewer_id, initial_zoom = 85L,
    description = "Use the zoom slider, drag the canvas, or use the scrollbars."
) {
  initial_zoom <- max(50L, min(350L, as.integer(initial_zoom)))

  div(
    id = viewer_id,
    class = "deep-svg-viewer",
    div(
      class = "deep-svg-toolbar",
      div(
        class = "deep-svg-zoom-control",
        tags$label("Zoom", class = "deep-svg-zoom-label"),
        tags$input(
          type = "range", min = 50, max = 350, step = 10,
          value = initial_zoom, class = "deep-svg-zoom-range",
          `aria-label` = paste("Zoom", viewer_id)
        ),
        tags$span(
          paste0(initial_zoom, "%"),
          class = "deep-svg-zoom-value", `aria-live` = "polite"
        )
      ),
      div(class = "deep-svg-viewer-hint", description)
    ),
    div(
      class = "deep-svg-viewport", tabindex = "0",
      `aria-label` = "Scrollable neural architecture diagram",
      div(
        class = "deep-svg-stage",
        style = paste0("width:", initial_zoom, "%;"),
        HTML(svg_markup)
      )
    )
  )
}

deep_pipeline_svg <- function(model_result = NULL) {
  m <- model_result %||% list()
  cell <- m$cell %||% "LSTM"
  lookback <- m$lookback %||% 12L
  objective_label <- if (identical(m$objective %||% "hurdle", "hurdle")) {
    "wet/dry occurrence + conditional positive amount"
  } else {
    "continuous non-negative rainfall amount"
  }

  connectors <- paste0(
    svg_arrow(380, 305, 430, 305),
    svg_path_arrow("M760 265 L795 265 L830 210", "training history", 772, 245),
    svg_path_arrow("M595 390 L595 545 L830 545", "sealed terminal months", 620, 528),
    svg_arrow(1190, 210, 1260, 210),
    svg_arrow(1455, 300, 1455, 450, "frozen model"),
    svg_arrow(1190, 545, 1260, 545),
    svg_path_arrow("M1650 545 L1705 545 L1705 380 L1750 380"),
    svg_path_arrow(
      "M1950 475 L1950 710 L1010 710 L1010 820",
      "approved specification", 1035, 694
    ),
    svg_arrow(1650, 900, 1750, 900),
    svg_path_arrow(
      "M1010 980 L1010 1030 L1950 1030 L1950 980",
      "full-history model", 1040, 1015
    )
  )

  nodes <- paste0(
    svg_lane_label(810, 105, "MODEL DEVELOPMENT", "#0f766e"),
    svg_lane_label(810, 445, "SEALED HOLDOUT AUDIT", "#b91c1c"),
    svg_lane_label(810, 805, "OPERATIONAL FORECAST", "#2563eb"),
    svg_box(50, 220, 330, 170, "1. Validated study data", c(
      "ordered monthly dates",
      "non-negative rainfall in one unit",
      "selected external predictors",
      "CSV/Excel quality decisions recorded"
    ), "#eff6ff", "#2563eb"),
    svg_box(430, 220, 330, 170, "2. Chronological split", c(
      "training history comes first",
      "terminal holdout is isolated",
      "validation tail stays inside training",
      "future months are forecast targets"
    ), "#fff7ed", "#ea580c"),
    svg_box(830, 120, 360, 180, "3A. Training-only preparation", c(
      if (isTRUE(m$log_target %||% TRUE)) "fit log1p scaling on training only" else "fit target scaling on training only",
      paste0("construct ", lookback, "-month lookback windows"),
      "select the epoch on the validation tail",
      "refit transforms at every rolling origin"
    ), "#ecfdf5", "#059669"),
    svg_box(1260, 120, 390, 180, "4A. Frozen neural specification", c(
      paste0(cell, "; ", m$layers %||% 1L, " layer(s) × ", m$hidden %||% 32L, " hidden units"),
      if (isTRUE(m$attention %||% TRUE)) "temporal-attention readout" else "final hidden-state readout",
      objective_label,
      "optimizer and stopping rule recorded"
    ), "#f0fdfa", "#0f766e"),
    svg_box(830, 460, 360, 170, "3B. Locked terminal holdout", c(
      "rainfall outcomes remain hidden",
      "no architecture or epoch selection",
      "identical dates for neural + benchmark",
      "opened only for the final audit"
    ), "#fef2f2", "#dc2626"),
    svg_box(1260, 450, 390, 190, "4B. Untouched holdout audit", c(
      "recursive forecasts on identical months",
      "amount + wet/dry performance",
      "interval + residual diagnostics",
      "benchmark skill and lead stability",
      "no post-audit model revision"
    ), "#fef2f2", "#dc2626"),
    svg_box(1750, 285, 400, 190, "5. Evidence and adoption gate", c(
      "require useful benchmark skill",
      "require acceptable interval calibration",
      "review bias, residuals and rolling origins",
      "weaken the claim when a gate fails"
    ), "#faf5ff", "#7e22ce"),
    svg_box(830, 820, 360, 160, "6A. Full-history refit", c(
      "refit the frozen specification",
      "use all observed months",
      "preserve transforms and procedure"
    ), "#eff6ff", "#2563eb"),
    svg_box(1260, 820, 390, 160, "6B. Future-predictor scenario", c(
      "upload or document future predictors",
      "advance calendar values each month",
      "separate scenario and model uncertainty"
    ), "#fff7ed", "#ea580c"),
    svg_box(1750, 800, 400, 180, "7. Operational rainfall forecast", c(
      "recursive non-negative point path",
      "validation-calibrated limits",
      "wet probability in hurdle mode",
      "complete month-by-month export"
    ), "#ecfdf5", "#059669")
  )

  body <- paste0(
    '<text x="50" y="72" class="diagram-subtitle">Landscape evidence flow: study data → model development → sealed audit → operational forecast</text>',
    connectors,
    nodes
  )
  svg_document(
    body, "Pipeline overview", height = 1080, width = 2200,
    id_suffix = "pipeline"
  )
}

deep_forecast_architecture_svg <- function(model_result = NULL) {
  m <- model_result %||% list()
  objective <- m$objective %||% "hurdle"
  cell <- m$cell %||% "LSTM"
  readout <- if (isTRUE(m$attention %||% TRUE)) {
    "Temporal attention pooling"
  } else {
    "Last hidden state"
  }

  point_lines <- if (identical(objective, "hurdle")) {
    c(
      "P(wet) × conditional amount",
      "inverse rainfall transform",
      "clip impossible values at zero",
      "retain wet probability",
      "one target-month forecast"
    )
  } else {
    c(
      paste0(toupper(m$loss_name %||% "huber"), " regression output"),
      "inverse rainfall transform",
      "clip impossible values at zero",
      "no separate wet probability",
      "one target-month forecast"
    )
  }

  head_connectors <- if (identical(objective, "hurdle")) {
    paste0(
      svg_path_arrow("M1720 395 L1760 395 L1760 240 L1800 240"),
      svg_path_arrow("M1720 395 L1760 395 L1760 540 L1800 540"),
      svg_path_arrow("M2160 240 L2190 240 L2220 360"),
      svg_path_arrow("M2160 540 L2190 540 L2220 450")
    )
  } else {
    paste0(
      svg_arrow(1720, 395, 1800, 395),
      svg_arrow(2160, 395, 2220, 405)
    )
  }

  connectors <- paste0(
    svg_path_arrow("M380 240 L420 240 L460 350"),
    svg_path_arrow("M380 530 L420 530 L460 440"),
    svg_arrow(820, 395, 900, 395),
    svg_arrow(1290, 395, 1370, 395),
    head_connectors,
    svg_path_arrow(
      "M2360 515 L2360 680 L1095 680 L1095 750",
      "append, advance and repeat", 1115, 664
    ),
    svg_path_arrow(
      "M2360 515 L2390 515 L2390 660 L1545 660 L1545 750",
      "apply frozen interval rule", 1570, 644
    ),
    svg_path_arrow("M1095 910 L1095 950 L1980 950 L1980 910"),
    svg_arrow(1720, 830, 1800, 830)
  )

  nodes <- paste0(
    svg_lane_label(50, 125, "STEP INPUTS", "#2563eb"),
    svg_lane_label(460, 290, "SEQUENCE ASSEMBLY", "#059669"),
    svg_lane_label(900, 285, "TEMPORAL ENCODER", "#0f766e"),
    svg_lane_label(1800, 125, "RAINFALL OUTPUT HEADS", "#ea580c"),
    svg_lane_label(900, 735, "RECURSION & UNCERTAINTY", "#7e22ce"),
    svg_box(50, 160, 330, 160, "1A. Evolving rainfall history", c(
      "observed rainfall where available",
      "previous forecasts after the origin",
      "calendar + lagged predictor history",
      "no future rainfall outcomes"
    ), "#eff6ff", "#2563eb"),
    svg_box(50, 450, 330, 160, "1B. Target-month scenario", c(
      "calendar values for the target month",
      "uploaded future-predictor path",
      "or documented fallback assumptions",
      "aligned to the rainfall forecast month"
    ), "#fff7ed", "#ea580c"),
    svg_box(460, 305, 360, 180, "2. Leakage-safe tensor", c(
      paste0(m$lookback %||% 12L, " months × ", m$input_size %||% 4L, " features"),
      "training-fitted transforms only",
      "join history and target context",
      "one tensor per forecast step"
    ), "#ecfdf5", "#059669"),
    svg_box(900, 300, 390, 190, paste0(
      "3. ", if (isTRUE(m$bidirectional)) "Bidirectional " else "", cell, " encoder"
    ), c(
      paste0(m$layers %||% 1L, " layer(s) × ", m$hidden %||% 32L, " hidden units"),
      if (isTRUE(m$bidirectional)) "both directions stay inside the past window" else "oldest-to-newest recurrent encoding",
      "shared weights across time steps",
      paste0("dropout ", m$dropout %||% 0.15, "; clip ", m$gradient_clip %||% 1)
    ), "#f0fdfa", "#0f766e"),
    svg_box(1370, 305, 350, 180, paste0("4. ", readout), c(
      if (isTRUE(m$attention %||% TRUE)) "weight the encoded months" else "retain the final hidden state",
      "form one temporal context vector",
      "fuse target-month information",
      "supply the rainfall heads"
    ), "#faf5ff", "#7e22ce"),
    if (identical(objective, "hurdle")) {
      paste0(
        svg_box(1800, 150, 360, 180, "5A. Wet/dry occurrence head", c(
          "sigmoid probability P(wet)",
          paste0("wet threshold = ", m$wet_threshold %||% 1),
          paste0("BCE weight = ", m$occurrence_weight %||% 0.5),
          "probability retained for evaluation"
        ), "#fff7ed", "#ea580c"),
        svg_box(1800, 450, 360, 180, "5B. Positive-amount head", c(
          "conditional wet-month amount",
          paste0(toupper(m$loss_name %||% "huber"), " regression contribution"),
          "predict in transformed scale",
          "keep occurrence and amount separate"
        ), "#ecfdf5", "#059669")
      )
    } else {
      paste0(
        svg_box(1800, 300, 360, 190, "5. Continuous rainfall head", c(
          paste0(toupper(m$loss_name %||% "huber"), " regression objective"),
          "predict one transformed amount",
          "no separate occurrence head",
          "pass the value to inverse scaling"
        ), "#ecfdf5", "#059669")
      )
    },
    svg_box(2220, 295, 280, 220, "6. One-month output", point_lines,
      "#eff6ff", "#2563eb"),
    svg_box(900, 750, 390, 160, "7A. Recursive controller", c(
      "append the current point forecast",
      "remove the oldest history row",
      "advance month + predictor scenario",
      "repeat stages 1–6"
    ), "#fef2f2", "#dc2626"),
    svg_box(1370, 750, 350, 160, "7B. Frozen calibration", c(
      "validation residuals only",
      "declared empirical interval rule",
      "apply separately at each lead",
      "not cross-model spread"
    ), "#faf5ff", "#7e22ce"),
    svg_box(1800, 740, 360, 170, "8. Complete forecast horizon", c(
      "recursive monthly point path",
      "calibrated lower + upper limits",
      "wet probability when available",
      "conditional on predictor scenario"
    ), "#ecfdf5", "#059669")
  )

  body <- paste0(
    '<text x="50" y="72" class="diagram-subtitle">Landscape neural data flow for one forecast step, followed by transparent recursion and interval calibration</text>',
    connectors,
    nodes
  )
  svg_document(
    body, "Forecast architecture pipeline", height = 1000, width = 2550,
    id_suffix = "forecast"
  )
}

deep_detailed_svg <- function(model_result = NULL) {
  m <- model_result %||% list()
  cell <- m$cell %||% "LSTM"
  lookback <- m$lookback %||% 12L
  input_size <- m$input_size %||% 4L
  hidden <- m$hidden %||% 32L
  layers <- m$layers %||% 1L
  objective <- m$objective %||% "hurdle"
  bidirectional <- isTRUE(m$bidirectional)
  attention <- isTRUE(m$attention %||% TRUE)
  params <- m$parameter_count %||% deep_parameter_estimate(
    input_size, cell, hidden, layers, bidirectional, attention, objective
  )
  param_label <- if (is.finite(params)) {
    paste0(format(round(params), big.mark = ",", scientific = FALSE), " trainable parameters")
  } else {
    "parameter count unavailable"
  }
  cell_lines <- switch(
    toupper(cell),
    LSTM = c("input, forget and output gates", "candidate memory + cell-state update"),
    GRU = c("reset and update gates", "candidate hidden-state interpolation"),
    RNN = c("recurrent affine state transition", "nonlinear hidden-state activation"),
    c("gated recurrent state transition", "learned temporal representation")
  )

  body <- paste0(
    '<text x="50" y="72" class="diagram-subtitle">The selected neural specification, expanded from input tensors to rainfall output</text>',
    svg_box(80, 120, 470, 135, "1A. Historical sequence tensor", c(
      paste0("batch × ", lookback, " months × ", input_size, " features"),
      "past rainfall + calendar + lagged predictor history"
    ), "#eff6ff", "#2563eb"),
    svg_box(650, 120, 470, 135, "1B. Target-month context", c(
      "known calendar values for the forecast month",
      "external predictors from the documented future scenario"
    ), "#fff7ed", "#ea580c"),
    svg_box(320, 365, 560, 145, "2. Leakage-safe transformation", c(
      if (isTRUE(m$log_target %||% TRUE)) "log1p rainfall + training-only scaling" else "training-only rainfall standardization",
      "feature scalers are fitted on the estimation history only",
      paste0("chronological validation tail = ", round(100 * (m$validation_fraction %||% 0.15)), "%")
    ), "#ecfdf5", "#059669"),
    svg_box(270, 620, 660, 225, paste0(
      "3. ", if (bidirectional) "Bidirectional " else "", cell, " encoder stack"
    ), c(
      paste0("input width = ", input_size, "; lookback = ", lookback, " time steps"),
      paste0(layers, " recurrent layer(s) × ", hidden, " hidden units"),
      cell_lines[1],
      cell_lines[2],
      paste0("dropout = ", m$dropout %||% 0.15, "; gradient clip = ", m$gradient_clip %||% 1),
      param_label
    ), "#f0fdfa", "#0f766e"),
    svg_box(320, 970, 560, 145, paste0(
      "4. ", if (attention) "Temporal attention readout" else "Final-state readout"
    ), c(
      if (attention) "learned weights across the lookback window" else "last encoded hidden state",
      "summarize the recurrent state sequence",
      if (attention) "attention map remains available for interpretation" else "no attention parameters are used"
    ), "#faf5ff", "#7e22ce"),
    svg_box(320, 1235, 560, 135, "5. Context fusion", c(
      "concatenate the recurrent readout with target-month context",
      "form the final representation supplied to the output head"
    ), "#eff6ff", "#2563eb"),
    if (identical(objective, "hurdle")) {
      paste0(
        svg_box(70, 1490, 480, 145, "6A. Occurrence head", c(
          "sigmoid probability for wet versus dry",
          paste0("wet threshold = ", m$wet_threshold %||% 1),
          paste0("BCE weight = ", m$occurrence_weight %||% 0.5)
        ), "#fff7ed", "#ea580c"),
        svg_box(650, 1490, 480, 145, "6B. Positive-amount head", c(
          "conditional regression for wet months",
          paste0(toupper(m$loss_name %||% "huber"), " loss on wet months"),
          "linear output + inverse target transform"
        ), "#ecfdf5", "#059669"),
        svg_path_arrow("M470 1370 L470 1430 L310 1490"),
        svg_path_arrow("M730 1370 L730 1430 L890 1490")
      )
    } else {
      paste0(
        svg_box(320, 1490, 560, 145, "6. Rainfall amount head", c(
          paste0(toupper(m$loss_name %||% "huber"), " regression loss"),
          "linear output + inverse rainfall transform",
          "clip impossible negative rainfall amounts to zero"
        ), "#ecfdf5", "#059669"),
        svg_arrow(600, 1370, 600, 1490)
      )
    },
    svg_box(320, 1745, 560, 125, "7. Non-negative rainfall estimate", c(
      if (identical(objective, "hurdle")) "P(wet) × conditional positive amount" else "continuous inverse-transformed amount",
      "one forecast value is appended to the recursive history"
    ), "#eff6ff", "#2563eb"),
    svg_box(320, 1980, 560, 155, "8. Selection, calibration and output", c(
      paste0("AdamW lr = ", m$learning_rate %||% "configured", "; batch = ", m$batch_size %||% 16),
      paste0("best epoch = ", m$best_epoch %||% "not fitted", "; device = ", m$device %||% "selected at training"),
      "chronological validation selects the epoch and interval quantile",
      "output: recursive point path + calibrated 95% limits"
    ), "#fef2f2", "#dc2626"),
    svg_path_arrow("M315 255 L315 310 L500 365"),
    svg_path_arrow("M885 255 L885 310 L700 365"),
    svg_path_arrow(
      "M880 437 L1085 437 L1085 1302 L880 1302",
      "scaled target-month context", 890, 421
    ),
    svg_arrow(600, 510, 600, 620),
    svg_arrow(600, 845, 600, 970),
    svg_arrow(600, 1115, 600, 1235),
    if (identical(objective, "hurdle")) {
      paste0(
        svg_path_arrow("M310 1635 L310 1685 L500 1745"),
        svg_path_arrow("M890 1635 L890 1685 L700 1745")
      )
    } else {
      svg_arrow(600, 1635, 600, 1745)
    },
    svg_arrow(600, 1870, 600, 1980)
  )
  svg_document(
    body, "Detailed selected neural model", height = 2190, width = 1200,
    id_suffix = "selected_model"
  )
}


# ------------------------------------------------------------------------------
# UI helpers
# ------------------------------------------------------------------------------

metric_card <- function(label, value, subtitle = NULL) {
  div(
    class = "metric-card",
    div(class = "metric-label", label),
    div(class = "metric-value", value),
    if (!is.null(subtitle)) div(class = "metric-sub", subtitle)
  )
}

css <- "
body{background:#f4f7fb;font-family:system-ui,-apple-system,BlinkMacSystemFont,'Segoe UI',sans-serif}
.navbar{background:#10243f;border:0;box-shadow:0 2px 10px rgba(0,0,0,.18)}
.navbar-default .navbar-brand{color:#fff!important;font-weight:700}
.navbar-default .navbar-nav>li>a{color:#cbd5e1!important}
.navbar-default .navbar-nav>.active>a,.navbar-default .navbar-nav>li>a:hover{color:#fff!important;background:rgba(255,255,255,.08)!important}
.well{background:#fff;border:1px solid #e2e8f0;border-radius:12px;box-shadow:0 2px 8px rgba(15,23,42,.04)}
h2,h3{color:#17365d;font-weight:700}
h4{color:#334155;font-weight:650}
.info,.good,.warn,.bad{padding:11px 14px;border-radius:8px;margin:8px 0}
.info{background:#eff6ff;border-left:4px solid #3b82f6}
.good{background:#ecfdf5;border-left:4px solid #10b981}
.warn{background:#fffbeb;border-left:4px solid #f59e0b}
.bad{background:#fef2f2;border-left:4px solid #ef4444}
.metric-card{background:#fff;border:1px solid #e2e8f0;border-radius:10px;padding:12px;text-align:center;margin-bottom:8px}
.metric-label{font-size:10px;text-transform:uppercase;color:#64748b;font-weight:700;letter-spacing:.04em}
.metric-value{font-size:20px;color:#0f172a;font-weight:750}
.metric-sub{font-size:10px;color:#94a3b8}
.db{background:#fff;border:1px solid #e2e8f0;border-radius:10px;padding:15px 18px;margin:10px 0;line-height:1.65}
.model-equation-card{
  background:#f8fafc;
  border:1px solid #cbd5e1;
  border-left:4px solid #475569;
  border-radius:10px;
  padding:14px 18px;
  margin:12px 0 16px 0;
  overflow-x:auto;
}
.model-equation-card h4{
  margin-top:0;
  margin-bottom:8px;
}
.model-equation-display{
  font-size:1.08em;
  overflow-x:auto;
  padding:2px 0;
}
.model-equation-note{
  margin:8px 0 0 0;
  line-height:1.55;
  color:#334155;
}
.model-equation-card-numeric{
  background:#f0fdf4;
  border-color:#bbf7d0;
  border-left-color:#166534;
}
.model-parameter-table-wrap{
  overflow-x:auto;
  margin-top:12px;
  max-height:360px;
  overflow-y:auto;
}
.model-parameter-table{
  margin-bottom:0;
  font-size:12px;
}
.model-parameter-table th{
  white-space:nowrap;
  position:sticky;
  top:0;
  background:#f8fafc;
  z-index:1;
}
.model-parameter-table td{
  vertical-align:top;
}

pre{background:#111827;color:#e5e7eb;border-radius:8px;padding:12px}
.control-label{font-weight:650;color:#334155}
.shiny-input-container{margin-bottom:12px}
.selectize-control.multi .selectize-input>div{border-radius:12px}
.btn-xs{font-size:11px}
.data-presentation-tabs .nav-tabs{
  margin-top:8px;
  margin-bottom:0;
  border-bottom:1px solid #cbd5e1;
}
.data-presentation-tabs .nav-tabs>li>a{
  font-weight:650;
  padding:10px 13px;
}
.data-presentation-tabs .tab-content{
  padding-top:8px;
}
.data-presentation-tabs .text-muted{
  font-size:12px;
  line-height:1.45;
  min-height:34px;
}
.deep-hero{
  background:linear-gradient(135deg,#0f172a 0%,#123b55 56%,#0f766e 100%);
  color:#f8fafc;
  border-radius:14px;
  padding:18px 20px;
  margin:0 0 16px 0;
  box-shadow:0 10px 28px rgba(15,23,42,.16);
}
.deep-hero h3{margin:0 0 6px 0;color:#fff}
.deep-hero p{margin:0;color:#dbeafe;line-height:1.55}
.deep-metric-grid{
  display:grid;
  grid-template-columns:repeat(auto-fit,minmax(145px,1fr));
  gap:10px;
  margin:12px 0 16px 0;
}
.deep-metric{
  background:#fff;
  border:1px solid #dbe5ee;
  border-top:4px solid #0f766e;
  border-radius:10px;
  padding:11px 13px;
  box-shadow:0 3px 10px rgba(15,23,42,.06);
}
.deep-metric-label{
  color:#64748b;
  font-size:11px;
  font-weight:700;
  letter-spacing:.04em;
  text-transform:uppercase;
}
.deep-metric-value{
  color:#0f172a;
  font-size:22px;
  font-weight:750;
  margin-top:3px;
}
.deep-diagram-shell{
  width:100%;
  overflow:visible;
  background:#f8fafc;
  border:0;
  border-radius:0;
  padding:18px;
  margin:0;
  box-sizing:border-box;
}
.deep-diagram-shell svg{
  display:block;
  width:100%;
  min-width:0;
  height:auto;
  margin:0 auto;
}
.deep-svg-viewer{
  width:100%;
  margin:12px 0 16px 0;
  border:1px solid #b9cbd8;
  border-radius:14px;
  background:#fff;
  box-shadow:0 7px 22px rgba(15,23,42,.08);
  overflow:hidden;
}
.deep-svg-toolbar{
  display:flex;
  align-items:center;
  justify-content:space-between;
  gap:18px;
  padding:11px 15px;
  background:#eef6f7;
  border-bottom:1px solid #cbd5e1;
}
.deep-svg-zoom-control{
  display:flex;
  align-items:center;
  gap:10px;
  min-width:330px;
}
.deep-svg-zoom-label{
  margin:0;
  color:#0b2545;
  font-weight:750;
}
.deep-svg-zoom-range{
  width:220px;
  accent-color:#116466;
  cursor:pointer;
}
.deep-svg-zoom-value{
  display:inline-block;
  min-width:48px;
  color:#0b2545;
  font-weight:800;
  font-variant-numeric:tabular-nums;
}
.deep-svg-viewer-hint{
  color:#475569;
  font-size:12px;
  text-align:right;
}
.deep-svg-viewport{
  position:relative;
  width:100%;
  height:720px;
  min-height:520px;
  overflow:auto;
  background:linear-gradient(180deg,#f8fafc,#edf7f6);
  cursor:grab;
  overscroll-behavior:contain;
  scrollbar-gutter:stable both-edges;
  touch-action:none;
}
.deep-svg-viewport.is-dragging{
  cursor:grabbing;
  user-select:none;
}
.deep-svg-viewport:focus-visible{
  outline:3px solid rgba(37,99,235,.35);
  outline-offset:-3px;
}
.deep-svg-stage{
  min-width:0;
  margin:0 auto;
  transform-origin:top center;
}
.deep-svg-stage .deep-diagram-shell{
  width:100%;
}
.diagram-guide{
  background:#f8fafc;
  border-left:4px solid #0f766e;
  border-radius:8px;
  padding:12px 15px;
  margin:12px 0;
  line-height:1.55;
}
.deep-config-table td:first-child{font-weight:700;color:#334155}
.deep-sidebar-section{
  border-top:1px solid #dbe5ee;
  padding-top:10px;
  margin-top:12px;
}
@media(max-width:767px){
  .deep-svg-toolbar{align-items:flex-start;flex-direction:column;gap:7px}
  .deep-svg-zoom-control{min-width:0;width:100%}
  .deep-svg-zoom-range{width:100%}
  .deep-svg-viewer-hint{text-align:left}
  .deep-svg-viewport{height:620px;min-height:460px}
}

"

ui <- fluidPage(
  tags$head(tags$style(HTML(css))),

  navbarPage(
    "Deep Learning Rainfall Prediction v7",
    id = "nav",

    # ------------------------------------------------------------------------
    # Data
    # ------------------------------------------------------------------------
    tabPanel(
      "Data",
      icon = icon("database"),
      sidebarLayout(
        sidebarPanel(
          width = 3,

          h4("1. Data source"),
          radioButtons(
            "data_source", NULL,
            choices = c(
              "Sample data" = "sample",
              "Upload CSV / Excel" = "file"
            ),
            selected = "sample"
          ),

          conditionalPanel(
            "input.data_source == 'sample'",
            selectInput(
              "climate", "Climate regime",
              c("temperate", "tropical", "arid", "monsoon")
            ),
            sliderInput("years", "Years", min = 8, max = 35, value = 18),
            numericInput("sample_seed", "Seed", 42, min = 1),

            h5("External regressors"),
            checkboxGroupInput(
              "sample_external_cols",
              NULL,
              choices = c(
                "Temperature" = "temperature",
                "Pressure" = "pressure",
                "Humidity proxy" = "humidity_proxy",
                "ENSO index" = "enso_index",
                "NAO index" = "nao_index"
              ),
              selected = c(
                "temperature", "pressure", "humidity_proxy",
                "enso_index", "nao_index"
              )
            ),
            fluidRow(
              column(
                6,
                actionButton(
                  "sample_select_all_xreg", "Select all",
                  class = "btn-default btn-xs btn-block"
                )
              ),
              column(
                6,
                actionButton(
                  "sample_clear_xreg", "Clear",
                  class = "btn-default btn-xs btn-block"
                )
              )
            )
          ),

          conditionalPanel(
            "input.data_source == 'file'",

            fileInput(
              "data_file",
              "Monthly data file",
              accept = c(".csv", ".xlsx", ".xls")
            ),

            uiOutput("source_file_format_controls"),
            uiOutput("column_selector")
          ),

          hr(),
          h4("2. Temporal evaluation"),
          sliderInput("test_n", "Final holdout months", 6, 36, 12),
          sliderInput("val_n", "Training-validation months", 6, 24, 12),
          sliderInput("future_h", "Future horizon (months)", 3, 48, 12),

          hr(),
          h4("3. External-regressor assumptions"),
          selectInput(
            "xreg_eval_mode",
            "Holdout evaluation",
            choices = c(
              "Operational: future regressors not observed" = "scenario",
              "Conditional: use observed holdout regressors" = "observed"
            ),
            selected = "scenario"
          ),

          selectInput(
            "xreg_fallback_strategy",
            "Fallback when future regressors are unavailable",
            choices = c(
              "Monthly climatology (recommended)" = "climatology",
              "Repeat most recent 12 months" = "seasonal_last",
              "Carry last observed value forward" = "last",
              "Historical mean" = "mean"
            ),
            selected = "climatology"
          ),

          fileInput(
            "future_xreg_file",
            "Future external scenario CSV (optional)",
            accept = ".csv"
          ),

          div(
            class = "info",
            "Only regressors selected above are used downstream. ",
            "An uploaded scenario overrides the fallback strategy for those selected variables."
          ),

          hr(),
          h4("4. Forecast uncertainty"),
          checkboxInput(
            "bootstrap_pi",
            "Bootstrap classical 95% intervals when supported",
            TRUE
          ),

          uiOutput("config_dirty_status"),

          actionButton(
            "load_data", "Apply data configuration",
            class = "btn-primary btn-block",
            icon = icon("check")
          )
        ),

        mainPanel(
          width = 9,

          h3("Data configuration & audit"),

          div(
            class = "data-presentation-tabs",

            tabsetPanel(
              id = "data_presentation_tab",
              type = "tabs",

              tabPanel(
                "Overview",
                icon = icon("info-circle"),
                br(),

                uiOutput("source_status"),
                uiOutput("data_status"),

                div(
                  class = "info",
                  tags$b("How to use this section: "),
                  "configure the data from the unchanged menu on the left, press ",
                  tags$em("Apply data configuration"),
                  ", then use the tabs above to audit the source, applied modelling dataset, ",
                  "target split, selected external regressors and package environment."
                ),

                br(),

                fluidRow(
                  column(
                    4,
                    div(
                      class = "db",
                      h4(icon("columns"), " Source & Roles"),
                      p(
                        "Inspect imported column types, numeric/date coercibility, ",
                        "and the modelling role assigned to every source variable."
                      )
                    )
                  ),
                  column(
                    4,
                    div(
                      class = "db",
                      h4(icon("table"), " Applied Dataset"),
                      p(
                        "Inspect the exact monthly table used by the forecasting pipeline ",
                        "after Date, target and external-regressor selections are applied."
                      )
                    )
                  ),
                  column(
                    4,
                    div(
                      class = "db",
                      h4(icon("chart-line"), " Target & Split"),
                      p(
                        "Audit the target distribution and the chronological ",
                        "training/final-holdout partition before interpreting model results."
                      )
                    )
                  )
                ),

                fluidRow(
                  column(
                    6,
                    div(
                      class = "db",
                      h4(icon("project-diagram"), " External Regressors"),
                      p(
                        "Review only the regressors selected in the left menu, ",
                        "including association, collinearity and operational fallback assumptions."
                      )
                    )
                  ),
                  column(
                    6,
                    div(
                      class = "db",
                      h4(icon("cogs"), " Environment"),
                      p(
                        "Check installed package versions and which compatibility backend ",
                        "is active before reproducing or sharing an analysis."
                      )
                    )
                  )
                )
              ),

              tabPanel(
                "Source & Roles",
                icon = icon("columns"),
                br(),

                div(
                  class = "info",
                  tags$b("Source audit: "),
                  "this tab describes the data before modelling. ",
                  "Use it to verify parsing and variable-role assignments before relying on downstream results."
                ),

                br(),

                fluidRow(
                  column(
                    6,
                    h4("Source-column profile"),
                    p(
                      class = "text-muted",
                      "Imported class, missingness, uniqueness, numeric coercibility, ",
                      "date parseability and suggested role."
                    ),
                    DT::DTOutput("source_profile_dt")
                  ),
                  column(
                    6,
                    h4("Current modelling roles"),
                    p(
                      class = "text-muted",
                      "Each source variable is explicitly classified as Date, Target, ",
                      "External regressor or Excluded."
                    ),
                    DT::DTOutput("role_assignment_dt")
                  )
                )
              ),

              tabPanel(
                "Dataset",
                icon = icon("table"),
                br(),

                div(
                  class = "info",
                  tags$b("Applied modelling dataset: "),
                  "this is the exact monthly table used downstream after the current ",
                  "Date, target and external-regressor configuration has been applied."
                ),

                br(),

                DT::DTOutput("raw_data_table")
              ),

              tabPanel(
                "Target & Split",
                icon = icon("chart-line"),
                br(),

                div(
                  class = "info",
                  tags$b("Temporal audit: "),
                  "the split is chronological. Training observations precede the untouched ",
                  "final holdout, so the graph should be checked before model fitting."
                ),

                br(),

                plotOutput("data_plot", height = 360),

                hr(),

                h4("Target summary"),
                fluidRow(
                  column(
                    7,
                    tableOutput("data_summary")
                  ),
                  column(
                    5,
                    div(
                      class = "db",
                      h4("Interpretation"),
                      p(
                        "The target summary reports location, spread, tail quantiles, ",
                        "coefficient of variation, zero-rainfall frequency and total rainfall."
                      ),
                      p(
                        "Large skewness, many zero months or extreme CV values should be ",
                        "considered when choosing transformations, metrics and forecast distributions."
                      )
                    )
                  )
                )
              ),

              tabPanel(
                "External Regressors",
                icon = icon("project-diagram"),
                br(),

                uiOutput("external_selection_status"),

                div(
                  class = "info",
                  tags$b("Selection rule: "),
                  "only regressors selected in the left-hand Data menu are included here ",
                  "and propagated to eligible downstream models."
                ),

                br(),

                h4("Selected-regressor audit"),
                DT::DTOutput("selected_regressor_audit_dt"),

                hr(),

                h4("Regressor time-series view"),
                plotOutput("external_plot", height = 340)
              ),

              tabPanel(
                "Environment",
                icon = icon("cogs"),
                br(),

                div(
                  class = "info",
                  tags$b("Reproducibility environment: "),
                  "record these versions when exporting or sharing an analysis."
                ),

                br(),

                verbatimTextOutput("package_status")
              )
            )
          )
        )
      )
    ),

    # ------------------------------------------------------------------------
    # Detailed data tables
    # ------------------------------------------------------------------------
    tabPanel(
      "Data Tables",
      icon = icon("table"),
      fluidPage(
        h3("Detailed tabular data explorer"),
        div(
          class = "info",
          "Every table is searchable and sortable. Use the Copy/CSV buttons to export the currently displayed table. ",
          "Plots remain available elsewhere, but the numerical audit trail is presented here explicitly."
        ),
        tabsetPanel(
          tabPanel(
            "Monthly records",
            br(),
            DT::DTOutput("records_table")
          ),
          tabPanel(
            "Dictionary",
            br(),
            DT::DTOutput("dictionary_table")
          ),
          tabPanel(
            "Quality & split",
            br(),
            h4("Data-quality checks"),
            DT::DTOutput("quality_table"),
            hr(),
            h4("Training / holdout split"),
            DT::DTOutput("split_table")
          ),
          tabPanel(
            "Target summary",
            br(),
            DT::DTOutput("target_descriptive_dt")
          ),
          tabPanel(
            "Monthly climatology",
            br(),
            DT::DTOutput("monthly_climatology_dt")
          ),
          tabPanel(
            "Annual summary",
            br(),
            DT::DTOutput("annual_summary_dt")
          ),
          tabPanel(
            "External regressors",
            br(),
            h4("Selection audit"),
            DT::DTOutput("external_selection_audit_dt"),
            hr(),
            h4("Selected-regressor diagnostics"),
            div(
              class = "warn",
              "Only selected regressors are analysed and passed downstream. ",
              "Correlations and VIF values are descriptive diagnostics only and do not establish causal effects."
            ),
            DT::DTOutput("external_regressor_dt")
          ),
          tabPanel(
            "Extreme months",
            br(),
            DT::DTOutput("extreme_events_dt")
          ),
          tabPanel(
            "Future scenario",
            br(),
            div(
              class = "info",
              "If the uploaded CSV contains a date/Date/ds/month column, the app aligns selected regressors by month. ",
              "Without a date column, rows are interpreted in forecast-horizon order."
            ),
            DT::DTOutput("future_scenario_dt")
          ),
          tabPanel(
            "Packages",
            br(),
            DT::DTOutput("package_table_dt")
          )
        )
      )
    ),

    # ------------------------------------------------------------------------
    # Statistics / EDA
    # ------------------------------------------------------------------------
    tabPanel(
      "Statistics",
      icon = icon("chart-line"),
      sidebarLayout(
        sidebarPanel(
          width = 3,
          h4("Statistical analysis controls"),

          selectInput(
            "stats_alpha",
            "Significance level (alpha)",
            choices = c(
              "0.01" = 0.01,
              "0.05" = 0.05,
              "0.10" = 0.10
            ),
            selected = 0.05
          ),

          selectInput(
            "stats_boot_reps",
            "Year-block bootstrap replicates",
            choices = c(
              "250 (fast)" = 250,
              "500" = 500,
              "1000 (more stable)" = 1000
            ),
            selected = 500
          ),

          sliderInput(
            "stats_max_lag",
            "Dependence diagnostics: maximum lag",
            min = 12,
            max = 60,
            value = 36,
            step = 12
          ),

          selectInput(
            "stats_extreme_prob",
            "Primary extreme threshold",
            choices = c(
              "90th percentile" = 0.90,
              "95th percentile" = 0.95,
              "99th percentile" = 0.99
            ),
            selected = 0.95
          ),

          actionButton(
            "run_stats",
            "Recompute statistics",
            class = "btn-primary btn-block",
            icon = icon("calculator")
          ),

          br(),
          uiOutput("stats_status"),

          div(
            class = "info",
            tags$b("Inference principles"),
            tags$ul(
              tags$li("Annual trend tests use complete 12-month years only."),
              tags$li("Monthly mean CIs resample whole years, preserving within-year seasonality."),
              tags$li("Pairwise month tests use paired Wilcoxon tests with Holm multiplicity correction."),
              tags$li("ADF/PP and KPSS have opposite null hypotheses and should be interpreted jointly."),
              tags$li("Change-point and lag scans are exploratory when serial dependence is strong.")
            )
          )
        ),

        mainPanel(
          width = 9,
          h3("Advanced exploratory & inferential statistics"),

          tabsetPanel(
            id = "stats_subtab",

            tabPanel(
              "Overview",
              br(),
              DT::DTOutput("stats_overview_dt"),
              hr(),
              uiOutput("stats_interpretation")
            ),

            tabPanel(
              "Seasonality",
              br(),
              fluidRow(
                column(6, plotOutput("stl_plot", height = 320)),
                column(6, plotOutput("monthly_plot", height = 320))
              ),
              hr(),
              h4("Monthly climatology with year-block bootstrap confidence intervals"),
              plotOutput("monthly_ci_plot", height = 320),
              DT::DTOutput("monthly_stats_dt"),
              hr(),
              h4("Post-hoc month comparisons"),
              div(
                class = "info",
                "All 66 month-pair comparisons use paired Wilcoxon signed-rank tests across complete years. ",
                "P-values are adjusted with Holm's method. Rank-biserial effect size is positive when Month 1 tends to exceed Month 2."
              ),
              plotOutput("season_pairwise_plot", height = 430),
              DT::DTOutput("season_pairwise_dt")
            ),

            tabPanel(
              "Trend & Change",
              br(),
              plotOutput("annual_trend_plot", height = 360),
              hr(),
              DT::DTOutput("trend_change_dt"),
              div(
                class = "warn",
                "Pettitt is used as an exploratory single-change-point screen. ",
                "Its nominal p-value can be distorted by serial dependence; interpret it jointly with trend and residual diagnostics."
              )
            ),

            tabPanel(
              "Stationarity & Dependence",
              br(),
              fluidRow(
                column(6, plotOutput("acf_pacf_plot", height = 360)),
                column(6, plotOutput("spectrum_plot", height = 360))
              ),
              hr(),
              h4("Unit-root / stationarity tests"),
              DT::DTOutput("stationarity_dt"),
              h4("Differencing recommendations"),
              DT::DTOutput("differencing_dt"),
              h4("Autocorrelation & Ljung-Box diagnostics"),
              DT::DTOutput("dependence_dt")
            ),

            tabPanel(
              "Distribution & Extremes",
              br(),
              fluidRow(
                column(6, plotOutput("distribution_plot", height = 320)),
                column(6, plotOutput("extreme_timeline_plot", height = 320))
              ),
              hr(),
              h4("Distribution summary"),
              DT::DTOutput("distribution_stats_dt"),
              h4("Threshold exceedance summary"),
              DT::DTOutput("extreme_threshold_dt")
            ),

            tabPanel(
              "External Associations",
              br(),
              div(
                class = "info",
                "Raw associations are shown alongside season-and-linear-trend adjusted associations. ",
                "Adjusted p-values use Holm correction across selected regressors. ",
                "Positive lead-lag values mean the regressor is compared with rainfall occurring that many months later; lag scans are exploratory."
              ),
              DT::DTOutput("external_stats_dt"),
              hr(),
              plotOutput("external_lag_plot", height = 420)
            )
          )
        )
      )
    ),

    # ------------------------------------------------------------------------
    # Leakage-safe features
    # ------------------------------------------------------------------------
    tabPanel(
      "Features",
      icon = icon("wrench"),
      fluidPage(
        h3("Leakage-safe target-derived features"),
        div(
          class = "warn",
          tags$b("Important: "),
          "These features are computed strictly from prior target values and are used for exploration only. ",
          "They are not fed into SARIMAX/Prophet/torch future xreg matrices because future target-derived features ",
          "would otherwise require unavailable future rainfall and can leak the held-out target."
        ),
        plotOutput("feature_cor_plot", height = 420),
        hr(),
        h4("Feature preview"),
        tableOutput("feature_preview")
      )
    ),

    # ------------------------------------------------------------------------
    # Benchmarks
    # ------------------------------------------------------------------------
    tabPanel(
      "Benchmarks",
      icon = icon("flag-checkered"),
      fluidPage(
        h3("Automatic benchmark models"),
        div(
          class = "info",
          "Seasonal naïve is the minimum benchmark: a sophisticated model should usually demonstrate positive skill against it."
        ),
        h4("Benchmark equations — symbolic and fitted numerical form"),
        uiOutput("benchmark_equations"),
        tableOutput("benchmark_table"),
        hr(),
        plotOutput("benchmark_test_plot", height = 340),
        hr(),
        plotOutput("benchmark_future_plot", height = 320)
      )
    ),

    # ------------------------------------------------------------------------
    # SARIMA
    # ------------------------------------------------------------------------
    tabPanel(
      "SARIMA",
      icon = icon("wave-square"),
      sidebarLayout(
        sidebarPanel(
          width = 3,
          checkboxInput("arima_auto", "Automatic ARIMA order selection", TRUE),
          checkboxInput("arima_exhaustive", "Exhaustive search (slower)", FALSE),

          conditionalPanel(
            "!input.arima_auto",
            fluidRow(
              column(4, numericInput("p", "p", 1, min = 0, max = 6)),
              column(4, numericInput("d", "d", 0, min = 0, max = 2)),
              column(4, numericInput("q", "q", 1, min = 0, max = 6))
            ),
            fluidRow(
              column(4, numericInput("P", "P", 1, min = 0, max = 3)),
              column(4, numericInput("D", "D", 1, min = 0, max = 2)),
              column(4, numericInput("Q", "Q", 1, min = 0, max = 3))
            )
          ),

          checkboxInput("arima_xreg", "Use external regressors (SARIMAX)", TRUE),
          actionButton(
            "fit_arima", "Fit SARIMA/SARIMAX",
            class = "btn-primary btn-block", icon = icon("play")
          )
        ),
        mainPanel(
          width = 9,
          h3("SARIMA / SARIMAX"),
          uiOutput("arima_status"),
          uiOutput("arima_equation"),
          fluidRow(
            column(3, uiOutput("arima_rmse")),
            column(3, uiOutput("arima_mase")),
            column(3, uiOutput("arima_smape")),
            column(3, uiOutput("arima_cov"))
          ),
          plotOutput("arima_plot", height = 340),
          hr(),
          verbatimTextOutput("arima_summary")
        )
      )
    ),

    # ------------------------------------------------------------------------
    # Prophet
    # ------------------------------------------------------------------------
    tabPanel(
      "Prophet",
      icon = icon("project-diagram"),
      sidebarLayout(
        sidebarPanel(
          width = 3,
          uiOutput("prophet_availability"),
          selectInput("prophet_growth", "Growth", c("linear", "flat")),
          sliderInput(
            "cp_prior", "Changepoint prior scale",
            min = 0.001, max = 0.5, value = 0.05, step = 0.005
          ),
          sliderInput(
            "season_prior", "Seasonality prior scale",
            min = 0.1, max = 20, value = 10, step = 0.1
          ),
          checkboxInput("prophet_xreg", "Use external regressors", TRUE),
          actionButton(
            "fit_prophet", "Fit Prophet",
            class = "btn-primary btn-block", icon = icon("play")
          )
        ),
        mainPanel(
          width = 9,
          h3("Prophet"),
          uiOutput("prophet_status"),
          uiOutput("prophet_equation"),
          tableOutput("prophet_metrics"),
          plotOutput("prophet_plot", height = 340)
        )
      )
    ),

    # ------------------------------------------------------------------------
    # Deep learning
    # ------------------------------------------------------------------------
    tabPanel(
      "Deep Learning",
      icon = icon("brain"),
      sidebarLayout(
        sidebarPanel(
          width = 3,
          uiOutput("torch_availability"),

          h4("Rainfall-aware network"),
          selectInput(
            "deep_preset", "Configuration preset",
            choices = c(
              "Small monthly dataset" = "small",
              "Balanced (recommended)" = "balanced",
              "Higher capacity" = "capacity"
            ),
            selected = "balanced"
          ),
          actionButton(
            "apply_deep_preset", "Apply preset",
            class = "btn-default btn-block", icon = icon("sliders-h")
          ),

          selectInput("deep_cell", "Recurrent cell", c("LSTM", "GRU", "RNN"), selected = "LSTM"),
          selectInput(
            "deep_objective", "Rainfall objective",
            choices = c(
              "Wet/dry + positive amount (recommended)" = "hurdle",
              "Continuous amount only" = "amount"
            ),
            selected = "hurdle"
          ),
          conditionalPanel(
            "input.deep_objective == 'hurdle'",
            numericInput(
              "deep_wet_threshold", "Wet-month threshold",
              value = 1, min = 0, step = 0.5
            ),
            sliderInput(
              "deep_occurrence_weight", "Occurrence-loss weight",
              min = 0.1, max = 2, value = 0.5, step = 0.1
            )
          ),
          checkboxInput("deep_log", "log1p target transform", TRUE),

          div(class = "deep-sidebar-section", h5("Architecture")),
          sliderInput("deep_lookback", "Lookback months", 3, 36, 12),
          sliderInput("deep_hidden", "Hidden units", 8, 128, 32, step = 8),
          sliderInput("deep_layers", "Recurrent layers", 1, 3, 1),
          checkboxInput("deep_attention", "Temporal attention readout", TRUE),
          checkboxInput("deep_bidirectional", "Bidirectional encoder (past window only)", FALSE),
          sliderInput("deep_dropout", "Dropout", 0, 0.5, 0.15, step = 0.05),

          div(class = "deep-sidebar-section", h5("Optimization")),
          selectInput(
            "deep_loss", "Amount loss",
            choices = c(
              "Huber / smooth-L1 (recommended)" = "huber",
              "Mean squared error" = "mse",
              "Mean absolute error" = "mae"
            ),
            selected = "huber"
          ),
          selectInput(
            "deep_batch_size", "Mini-batch size",
            choices = c(8, 16, 32, 64), selected = 16
          ),
          sliderInput(
            "deep_validation_fraction", "Internal validation fraction",
            min = 0.10, max = 0.30, value = 0.15, step = 0.05
          ),
          sliderInput("deep_epochs", "Max epochs", 30, 500, 220, step = 10),
          sliderInput("deep_patience", "Early-stopping patience", 5, 60, 25),
          numericInput("deep_lr", "Learning rate", 0.001, min = 0.00005, step = 0.0001),
          numericInput("deep_weight_decay", "AdamW weight decay", 0.001, min = 0, step = 0.0001),
          numericInput("deep_gradient_clip", "Gradient clipping norm", 1, min = 0.1, step = 0.1),
          selectInput(
            "deep_device", "Compute device",
            choices = c(
              "Safe automatic (CPU)" = "auto",
              "CPU" = "cpu",
              "CUDA GPU (advanced)" = "cuda"
            ),
            selected = "auto"
          ),
          numericInput("deep_seed", "Seed", 42, min = 1),
          uiOutput("deep_configuration_advice"),
          actionButton(
            "fit_deep", "Train rainfall network",
            class = "btn-success btn-block", icon = icon("play")
          ),

          div(class = "deep-sidebar-section", h5("Deep rolling validation")),
          sliderInput("deep_cv_folds", "Deep CV origins", 3, 8, 4),
          sliderInput("deep_cv_h", "Deep CV horizon", 1, 12, 3),
          sliderInput("deep_cv_initial", "Minimum history", 36, 180, 72, step = 12),
          actionButton(
            "run_deep_cv", "Run deep rolling CV",
            class = "btn-primary btn-block", icon = icon("sync-alt")
          )
        ),
        mainPanel(
          width = 9,
          div(
            class = "deep-hero",
            h3("Deep Learning Rainfall Prediction System"),
            p(
              "A leakage-safe recurrent forecasting laboratory designed for intermittent monthly rainfall, ",
              "with occurrence/amount modelling, temporal attention, conformal uncertainty and rolling-origin validation."
            )
          ),
          uiOutput("deep_status"),
          uiOutput("deep_error_panel"),
          uiOutput("deep_metric_cards"),

          tabsetPanel(
            id = "deep_subtab",

            tabPanel(
              "Forecast Performance",
              br(),
              uiOutput("deep_equation"),
              h4("Amount forecast metrics"),
              tableOutput("deep_metrics"),
              h4("Wet/dry occurrence metrics"),
              tableOutput("deep_event_metrics"),
              uiOutput("deep_event_metrics_note"),
              fluidRow(
                column(6, plotOutput("deep_test_plot", height = 310)),
                column(6, plotOutput("deep_future_plot", height = 310))
              ),
              hr(),
              h4("Future neural forecast table"),
              downloadButton(
                "download_deep_future_csv",
                "Download future forecast CSV"
              ),
              br(), br(),
              tableOutput("deep_future_table")
            ),

            tabPanel(
              "Training Diagnostics",
              br(),
              uiOutput("deep_generalization_ui"),
              fluidRow(
                column(7, plotOutput("deep_loss_plot", height = 340)),
                column(5, tableOutput("deep_training_summary"))
              ),
              hr(),
              DT::DTOutput("deep_training_history_dt")
            ),

            tabPanel(
              "Architecture",
              br(),
              tabsetPanel(
                tabPanel(
                  "Pipeline overview",
                  br(),
                  downloadButton("download_deep_pipeline_svg", "Download SVG"),
                  uiOutput("deep_pipeline_svg_ui"),
                  div(
                    class = "diagram-guide",
                    tags$b("Diagram guide: "),
                    "the final holdout is isolated before preprocessing. Scaling is fitted only on each training history, ",
                    "and the final operational forecast is produced only after the untouched holdout audit."
                  )
                ),
                tabPanel(
                  "Forecast architecture pipeline",
                  br(),
                  downloadButton("download_deep_forecast_svg", "Download SVG"),
                  uiOutput("deep_forecast_svg_ui"),
                  div(
                    class = "diagram-guide",
                    tags$b("Diagram guide: "),
                    "each forecast uses a rolling lookback window. In hurdle mode, the expected rainfall amount combines ",
                    "wet-event probability with the conditional positive-amount prediction."
                  )
                ),
                tabPanel(
                  "Detailed selected model",
                  br(),
                  downloadButton("download_deep_detailed_svg", "Download SVG"),
                  uiOutput("deep_detailed_svg_ui"),
                  div(
                    class = "diagram-guide",
                    tags$b("Diagram guide: "),
                    "the displayed dimensions and training choices come from the fitted model. The two output heads appear only ",
                    "for the rainfall-aware hurdle objective; the interval layer is calibrated from validation forecast errors."
                  ),
                  hr(),
                  h4("Learned tensors and scalers"),
                  DT::DTOutput("deep_parameter_dt")
                )
              )
            ),

            tabPanel(
              "Attention",
              br(),
              div(
                class = "info",
                "Attention weights describe which positions in the past lookback window receive more weight for each recursive forecast step. ",
                "They are an internal model diagnostic, not causal feature importance."
              ),
              plotOutput("deep_attention_plot", height = 430)
            ),

            tabPanel(
              "Deep Rolling CV",
              br(),
              uiOutput("deep_cv_status"),
              tableOutput("deep_cv_summary"),
              plotOutput("deep_cv_plot", height = 350),
              hr(),
              DT::DTOutput("deep_cv_errors_dt")
            )
          )
        )
      )
    ),

    # ------------------------------------------------------------------------
    # Rolling CV
    # ------------------------------------------------------------------------
    tabPanel(
      "Rolling CV",
      icon = icon("sync-alt"),
      sidebarLayout(
        sidebarPanel(
          width = 3,
          sliderInput("cv_folds", "Origins / folds", 6, 24, 12),
          sliderInput("cv_h", "Forecast horizon per origin", 1, 12, 6),
          sliderInput("cv_initial", "Minimum initial months", 36, 120, 60, step = 12),
          actionButton(
            "run_cv", "Run rolling-origin CV",
            class = "btn-primary btn-block", icon = icon("play")
          ),
          div(
            class = "info",
            "Rolling CV is restricted to the training partition, preserving the final holdout as an untouched audit set. DM tests are reported only for 1-step errors across rolling origins."
          )
        ),
        mainPanel(
          width = 9,
          h3("Training-only rolling-origin validation"),
          tableOutput("cv_summary"),
          hr(),
          plotOutput("cv_plot", height = 330),
          hr(),
          h4("Diebold-Mariano vs seasonal naïve (h = 1)"),
          tableOutput("dm_table")
        )
      )
    ),

    # ------------------------------------------------------------------------
    # Diagnostics
    # ------------------------------------------------------------------------
    tabPanel(
      "Diagnostics",
      icon = icon("stethoscope"),
      sidebarLayout(
        sidebarPanel(
          width = 3,

          h4("Diagnostic controls"),

          uiOutput("diag_model_ui"),

          selectInput(
            "diag_alpha",
            "Diagnostic alpha",
            choices = c(
              "0.01" = 0.01,
              "0.05" = 0.05,
              "0.10" = 0.10
            ),
            selected = 0.05
          ),

          sliderInput(
            "diag_max_lag",
            "Maximum residual lag",
            min = 6,
            max = 48,
            value = 24,
            step = 6
          ),

          sliderInput(
            "diag_arch_lag",
            "ARCH-LM lag order",
            min = 1,
            max = 12,
            value = 6,
            step = 1
          ),

          div(
            class = "info",
            tags$b("Priority order"),
            tags$ol(
              tags$li("Residual mean/bias"),
              tags$li("Residual autocorrelation / whiteness"),
              tags$li("Conditional variance / heteroskedasticity"),
              tags$li("Drift, seasonality and sign persistence"),
              tags$li("Distributional shape"),
              tags$li("Untouched-holdout calibration")
            )
          ),

          div(
            class = "warn",
            "Normality is not required for unbiased point forecasts. ",
            "It is mainly relevant to analytic Gaussian uncertainty assumptions. ",
            "A non-significant test never proves that an assumption is true."
          ),

          div(
            class = "info",
            tags$b("Multiplicity: "),
            "the diagnostic p-values are not adjusted as one large hypothesis-testing family. ",
            "Mean bias, Ljung-Box and ARCH-LM are treated as the primary adequacy checks; ",
            "normality, runs, drift, month effect and stationarity tests are supporting diagnostics."
          )
        ),

        mainPanel(
          width = 9,
          h3("Model adequacy & residual diagnostics"),

          uiOutput("diag_status"),

          tabsetPanel(
            id = "diagnostic_subtab",

            tabPanel(
              "Overview",
              br(),

              div(
                class = "info",
                "The overview compares all fitted models. Residual sources are labelled because ",
                "classical models generally expose model-fit residuals, whereas Prophet/deep/ensemble ",
                "diagnostics use training-validation forecast errors."
              ),

              br(),

              DT::DTOutput("diagnostic_table"),

              hr(),

              h4("Selected-model interpretation"),
              uiOutput("diagnostic_interpretation")
            ),

            tabPanel(
              "Residual Series",
              br(),

              fluidRow(
                column(
                  7,
                  plotOutput("residual_time_plot", height = 340)
                ),
                column(
                  5,
                  plotOutput("residual_vs_fitted_plot", height = 340)
                )
              ),

              hr(),

              h4("Residual summary"),
              DT::DTOutput("residual_summary_dt")
            ),

            tabPanel(
              "Autocorrelation",
              br(),

              div(
                class = "info",
                "Ljung-Box tests the joint null of no autocorrelation through the selected lag. ",
                "For ARIMA models, fitted AR/MA degrees of freedom are accounted for. ",
                "ACF/PACF reference limits are approximate."
              ),

              br(),

              plotOutput("residual_acf_pacf_plot", height = 430),

              hr(),

              DT::DTOutput("serial_tests_dt")
            ),

            tabPanel(
              "Variance",
              br(),

              div(
                class = "info",
                "Squared-residual Ljung-Box and ARCH-LM assess serial dependence in error magnitude. ",
                "The scale-vs-fitted LM diagnostic checks whether error variance changes with fitted rainfall level."
              ),

              br(),

              fluidRow(
                column(
                  6,
                  plotOutput("squared_residual_plot", height = 330)
                ),
                column(
                  6,
                  plotOutput("scale_location_plot", height = 330)
                )
              ),

              hr(),

              DT::DTOutput("variance_tests_dt")
            ),

            tabPanel(
              "Distribution",
              br(),

              fluidRow(
                column(
                  6,
                  plotOutput("residual_hist_plot", height = 330)
                ),
                column(
                  6,
                  plotOutput("residual_qq_plot", height = 330)
                )
              ),

              hr(),

              DT::DTOutput("distribution_tests_dt"),

              div(
                class = "warn",
                tags$b("Interpretation: "),
                "Jarque-Bera targets skewness/kurtosis and Shapiro-Wilk is an omnibus normality test. ",
                "Shapiro-Wilk is secondary here and is never used as a model-selection or deployment gate. ",
                "With large samples, minor deviations can be significant; with small samples, power is limited. ",
                "Use the plots and tail/outlier measures together with the p-values."
              )
            ),

            tabPanel(
              "Structure & Outliers",
              br(),

              fluidRow(
                column(
                  7,
                  plotOutput("residual_structure_plot", height = 350)
                ),
                column(
                  5,
                  plotOutput("residual_month_plot", height = 350)
                )
              ),

              hr(),

              DT::DTOutput("structure_tests_dt")
            ),

            tabPanel(
              "Holdout Calibration",
              br(),

              div(
                class = "good",
                tags$b("Untouched final holdout: "),
                "these diagnostics use only the final test path and are kept separate from model-fit residual tests."
              ),

              br(),

              plotOutput("actual_pred_plot", height = 350),

              hr(),

              fluidRow(
                column(
                  7,
                  plotOutput("holdout_error_plot", height = 330)
                ),
                column(
                  5,
                  plotOutput("holdout_interval_plot", height = 330)
                )
              ),

              hr(),

              DT::DTOutput("holdout_diagnostic_dt")
            )
          )
        )
      )
    ),

    # ------------------------------------------------------------------------
    # Comparison / ensemble
    # ------------------------------------------------------------------------
    tabPanel(
      "Comparison",
      icon = icon("balance-scale"),
      fluidPage(
        h3("Model comparison & leakage-safe ensemble"),
        selectInput(
          "ensemble_method",
          "Ensemble weighting",
          choices = c(
            "Validation stacking (recommended)" = "stack",
            "Validation inverse-RMSE" = "irmse",
            "Equal weights" = "equal"
          ),
          selected = "stack",
          width = "320px"
        ),
        div(
          class = "good",
          tags$b("No test-set tuning: "),
          "ensemble weights are estimated only from the training-validation window."
        ),
        h4("Holdout scorecard"),
        tableOutput("comparison_table"),
        hr(),
        h4("Decision audit table"),
        DT::DTOutput("model_decision_dt"),
        hr(),
        h4("Model ledger"),
        DT::DTOutput("model_ledger_dt"),
        hr(),
        h4("Ensemble weights"),
        DT::DTOutput("ensemble_weights_dt"),
        uiOutput("ensemble_weights_ui"),
        uiOutput("ensemble_equation"),
        hr(),
        plotOutput("comparison_test_plot", height = 360),
        hr(),
        plotOutput("comparison_future_plot", height = 340)
      )
    ),

    # ------------------------------------------------------------------------
    # Forecast decision workspace
    # ------------------------------------------------------------------------
    tabPanel(
      "Forecast",
      icon = icon("table"),
      sidebarLayout(
        sidebarPanel(
          width = 3,

          h4("Forecast controls"),

          uiOutput("forecast_model_ui"),
          uiOutput("forecast_horizon_ui"),

          selectInput(
            "forecast_history_n",
            "Historical context",
            choices = c(
              "Last 12 months" = 12,
              "Last 24 months" = 24,
              "Last 36 months" = 36,
              "Last 60 months" = 60,
              "All observations" = -1
            ),
            selected = 36
          ),

          selectInput(
            "forecast_threshold_prob",
            "Historical high-rainfall threshold",
            choices = c(
              "90th percentile" = 0.90,
              "95th percentile" = 0.95,
              "99th percentile" = 0.99
            ),
            selected = 0.95
          ),

          checkboxInput(
            "forecast_show_climatology",
            "Overlay historical monthly climatology",
            TRUE
          ),

          hr(),

          uiOutput("forecast_model_status"),

          div(
            class = "info",
            tags$b("Interpretation rule: "),
            "cross-model spread is a disagreement diagnostic, not a prediction interval. ",
            "Historical percentile/threshold flags compare point forecasts with the observed record; ",
            "they are not exceedance probabilities."
          ),

          hr(),

          downloadButton(
            "download_selected_forecast",
            "Selected forecast CSV",
            class = "btn-primary btn-block"
          ),

          downloadButton(
            "download_future",
            "All-model future CSV",
            class = "btn-info btn-block"
          ),

          downloadButton(
            "download_test",
            "All-model holdout CSV",
            class = "btn-info btn-block"
          ),

          downloadButton(
            "download_report",
            "Full report",
            class = "btn-info btn-block"
          )
        ),

        mainPanel(
          width = 9,

          h3("Forecast decision workspace"),

          tabsetPanel(
            id = "forecast_subtab",

            tabPanel(
              "Overview",
              br(),

              uiOutput("forecast_kpis"),

              hr(),

              h4("Selected model equation — symbolic and fitted numerical form"),
              uiOutput("forecast_model_equation"),

              hr(),

              plotOutput(
                "forecast_main_plot",
                height = 430
              ),

              hr(),

              h4("Interpretation"),
              uiOutput("forecast_interpretation")
            ),

            tabPanel(
              "Detailed Forecast",
              br(),

              div(
                class = "info",
                "The cumulative column is the sum of point forecasts only. ",
                "Pointwise lower/upper bounds are not summed into a cumulative prediction interval because ",
                "that would require the joint dependence structure of forecast errors."
              ),

              br(),

              DT::DTOutput("selected_future_forecast_dt"),

              hr(),

              h4("Calendar-period aggregation"),
              DT::DTOutput("forecast_period_summary_dt")
            ),

            tabPanel(
              "Seasonal Context",
              br(),

              div(
                class = "info",
                "Forecasts are compared with the historical distribution for the same calendar month. ",
                "This answers whether a future month is unusually wet/dry relative to its own season rather than relative to the entire year."
              ),

              br(),

              plotOutput(
                "forecast_climatology_plot",
                height = 410
              ),

              hr(),

              DT::DTOutput("forecast_context_dt")
            ),

            tabPanel(
              "Model Agreement",
              br(),

              div(
                class = "warn",
                tags$b("Model spread is not probabilistic uncertainty. "),
                "The range and IQR below describe disagreement among standalone fitted point forecasts; the ensemble is excluded to avoid double-counting its members. ",
                "The Low/Moderate/High label is a heuristic based on cross-model range relative to the model median."
              ),

              br(),

              plotOutput(
                "forecast_agreement_plot",
                height = 430
              ),

              hr(),

              DT::DTOutput("forecast_consensus_dt")
            ),

            tabPanel(
              "Horizon Reliability",
              br(),

              div(
                class = "info",
                "When training-only rolling-origin CV has been run, this tab shows how forecast error changes with lead time. ",
                "This is stronger evidence about horizon degradation than a single final-holdout path."
              ),

              br(),

              uiOutput("forecast_horizon_reliability_status"),

              plotOutput(
                "forecast_cv_horizon_plot",
                height = 400
              ),

              hr(),

              DT::DTOutput("forecast_cv_horizon_dt"),

              div(
                class = "warn",
                "The main rolling-CV routine covers the classical benchmark set. The Deep Learning tab now provides a dedicated ",
                "training-only rolling-origin audit for the configured torch architecture; run it before interpreting neural horizon reliability. ",
                "Prophet and the ensemble still require their own nested multi-origin validation for horizon-specific claims."
              )
            ),

            tabPanel(
              "Threshold & Risk",
              br(),

              div(
                class = "warn",
                "Threshold flags do not estimate the probability of an extreme event. ",
                "They only show whether the point forecast or its marginal 95% interval crosses an empirical historical threshold."
              ),

              br(),

              plotOutput(
                "forecast_risk_plot",
                height = 400
              ),

              hr(),

              DT::DTOutput("forecast_risk_dt")
            ),

            tabPanel(
              "Holdout Audit",
              br(),

              div(
                class = "good",
                "The final holdout remains an audit set. ",
                "This tab shows how the selected model behaved before interpreting its future trajectory."
              ),

              br(),

              plotOutput(
                "forecast_holdout_plot",
                height = 410
              ),

              hr(),

              DT::DTOutput("forecast_holdout_dt")
            ),

            tabPanel(
              "Assumptions",
              br(),

              h4("Forecast specification"),
              DT::DTOutput("forecast_assumptions_dt"),

              hr(),

              h4("Future external-regressor path used"),
              DT::DTOutput("forecast_xreg_dt"),

              div(
                class = "warn",
                tags$b("Important limitation: "),
                "future external-regressor uncertainty is not propagated through these forecast intervals. ",
                "If external variables are themselves uncertain, scenario analysis or a joint forecasting system is preferable."
              )
            ),

            tabPanel(
              "All Models",
              br(),

              h4("Future forecasts — all fitted models"),
              DT::DTOutput("future_forecast_table"),

              hr(),

              h4("Final-holdout predictions — all fitted models"),
              DT::DTOutput("test_forecast_table")
            )
          )
        )
      )
    ),

    # ------------------------------------------------------------------------
    # Conclusions
    # ------------------------------------------------------------------------
    tabPanel(
      "Conclusions",
      icon = icon("file-alt"),
      fluidPage(
        h3("Comprehensive evidence-based conclusions"),

        div(
          class = "info",
          tags$b("Purpose: "),
          "this section integrates data quality, statistical structure, model comparison, ",
          "multi-origin validation, residual adequacy, probabilistic calibration, future-forecast behaviour, ",
          "external-regressor assumptions and operational limitations. ",
          "The evidence-maturity label is a transparent decision heuristic, not a statistical probability."
        ),

        tabsetPanel(
          id = "conclusion_subtab",

          tabPanel(
            "Executive Synthesis",
            br(),
            uiOutput("conclusion_executive_ui"),
            hr(),
            h4("Readiness / evidence-maturity matrix"),
            DT::DTOutput("conclusion_readiness_dt")
          ),

          tabPanel(
            "Data & Statistical Structure",
            br(),
            uiOutput("conclusion_data_structure_ui")
          ),

          tabPanel(
            "Model Evidence",
            br(),
            uiOutput("conclusion_model_evidence_ui"),
            hr(),
            h4("Model decision evidence"),
            DT::DTOutput("conclusion_model_dt")
          ),

          tabPanel(
            "Diagnostics & Uncertainty",
            br(),
            uiOutput("conclusion_diagnostics_ui"),
            hr(),
            h4("Operational forecast-model residual tests"),
            DT::DTOutput("conclusion_residual_tests_dt"),
            hr(),
            h4("Operational forecast-model holdout calibration"),
            DT::DTOutput("conclusion_holdout_diag_dt")
          ),

          tabPanel(
            "Forecast & Operations",
            br(),
            uiOutput("conclusion_forecast_operations_ui"),
            hr(),
            h4("Future forecast summary"),
            DT::DTOutput("conclusion_forecast_dt"),
            hr(),
            h4("Cross-model forecast agreement"),
            DT::DTOutput("conclusion_agreement_dt"),
            hr(),
            h4("Forecast-time assumptions"),
            DT::DTOutput("conclusion_assumptions_dt")
          ),

          tabPanel(
            "Limitations & Actions",
            br(),
            uiOutput("conclusion_limitations_ui"),
            hr(),
            h4("Prioritized action plan"),
            DT::DTOutput("conclusion_actions_dt")
          ),

          tabPanel(
            "Evidence Matrix",
            br(),
            div(
              class = "info",
              "This table is the compact audit trail behind the narrative conclusions. ",
              "It is intended for filtering, export and review."
            ),
            br(),
            DT::DTOutput("conclusion_evidence_dt")
          )
        )
      )
    )
  )
)

# ==============================================================================
# SERVER
# ==============================================================================

server <- function(input, output, session) {
  rv <- reactiveValues(
    raw = NULL,
    source_df = NULL,
    source_date_col = NULL,
    external_candidates = character(),
    applied_signature = NULL,
    df = NULL,
    target = NULL,
    external = character(),
    train = NULL,
    test = NULL,
    features = NULL,
    stats = NULL,
    stats_detail = NULL,
    stats_signature = NULL,
    benchmarks = list(),
    sarimax = NULL,
    prophet = NULL,
    deep = NULL,
    deep_error = NULL,
    deep_cv = NULL,
    cv = NULL
  )

  # --------------------------------------------------------------------------
  # Data source inspection and column-role mapping
  # --------------------------------------------------------------------------
  output$source_file_format_controls <- renderUI({
    req(input$data_file)

    ext <- source_file_extension(
      input$data_file
    )

    if (identical(ext, "csv")) {
      return(
        tagList(
          div(
            class = "info",
            tags$b("Detected format: CSV. "),
            "Choose the delimiter and decimal mark used by the file."
          ),

          fluidRow(
            column(
              6,
              selectInput(
                "csv_separator",
                "Delimiter",
                choices = c(
                  "Comma (,)" = ",",
                  "Semicolon (;)" = ";",
                  "Tab" = "\\t"
                ),
                selected = input$csv_separator %||% ","
              )
            ),
            column(
              6,
              selectInput(
                "csv_decimal",
                "Decimal mark",
                choices = c(
                  "Dot (.)" = ".",
                  "Comma (,)" = ","
                ),
                selected = input$csv_decimal %||% "."
              )
            )
          )
        )
      )
    }

    if (ext %in% c("xlsx", "xls")) {
      if (!HAS_READXL) {
        return(
          div(
            class = "bad",
            tags$b("Excel import requires the readxl package. "),
            "Run install.packages(\"readxl\"), restart the application, ",
            "and upload the workbook again."
          )
        )
      }

      sheets <- excel_sheet_names(
        input$data_file
      )

      if (!length(sheets)) {
        return(
          div(
            class = "bad",
            "The Excel workbook could not be inspected or contains no readable worksheets."
          )
        )
      }

      current_sheet <- input$excel_sheet

      if (
        is.null(current_sheet) ||
        !(current_sheet %in% sheets)
      ) {
        current_sheet <- sheets[1]
      }

      return(
        tagList(
          div(
            class = "info",
            tags$b(
              paste0(
                "Detected format: Excel (.",
                ext,
                "). "
              )
            ),
            length(sheets),
            " worksheet(s) detected."
          ),

          selectInput(
            "excel_sheet",
            "Worksheet",
            choices = sheets,
            selected = current_sheet
          ),

          helpText(
            "The selected worksheet is imported as a rectangular table. ",
            "The first row should contain variable names; merged title/header rows ",
            "above the table should be removed in Excel before import."
          )
        )
      )
    }

    div(
      class = "bad",
      "Unsupported file format. Upload a .csv, .xlsx, or .xls file."
    )
  })

  observeEvent(
    list(
      input$data_file,
      input$csv_separator,
      input$csv_decimal,
      input$excel_sheet
    ),
    {
      req(input$data_file)

      ext <- source_file_extension(
        input$data_file
      )

      if (
        !(ext %in% c("csv", "xlsx", "xls"))
      ) {
        rv$raw <- NULL
        rv$source_df <- NULL

        showNotification(
          "Unsupported file type. Upload .csv, .xlsx, or .xls.",
          type = "error",
          duration = NULL
        )

        return()
      }

      # Dynamic controls can briefly be NULL while Shiny rebuilds their UI.
      # Safe defaults preserve existing CSV behaviour.
      csv_sep <- input$csv_separator %||% ","
      csv_dec <- input$csv_decimal %||% "."

      excel_sheet <- if (
        ext %in% c("xlsx", "xls")
      ) {
        sheets <- excel_sheet_names(
          input$data_file
        )

        if (!length(sheets)) {
          input$excel_sheet %||% NULL
        } else if (
          !is.null(input$excel_sheet) &&
          input$excel_sheet %in% sheets
        ) {
          input$excel_sheet
        } else {
          sheets[1]
        }
      } else {
        NULL
      }

      rv$raw <- tryCatch(
        read_uploaded_source(
          file_info = input$data_file,
          csv_separator = csv_sep,
          csv_decimal = csv_dec,
          excel_sheet = excel_sheet
        ),
        error = function(e) {
          showNotification(
            paste(
              source_file_type(
                input$data_file
              ),
              "read error:",
              e$message
            ),
            type = "error",
            duration = NULL
          )

          NULL
        }
      )

      rv$source_df <- rv$raw
    },
    ignoreInit = TRUE
  )

  observeEvent(input$sample_select_all_xreg, {
    updateCheckboxGroupInput(
      session,
      "sample_external_cols",
      selected = c(
        "temperature", "pressure", "humidity_proxy",
        "enso_index", "nao_index"
      )
    )
  })

  observeEvent(input$sample_clear_xreg, {
    updateCheckboxGroupInput(
      session,
      "sample_external_cols",
      selected = character()
    )
  })

  output$column_selector <- renderUI({
    req(rv$raw)

    cols <- names(rv$raw)
    guessed_date <- guess_date_column(rv$raw)

    date_selected <- input$date_col %||% guessed_date
    if (!(date_selected %in% cols)) date_selected <- guessed_date

    numeric_cols <- numeric_candidate_names(rv$raw)
    target_choices <- setdiff(numeric_cols, date_selected)

    # Keep the user's current target when still valid.
    target_selected <- input$target_col
    if (is.null(target_selected) || !(target_selected %in% target_choices)) {
      rainfall_like <- target_choices[
        grepl("rain|precip", tolower(target_choices))
      ]
      target_selected <- if (length(rainfall_like)) {
        rainfall_like[1]
      } else if (length(target_choices)) {
        target_choices[1]
      } else {
        NULL
      }
    }

    external_choices <- setdiff(
      numeric_cols,
      c(date_selected, target_selected)
    )

    selected_external <- intersect(
      input$external_cols %||% character(),
      external_choices
    )

    tagList(
      if (!length(target_choices)) {
        div(
          class = "bad",
          "No eligible numeric target column detected. For CSV, check delimiter/decimal settings; for Excel, check the selected worksheet and cell values."
        )
      },

      selectInput(
        "date_col",
        "Date column",
        choices = cols,
        selected = date_selected
      ),

      selectInput(
        "target_col",
        "Rainfall target",
        choices = target_choices,
        selected = target_selected
      ),

      selectizeInput(
        "external_cols",
        "External regressors",
        choices = external_choices,
        selected = selected_external,
        multiple = TRUE,
        options = list(
          placeholder = "Choose zero or more regressors",
          plugins = list("remove_button")
        )
      ),

      fluidRow(
        column(
          6,
          actionButton(
            "csv_select_all_xreg", "Select candidates",
            class = "btn-default btn-xs btn-block"
          )
        ),
        column(
          6,
          actionButton(
            "csv_clear_xreg", "Clear",
            class = "btn-default btn-xs btn-block"
          )
        )
      ),

      helpText(
        "Numeric-looking character columns are eligible when at least 95% of ",
        "their non-missing values can be converted to numeric. Excel date/datetime ",
        "columns imported by readxl are also supported by the monthly date parser."
      )
    )
  })

  observeEvent(input$csv_select_all_xreg, {
    req(rv$raw, input$date_col, input$target_col)

    choices <- setdiff(
      numeric_candidate_names(rv$raw),
      c(input$date_col, input$target_col)
    )

    updateSelectizeInput(
      session,
      "external_cols",
      choices = choices,
      selected = choices,
      server = TRUE
    )
  })

  observeEvent(input$csv_clear_xreg, {
    updateSelectizeInput(
      session,
      "external_cols",
      selected = character(),
      server = TRUE
    )
  })

  # --------------------------------------------------------------------------
  # Data load, validation and automatic benchmarks
  # --------------------------------------------------------------------------
  observeEvent(input$load_data, {
    withProgress(message = "Loading and validating data", value = 0.05, {
      if (input$data_source == "sample") {
        target <- "rainfall"
        external <- input$sample_external_cols %||% character()

        source <- generate_sample_data(
          years = input$years,
          seed = input$sample_seed,
          climate = input$climate,
          external = TRUE
        )

        rv$source_df <- source
        rv$source_date_col <- "date"
        rv$external_candidates <- setdiff(
          names(source),
          c("date", target)
        )

        df <- source[
          c("date", target, external),
          drop = FALSE
        ]
      } else {
        req(rv$raw, input$date_col, input$target_col)

        ext <- source_file_extension(
          input$data_file
        )

        if (!(ext %in% c("csv", "xlsx", "xls"))) {
          stop(
            "Unsupported data source. Upload .csv, .xlsx, or .xls."
          )
        }

        if (
          ext %in% c("xlsx", "xls") &&
          !HAS_READXL
        ) {
          stop(
            "Excel import requires package 'readxl'. ",
            "Install it with install.packages('readxl') and restart the app."
          )
        }

        source <- rv$raw
        target <- input$target_col
        external <- setdiff(
          input$external_cols %||% character(),
          c(input$date_col, target)
        )

        rv$source_df <- source
        rv$source_date_col <- input$date_col
        rv$external_candidates <- setdiff(
          numeric_candidate_names(source),
          c(input$date_col, target)
        )

        df <- data.frame(
          date = parse_date_safely(source[[input$date_col]])
        )
        df[[target]] <- numeric_coercion(source[[target]])

        for (nm in external) {
          df[[nm]] <- numeric_coercion(source[[nm]])
        }

        df <- df |>
          arrange(date)
      }

      incProgress(0.15)

      chk <- validate_monthly_data(df, target, external)
      if (!chk$ok) {
        showNotification(
          paste(chk$problems, collapse = "\n"),
          type = "error",
          duration = NULL
        )
        return()
      }

      n <- nrow(df)
      test_n <- min(input$test_n, n - 36L)

      if (test_n < 3L || n - test_n < 36L) {
        showNotification(
          "Need at least 36 training months plus at least 3 test months.",
          type = "error",
          duration = 8
        )
        return()
      }

      split <- n - test_n

      rv$df <- df
      rv$target <- target
      rv$external <- external
      rv$train <- df[seq_len(split), , drop = FALSE]
      rv$test <- df[(split + 1L):n, , drop = FALSE]
      rv$features <- engineer_diagnostic_features(df, target)
      rv$stats <- series_diagnostics(df, target)

      rv$stats_detail <- comprehensive_statistics(
        df = df,
        target = target,
        external = external,
        alpha = as.numeric(input$stats_alpha %||% 0.05),
        bootstrap_reps = as.integer(input$stats_boot_reps %||% 500L),
        max_lag = as.integer(input$stats_max_lag %||% 36L),
        extreme_prob = as.numeric(input$stats_extreme_prob %||% 0.95)
      )

      # The applied data signature is stored later in this handler. Build the
      # statistics signature explicitly from the current analysis settings and
      # the current data-role signature so stale statistical results can be flagged.
      rv$stats_signature <- paste(
        as.numeric(input$stats_alpha %||% 0.05),
        as.integer(input$stats_boot_reps %||% 500L),
        as.integer(input$stats_max_lag %||% 36L),
        as.numeric(input$stats_extreme_prob %||% 0.95),
        current_config_signature(),
        sep = "|"
      )

      rv$sarimax <- NULL
      rv$prophet <- NULL
      rv$deep <- NULL
      rv$deep_cv <- NULL
      rv$cv <- NULL

      incProgress(0.15, detail = "Preparing seasonal-naive benchmark")


      # A single seasonal-naive comparator is retained as a scientific
      # adequacy check; the user-facing application is otherwise deep-only.
      kinds <- "SNaive"
      b <- list()

      for (i in seq_along(kinds)) {
        kind <- kinds[i]
        incProgress(0.12, detail = paste("Benchmark:", kind))

        b[[kind]] <- tryCatch(
          fit_benchmark_result(
            kind,
            rv$train,
            rv$test,
            rv$df,
            target,
            val_n = input$val_n,
            future_h = input$future_h,
            bootstrap = isTRUE(input$bootstrap_pi)
          ),
          error = function(e) {
            showNotification(
              paste(kind, "benchmark failed:", e$message),
              type = "warning"
            )
            NULL
          }
        )
      }

      rv$benchmarks <- b[!vapply(b, is.null, logical(1))]

      # Store the exact UI/data-role configuration used to create this dataset.
      # Subsequent UI changes are flagged until the user reapplies them.
      rv$applied_signature <- current_config_signature()

      if (length(rv$external)) {
        risk <- external_set_risk(
          rv$train,
          rv$target,
          rv$external,
          train_n = nrow(rv$train)
        )

        if (
          isTRUE(risk$high_dimensional) ||
          (is.finite(risk$max_abs_pairwise_r) &&
             risk$max_abs_pairwise_r >= 0.90)
        ) {
          showNotification(
            paste("External-regressor warning:", risk$message),
            type = "warning",
            duration = 10
          )
        }
      }

      incProgress(0.1)
    })
  })

  applied_configuration_current <- reactive({
    !is.null(rv$applied_signature) &&
      identical(current_config_signature(), rv$applied_signature)
  })

  require_current_configuration <- function() {
    if (!isTRUE(applied_configuration_current())) {
      showNotification(
        paste(
          "Data configuration has changed.",
          "Press 'Apply data configuration' before fitting models."
        ),
        type = "warning",
        duration = 7
      )
      return(FALSE)
    }
    TRUE
  }

  # --------------------------------------------------------------------------
  # Future scenario reactive
  # --------------------------------------------------------------------------
  future_scenario <- reactive({
    req(rv$df)
    if (!length(rv$external) || is.null(input$future_xreg_file)) return(NULL)

    tryCatch(
      read_future_scenario(input$future_xreg_file, rv$external),
      error = function(e) {
        showNotification(
          paste("Future scenario:", e$message),
          type = "error"
        )
        NULL
      }
    )
  })

  # --------------------------------------------------------------------------
  # Source preview, role assignment and data outputs
  # --------------------------------------------------------------------------
  output$source_status <- renderUI({
    if (identical(input$data_source, "sample")) {
      selected <- input$sample_external_cols %||% character()

      return(
        div(
          class = "info",
          tags$b("Sample-data configuration: "),
          "target = rainfall | selected external regressors = ",
          if (length(selected)) paste(selected, collapse = ", ") else "none"
        )
      )
    }

    if (is.null(rv$raw)) {
      return(
        div(
          class = "warn",
          "Upload a CSV or Excel workbook to inspect columns and assign Date, target and external-regressor roles."
        )
      )
    }

    source_type <- source_file_type(
      input$data_file
    )

    sheet_txt <- if (
      identical(source_type, "Excel") &&
      !is.null(input$excel_sheet)
    ) {
      paste0(
        " | worksheet: ",
        input$excel_sheet
      )
    } else {
      ""
    }

    div(
      class = "info",
      paste0(
        source_type,
        " source | ",
        nrow(rv$raw), " rows × ", ncol(rv$raw), " columns detected",
        sheet_txt,
        ". Review the source profile before applying the configuration."
      )
    )
  })

  source_preview_reactive <- reactive({
    if (identical(input$data_source, "sample")) {
      source <- generate_sample_data(
        years = input$years,
        seed = input$sample_seed,
        climate = input$climate,
        external = TRUE
      )
      source
    } else {
      rv$raw
    }
  })

  current_role_config <- reactive({
    source <- source_preview_reactive()
    if (is.null(source)) {
      return(list(
        source = NULL,
        date_col = NULL,
        target = NULL,
        external = character()
      ))
    }

    if (identical(input$data_source, "sample")) {
      return(list(
        source = source,
        date_col = "date",
        target = "rainfall",
        external = input$sample_external_cols %||% character()
      ))
    }

    list(
      source = source,
      date_col = input$date_col %||% guess_date_column(source),
      target = input$target_col %||% NULL,
      external = input$external_cols %||% character()
    )
  })

  current_config_signature <- reactive({
    cfg <- current_role_config()

    if (is.null(cfg$source)) return(NULL)

    source_id <- if (identical(input$data_source, "file")) {
      paste0(
        input$data_file$name %||% "uploaded_file",
        "::",
        source_file_extension(
          input$data_file
        ),
        "::",
        if (
          source_file_extension(
            input$data_file
          ) %in% c("xlsx", "xls")
        ) {
          input$excel_sheet %||% "first_sheet"
        } else {
          "not_excel"
        },
        "::",
        nrow(cfg$source), "x", ncol(cfg$source)
      )
    } else {
      paste0(
        "sample::", input$climate, "::", input$years, "::",
        input$sample_seed
      )
    }

    paste(
      source_id,
      if (
        identical(input$data_source, "file") &&
        identical(
          source_file_extension(
            input$data_file
          ),
          "csv"
        )
      ) {
        input$csv_separator %||% ","
      } else "",
      if (
        identical(input$data_source, "file") &&
        identical(
          source_file_extension(
            input$data_file
          ),
          "csv"
        )
      ) {
        input$csv_decimal %||% "."
      } else "",
      if (
        identical(input$data_source, "file") &&
        source_file_extension(
          input$data_file
        ) %in% c("xlsx", "xls")
      ) {
        input$excel_sheet %||% "first_sheet"
      } else "",
      cfg$date_col %||% "",
      cfg$target %||% "",
      paste(sort(cfg$external), collapse = ","),
      input$test_n,
      input$val_n,
      input$future_h,
      input$xreg_eval_mode,
      input$xreg_fallback_strategy,
      isTRUE(input$bootstrap_pi),
      input$future_xreg_file$name %||% "no_future_scenario",
      sep = "|"
    )
  })

  output$config_dirty_status <- renderUI({
    current <- current_config_signature()

    if (is.null(rv$df) || is.null(rv$applied_signature)) {
      return(
        div(
          class = "info",
          "Apply the configuration before fitting the neural rainfall model."
        )
      )
    }

    if (!identical(current, rv$applied_signature)) {
      return(
        div(
          class = "warn",
          tags$b("Configuration changed. "),
          "The displayed applied dataset/model results may reflect the previous settings. ",
          "Press 'Apply data configuration' before fitting or interpreting models."
        )
      )
    }

    div(
      class = "good",
      tags$b("Configuration is current. "),
      "Selected roles, evaluation settings and future-regressor assumptions match the applied modelling dataset."
    )
  })

  output$source_profile_dt <- DT::renderDT({
    source <- source_preview_reactive()

    if (is.null(source)) {
      return(
        dt_table(
          data.frame(Note = "No source data loaded yet."),
          page_length = 5,
          filter = "none"
        )
      )
    }

    x <- column_profile_table(source)
    dt_table(
      fmt_num_df(x, 2),
      page_length = 12,
      filter = "top",
      buttons = TRUE
    )
  }, server = FALSE)

  output$role_assignment_dt <- DT::renderDT({
    cfg <- current_role_config()

    if (is.null(cfg$source)) {
      return(
        dt_table(
          data.frame(Note = "Assign roles after choosing a data source."),
          page_length = 5,
          filter = "none"
        )
      )
    }

    roles <- data.frame(
      Variable = names(cfg$source),
      Role = vapply(names(cfg$source), function(nm) {
        if (!is.null(cfg$date_col) && nm == cfg$date_col) {
          "Date"
        } else if (!is.null(cfg$target) && nm == cfg$target) {
          "Target"
        } else if (nm %in% cfg$external) {
          "External regressor"
        } else {
          "Excluded"
        }
      }, character(1)),
      stringsAsFactors = FALSE
    )

    roles$Numeric_coercible_pct <- vapply(
      roles$Variable,
      function(nm) 100 * numeric_coercion_rate(cfg$source[[nm]]),
      numeric(1)
    )

    roles$Status <- vapply(roles$Variable, function(nm) {
      role <- roles$Role[roles$Variable == nm][1]
      x <- cfg$source[[nm]]

      if (role == "Date") {
        return(
          if (date_coercion_rate(x) >= 0.95) "PASS" else "WARN: date parsing"
        )
      }

      if (role %in% c("Target", "External regressor")) {
        z <- numeric_coercion(x)

        if (numeric_coercion_rate(x) < 0.95) {
          return("WARN: numeric conversion")
        }
        if (any(!is.finite(z))) {
          return("WARN: missing/non-finite")
        }
        if (constant_or_near_constant(x) && role == "External regressor") {
          return("WARN: constant")
        }
        if (
          role == "Target" &&
          (length(unique(z[is.finite(z)])) < 3L || safe_sd(z) < 1e-10)
        ) {
          return("WARN: insufficient target variation")
        }
        return("PASS")
      }

      "INFO"
    }, character(1))

    w <- dt_table(
      fmt_num_df(roles, 2),
      page_length = 20,
      filter = "top"
    )

    DT::formatStyle(
      w,
      "Role",
      fontWeight = "bold",
      backgroundColor = DT::styleEqual(
        c("Date", "Target", "External regressor", "Excluded"),
        c("#dbeafe", "#dcfce7", "#fef3c7", "#f1f5f9")
      )
    )
  }, server = FALSE)

  output$data_status <- renderUI({
    req(rv$df)

    div(
      class = "good",
      tags$b("Applied modelling dataset: "),
      paste0(
        nrow(rv$df), " monthly observations | ",
        nrow(rv$train), " train | ",
        nrow(rv$test), " final holdout | target = ", rv$target,
        " | ", length(rv$external), " selected external regressor(s)"
      ),
      if (length(rv$external)) {
        tagList(
          br(),
          "Selected: ", paste(rv$external, collapse = ", "),
          br(),
          "Fallback: ", fallback_strategy_label(input$xreg_fallback_strategy)
        )
      }
    )
  })

  output$data_plot <- renderPlot({
    req(rv$df)

    d <- rv$df |>
      mutate(
        set = ifelse(
          seq_len(n()) <= nrow(rv$train),
          "Training",
          "Held-out test"
        )
      )

    ggplot(d, aes(date, .data[[rv$target]], colour = set)) +
      geom_line(linewidth = 0.65) +
      labs(x = NULL, y = rv$target, colour = NULL) +
      theme_minimal(base_size = 12) +
      theme(legend.position = "top")
  })

  output$data_summary <- renderTable({
    req(rv$df)
    y <- rv$df[[rv$target]]

    q <- quantile(
      y,
      probs = c(0.05, 0.25, 0.75, 0.95),
      na.rm = TRUE,
      names = FALSE
    )

    data.frame(
      Statistic = c(
        "N", "Minimum", "P05", "P25", "Median", "Mean",
        "P75", "P95", "Maximum", "SD", "CV (%)",
        "Zero months (%)", "Total"
      ),
      Value = c(
        length(y),
        min(y),
        q[1],
        q[2],
        median(y),
        mean(y),
        q[3],
        q[4],
        max(y),
        sd(y),
        if (mean(y) > 1e-12) 100 * sd(y) / mean(y) else NA_real_,
        100 * mean(y <= 1e-12),
        sum(y)
      )
    )
  }, striped = TRUE, bordered = TRUE)

  output$package_status <- renderPrint({
    cat("R package status\n")
    cat("----------------\n")
    cat("forecast:", pkg_version_or_na("forecast"), "\n")
    cat(
      "seasonal-naive backend:",
      if (HAS_RW_MODEL) "forecast::rw_model" else "forecast::snaive (compatibility mode)",
      "\n"
    )
    cat("shiny:", pkg_version_or_na("shiny"), "\n")
    cat("DT:", pkg_version_or_na("DT"), "\n")
    cat(
      "readxl:",
      pkg_version_or_na("readxl"),
      if (HAS_READXL) "(Excel import available)" else "(needed only for .xlsx/.xls import)",
      "\n"
    )
    cat("dplyr:", pkg_version_or_na("dplyr"), "\n")
    cat("ggplot2:", pkg_version_or_na("ggplot2"), "\n")
    cat("prophet:", pkg_version_or_na("prophet"), "\n")
    cat("torch:", pkg_version_or_na("torch"), "\n")
    cat("tseries:", pkg_version_or_na("tseries"), "\n")
  })


  output$raw_data_table <- DT::renderDT({
    req(rv$df)
    d <- rv$df
    d$date <- format(d$date, "%Y-%m-%d")
    dt_table(fmt_num_df(d, 3), page_length = 10, filter = "top")
  }, server = TRUE)

  output$records_table <- DT::renderDT({
    req(rv$df)
    d <- rv$df
    d$Partition <- ifelse(
      seq_len(nrow(d)) <= nrow(rv$train),
      "Training",
      "Final holdout"
    )
    d$date <- format(d$date, "%Y-%m-%d")
    dt_table(fmt_num_df(d, 3), page_length = 25, filter = "top")
  }, server = TRUE)

  output$dictionary_table <- DT::renderDT({
    req(rv$df)
    x <- data_dictionary_table(rv$df, rv$target, rv$external)
    dt_table(fmt_num_df(x, 3), page_length = 25, filter = "top")
  }, server = FALSE)

  output$quality_table <- DT::renderDT({
    req(rv$df)
    x <- data_quality_table(rv$df, rv$target, rv$external)
    w <- dt_table(x, page_length = 25, filter = "none", buttons = TRUE)
    DT::formatStyle(
      w, "Status",
      fontWeight = "bold",
      backgroundColor = DT::styleEqual(
        c("PASS", "WARN", "FAIL", "INFO"),
        c("#dcfce7", "#fef3c7", "#fee2e2", "#dbeafe")
      )
    )
  }, server = FALSE)

  output$split_table <- DT::renderDT({
    req(rv$train, rv$test)
    x <- split_summary_table(rv$train, rv$test, rv$target)
    dt_table(fmt_num_df(x, 3), page_length = 10, filter = "none")
  }, server = FALSE)

  output$target_descriptive_dt <- DT::renderDT({
    req(rv$df)
    x <- target_descriptive_table(rv$df, rv$target)
    dt_table(fmt_num_df(x, 4), page_length = 25, filter = "none")
  }, server = FALSE)

  output$monthly_climatology_dt <- DT::renderDT({
    req(rv$df)
    x <- monthly_climatology_table(rv$df, rv$target)
    dt_table(fmt_num_df(x, 3), page_length = 12, filter = "none")
  }, server = FALSE)

  output$annual_summary_dt <- DT::renderDT({
    req(rv$df)
    x <- annual_summary_table(rv$df, rv$target)
    dt_table(fmt_num_df(x, 3), page_length = 25, filter = "top")
  }, server = FALSE)

  output$external_regressor_dt <- DT::renderDT({
    req(rv$df)
    x <- external_regressor_table(rv$df, rv$target, rv$external)
    dt_table(fmt_num_df(x, 4), page_length = 25, filter = "top")
  }, server = FALSE)

  output$future_scenario_dt <- DT::renderDT({
    req(rv$df)

    if (!length(rv$external)) {
      x <- data.frame(Note = "No external regressors are selected.")
    } else if (is.null(input$future_xreg_file)) {
      x <- data.frame(
        Note = paste0(
          "No future scenario CSV uploaded. Selected external regressors will use: ",
          fallback_strategy_label(input$xreg_fallback_strategy),
          "."
        )
      )
    } else {
      x <- future_scenario()

      if (is.null(x)) {
        x <- data.frame(Note = "Future scenario could not be loaded.")
      } else {
        keep <- c(
          if (".scenario_date" %in% names(x)) ".scenario_date" else character(),
          rv$external
        )
        x <- x[keep]
        if (".scenario_date" %in% names(x)) {
          x$.scenario_date <- format(x$.scenario_date, "%Y-%m-%d")
          names(x)[names(x) == ".scenario_date"] <- "Date"
        }
      }
    }

    dt_table(fmt_num_df(x, 4), page_length = 25, filter = "top")
  }, server = FALSE)

  output$extreme_events_dt <- DT::renderDT({
    req(rv$df)
    x <- extreme_events_table(rv$df, rv$target, n_top = min(30L, nrow(rv$df)))
    x$Date <- format(x$Date, "%Y-%m-%d")
    dt_table(fmt_num_df(x, 3), page_length = 15, filter = "top")
  }, server = FALSE)

  output$package_table_dt <- DT::renderDT({
    dt_table(package_table(), page_length = 15, filter = "top")
  }, server = FALSE)

  output$external_selection_status <- renderUI({
    req(rv$df)

    if (!length(rv$external)) {
      return(
        div(
          class = "warn",
          tags$b("No external regressors selected. "),
          "SARIMA/ETS/Theta/Auto-ARIMA remain fully available. ",
          "SARIMAX/Prophet exogenous mode and deep-learning exogenous inputs will have no selected external variables."
        )
      )
    }

    risk <- external_set_risk(
      rv$train,
      rv$target,
      rv$external,
      train_n = nrow(rv$train)
    )

    risk_flag <- isTRUE(risk$high_dimensional) ||
      (is.finite(risk$max_abs_pairwise_r) && risk$max_abs_pairwise_r >= 0.90)

    div(
      class = if (risk_flag) "warn" else "info",
      tags$b(length(rv$external), " selected: "),
      paste(rv$external, collapse = ", "),
      br(),
      "Operational fallback: ",
      fallback_strategy_label(input$xreg_fallback_strategy),
      ". Uploaded future scenarios override this fallback when supplied.",
      br(),
      tags$b("Selection audit: "),
      risk$message
    )
  })

  output$selected_regressor_audit_dt <- DT::renderDT({
    req(rv$df)

    if (!length(rv$external)) {
      return(
        dt_table(
          data.frame(Note = "No external regressors selected."),
          page_length = 5,
          filter = "none"
        )
      )
    }

    x <- external_regressor_table(
      rv$df,
      rv$target,
      rv$external
    )

    dt_table(
      fmt_num_df(x, 4),
      page_length = 15,
      filter = "top",
      buttons = TRUE
    )
  }, server = FALSE)

  output$external_selection_audit_dt <- DT::renderDT({
    cfg <- current_role_config()

    if (is.null(cfg$source) || is.null(cfg$target)) {
      return(
        dt_table(
          data.frame(Note = "Configure the data source first."),
          page_length = 5,
          filter = "none"
        )
      )
    }

    x <- regressor_selection_audit(
      source_df = cfg$source,
      target = cfg$target,
      selected = cfg$external,
      date_col = cfg$date_col %||% "date",
      fallback_strategy = fallback_strategy_label(
        input$xreg_fallback_strategy
      )
    )

    w <- dt_table(
      fmt_num_df(x, 3),
      page_length = 25,
      filter = "top",
      buttons = TRUE
    )

    if ("Selected" %in% names(x)) {
      w <- DT::formatStyle(
        w,
        "Selected",
        fontWeight = "bold",
        backgroundColor = DT::styleEqual(
          c("Yes", "No"),
          c("#dcfce7", "#f1f5f9")
        )
      )
    }

    w
  }, server = FALSE)

  output$external_plot <- renderPlot({
    req(rv$df)

    if (!length(rv$external)) {
      ggplot() +
        annotate("text", x = 0, y = 0, label = "No external regressors") +
        theme_void()
    } else {
      rv$df |>
        select(date, all_of(rv$external)) |>
        pivot_longer(-date, names_to = "variable", values_to = "value") |>
        ggplot(aes(date, value)) +
        geom_line(linewidth = 0.45) +
        facet_wrap(~ variable, scales = "free_y", ncol = 2) +
        labs(x = NULL, y = NULL) +
        theme_minimal(base_size = 11)
    }
  })

  current_stats_signature <- reactive({
    paste(
      as.numeric(input$stats_alpha %||% 0.05),
      as.integer(input$stats_boot_reps %||% 500L),
      as.integer(input$stats_max_lag %||% 36L),
      as.numeric(input$stats_extreme_prob %||% 0.95),
      rv$applied_signature %||% "no-applied-data",
      sep = "|"
    )
  })

  # --------------------------------------------------------------------------
  # Advanced Statistics / EDA outputs
  # --------------------------------------------------------------------------
  observeEvent(input$run_stats, {
    req(rv$df, rv$target)

    if (!require_current_configuration()) return()

    withProgress(
      message = "Recomputing statistical diagnostics",
      value = 0.15,
      {
        rv$stats <- series_diagnostics(rv$df, rv$target)

        incProgress(0.25, detail = "Seasonality and block bootstrap")

        rv$stats_detail <- comprehensive_statistics(
          df = rv$df,
          target = rv$target,
          external = rv$external,
          alpha = as.numeric(input$stats_alpha),
          bootstrap_reps = as.integer(input$stats_boot_reps),
          max_lag = as.integer(input$stats_max_lag),
          extreme_prob = as.numeric(input$stats_extreme_prob)
        )

        rv$stats_signature <- current_stats_signature()

        incProgress(0.60, detail = "Trend, stationarity and association diagnostics")
      }
    )
  })

  output$stats_status <- renderUI({
    req(rv$df)

    if (is.null(rv$stats_detail)) {
      return(
        div(
          class = "warn",
          "Advanced statistics have not been computed."
        )
      )
    }

    d <- rv$stats_detail
    n_complete <- nrow(complete_year_matrix(rv$df, rv$target))

    stale <- is.null(rv$stats_signature) ||
      !identical(current_stats_signature(), rv$stats_signature)

    if (stale) {
      return(
        div(
          class = "warn",
          tags$b("Statistical settings changed. "),
          "Tables and plots still represent the last computed settings: ",
          "alpha = ", fmt(d$alpha, 2),
          ", bootstrap = ", d$bootstrap_reps,
          ", max lag = ", d$max_lag,
          ", extreme threshold = ", round(100 * d$extreme_prob), "th percentile. ",
          "Press 'Recompute statistics' to apply the new controls."
        )
      )
    }

    div(
      class = "good",
      tags$b("Statistics current for applied data. "),
      "alpha = ", fmt(d$alpha, 2),
      " | bootstrap = ", d$bootstrap_reps,
      " whole-year resamples | max lag = ", d$max_lag,
      " | extreme threshold = ", round(100 * d$extreme_prob), "th percentile",
      " | complete years = ", n_complete,
      " | selected regressors = ", length(rv$external)
    )
  })

  output$stl_plot <- renderPlot({
    req(rv$df)

    fit <- stats::stl(
      make_ts(rv$df, rv$target),
      s.window = "periodic",
      robust = TRUE
    )

    forecast::autoplot(fit) +
      labs(
        title = "Robust STL decomposition",
        subtitle = "Seasonal, trend and remainder components"
      ) +
      theme_minimal(base_size = 11)
  })

  output$monthly_plot <- renderPlot({
    req(rv$df)

    d <- rv$df |>
      mutate(
        month = factor(
          month.abb[as.integer(format(date, "%m"))],
          levels = month.abb
        )
      )

    ggplot(d, aes(month, .data[[rv$target]])) +
      geom_boxplot(outlier.alpha = 0.40) +
      stat_summary(
        fun = mean,
        geom = "point",
        shape = 18,
        size = 2.4
      ) +
      labs(
        x = NULL,
        y = rv$target,
        title = "Monthly rainfall distributions",
        subtitle = "Diamond = arithmetic mean"
      ) +
      theme_minimal(base_size = 11)
  })

  output$monthly_ci_plot <- renderPlot({
    req(rv$stats_detail)

    d <- rv$stats_detail$monthly

    ggplot(
      d,
      aes(
        x = Month,
        y = Mean,
        group = 1
      )
    ) +
      geom_line(linewidth = 0.55) +
      geom_point(size = 2.2) +
      geom_errorbar(
        aes(
          ymin = Mean_CI_Lo,
          ymax = Mean_CI_Hi
        ),
        width = 0.15
      ) +
      geom_point(
        aes(y = Median),
        shape = 1,
        size = 2.0
      ) +
      labs(
        x = NULL,
        y = rv$target,
        title = "Monthly climatology",
        subtitle = paste0(
          round((1 - rv$stats_detail$alpha) * 100),
          "% year-block bootstrap CI for the monthly mean; open circles = median"
        )
      ) +
      theme_minimal(base_size = 11)
  })

  output$monthly_stats_dt <- DT::renderDT({
    req(rv$stats_detail)

    dt_table(
      fmt_num_df(rv$stats_detail$monthly, 3),
      page_length = 12,
      filter = "none",
      buttons = TRUE
    )
  }, server = FALSE)

  output$season_pairwise_plot <- renderPlot({
    req(rv$stats_detail)

    d <- rv$stats_detail$pairwise_months

    if (!nrow(d)) {
      return(
        ggplot() +
          annotate(
            "text",
            x = 0,
            y = 0,
            label = "At least four complete years are required."
          ) +
          theme_void()
      )
    }

    # Mirror the triangular pairwise table for an interpretable heatmap.
    d1 <- d |>
      transmute(
        Month_1,
        Month_2,
        Effect = Rank_biserial,
        p = p_Holm
      )

    d2 <- d |>
      transmute(
        Month_1 = Month_2,
        Month_2 = Month_1,
        Effect = -Rank_biserial,
        p = p_Holm
      )

    dd <- bind_rows(d1, d2) |>
      mutate(
        Month_1 = factor(Month_1, levels = month.abb),
        Month_2 = factor(Month_2, levels = month.abb),
        Label = ifelse(
          is.finite(p) & p < rv$stats_detail$alpha,
          "*",
          ""
        )
      )

    ggplot(dd, aes(Month_1, Month_2, fill = Effect)) +
      geom_tile() +
      geom_text(aes(label = Label), size = 4) +
      scale_fill_gradient2(
        low = "#2166ac",
        mid = "white",
        high = "#b2182b",
        midpoint = 0,
        limits = c(-1, 1)
      ) +
      labs(
        x = "Month 1",
        y = "Month 2",
        fill = "Rank-biserial",
        title = "Paired month differences",
        subtitle = "* Holm-adjusted p < alpha; positive effect means Month 1 tends to be wetter"
      ) +
      theme_minimal(base_size = 10)
  })

  output$season_pairwise_dt <- DT::renderDT({
    req(rv$stats_detail)

    d <- rv$stats_detail$pairwise_months

    if (!nrow(d)) {
      d <- data.frame(
        Note = "At least four complete calendar years are required for paired post-hoc month comparisons."
      )
    }

    dt_table(
      fmt_num_df(d, 4),
      page_length = 20,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE
    )
  }, server = FALSE)

  output$annual_trend_plot <- renderPlot({
    req(rv$stats_detail)

    a <- rv$stats_detail$annual_trend
    d <- a$annual

    if (nrow(d) < 2L) {
      return(
        ggplot() +
          annotate(
            "text",
            x = 0,
            y = 0,
            label = "Too few complete years for annual trend analysis."
          ) +
          theme_void()
      )
    }

    g <- ggplot(d, aes(year, total)) +
      geom_line(linewidth = 0.6) +
      geom_point(size = 2.2) +
      geom_smooth(
        method = "lm",
        formula = y ~ x,
        se = TRUE,
        linewidth = 0.65
      ) +
      labs(
        x = "Year",
        y = paste("Annual total", rv$target),
        title = "Complete-year rainfall totals",
        subtitle = paste0(
          "Theil-Sen slope = ",
          fmt(a$sen_slope, 3),
          " units/year"
        )
      ) +
      theme_minimal(base_size = 11)

    if (is.finite(a$change_year)) {
      g <- g +
        geom_vline(
          xintercept = a$change_year,
          linetype = "dashed",
          linewidth = 0.65
        ) +
        annotate(
          "text",
          x = a$change_year,
          y = max(d$total, na.rm = TRUE),
          label = paste("Pettitt:", a$change_year),
          angle = 90,
          vjust = -0.5,
          hjust = 1
        )
    }

    g
  })

  output$trend_change_dt <- DT::renderDT({
    req(rv$stats_detail)

    dt_table(
      fmt_num_df(
        rv$stats_detail$annual_trend$table,
        4
      ),
      page_length = 15,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE
    )
  }, server = FALSE)

  output$acf_pacf_plot <- renderPlot({
    req(rv$stats_detail)

    d <- bind_rows(
      rv$stats_detail$dependence$acf,
      rv$stats_detail$dependence$pacf
    )

    n <- nrow(rv$df)
    bound <- 1.96 / sqrt(n)

    ggplot(d, aes(Lag, Value)) +
      geom_hline(yintercept = 0, linewidth = 0.35) +
      geom_hline(
        yintercept = c(-bound, bound),
        linetype = "dashed",
        linewidth = 0.4
      ) +
      geom_segment(
        aes(
          xend = Lag,
          y = 0,
          yend = Value
        ),
        linewidth = 0.55
      ) +
      facet_wrap(~ Type, ncol = 1) +
      labs(
        x = "Lag (months)",
        y = "Correlation",
        title = "ACF / PACF",
        subtitle = "Dashed lines are approximate ±1.96/sqrt(N) reference bounds"
      ) +
      theme_minimal(base_size = 10)
  })

  output$spectrum_plot <- renderPlot({
    req(rv$stats_detail)

    sp <- rv$stats_detail$dependence$spectrum

    if (is.null(sp) || !length(sp$freq)) {
      return(
        ggplot() +
          annotate(
            "text",
            x = 0,
            y = 0,
            label = "Spectrum unavailable."
          ) +
          theme_void()
      )
    }

    d <- data.frame(
      Frequency_per_year = sp$freq,
      Spectral_density = as.numeric(sp$spec)
    ) |>
      filter(
        is.finite(Frequency_per_year),
        is.finite(Spectral_density),
        Frequency_per_year > 0
      ) |>
      mutate(
        Period_months = 12 / Frequency_per_year
      )

    ggplot(d, aes(Period_months, Spectral_density)) +
      geom_line(linewidth = 0.65) +
      scale_x_log10() +
      labs(
        x = "Period (months, log scale)",
        y = "Spectral density",
        title = "Smoothed periodogram",
        subtitle = paste0(
          "Dominant period ≈ ",
          fmt(
            rv$stats_detail$dependence$dominant_period_months,
            1
          ),
          " months"
        )
      ) +
      theme_minimal(base_size = 11)
  })

  output$stationarity_dt <- DT::renderDT({
    req(rv$stats_detail)

    d <- rv$stats_detail$stationarity$tests

    if (!HAS_TSERIES) {
      d <- data.frame(
        Note = paste(
          "Install tseries to enable ADF, KPSS and Phillips-Perron tests.",
          "Differencing recommendations below remain available."
        )
      )
    }

    dt_table(
      fmt_num_df(d, 4),
      page_length = 25,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE
    )
  }, server = FALSE)

  output$differencing_dt <- DT::renderDT({
    req(rv$stats_detail)

    dt_table(
      rv$stats_detail$stationarity$differencing,
      page_length = 10,
      filter = "none",
      buttons = TRUE
    )
  }, server = FALSE)

  output$dependence_dt <- DT::renderDT({
    req(rv$stats_detail)

    lag_tab <- rv$stats_detail$dependence$lag_table |>
      mutate(Section = "Selected ACF/PACF lags")

    lb <- rv$stats_detail$dependence$ljung_box

    # Keep two compact tables in one long audit table.
    d1 <- lag_tab |>
      transmute(
        Section,
        Item = paste0("Lag ", Lag),
        Estimate_1 = ACF,
        Estimate_2 = PACF,
        p_value = NA_real_,
        Note = paste0(
          "Approx. 95% reference bound ±",
          round(Approx_95_bound, 3)
        )
      )

    d2 <- lb |>
      transmute(
        Section = "Ljung-Box",
        Item = Series,
        Estimate_1 = LjungBox_stat,
        Estimate_2 = LjungBox_lag,
        p_value = p_value,
        Note = "Estimate_1 = statistic; Estimate_2 = test lag"
      )

    d3 <- data.frame(
      Section = "Spectrum",
      Item = "Dominant period (months)",
      Estimate_1 = rv$stats_detail$dependence$dominant_period_months,
      Estimate_2 = rv$stats_detail$dependence$dominant_frequency,
      p_value = NA_real_,
      Note = "Estimate_2 = cycles/year; periodogram peak is descriptive.",
      stringsAsFactors = FALSE
    )

    dt_table(
      fmt_num_df(bind_rows(d1, d2, d3), 4),
      page_length = 20,
      filter = "top",
      buttons = TRUE
    )
  }, server = FALSE)

  output$distribution_plot <- renderPlot({
    req(rv$df)

    d <- rv$df

    ggplot(d, aes(.data[[rv$target]])) +
      geom_histogram(
        aes(y = after_stat(density)),
        bins = 30,
        alpha = 0.60
      ) +
      geom_density(linewidth = 0.75) +
      geom_vline(
        xintercept = median(d[[rv$target]]),
        linetype = "dashed"
      ) +
      labs(
        x = rv$target,
        y = "Density",
        title = "Rainfall distribution",
        subtitle = "Dashed line = median"
      ) +
      theme_minimal(base_size = 11)
  })

  output$distribution_stats_dt <- DT::renderDT({
    req(rv$stats_detail)

    dt_table(
      fmt_num_df(
        rv$stats_detail$distribution,
        4
      ),
      page_length = 25,
      filter = "top",
      buttons = TRUE
    )
  }, server = FALSE)

  output$extreme_timeline_plot <- renderPlot({
    req(rv$df, rv$stats_detail)

    prob <- rv$stats_detail$extreme_prob
    threshold <- unname(
      stats::quantile(
        rv$df[[rv$target]],
        prob,
        na.rm = TRUE
      )
    )

    d <- rv$df |>
      mutate(
        Extreme = .data[[rv$target]] > threshold
      )

    ggplot(d, aes(date, .data[[rv$target]])) +
      geom_line(linewidth = 0.5) +
      geom_hline(
        yintercept = threshold,
        linetype = "dashed"
      ) +
      geom_point(
        data = d |> filter(Extreme),
        size = 2.1
      ) +
      labs(
        x = NULL,
        y = rv$target,
        title = paste0(
          "Exceedances above the ",
          round(100 * prob),
          "th percentile"
        ),
        subtitle = paste0(
          "Threshold = ",
          fmt(threshold, 2)
        )
      ) +
      theme_minimal(base_size = 11)
  })

  output$extreme_threshold_dt <- DT::renderDT({
    req(rv$stats_detail)

    dt_table(
      fmt_num_df(
        rv$stats_detail$extremes,
        4
      ),
      page_length = 10,
      filter = "none",
      buttons = TRUE
    )
  }, server = FALSE)

  output$external_stats_dt <- DT::renderDT({
    req(rv$stats_detail)

    d <- rv$stats_detail$external$table

    dt_table(
      fmt_num_df(d, 4),
      page_length = 20,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE
    )
  }, server = FALSE)

  output$external_lag_plot <- renderPlot({
    req(rv$stats_detail)

    d <- rv$stats_detail$external$lag_curves

    if (!nrow(d)) {
      return(
        ggplot() +
          annotate(
            "text",
            x = 0,
            y = 0,
            label = "No selected external regressors."
          ) +
          theme_void()
      )
    }

    ggplot(
      d,
      aes(
        Lag,
        Correlation,
        colour = Regressor
      )
    ) +
      geom_hline(yintercept = 0, linewidth = 0.35) +
      geom_line(linewidth = 0.7) +
      geom_point(size = 1.25) +
      labs(
        x = "Lead/lag (months; positive = regressor leads rainfall)",
        y = "Season-and-trend adjusted correlation",
        colour = "Regressor",
        title = "Exploratory lead-lag association scan"
      ) +
      theme_minimal(base_size = 11) +
      theme(legend.position = "top")
  })

  stats_overview_data <- reactive({
    req(rv$stats, rv$stats_detail)

    x <- rv$stats
    d <- rv$stats_detail
    trend <- d$annual_trend
    st <- d$stationarity$differencing
    ext <- d$extremes

    selected_extreme <- ext[
      which.min(
        abs(ext$Quantile - rv$stats_detail$extreme_prob)
      ),
      ,
      drop = FALSE
    ]

    hac_row <- trend$table[
      trend$table$Diagnostic == "HAC-robust annual slope",
      ,
      drop = FALSE
    ]

    sen_row <- trend$table[
      trend$table$Diagnostic == "Theil-Sen slope",
      ,
      drop = FALSE
    ]

    pettitt_row <- trend$table[
      trend$table$Diagnostic == "Pettitt change-point year",
      ,
      drop = FALSE
    ]

    nd_kpss <- st$Suggested[
      st$Type == "Regular differences" &
        st$Method == "KPSS"
    ][1]

    ns_seas <- st$Suggested[
      st$Type == "Seasonal differences" &
        st$Method == "SEAS"
    ][1]

    data.frame(
      Domain = c(
        "Sample", "Distribution", "Distribution",
        "Seasonality", "Seasonality", "Seasonality",
        "Trend", "Trend", "Trend",
        "Stationarity", "Stationarity",
        "Dependence", "Extremes"
      ),
      Diagnostic = c(
        "Observations",
        "Zero-rainfall months (%)",
        "Skewness",
        "STL seasonality strength",
        "Friedman p / Kendall W",
        "Lag-12 ACF",
        "Spearman annual trend rho / p",
        "HAC annual slope / p",
        "Theil-Sen slope",
        "Suggested regular differences (KPSS)",
        "Suggested seasonal differences (SEAS)",
        "Dominant period (months)",
        paste0(
          round(100 * selected_extreme$Quantile),
          "th-percentile exceedances"
        )
      ),
      Estimate = c(
        nrow(rv$df),
        fmt(x$Zero_pct, 2),
        fmt(
          d$distribution$Value[
            d$distribution$Diagnostic == "Skewness"
          ],
          3
        ),
        fmt(x$Season_strength, 3),
        paste0(
          signif(x$Friedman_p, 3),
          " / ",
          fmt(x$Friedman_KendallW, 3)
        ),
        fmt(x$ACF12, 3),
        paste0(
          fmt(x$Annual_Spearman_rho, 3),
          " / ",
          signif(x$Annual_trend_p, 3)
        ),
        if (nrow(hac_row)) {
          paste0(
            fmt(hac_row$Estimate, 3),
            " / ",
            signif(hac_row$p_value, 3)
          )
        } else "NA",
        if (nrow(sen_row)) fmt(sen_row$Estimate, 3) else "NA",
        nd_kpss,
        ns_seas,
        fmt(d$dependence$dominant_period_months, 2),
        selected_extreme$Exceedances
      ),
      Interpretation = c(
        "Monthly observations in the applied dataset.",
        "High zero mass can invalidate ordinary MAPE and motivate intermittent/hurdle models.",
        "Positive values indicate a long right tail.",
        "0–1 strength measure from robust STL.",
        "Year-blocked overall month effect and Kendall's W effect size.",
        "Persistence at the annual seasonal lag.",
        "Monotonic complete-year trend screen.",
        "Serial-correlation/heteroskedasticity-robust linear trend sensitivity check.",
        "Robust descriptive annual trend magnitude.",
        "Unit-root based guidance; compare across ADF/PP/KPSS methods.",
        "Seasonal differencing guidance.",
        "Largest smoothed periodogram peak; descriptive.",
        "Observed months exceeding the selected empirical threshold."
      ),
      stringsAsFactors = FALSE
    )
  })

  output$stats_overview_dt <- DT::renderDT({
    dt_table(
      stats_overview_data(),
      page_length = 20,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE
    )
  }, server = FALSE)

  output$stats_interpretation <- renderUI({
    req(rv$stats, rv$stats_detail)

    x <- rv$stats
    d <- rv$stats_detail
    alpha <- d$alpha

    season_strength_txt <- if (
      is.finite(x$Season_strength) &&
      x$Season_strength >= 0.60
    ) {
      "STL indicates strong recurring annual seasonality."
    } else if (
      is.finite(x$Season_strength) &&
      x$Season_strength >= 0.30
    ) {
      "STL indicates moderate annual seasonality."
    } else {
      "STL indicates weak annual seasonality."
    }

    friedman_txt <- if (is.finite(x$Friedman_p)) {
      paste0(
        "The year-blocked Friedman test has p = ",
        signif(x$Friedman_p, 3),
        " with Kendall's W = ",
        fmt(x$Friedman_KendallW, 3),
        ". ",
        if (x$Friedman_p < alpha) {
          "At least some months differ after accounting for repeated years; use the Holm-adjusted post-hoc table to identify the supported contrasts."
        } else {
          "The global month effect is not detected at the selected alpha."
        }
      )
    } else {
      "Friedman inference is unavailable because too few complete years are present."
    }

    tr <- d$annual_trend$table
    hac <- tr[tr$Diagnostic == "HAC-robust annual slope", , drop = FALSE]
    sen <- tr[tr$Diagnostic == "Theil-Sen slope", , drop = FALSE]
    cp <- tr[tr$Diagnostic == "Pettitt change-point year", , drop = FALSE]

    trend_txt <- paste0(
      "Annual trend inference uses complete years only. ",
      if (nrow(sen)) {
        paste0(
          "Theil-Sen slope = ",
          fmt(sen$Estimate, 3),
          " units/year. "
        )
      } else "",
      if (nrow(hac) && is.finite(hac$p_value)) {
        paste0(
          "HAC-robust linear slope p = ",
          signif(hac$p_value, 3),
          ". "
        )
      } else "",
      if (
        nrow(cp) &&
        is.finite(cp$Estimate) &&
        is.finite(cp$p_value)
      ) {
        paste0(
          "The exploratory Pettitt screen places the strongest single shift near ",
          round(cp$Estimate),
          " (p ≈ ",
          signif(cp$p_value, 3),
          ")."
        )
      } else {
        "No usable Pettitt change-point result is available."
      }
    )

    stat_tests <- d$stationarity$tests
    raw_adf <- stat_tests[
      stat_tests$Transformation == "Raw" &
        stat_tests$Test == "ADF",
      ,
      drop = FALSE
    ]
    raw_kpss <- stat_tests[
      stat_tests$Transformation == "Raw" &
        stat_tests$Test == "KPSS",
      ,
      drop = FALSE
    ]

    stationarity_txt <- if (
      nrow(raw_adf) &&
      nrow(raw_kpss) &&
      is.finite(raw_adf$p_value) &&
      is.finite(raw_kpss$p_value)
    ) {
      paste0(
        "For the raw series, ADF p = ",
        signif(raw_adf$p_value, 3),
        " and KPSS p = ",
        signif(raw_kpss$p_value, 3),
        ". Because ADF/PP test a unit-root null while KPSS tests a stationarity null, agreement is more informative than either p-value alone."
      )
    } else {
      "Install tseries to obtain ADF, KPSS and Phillips-Perron diagnostics; forecast-based differencing recommendations remain available."
    }

    dep <- d$dependence
    lb_rem <- dep$ljung_box[
      dep$ljung_box$Series == "STL remainder",
      ,
      drop = FALSE
    ]

    dependence_txt <- if (
      nrow(lb_rem) &&
      is.finite(lb_rem$p_value)
    ) {
      paste0(
        "The STL remainder Ljung-Box p-value is ",
        signif(lb_rem$p_value, 3),
        ". ",
        if (lb_rem$p_value < alpha) {
          "Residual seasonal/trend-adjusted serial dependence remains detectable, so a forecasting model should explicitly capture additional temporal structure."
        } else {
          "No strong residual autocorrelation is detected at the tested lags after STL decomposition."
        }
      )
    } else {
      "STL-remainder dependence could not be assessed reliably."
    }

    dist <- d$distribution
    zero_pct <- dist$Value[
      dist$Diagnostic == "Zero months (%)"
    ]
    skew <- dist$Value[
      dist$Diagnostic == "Skewness"
    ]

    distribution_txt <- paste0(
      "Rainfall zero frequency = ",
      fmt(zero_pct, 1),
      "% and skewness = ",
      fmt(skew, 2),
      ". ",
      if (is.finite(zero_pct) && zero_pct >= 20) {
        "The series is materially intermittent; consider hurdle/distributional sensitivity models."
      } else if (is.finite(skew) && skew >= 1) {
        "The right tail is pronounced; robust metrics and explicit extreme-event checks are important."
      } else {
        "The distribution is not strongly zero-inflated, although tail risk should still be evaluated separately."
      }
    )

    external_txt <- if (length(rv$external)) {
      et <- d$external$table
      sig_n <- if (
        "Adjusted_Spearman_significant" %in% names(et)
      ) {
        sum(
          et$Adjusted_Spearman_significant == "Yes",
          na.rm = TRUE
        )
      } else 0L

      paste0(
        sig_n,
        " selected regressor(s) retain a Holm-adjusted season-and-trend adjusted Spearman association at alpha = ",
        fmt(alpha, 2),
        ". These associations are predictive/descriptive, not causal."
      )
    } else {
      "No external regressors are selected, so external-association inference is not applicable."
    }

    div(
      div(
        class = "db",
        h4("Seasonality"),
        p(season_strength_txt),
        p(friedman_txt)
      ),
      div(
        class = "db",
        h4("Trend and structural change"),
        p(trend_txt)
      ),
      div(
        class = "db",
        h4("Stationarity and dependence"),
        p(stationarity_txt),
        p(dependence_txt)
      ),
      div(
        class = "db",
        h4("Distribution and extremes"),
        p(distribution_txt)
      ),
      div(
        class = "db",
        h4("External associations"),
        p(external_txt)
      ),
      div(
        class = "warn",
        tags$b("Inference boundary: "),
        "These diagnostics characterize the observed time series. ",
        "They do not by themselves establish causal climate attribution, guarantee future stationarity, or prove that a statistically significant association improves out-of-sample forecasts."
      )
    )
  })

  # --------------------------------------------------------------------------
  # Feature outputs
  # --------------------------------------------------------------------------
  output$feature_cor_plot <- renderPlot({
    req(rv$features)

    d <- rv$features |>
      select(
        all_of(rv$target),
        lag_1, lag_3, lag_6, lag_12,
        roll_mean_3, roll_mean_6, roll_mean_12,
        diff_1_lagged, diff_12_lagged,
        month_sin, month_cos
      )

    cm <- cor(d, use = "pairwise.complete.obs")
    dd <- as.data.frame(as.table(cm))
    names(dd) <- c("x", "y", "r")

    ggplot(dd, aes(x, y, fill = r)) +
      geom_tile() +
      geom_text(aes(label = sprintf("%.2f", r)), size = 2.5) +
      scale_fill_gradient2(
        low = "#2166ac", mid = "white", high = "#b2182b",
        midpoint = 0, limits = c(-1, 1)
      ) +
      labs(x = NULL, y = NULL, fill = "r") +
      theme_minimal(base_size = 10) +
      theme(axis.text.x = element_text(angle = 45, hjust = 1))
  })

  output$feature_preview <- renderTable({
    req(rv$features)
    tail(rv$features, 12)
  }, striped = TRUE, bordered = TRUE)

  # --------------------------------------------------------------------------
  # Benchmarks
  # --------------------------------------------------------------------------
  output$benchmark_equations <- renderUI({
    req(length(rv$benchmarks) > 0)

    tags$div(
      lapply(
        rv$benchmarks,
        function(m) {
          render_model_equation_ui(
            m,
            external_names = character()
          )
        }
      )
    )
  })

  output$benchmark_table <- renderTable({
    req(length(rv$benchmarks) > 0)

    bind_rows(lapply(rv$benchmarks, function(m) {
      cbind(
        Model = m$name,
        m$metrics[c("RMSE", "MAE", "MASE", "RMSSE", "sMAPE", "WAPE", "R2", "Bias")],
        m$interval_metrics[c("Coverage", "Width", "Winkler")],
        Validation_RMSE = m$val_rmse
      )
    })) |>
      arrange(RMSE)
  }, digits = 3, striped = TRUE, bordered = TRUE)

  output$benchmark_test_plot <- renderPlot({
    req(rv$df, length(rv$benchmarks) > 0)

    actual <- data.frame(
      date = rv$test$date,
      value = rv$test[[rv$target]],
      model = "Actual"
    )

    pred <- bind_rows(lapply(rv$benchmarks, function(m) {
      data.frame(
        date = rv$test$date,
        value = m$pred_test,
        model = m$name
      )
    }))

    bind_rows(actual, pred) |>
      ggplot(aes(date, value, colour = model)) +
      geom_line(linewidth = 0.7) +
      labs(x = NULL, y = rv$target, colour = NULL, title = "Held-out test period") +
      theme_minimal(base_size = 11) +
      theme(legend.position = "top")
  })

  output$benchmark_future_plot <- renderPlot({
    req(rv$df, length(rv$benchmarks) > 0)

    dates <- future_months(max(rv$df$date), input$future_h)
    pred <- bind_rows(lapply(rv$benchmarks, function(m) {
      data.frame(
        date = dates[seq_along(m$pred_future)],
        value = m$pred_future,
        model = m$name
      )
    }))

    ggplot(pred, aes(date, value, colour = model)) +
      geom_line(linewidth = 0.7) +
      labs(x = NULL, y = rv$target, colour = NULL, title = "Future benchmark forecasts") +
      theme_minimal(base_size = 11) +
      theme(legend.position = "top")
  })

  # --------------------------------------------------------------------------
  # SARIMA
  # --------------------------------------------------------------------------
  observeEvent(input$fit_arima, {
    req(rv$train, rv$test, rv$df)
    if (!require_current_configuration()) return()

    withProgress(message = "Fitting SARIMA/SARIMAX", value = 0.1, {
      rv$sarimax <- tryCatch(
        fit_sarimax_result(
          train_df = rv$train,
          test_df = rv$test,
          full_df = rv$df,
          target = rv$target,
          external = rv$external,
          val_n = input$val_n,
          future_h = input$future_h,
          use_xreg = isTRUE(input$arima_xreg),
          auto = isTRUE(input$arima_auto),
          order = c(input$p, input$d, input$q),
          seasonal_order = c(input$P, input$D, input$Q),
          exhaustive = isTRUE(input$arima_exhaustive),
          bootstrap = isTRUE(input$bootstrap_pi),
          observed_holdout = identical(input$xreg_eval_mode, "observed"),
          future_scenario = future_scenario(),
          xreg_fallback = input$xreg_fallback_strategy
        ),
        error = function(e) {
          showNotification(
            paste("SARIMA/SARIMAX failed:", e$message),
            type = "error",
            duration = NULL
          )
          NULL
        }
      )
      incProgress(0.9)
    })
  })

  output$arima_status <- renderUI({
    if (is.null(rv$sarimax)) {
      return(div(class = "warn", "Fit the model to populate results."))
    }

    div(
      class = "good",
      tags$b(rv$sarimax$name),
      " | validation RMSE = ", fmt(rv$sarimax$val_rmse, 3),
      " | ", rv$sarimax$notes
    )
  })

  output$arima_equation <- renderUI({
    req(rv$sarimax)

    render_model_equation_ui(
      rv$sarimax,
      external_names = if (
        isTRUE(rv$sarimax$use_xreg)
      ) {
        rv$external
      } else {
        character()
      }
    )
  })

  output$arima_rmse <- renderUI({
    req(rv$sarimax)
    metric_card("RMSE", fmt(rv$sarimax$metrics$RMSE, 2))
  })
  output$arima_mase <- renderUI({
    req(rv$sarimax)
    metric_card("MASE", fmt(rv$sarimax$metrics$MASE, 3), "<1 beats seasonal-naive scale")
  })
  output$arima_smape <- renderUI({
    req(rv$sarimax)
    metric_card("sMAPE", pct(rv$sarimax$metrics$sMAPE, 1))
  })
  output$arima_cov <- renderUI({
    req(rv$sarimax)
    metric_card("95% coverage", pct(rv$sarimax$interval_metrics$Coverage, 1))
  })

  output$arima_plot <- renderPlot({
    req(rv$sarimax)

    d <- data.frame(
      date = rv$test$date,
      actual = rv$test[[rv$target]],
      pred = rv$sarimax$pred_test,
      lo = rv$sarimax$test_ci$lower,
      hi = rv$sarimax$test_ci$upper
    )

    ggplot(d, aes(date)) +
      geom_ribbon(aes(ymin = lo, ymax = hi), alpha = 0.18) +
      geom_line(aes(y = actual, colour = "Actual"), linewidth = 0.7) +
      geom_line(aes(y = pred, colour = rv$sarimax$name), linewidth = 0.7) +
      labs(x = NULL, y = rv$target, colour = NULL, title = "Held-out test forecast") +
      theme_minimal(base_size = 11) +
      theme(legend.position = "top")
  })

  output$arima_summary <- renderPrint({
    req(rv$sarimax)
    print(summary(rv$sarimax$model))
  })

  # --------------------------------------------------------------------------
  # Prophet
  # --------------------------------------------------------------------------
  output$prophet_availability <- renderUI({
    if (HAS_PROPHET) {
      div(class = "good", "prophet ", pkg_version_or_na("prophet"), " available")
    } else {
      div(class = "bad", "prophet is not installed. install.packages('prophet')")
    }
  })

  observeEvent(input$fit_prophet, {
    req(rv$train, rv$test, rv$df)
    if (!require_current_configuration()) return()

    if (!HAS_PROPHET) {
      showNotification("prophet is not installed.", type = "error")
      return()
    }

    withProgress(message = "Fitting Prophet", value = 0.1, {
      rv$prophet <- tryCatch(
        fit_prophet_result(
          train_df = rv$train,
          test_df = rv$test,
          full_df = rv$df,
          target = rv$target,
          external = rv$external,
          val_n = input$val_n,
          future_h = input$future_h,
          use_xreg = isTRUE(input$prophet_xreg),
          growth = input$prophet_growth,
          cp_prior = input$cp_prior,
          season_prior = input$season_prior,
          observed_holdout = identical(input$xreg_eval_mode, "observed"),
          future_scenario = future_scenario(),
          xreg_fallback = input$xreg_fallback_strategy
        ),
        error = function(e) {
          showNotification(
            paste("Prophet failed:", e$message),
            type = "error",
            duration = NULL
          )
          NULL
        }
      )
      incProgress(0.9)
    })
  })

  output$prophet_status <- renderUI({
    if (is.null(rv$prophet)) {
      return(div(class = "warn", "Fit Prophet to populate results."))
    }
    div(class = "good", rv$prophet$notes)
  })

  output$prophet_equation <- renderUI({
    req(rv$prophet)

    render_model_equation_ui(
      rv$prophet,
      external_names = if (
        isTRUE(rv$prophet$use_xreg)
      ) {
        rv$external
      } else {
        character()
      }
    )
  })

  output$prophet_metrics <- renderTable({
    req(rv$prophet)
    cbind(
      rv$prophet$metrics[
        c("RMSE", "MAE", "MASE", "RMSSE", "sMAPE", "WAPE", "R2", "Bias")
      ],
      rv$prophet$interval_metrics
    )
  }, digits = 3, striped = TRUE, bordered = TRUE)

  output$prophet_plot <- renderPlot({
    req(rv$prophet)

    d <- data.frame(
      date = rv$test$date,
      actual = rv$test[[rv$target]],
      pred = rv$prophet$pred_test,
      lo = rv$prophet$test_ci$lower,
      hi = rv$prophet$test_ci$upper
    )

    ggplot(d, aes(date)) +
      geom_ribbon(aes(ymin = lo, ymax = hi), alpha = 0.18) +
      geom_line(aes(y = actual, colour = "Actual"), linewidth = 0.7) +
      geom_line(aes(y = pred, colour = "Prophet"), linewidth = 0.7) +
      labs(x = NULL, y = rv$target, colour = NULL) +
      theme_minimal(base_size = 11) +
      theme(legend.position = "top")
  })

  # --------------------------------------------------------------------------
  # torch
  # --------------------------------------------------------------------------
  deep_config_signature <- reactive({
    paste(
      rv$applied_signature %||% "no-data",
      input$deep_cell,
      input$deep_objective,
      input$deep_wet_threshold %||% 1,
      input$deep_occurrence_weight %||% 0.5,
      input$deep_log,
      input$deep_lookback,
      input$deep_hidden,
      input$deep_layers,
      input$deep_attention,
      input$deep_bidirectional,
      input$deep_dropout,
      input$deep_loss,
      input$deep_batch_size,
      input$deep_validation_fraction,
      input$deep_epochs,
      input$deep_patience,
      input$deep_lr,
      input$deep_weight_decay,
      input$deep_gradient_clip,
      input$deep_device,
      input$deep_seed,
      input$xreg_eval_mode,
      input$xreg_fallback_strategy,
      sep = "|"
    )
  })

  observeEvent(input$apply_deep_preset, {
    preset <- input$deep_preset %||% "balanced"

    settings <- switch(
      preset,
      small = list(
        cell = "GRU", lookback = 12, hidden = 16, layers = 1,
        dropout = 0.10, attention = TRUE, bidirectional = FALSE,
        batch = "8", val_fraction = 0.20, epochs = 180,
        patience = 20, lr = 0.001, weight_decay = 0.003
      ),
      capacity = list(
        cell = "LSTM", lookback = 24, hidden = 64, layers = 2,
        dropout = 0.25, attention = TRUE, bidirectional = TRUE,
        batch = "32", val_fraction = 0.15, epochs = 320,
        patience = 35, lr = 0.0008, weight_decay = 0.001
      ),
      list(
        cell = "LSTM", lookback = 12, hidden = 32, layers = 1,
        dropout = 0.15, attention = TRUE, bidirectional = FALSE,
        batch = "16", val_fraction = 0.15, epochs = 220,
        patience = 25, lr = 0.001, weight_decay = 0.001
      )
    )

    updateSelectInput(session, "deep_cell", selected = settings$cell)
    updateSliderInput(session, "deep_lookback", value = settings$lookback)
    updateSliderInput(session, "deep_hidden", value = settings$hidden)
    updateSliderInput(session, "deep_layers", value = settings$layers)
    updateSliderInput(session, "deep_dropout", value = settings$dropout)
    updateCheckboxInput(session, "deep_attention", value = settings$attention)
    updateCheckboxInput(session, "deep_bidirectional", value = settings$bidirectional)
    updateSelectInput(session, "deep_batch_size", selected = settings$batch)
    updateSliderInput(session, "deep_validation_fraction", value = settings$val_fraction)
    updateSliderInput(session, "deep_epochs", value = settings$epochs)
    updateSliderInput(session, "deep_patience", value = settings$patience)
    updateNumericInput(session, "deep_lr", value = settings$lr)
    updateNumericInput(session, "deep_weight_decay", value = settings$weight_decay)

    showNotification(
      paste("Applied", input$deep_preset, "deep-learning preset."),
      type = "message"
    )
  })

  output$torch_availability <- renderUI({
    if (HAS_TORCH) {
      torch_is_legacy <- TORCH_VERSION < TORCH_MIN_VERSION
      div(
        class = if (torch_is_legacy) "warn" else "good",
        "torch ", pkg_version_or_na("torch"),
        if (tryCatch(torch::cuda_is_available(), error = function(e) FALSE)) {
          " | CUDA detected; Safe automatic still uses CPU"
        } else " | CPU mode",
        if (torch_is_legacy) {
          " | Update torch and restart R before training"
        } else {
          " | CPU-safe dispatcher mode"
        }
      )
    } else {
      div(
        class = "bad",
        "torch is not installed. install.packages('torch'); torch::install_torch()"
      )
    }
  })

  output$deep_configuration_advice <- renderUI({
    input_size <- 3L + length(rv$external %||% character())
    estimate <- deep_parameter_estimate(
      input_size = input_size,
      cell = input$deep_cell %||% "LSTM",
      hidden = input$deep_hidden %||% 32,
      layers = input$deep_layers %||% 1,
      bidirectional = isTRUE(input$deep_bidirectional),
      attention = isTRUE(input$deep_attention),
      objective = input$deep_objective %||% "hurdle"
    )

    if (is.null(rv$train)) {
      return(
        div(
          class = "info",
          "Estimated trainable parameters: ",
          format(round(estimate), big.mark = ",", scientific = FALSE),
          ". Apply a dataset to obtain the capacity audit."
        )
      )
    }

    sequences <- max(1L, nrow(rv$train) - as.integer(input$deep_lookback))
    ratio <- estimate / sequences
    wet_threshold <- as.numeric(input$deep_wet_threshold %||% 1)
    wet_n <- sum(rv$train[[rv$target]] >= wet_threshold)
    dry_n <- nrow(rv$train) - wet_n
    sparse_regime <- identical(input$deep_objective, "hurdle") &&
      (wet_n < 8L || dry_n < 8L)

    cls <- if (ratio > 100 || sparse_regime || sequences < 48L) "warn" else "good"

    div(
      class = cls,
      tags$b("Capacity audit: "),
      format(round(estimate), big.mark = ",", scientific = FALSE),
      " parameters / ", sequences, " sequences (",
      fmt(ratio, 1), " parameters per sequence). ",
      if (sparse_regime) {
        paste0(
          "The hurdle classes are sparse (wet = ", wet_n,
          ", dry = ", dry_n, "); revise the threshold or use amount-only mode."
        )
      } else if (ratio > 100) {
        "This is highly over-parameterized for the available history; prefer the small preset and require rolling-CV evidence."
      } else {
        "Use early stopping and compare with simple baselines; this ratio is descriptive, not a formal adequacy test."
      }
    )
  })

  observeEvent(input$fit_deep, {
    req(rv$train, rv$test, rv$df)
    if (!require_current_configuration()) return()
    rv$deep_error <- NULL

    if (!HAS_TORCH) {
      rv$deep_error <- list(
        timestamp = Sys.time(),
        message = "torch is not installed.",
        stage_path = "preflight",
        configuration = "No torch package was detected in this R session."
      )
      showNotification("torch is not installed.", type = "error")
      return()
    }

    if (nrow(rv$train) < input$deep_lookback + 40L) {
      rv$deep_error <- list(
        timestamp = Sys.time(),
        message = "Training history is too short for this lookback and validation design.",
        stage_path = "preflight",
        configuration = paste0(
          "training rows=", nrow(rv$train),
          "; lookback=", input$deep_lookback
        )
      )
      showNotification(
        "Training history is too short for this lookback and validation design.",
        type = "error"
      )
      return()
    }

    if (
      identical(input$deep_objective, "hurdle") &&
      length(unique(rv$train[[rv$target]] >= input$deep_wet_threshold)) < 2L
    ) {
      rv$deep_error <- list(
        timestamp = Sys.time(),
        message = "The wet-month threshold creates only one class in training.",
        stage_path = "preflight",
        configuration = paste0(
          "objective=hurdle; wet threshold=", input$deep_wet_threshold,
          "; training rows=", nrow(rv$train)
        )
      )
      showNotification(
        "The wet-month threshold creates only one class in training. Change the threshold or select amount-only mode.",
        type = "error",
        duration = NULL
      )
      return()
    }

    rv$deep_cv <- NULL

    withProgress(message = paste("Training torch", input$deep_cell), value = 0, {
      rv$deep <- tryCatch(
        fit_deep_result(
          train_df = rv$train,
          test_df = rv$test,
          full_df = rv$df,
          target = rv$target,
          external = rv$external,
          val_n = input$val_n,
          future_h = input$future_h,
          cell = input$deep_cell,
          lookback = input$deep_lookback,
          hidden = input$deep_hidden,
          layers = input$deep_layers,
          dropout = input$deep_dropout,
          epochs = input$deep_epochs,
          lr = input$deep_lr,
          patience = input$deep_patience,
          seed = input$deep_seed,
          log_target = isTRUE(input$deep_log),
          objective = input$deep_objective,
          wet_threshold = as.numeric(input$deep_wet_threshold %||% 1),
          occurrence_weight = as.numeric(input$deep_occurrence_weight %||% 0.5),
          attention = isTRUE(input$deep_attention),
          bidirectional = isTRUE(input$deep_bidirectional),
          batch_size = as.integer(input$deep_batch_size),
          loss_name = input$deep_loss,
          weight_decay = as.numeric(input$deep_weight_decay),
          gradient_clip = as.numeric(input$deep_gradient_clip),
          validation_fraction = as.numeric(input$deep_validation_fraction),
          device_preference = input$deep_device,
          observed_holdout = identical(input$xreg_eval_mode, "observed"),
          future_scenario = future_scenario(),
          xreg_fallback = input$xreg_fallback_strategy,
          progress = function(v, msg) {
            setProgress(value = min(1, v), detail = msg)
          }
        ),
        error = function(e) {
          stage_path <- if (inherits(e, "rain_torch_stage_error")) {
            paste(e$stage_path %||% character(), collapse = " -> ")
          } else {
            "unclassified model stage"
          }
          rv$deep_error <- list(
            timestamp = Sys.time(),
            message = format_torch_user_error(e),
            raw_message = conditionMessage(e),
            stage_path = stage_path,
            configuration = paste0(
              "cell=", input$deep_cell,
              "; objective=", input$deep_objective,
              "; lookback=", input$deep_lookback,
              "; hidden=", input$deep_hidden,
              "; layers=", input$deep_layers,
              "; attention=", isTRUE(input$deep_attention),
              "; device request=", input$deep_device,
              "; torch=", as.character(TORCH_VERSION),
              "; app=", APP_VERSION
            )
          )
          showNotification(
            "Neural training stopped. The exact stage and repair guidance are shown in the red diagnostic panel.",
            type = "error",
            duration = NULL
          )
          NULL
        }
      )
    })

    if (!is.null(rv$deep)) {
      rv$deep_error <- NULL
      rv$deep$config_signature <- isolate(deep_config_signature())
    }
  })

  output$deep_error_panel <- renderUI({
    error_info <- rv$deep_error
    if (is.null(error_info)) return(NULL)

    div(
      class = "bad",
      h4(icon("exclamation-triangle"), " Neural run diagnostic"),
      p(
        tags$b("Stage: "),
        error_info$stage_path %||% "unclassified model stage"
      ),
      tags$pre(
        style = paste(
          "white-space:pre-wrap; overflow-wrap:anywhere;",
          "background:#fff; color:#7f1d1d; border:1px solid #fecaca;",
          "padding:10px; border-radius:6px;"
        ),
        error_info$message %||% "Unknown neural-model error."
      ),
      p(tags$b("Run configuration: "), error_info$configuration %||% "unavailable"),
      p(
        "The app has discarded the incomplete fit; no partial result is used in metrics, forecasts, or conclusions."
      ),
      downloadButton(
        "download_deep_error_txt",
        "Download diagnostic report",
        class = "btn-danger"
      )
    )
  })

  output$download_deep_error_txt <- downloadHandler(
    filename = function() {
      paste0("neural_run_diagnostic_", Sys.Date(), ".txt")
    },
    content = function(file) {
      req(rv$deep_error)
      info <- rv$deep_error
      writeLines(
        c(
          "Deep Learning Rainfall Prediction — neural run diagnostic",
          paste("Timestamp:", format(info$timestamp, "%Y-%m-%d %H:%M:%S %Z")),
          paste("App version:", APP_VERSION),
          paste("torch version:", as.character(TORCH_VERSION)),
          paste("Stage:", info$stage_path %||% "unclassified"),
          paste("Configuration:", info$configuration %||% "unavailable"),
          "",
          "Displayed message:",
          info$message %||% "Unknown neural-model error.",
          "",
          "Raw message:",
          info$raw_message %||% info$message %||% "Unknown neural-model error."
        ),
        con = file,
        useBytes = TRUE
      )
    }
  )

  output$deep_status <- renderUI({
    if (is.null(rv$deep)) {
      return(
        div(
          class = "warn",
          tags$b("No neural model fitted. "),
          "Review the capacity audit, train a rainfall network, and then use deep rolling CV before making an operational choice."
        )
      )
    }

    if (!identical(rv$deep$config_signature %||% "", deep_config_signature())) {
      return(
        div(
          class = "warn",
          tags$b("Neural settings changed after fitting. "),
          "The displayed results belong to the previous configuration. Retrain the rainfall network before comparing or exporting it."
        )
      )
    }

    div(
      class = "good",
      tags$b(rv$deep$name),
      " | ", if (identical(rv$deep$objective, "hurdle")) {
        "two-part rainfall objective"
      } else {
        "continuous amount objective"
      },
      " | best epoch ", rv$deep$best_epoch, " of ", rv$deep$stopped_epoch,
      " | validation RMSE ", fmt(rv$deep$val_rmse, 3),
      " | ", format(round(rv$deep$parameter_count), big.mark = ",", scientific = FALSE),
      " parameters | device ", rv$deep$device,
      if (!is.null(rv$deep$cuda_fallback_reason)) {
        " | CUDA transfer failed safely; CPU fallback used"
      }
    )
  })

  output$deep_metric_cards <- renderUI({
    req(rv$deep)
    m <- rv$deep$metrics
    e <- rv$deep$event_metrics

    metric <- function(label, value) {
      div(
        class = "deep-metric",
        div(class = "deep-metric-label", label),
        div(class = "deep-metric-value", value)
      )
    }

    div(
      class = "deep-metric-grid",
      metric("Holdout RMSE", fmt(m$RMSE[1], 2)),
      metric("Holdout MASE", fmt(m$MASE[1], 2)),
      metric("95% coverage", pct(rv$deep$interval_metrics$Coverage[1], 1)),
      metric("Wet-event F1", pct(e$F1_pct[1], 1)),
      metric("Wet-event AUC", fmt(e$AUC[1], 3)),
      metric("Best epoch", paste0(rv$deep$best_epoch, "/", rv$deep$stopped_epoch))
    )
  })

  output$deep_equation <- renderUI({
    req(rv$deep)

    render_model_equation_ui(
      rv$deep,
      external_names = if (
        isTRUE(rv$deep$use_xreg)
      ) {
        rv$external
      } else {
        character()
      }
    )
  })

  output$deep_metrics <- renderTable({
    req(rv$deep)
    cbind(
      rv$deep$metrics[
        c("RMSE", "MAE", "MASE", "RMSSE", "sMAPE", "WAPE", "R2", "Bias")
      ],
      rv$deep$interval_metrics
    )
  }, digits = 3, striped = TRUE, bordered = TRUE)

  output$deep_event_metrics <- renderTable({
    req(rv$deep)
    e <- as.data.frame(rv$deep$event_metrics, stringsAsFactors = FALSE)
    scalar <- function(name) {
      value <- e[[name]]
      if (is.null(value) || !length(value)) NA_real_ else as.numeric(value[1])
    }

    data.frame(
      Metric = c(
        "Evaluated months", "Wet threshold", "Observed wet rate",
        "Accuracy", "Balanced accuracy", "Precision", "Recall",
        "Specificity", "F1 score", "Brier score", "ROC AUC",
        "Wet-month MAE", "Dry-month false-alarm rate"
      ),
      Value = c(
        scalar("N"), scalar("Wet_threshold"), scalar("Wet_rate_pct"),
        scalar("Accuracy_pct"), scalar("Balanced_accuracy_pct"),
        scalar("Precision_pct"), scalar("Recall_pct"),
        scalar("Specificity_pct"), scalar("F1_pct"), scalar("Brier"),
        scalar("AUC"), scalar("Wet_month_MAE"),
        scalar("Dry_month_false_alarm_pct")
      ),
      Unit = c(
        "months", "rainfall units", "%", "%", "%", "%", "%", "%",
        "%", "0–1 (lower is better)", "0–1 (higher is better)",
        "rainfall units", "%"
      ),
      stringsAsFactors = FALSE,
      check.names = FALSE
    )
  }, digits = 3, striped = TRUE, bordered = TRUE)

  output$deep_event_metrics_note <- renderUI({
    req(rv$deep)
    e <- as.data.frame(rv$deep$event_metrics, stringsAsFactors = FALSE)
    scalar <- function(name) {
      value <- e[[name]]
      if (is.null(value) || !length(value)) NA_real_ else as.numeric(value[1])
    }

    n <- scalar("N")
    wet_rate <- scalar("Wet_rate_pct")
    threshold <- scalar("Wet_threshold")
    if (
      !is.finite(n) || !is.finite(wet_rate) ||
        (wet_rate > 0 && wet_rate < 100)
    ) {
      return(NULL)
    }

    all_wet <- wet_rate >= 100
    div(
      class = "warn",
      tags$b("Single-class holdout: "),
      if (all_wet) {
        paste0(
          "all ", round(n), " evaluated months are wet at threshold ",
          fmt(threshold, 2), ". Specificity, dry-month false-alarm rate, ",
          "balanced accuracy and ROC AUC are undefined because no dry month is available. "
        )
      } else {
        paste0(
          "all ", round(n), " evaluated months are dry at threshold ",
          fmt(threshold, 2), ". Precision, recall, F1, balanced accuracy and ROC AUC ",
          "are undefined because no wet month is available. "
        )
      },
      "Do not interpret overall accuracy as two-class discrimination; add rolling-origin folds containing both classes."
    )
  })

  output$deep_generalization_ui <- renderUI({
    req(rv$deep)

    train_best <- rv$deep$best_training_loss
    validation_best <- rv$deep$best_validation_loss
    relative_gap <- if (is.finite(train_best) && train_best > 1e-12) {
      100 * (validation_best - train_best) / train_best
    } else {
      NA_real_
    }

    status_class <- if (is.finite(relative_gap) && relative_gap > 75) {
      "warn"
    } else {
      "good"
    }

    div(
      class = status_class,
      tags$b("Generalization audit: "),
      "best training loss = ", fmt(train_best, 5),
      "; best internal-validation loss = ", fmt(validation_best, 5),
      "; relative gap = ", pct(relative_gap, 1), ". ",
      if (is.finite(relative_gap) && relative_gap > 75) {
        "The validation gap is large; reduce capacity or strengthen regularization and verify with rolling CV."
      } else {
        "No large loss gap is visible, but only out-of-origin validation can establish temporal generalization."
      }
    )
  })

  output$deep_training_summary <- renderTable({
    req(rv$deep)
    data.frame(
      Item = c(
        "Architecture", "Objective", "Lookback", "Sequence features",
        "Target-month features",
        "Train sequences", "Validation sequences", "Parameters",
        "Batch size", "Optimizer", "Device", "Training seconds"
      ),
      Value = c(
        paste0(
          if (isTRUE(rv$deep$bidirectional)) "Bi" else "",
          rv$deep$cell, " × ", rv$deep$layers,
          if (isTRUE(rv$deep$attention)) " + attention" else ""
        ),
        rv$deep$objective,
        rv$deep$lookback,
        rv$deep$input_size,
        rv$deep$future_input_size,
        rv$deep$train_sequences,
        rv$deep$internal_validation_sequences,
        format(round(rv$deep$parameter_count), big.mark = ",", scientific = FALSE),
        rv$deep$batch_size,
        paste0("AdamW / ", toupper(rv$deep$loss_name)),
        rv$deep$device,
        fmt(rv$deep$training_seconds, 1)
      ),
      stringsAsFactors = FALSE
    )
  }, striped = TRUE, bordered = TRUE, spacing = "xs")

  output$deep_loss_plot <- renderPlot({
    req(rv$deep)

    n <- length(rv$deep$train_loss)
    d <- data.frame(
      epoch = rep(seq_len(n), 2),
      loss = c(rv$deep$train_loss, rv$deep$val_loss),
      set = rep(c("Train", "Internal validation"), each = n)
    )
    d$loss <- pmax(d$loss, 1e-10)

    ggplot(d, aes(epoch, loss, colour = set)) +
      geom_line(linewidth = 0.65) +
      geom_vline(xintercept = rv$deep$best_epoch, linetype = "dashed") +
      scale_y_log10() +
      labs(
        x = "Epoch", y = "Training objective (log scale)", colour = NULL,
        title = "Neural convergence and early stopping",
        subtitle = "Dashed line = epoch with minimum internal-validation loss"
      ) +
      theme_minimal(base_size = 11) +
      theme(legend.position = "top")
  })

  output$deep_training_history_dt <- DT::renderDT({
    req(rv$deep)
    n <- length(rv$deep$train_loss)
    d <- data.frame(
      Epoch = seq_len(n),
      Training_loss = rv$deep$train_loss,
      Validation_loss = rv$deep$val_loss,
      Generalization_gap = rv$deep$val_loss - rv$deep$train_loss,
      Best_epoch = seq_len(n) == rv$deep$best_epoch
    )

    dt_table(
      fmt_num_df(d, 6),
      page_length = 15,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE,
      caption = "Complete optimization trace for the holdout-evaluation neural fit."
    )
  }, server = FALSE)

  output$deep_test_plot <- renderPlot({
    req(rv$deep)

    d <- data.frame(
      date = rv$test$date,
      actual = rv$test[[rv$target]],
      pred = rv$deep$pred_test,
      lo = rv$deep$test_ci$lower,
      hi = rv$deep$test_ci$upper
    )

    ggplot(d, aes(date)) +
      geom_ribbon(aes(ymin = lo, ymax = hi), alpha = 0.18) +
      geom_line(aes(y = actual, colour = "Actual"), linewidth = 0.7) +
      geom_line(aes(y = pred, colour = rv$deep$name), linewidth = 0.7) +
      labs(x = NULL, y = rv$target, colour = NULL) +
      theme_minimal(base_size = 11) +
      theme(legend.position = "top")
  })

  output$deep_future_plot <- renderPlot({
    if (is.null(rv$deep) || is.null(rv$df) || is.null(rv$target)) {
      draw_deep_future_plot_message(
        "Train the neural rainfall model to display its future forecast."
      )
      return(invisible(NULL))
    }

    plot_data <- tryCatch(
      deep_future_plot_frame(rv$deep, rv$df$date),
      error = function(e) {
        structure(
          list(message = conditionMessage(e)),
          class = "deep_future_plot_error"
        )
      }
    )

    if (inherits(plot_data, "deep_future_plot_error")) {
      draw_deep_future_plot_message(plot_data$message)
      return(invisible(NULL))
    }

    tryCatch(
      draw_deep_future_plot(
        plot_data,
        target_name = rv$target,
        objective = rv$deep$objective %||% "hurdle"
      ),
      error = function(e) {
        draw_deep_future_plot_message(conditionMessage(e))
      }
    )
  })

  deep_future_table_data <- reactive({
    req(rv$deep)
    h <- length(rv$deep$pred_future)
    req(h > 0L)

    numeric_h <- function(x) {
      z <- as.numeric(x)
      if (length(z) < h) z <- c(z, rep(NA_real_, h - length(z)))
      z[seq_len(h)]
    }

    data.frame(
      Horizon = seq_len(h),
      Date = as.character(format(
        future_months(max(rv$df$date), h), "%Y-%m"
      )),
      Forecast = numeric_h(rv$deep$pred_future),
      Lo95 = numeric_h(rv$deep$ci_future$lower),
      Hi95 = numeric_h(rv$deep$ci_future$upper),
      Wet_probability = if (identical(rv$deep$objective, "hurdle")) {
        numeric_h(rv$deep$wet_probability_future)
      } else {
        rep(NA_real_, h)
      },
      stringsAsFactors = FALSE,
      check.names = FALSE
    )
  })

  output$deep_future_table <- renderTable({
    fmt_num_df(deep_future_table_data(), 4)
  }, digits = 4, striped = TRUE, bordered = TRUE, spacing = "xs")

  output$download_deep_future_csv <- downloadHandler(
    filename = function() {
      paste0("deep_learning_future_forecast_", Sys.Date(), ".csv")
    },
    content = function(file) {
      utils::write.csv(
        deep_future_table_data(),
        file,
        row.names = FALSE,
        na = ""
      )
    },
    contentType = "text/csv"
  )

  output$deep_attention_plot <- renderPlot({
    req(rv$deep)
    a <- rv$deep$attention_future

    if (is.null(a) || !length(a)) {
      return(
        ggplot() +
          annotate(
            "text", x = 0, y = 0,
            label = "Temporal attention was not enabled for this fitted model."
          ) +
          theme_void()
      )
    }

    nr <- nrow(a)
    nc <- ncol(a)
    d <- data.frame(
      Horizon = rep(seq_len(nr), times = nc),
      Lag = rep(seq(-nc, -1L), each = nr),
      Weight = as.vector(a)
    )

    ggplot(d, aes(Lag, Horizon, fill = Weight)) +
      geom_tile(colour = "white", linewidth = 0.25) +
      scale_fill_gradient(low = "#ecfeff", high = "#0f766e") +
      scale_y_reverse(breaks = seq_len(nr)) +
      scale_x_continuous(breaks = seq(-nc, -1L, by = max(1L, floor(nc / 6L)))) +
      labs(
        x = "Months before each recursive forecast origin",
        y = "Forecast horizon",
        fill = "Attention",
        title = "Temporal-attention map",
        subtitle = "Columns near -1 are the most recent values in each evolving lookback window"
      ) +
      theme_minimal(base_size = 11)
  })

  deep_diagram_model <- reactive({
    if (!is.null(rv$deep)) return(rv$deep)

    input_size <- 3L + length(rv$external %||% character())
    list(
      cell = input$deep_cell %||% "LSTM",
      lookback = input$deep_lookback %||% 12L,
      input_size = input_size,
      hidden = input$deep_hidden %||% 32L,
      layers = input$deep_layers %||% 1L,
      dropout = input$deep_dropout %||% 0.15,
      objective = input$deep_objective %||% "hurdle",
      wet_threshold = input$deep_wet_threshold %||% 1,
      occurrence_weight = input$deep_occurrence_weight %||% 0.5,
      bidirectional = isTRUE(input$deep_bidirectional),
      attention = isTRUE(input$deep_attention),
      validation_fraction = input$deep_validation_fraction %||% 0.15,
      loss_name = input$deep_loss %||% "huber",
      batch_size = as.integer(input$deep_batch_size %||% 16L),
      learning_rate = input$deep_lr %||% 0.001,
      weight_decay = input$deep_weight_decay %||% 0.001,
      gradient_clip = input$deep_gradient_clip %||% 1,
      log_target = isTRUE(input$deep_log),
      parameter_count = deep_parameter_estimate(
        input_size,
        input$deep_cell %||% "LSTM",
        input$deep_hidden %||% 32L,
        input$deep_layers %||% 1L,
        isTRUE(input$deep_bidirectional),
        isTRUE(input$deep_attention),
        input$deep_objective %||% "hurdle"
      )
    )
  })

  output$deep_pipeline_svg_ui <- renderUI({
    deep_diagram_viewer(
      deep_pipeline_svg(deep_diagram_model()),
      viewer_id = "deep_pipeline_viewer",
      initial_zoom = 160L,
      description = "Landscape view. Drag horizontally to follow development, sealed audit and operational forecasting."
    )
  })

  output$deep_forecast_svg_ui <- renderUI({
    deep_diagram_viewer(
      deep_forecast_architecture_svg(deep_diagram_model()),
      viewer_id = "deep_forecast_viewer",
      initial_zoom = 175L,
      description = "Landscape view. Drag horizontally from the two inputs through the neural heads and recursive output."
    )
  })

  output$deep_detailed_svg_ui <- renderUI({
    deep_diagram_viewer(
      deep_detailed_svg(deep_diagram_model()),
      viewer_id = "deep_detailed_viewer",
      initial_zoom = 85L,
      description = "Zoom 50–350%. Drag or use the scrollbars to inspect every layer."
    )
  })

  output$deep_selected_model_status_ui <- renderUI({
    if (is.null(rv$deep)) {
      div(
        class = "info",
        tags$b("Current selection preview. "),
        "Train the rainfall network to lock the selected architecture and display fitted epochs, device and measured parameter count."
      )
    } else {
      div(
        class = "good",
        tags$b("Fitted neural model. "),
        "The diagram and specification table below are generated from the trained model object, not generic defaults."
      )
    }
  })

  output$deep_selected_model_spec_table <- renderTable({
    m <- deep_diagram_model()
    value_or <- function(value, fallback = "Not available") {
      if (is.null(value) || !length(value) || all(is.na(value))) fallback else as.character(value[1])
    }
    parameter_label <- if (is.finite(as.numeric(m$parameter_count %||% NA_real_))) {
      format(
        round(as.numeric(m$parameter_count)),
        big.mark = ",", scientific = FALSE
      )
    } else {
      "Not available"
    }
    objective_label <- if (identical(m$objective, "hurdle")) {
      "Wet/dry occurrence + conditional positive amount"
    } else {
      "Continuous non-negative rainfall amount"
    }

    data.frame(
      Component = c(
        "Specification source", "Recurrent cell", "Rainfall objective",
        "Input tensor", "Hidden width", "Recurrent depth", "Direction",
        "Temporal readout", "Dropout", "Amount loss", "Optimizer",
        "Learning rate", "AdamW weight decay", "Gradient clipping norm",
        "Mini-batch size", "Internal validation", "Trainable parameters",
        "Best / stopped epoch", "Compute device"
      ),
      `Selected configuration` = c(
        if (is.null(rv$deep)) "Current UI selection (not yet fitted)" else "Fitted neural model object",
        value_or(m$cell),
        objective_label,
        paste0("batch × ", value_or(m$lookback), " months × ", value_or(m$input_size), " features"),
        value_or(m$hidden),
        value_or(m$layers),
        if (isTRUE(m$bidirectional)) "Bidirectional past encoder" else "Forward past encoder",
        if (isTRUE(m$attention)) "Learned temporal attention" else "Final hidden state",
        value_or(m$dropout),
        toupper(value_or(m$loss_name, "Configured")),
        "AdamW",
        value_or(m$learning_rate),
        value_or(m$weight_decay),
        value_or(m$gradient_clip),
        value_or(m$batch_size),
        paste0(round(100 * as.numeric(m$validation_fraction %||% 0.15)), "% chronological tail"),
        parameter_label,
        paste0(value_or(m$best_epoch), " / ", value_or(m$stopped_epoch)),
        value_or(m$device, if (is.null(rv$deep)) "Selected at training" else "Not available")
      ),
      stringsAsFactors = FALSE,
      check.names = FALSE
    )
  }, striped = TRUE, bordered = TRUE, spacing = "xs")

  output$deep_forecast_pipeline_table <- renderTable({
    m <- deep_diagram_model()
    objective_outputs <- if (identical(m$objective, "hurdle")) {
      "Wet probability × conditional positive amount"
    } else {
      "Continuous non-negative rainfall amount"
    }
    readout <- if (isTRUE(m$attention)) {
      "Learned temporal-attention context"
    } else {
      "Final encoded hidden state"
    }

    data.frame(
      Stage = c(
        "1. Historical window", "2. Recurrent encoder", "3. Temporal readout",
        "4. Rainfall output head", "5. Recursive update",
        "6. Validation-calibrated uncertainty"
      ),
      Inputs = c(
        paste0(m$lookback, " months of rainfall, calendar terms and selected lagged predictors"),
        paste0(m$input_size, " scaled sequence features"),
        paste0(m$lookback, " encoded time steps plus target-month predictors"),
        readout,
        "Current point forecast and next-month predictor scenario",
        "Frozen validation residuals"
      ),
      Transformation = c(
        "Training-only transform and chronological sequence construction",
        paste0(
          if (isTRUE(m$bidirectional)) "Bidirectional " else "Forward ",
          m$cell, " with ", m$layers, " layer(s) and ", m$hidden, " hidden units"
        ),
        readout,
        objective_outputs,
        "Feed forecast into the next lookback window without future target leakage",
        "Apply empirical absolute-error quantile around the recursive point path"
      ),
      Output = c(
        "Leakage-safe input tensor", "Encoded temporal states", "Forecast context",
        "One-month-ahead rainfall point forecast", "Next recursive forecast origin",
        "Point forecast with lower and upper limits"
      ),
      stringsAsFactors = FALSE,
      check.names = FALSE
    )
  }, striped = TRUE, bordered = TRUE, spacing = "xs")

  outputOptions(output, "deep_pipeline_svg_ui", suspendWhenHidden = FALSE)
  outputOptions(output, "deep_forecast_svg_ui", suspendWhenHidden = FALSE)
  outputOptions(output, "deep_detailed_svg_ui", suspendWhenHidden = FALSE)

  output$download_deep_pipeline_svg <- downloadHandler(
    filename = function() "deep_learning_pipeline_overview.svg",
    content = function(file) {
      writeLines(
        gsub('^<div class="deep-diagram-shell">|</div>$', "", deep_pipeline_svg(deep_diagram_model())),
        file,
        useBytes = TRUE
      )
    },
    contentType = "image/svg+xml"
  )

  output$download_deep_forecast_svg <- downloadHandler(
    filename = function() "deep_learning_forecast_architecture.svg",
    content = function(file) {
      writeLines(
        gsub('^<div class="deep-diagram-shell">|</div>$', "", deep_forecast_architecture_svg(deep_diagram_model())),
        file,
        useBytes = TRUE
      )
    },
    contentType = "image/svg+xml"
  )

  output$download_deep_detailed_svg <- downloadHandler(
    filename = function() "deep_learning_detailed_model.svg",
    content = function(file) {
      writeLines(
        gsub('^<div class="deep-diagram-shell">|</div>$', "", deep_detailed_svg(deep_diagram_model())),
        file,
        useBytes = TRUE
      )
    },
    contentType = "image/svg+xml"
  )

  output$deep_parameter_dt <- DT::renderDT({
    req(rv$deep)
    spec <- deep_numeric_spec(
      rv$deep,
      external_names = if (isTRUE(rv$deep$use_xreg)) rv$external else character()
    )

    dt_table(
      fmt_num_df(spec$table, 6),
      page_length = 18,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE,
      caption = spec$notes
    )
  }, server = FALSE)

  observeEvent(input$run_deep_cv, {
    req(rv$train, rv$target)
    if (!require_current_configuration()) return()

    if (!HAS_TORCH) {
      showNotification("torch is not installed.", type = "error")
      return()
    }

    if (nrow(rv$train) < input$deep_lookback + input$deep_cv_h + 30L) {
      showNotification(
        "Training history is too short for the selected deep rolling-CV design.",
        type = "error"
      )
      return()
    }

    withProgress(message = "Deep rolling-origin validation", value = 0, {
      rv$deep_cv <- tryCatch(
        rolling_cv_deep(
          train_df = rv$train,
          target = rv$target,
          external = rv$external,
          folds = input$deep_cv_folds,
          horizon = input$deep_cv_h,
          initial = input$deep_cv_initial,
          cell = input$deep_cell,
          lookback = input$deep_lookback,
          hidden = input$deep_hidden,
          layers = input$deep_layers,
          dropout = input$deep_dropout,
          epochs = input$deep_epochs,
          lr = input$deep_lr,
          patience = input$deep_patience,
          seed = input$deep_seed,
          log_target = isTRUE(input$deep_log),
          objective = input$deep_objective,
          wet_threshold = as.numeric(input$deep_wet_threshold %||% 1),
          occurrence_weight = as.numeric(input$deep_occurrence_weight %||% 0.5),
          attention = isTRUE(input$deep_attention),
          bidirectional = isTRUE(input$deep_bidirectional),
          batch_size = as.integer(input$deep_batch_size),
          loss_name = input$deep_loss,
          weight_decay = as.numeric(input$deep_weight_decay),
          gradient_clip = as.numeric(input$deep_gradient_clip),
          validation_fraction = as.numeric(input$deep_validation_fraction),
          device_preference = input$deep_device,
          observed_holdout = identical(input$xreg_eval_mode, "observed"),
          xreg_fallback = input$xreg_fallback_strategy,
          progress = function(v, msg) {
            setProgress(value = min(1, v), detail = msg)
          }
        ),
        error = function(e) {
          showNotification(
            paste("Deep rolling CV failed:", format_torch_user_error(e)),
            type = "error",
            duration = NULL
          )
          NULL
        }
      )
    })

    if (!is.null(rv$deep_cv)) {
      rv$deep_cv$config_signature <- isolate(deep_config_signature())
    }
  })

  output$deep_cv_status <- renderUI({
    if (is.null(rv$deep_cv)) {
      return(
        div(
          class = "warn",
          "Run deep rolling CV to evaluate the configured neural architecture across several historical forecast origins."
        )
      )
    }

    if (!identical(rv$deep_cv$config_signature %||% "", deep_config_signature())) {
      return(
        div(
          class = "warn",
          tags$b("Deep CV settings are stale. "),
          "The neural configuration changed after this rolling-origin audit. Run deep rolling CV again."
        )
      )
    }

    div(
      class = "good",
      tags$b("Deep temporal validation complete. "),
      nrow(rv$deep_cv$errors), " out-of-origin predictions across ",
      rv$deep_cv$summary$Folds[1], " forecast origins."
    )
  })

  output$deep_cv_summary <- renderTable({
    req(rv$deep_cv)
    rv$deep_cv$summary
  }, digits = 4, striped = TRUE, bordered = TRUE)

  output$deep_cv_plot <- renderPlot({
    req(rv$deep_cv)
    d <- rv$deep_cv$by_horizon |>
      select(horizon, Deep_RMSE, SNaive_RMSE) |>
      pivot_longer(
        c(Deep_RMSE, SNaive_RMSE),
        names_to = "Model",
        values_to = "RMSE"
      ) |>
      mutate(
        Model = recode(
          Model,
          Deep_RMSE = "Configured deep model",
          SNaive_RMSE = "Seasonal naive"
        )
      )

    ggplot(d, aes(horizon, RMSE, colour = Model)) +
      geom_line(linewidth = 0.9) +
      geom_point(size = 2.2) +
      scale_x_continuous(breaks = rv$deep_cv$by_horizon$horizon) +
      labs(
        x = "Forecast horizon",
        y = "Out-of-origin RMSE",
        colour = NULL,
        title = "Deep-learning error by forecast horizon",
        subtitle = "Compared with seasonal naive; all origins remain inside the training partition"
      ) +
      theme_minimal(base_size = 11) +
      theme(legend.position = "top")
  })

  output$deep_cv_errors_dt <- DT::renderDT({
    req(rv$deep_cv)
    d <- rv$deep_cv$errors
    d$origin <- format(d$origin, "%Y-%m")
    d$date <- format(d$date, "%Y-%m")

    dt_table(
      fmt_num_df(d, 4),
      page_length = 18,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE,
      caption = "Training-only deep rolling-origin predictions and errors."
    )
  }, server = FALSE)

  # --------------------------------------------------------------------------
  # Rolling CV
  # --------------------------------------------------------------------------
  observeEvent(input$run_cv, {
    req(rv$df)
    if (!require_current_configuration()) return()

    withProgress(message = "Rolling-origin validation", value = 0.1, {
      rv$cv <- tryCatch(
        rolling_cv_benchmarks(
          rv$train[[rv$target]],
          folds = input$cv_folds,
          horizon = input$cv_h,
          initial = input$cv_initial
        ),
        error = function(e) {
          showNotification(
            paste("Rolling CV failed:", e$message),
            type = "error"
          )
          NULL
        }
      )
      incProgress(0.9)
    })
  })

  output$cv_summary <- renderTable({
    req(rv$cv)
    rv$cv$summary
  }, digits = 3, striped = TRUE, bordered = TRUE)

  output$cv_plot <- renderPlot({
    req(rv$cv)

    ggplot(rv$cv$by_horizon, aes(horizon, RMSE, colour = model)) +
      geom_line(linewidth = 0.8) +
      geom_point(size = 1.8) +
      scale_x_continuous(breaks = seq_len(max(rv$cv$by_horizon$horizon))) +
      labs(x = "Forecast horizon", y = "Rolling-origin RMSE", colour = NULL) +
      theme_minimal(base_size = 11) +
      theme(legend.position = "top")
  })

  output$dm_table <- renderTable({
    req(rv$cv)
    if (!nrow(rv$cv$dm)) {
      return(data.frame(
        Note = "Need at least 8 one-step rolling origins for a Diebold-Mariano comparison."
      ))
    }
    rv$cv$dm
  }, digits = 4, striped = TRUE, bordered = TRUE)

  # --------------------------------------------------------------------------
  # Model registry
  # --------------------------------------------------------------------------
  all_models <- reactive({
    req(rv$df)

    m <- rv$benchmarks
    if (!is.null(rv$sarimax)) m[[rv$sarimax$name]] <- rv$sarimax
    if (!is.null(rv$prophet)) m[[rv$prophet$name]] <- rv$prophet
    if (!is.null(rv$deep)) m[[rv$deep$name]] <- rv$deep

    m[!vapply(m, is.null, logical(1))]
  })

  ensemble_model <- reactive({
    m <- all_models()
    if (length(m) < 2L) return(NULL)

    build_ensemble(
      models = m,
      method = input$ensemble_method,
      actual_test = rv$test[[rv$target]],
      train_ref = rv$train[[rv$target]]
    )
  })

  models_with_ensemble <- reactive({
    m <- all_models()
    e <- ensemble_model()
    if (!is.null(e)) m$Ensemble <- e
    m
  })

  # --------------------------------------------------------------------------
  # Advanced diagnostics
  # --------------------------------------------------------------------------
  output$diag_model_ui <- renderUI({
    m <- models_with_ensemble()
    req(length(m) > 0)

    choices <- names(m)
    selected <- input$diag_model

    if (is.null(selected) || !(selected %in% choices)) {
      selected <- choices[1]
    }

    selectInput(
      "diag_model",
      "Model to inspect",
      choices = choices,
      selected = selected
    )
  })

  selected_diag_model <- reactive({
    m <- models_with_ensemble()
    req(length(m) > 0)

    nm <- input$diag_model
    if (is.null(nm) || !(nm %in% names(m))) {
      nm <- names(m)[1]
    }

    m[[nm]]
  })

  selected_residual_diagnostics <- reactive({
    residual_diagnostic_bundle(
      selected_diag_model(),
      train_df = rv$train,
      alpha = as.numeric(input$diag_alpha %||% 0.05),
      max_lag = as.integer(input$diag_max_lag %||% 24L),
      arch_lag = as.integer(input$diag_arch_lag %||% 6L)
    )
  })

  selected_holdout_diagnostics <- reactive({
    holdout_diagnostic_bundle(
      selected_diag_model(),
      test_df = rv$test,
      target = rv$target,
      alpha = as.numeric(input$diag_alpha %||% 0.05)
    )
  })

  all_diagnostic_summaries <- reactive({
    m <- models_with_ensemble()
    req(length(m) > 0)

    bind_rows(lapply(
      m,
      model_diagnostic_row,
      train_df = rv$train,
      alpha = as.numeric(input$diag_alpha %||% 0.05),
      max_lag = as.integer(input$diag_max_lag %||% 24L),
      arch_lag = as.integer(input$diag_arch_lag %||% 6L)
    ))
  })

  output$diag_status <- renderUI({
    d <- selected_residual_diagnostics()
    req(nrow(d$summary) > 0)

    src <- d$summary$Residual_Source[1]
    n <- d$summary$Residual_N[1]

    div(
      class = if (
        identical(
          d$summary$Overall[1],
          "No primary residual failure detected"
        )
      ) "good" else "warn",
      tags$b(selected_diag_model()$name),
      " | residual source: ", src,
      " | N = ", n,
      " | Ljung-Box lag = ", d$diagnostic_lag %||% NA,
      " | alpha = ", input$diag_alpha
    )
  })

  output$diagnostic_table <- DT::renderDT({
    x <- all_diagnostic_summaries()

    keep <- c(
      "Model", "Family", "Residual_Source", "Residual_N",
      "Mean", "SD", "MAE", "MaxAbs", "Outlier3SD_n",
      "HAC_Mean_p", "LjungBox_p", "SqResidual_LjungBox_p",
      "ARCH_LM_p", "Scale_Fitted_p", "JB_p", "Shapiro_p",
      "Residual_ADF_p", "Residual_KPSS_p",
      "Runs_p", "Residual_Trend_p", "Residual_Month_p", "Overall"
    )

    x <- x[, intersect(keep, names(x)), drop = FALSE]

    w <- dt_table(
      fmt_num_df(x, 4),
      page_length = 20,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE,
      caption = "Residual adequacy overview across all fitted models."
    )

    if ("Overall" %in% names(x)) {
      w <- DT::formatStyle(
        w,
        "Overall",
        fontWeight = "bold",
        backgroundColor = DT::styleEqual(
          c(
            "No primary residual failure detected",
            "Review / revise model",
            "Limited diagnostics",
            "Insufficient residuals"
          ),
          c(
            "#dcfce7",
            "#fef3c7",
            "#f1f5f9",
            "#fee2e2"
          )
        )
      )
    }

    w
  }, server = FALSE)

  output$diagnostic_interpretation <- renderUI({
    d <- selected_residual_diagnostics()
    h <- selected_holdout_diagnostics()

    z <- diagnostic_interpretation(
      d,
      h,
      alpha = as.numeric(input$diag_alpha)
    )

    tags$div(
      div(
        class = z$class,
        tags$b(z$status)
      ),
      lapply(
        z$paragraphs,
        function(txt) {
          div(
            class = "db",
            p(txt)
          )
        }
      ),
      div(
        class = "info",
        tags$b("Residual source note: "),
        d$summary$Residual_Source[1],
        ". Diagnostics based on validation errors are pseudo-out-of-sample and may have much smaller N than classical model-fit residuals; ",
        "small-N tests can have low power and unstable p-values. ",
        "Do not rank models solely by residual-test p-values."
      )
    )
  })

  output$residual_time_plot <- renderPlot({
    d <- selected_residual_diagnostics()$frame
    req(nrow(d) > 0)

    xvar <- if (any(!is.na(d$Date))) "Date" else "Index"

    if (xvar == "Date") {
      g <- ggplot(d, aes(Date, Residual))
    } else {
      g <- ggplot(d, aes(Index, Residual))
    }

    g +
      geom_hline(yintercept = 0, linewidth = 0.4) +
      geom_line(linewidth = 0.55) +
      geom_point(
        aes(
          shape = abs(
            (Residual - mean(Residual, na.rm = TRUE)) /
              safe_sd(Residual)
          ) > 3
        ),
        size = 1.7
      ) +
      scale_shape_manual(
        values = c(`FALSE` = 16, `TRUE` = 4),
        name = "|z| > 3"
      ) +
      labs(
        x = if (xvar == "Date") NULL else "Residual index",
        y = "Residual (actual - fitted/forecast)",
        title = paste("Residual series —", selected_diag_model()$name)
      ) +
      theme_minimal(base_size = 11) +
      theme(legend.position = "top")
  })

  output$residual_vs_fitted_plot <- renderPlot({
    d <- selected_residual_diagnostics()$frame |>
      filter(
        is.finite(Residual),
        is.finite(Fitted)
      )

    if (nrow(d) < 4L) {
      return(
        ggplot() +
          annotate(
            "text",
            x = 0,
            y = 0,
            label = "Aligned fitted values are unavailable for this residual source."
          ) +
          theme_void()
      )
    }

    ggplot(d, aes(Fitted, Residual)) +
      geom_hline(yintercept = 0, linewidth = 0.4) +
      geom_point(alpha = 0.65, size = 1.8) +
      geom_smooth(
        method = "loess",
        formula = y ~ x,
        se = FALSE,
        linewidth = 0.7
      ) +
      labs(
        x = "Fitted / validation prediction",
        y = "Residual",
        title = "Residuals vs fitted values",
        subtitle = "Curvature suggests mean misspecification; funnel shape suggests scale dependence"
      ) +
      theme_minimal(base_size = 11)
  })

  output$residual_summary_dt <- DT::renderDT({
    d <- selected_residual_diagnostics()
    r <- as.numeric(d$frame$Residual)
    r <- r[is.finite(r)]

    if (!length(r)) {
      x <- data.frame(
        Statistic = "Status",
        Value = "Residuals unavailable.",
        stringsAsFactors = FALSE
      )
    } else {
      # Median is reported explicitly below, so P50 must NOT be repeated here.
      q_probs <- c(
        P01 = 0.01,
        P05 = 0.05,
        P25 = 0.25,
        P75 = 0.75,
        P95 = 0.95,
        P99 = 0.99
      )

      qs <- stats::quantile(
        r,
        probs = q_probs,
        names = TRUE,
        na.rm = TRUE,
        type = 7
      )

      statistic_labels <- c(
        "Source",
        "N",
        "Mean",
        "Median (P50)",
        "SD",
        "MAE",
        "Minimum",
        names(qs),
        "Maximum",
        "Skewness",
        "Excess kurtosis",
        "|z| > 3 count",
        "Ljung-Box fit df",
        "Diagnostic lag"
      )

      statistic_values <- c(
        as.character(
          d$summary$Residual_Source[1]
        ),
        as.character(length(r)),
        as.character(mean(r)),
        as.character(stats::median(r)),
        as.character(
          if (length(r) >= 2L) {
            stats::sd(r)
          } else {
            NA_real_
          }
        ),
        as.character(mean(abs(r))),
        as.character(min(r)),
        as.character(unname(qs)),
        as.character(max(r)),
        as.character(safe_skewness(r)),
        as.character(safe_excess_kurtosis(r)),
        as.character(
          d$summary$Outlier3SD_n[1]
        ),
        as.character(d$fitdf),
        as.character(d$diagnostic_lag)
      )

      # Defensive invariant: this turns a future programming mismatch into a
      # clear diagnostic message rather than data.frame's cryptic row-count error.
      if (
        length(statistic_labels) !=
          length(statistic_values)
      ) {
        stop(
          paste0(
            "Internal residual-summary definition mismatch: ",
            length(statistic_labels),
            " labels vs ",
            length(statistic_values),
            " values."
          )
        )
      }

      x <- data.frame(
        Statistic = statistic_labels,
        Value = statistic_values,
        stringsAsFactors = FALSE
      )

      # Reformat numeric-looking entries while preserving the text Source row.
      numeric_rows <- x$Statistic != "Source"

      numeric_values <- suppressWarnings(
        as.numeric(
          x$Value[numeric_rows]
        )
      )

      x$Value[numeric_rows] <- ifelse(
        is.finite(numeric_values),
        format(
          signif(
            numeric_values,
            6
          ),
          scientific = FALSE,
          trim = TRUE
        ),
        "NA"
      )
    }

    dt_table(
      x,
      page_length = 25,
      filter = "top",
      buttons = TRUE,
      caption = paste(
        "Residual descriptive summary for",
        selected_diag_model()$name
      )
    )
  }, server = FALSE)

  output$residual_acf_pacf_plot <- renderPlot({
    d <- selected_residual_diagnostics()
    req(nrow(d$acf) > 0)

    ac <- d$acf |>
      transmute(
        Lag,
        Value = ACF,
        Type = "ACF"
      )

    pc <- d$pacf |>
      transmute(
        Lag,
        Value = PACF,
        Type = "PACF"
      )

    dd <- bind_rows(ac, pc)
    n <- d$summary$Residual_N[1]
    bound <- 1.96 / sqrt(n)

    ggplot(dd, aes(Lag, Value)) +
      geom_hline(yintercept = 0, linewidth = 0.35) +
      geom_hline(
        yintercept = c(-bound, bound),
        linetype = "dashed",
        linewidth = 0.4
      ) +
      geom_segment(
        aes(
          xend = Lag,
          y = 0,
          yend = Value
        ),
        linewidth = 0.55
      ) +
      facet_wrap(~ Type, ncol = 1) +
      labs(
        x = "Lag",
        y = "Residual correlation",
        title = paste("Residual ACF/PACF —", selected_diag_model()$name),
        subtitle = "Dashed bounds are approximate ±1.96/sqrt(N)"
      ) +
      theme_minimal(base_size = 10)
  })

  output$serial_tests_dt <- DT::renderDT({
    d <- selected_residual_diagnostics()$tests |>
      filter(
        Domain %in% c(
          "Serial dependence",
          "Residual stationarity",
          "Sign randomness",
          "Drift",
          "Remaining seasonality",
          "Location"
        )
      )

    dt_table(
      fmt_num_df(d, 4),
      page_length = 15,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE
    )
  }, server = FALSE)

  output$squared_residual_plot <- renderPlot({
    d <- selected_residual_diagnostics()
    r <- d$frame$Residual
    r <- r[is.finite(r)]
    req(length(r) >= 5L)

    a <- stats::acf(
      r^2,
      lag.max = min(
        as.integer(input$diag_max_lag),
        length(r) - 1L
      ),
      plot = FALSE
    )

    dd <- data.frame(
      Lag = as.numeric(a$lag[-1]),
      ACF = as.numeric(a$acf[-1])
    )

    bound <- 1.96 / sqrt(length(r))

    ggplot(dd, aes(Lag, ACF)) +
      geom_hline(yintercept = 0, linewidth = 0.35) +
      geom_hline(
        yintercept = c(-bound, bound),
        linetype = "dashed",
        linewidth = 0.4
      ) +
      geom_segment(
        aes(
          xend = Lag,
          y = 0,
          yend = ACF
        ),
        linewidth = 0.6
      ) +
      labs(
        x = "Lag",
        y = "ACF of squared residuals",
        title = "Variance dependence"
      ) +
      theme_minimal(base_size = 11)
  })

  output$scale_location_plot <- renderPlot({
    d <- selected_residual_diagnostics()$frame |>
      filter(
        is.finite(Residual),
        is.finite(Fitted)
      )

    if (nrow(d) < 4L) {
      return(
        ggplot() +
          annotate(
            "text",
            x = 0,
            y = 0,
            label = "Aligned fitted values unavailable."
          ) +
          theme_void()
      )
    }

    sr <- (d$Residual - mean(d$Residual)) /
      safe_sd(d$Residual)

    d$SqrtAbsStdResidual <- sqrt(abs(sr))

    ggplot(
      d,
      aes(
        Fitted,
        SqrtAbsStdResidual
      )
    ) +
      geom_point(alpha = 0.65, size = 1.8) +
      geom_smooth(
        method = "loess",
        formula = y ~ x,
        se = FALSE,
        linewidth = 0.7
      ) +
      labs(
        x = "Fitted / validation prediction",
        y = "sqrt(|standardized residual|)",
        title = "Scale-location diagnostic"
      ) +
      theme_minimal(base_size = 11)
  })

  output$variance_tests_dt <- DT::renderDT({
    d <- selected_residual_diagnostics()$tests |>
      filter(
        Domain %in% c(
          "Variance dependence",
          "Conditional variance",
          "Scale"
        )
      )

    dt_table(
      fmt_num_df(d, 4),
      page_length = 10,
      filter = "none",
      buttons = TRUE,
      scroll_x = TRUE
    )
  }, server = FALSE)

  output$residual_hist_plot <- renderPlot({
    d <- selected_residual_diagnostics()$frame
    req(nrow(d) > 0)

    ggplot(d, aes(Residual)) +
      geom_histogram(
        aes(y = after_stat(density)),
        bins = 25,
        alpha = 0.60
      ) +
      geom_density(linewidth = 0.75) +
      geom_vline(
        xintercept = 0,
        linetype = "dashed"
      ) +
      labs(
        x = "Residual",
        y = "Density",
        title = "Residual distribution"
      ) +
      theme_minimal(base_size = 11)
  })

  output$residual_qq_plot <- renderPlot({
    d <- selected_residual_diagnostics()$frame
    req(nrow(d) >= 3L)

    ggplot(d, aes(sample = Residual)) +
      stat_qq(size = 1.7, alpha = 0.65) +
      stat_qq_line(linewidth = 0.65) +
      labs(
        x = "Theoretical normal quantile",
        y = "Observed residual quantile",
        title = "Normal Q-Q diagnostic",
        subtitle = "Tail curvature/outliers matter more than a p-value alone"
      ) +
      theme_minimal(base_size = 11)
  })

  output$distribution_tests_dt <- DT::renderDT({
    d <- selected_residual_diagnostics()$tests |>
      filter(Domain == "Distribution")

    dt_table(
      fmt_num_df(d, 4),
      page_length = 10,
      filter = "none",
      buttons = TRUE,
      scroll_x = TRUE
    )
  }, server = FALSE)

  output$residual_structure_plot <- renderPlot({
    d <- selected_residual_diagnostics()$frame
    req(nrow(d) > 0)

    xvar <- if (any(!is.na(d$Date))) "Date" else "Index"

    d$RollingMean <- as.numeric(
      stats::filter(
        d$Residual,
        rep(1 / min(6L, nrow(d)), min(6L, nrow(d))),
        sides = 1
      )
    )

    if (xvar == "Date") {
      g <- ggplot(d, aes(Date, Residual))
    } else {
      g <- ggplot(d, aes(Index, Residual))
    }

    g +
      geom_hline(yintercept = 0, linewidth = 0.4) +
      geom_point(alpha = 0.50, size = 1.4) +
      geom_line(
        aes(y = RollingMean),
        linewidth = 0.8
      ) +
      labs(
        x = if (xvar == "Date") NULL else "Residual index",
        y = "Residual",
        title = "Residual drift / local bias",
        subtitle = "Line = trailing residual mean (up to 6 observations)"
      ) +
      theme_minimal(base_size = 11)
  })

  output$residual_month_plot <- renderPlot({
    d <- selected_residual_diagnostics()$frame |>
      filter(
        !is.na(Date),
        is.finite(Residual)
      )

    if (nrow(d) < 12L) {
      return(
        ggplot() +
          annotate(
            "text",
            x = 0,
            y = 0,
            label = "Calendar-month residual analysis unavailable."
          ) +
          theme_void()
      )
    }

    d$Month <- factor(
      month.abb[
        as.integer(format(d$Date, "%m"))
      ],
      levels = month.abb
    )

    ggplot(d, aes(Month, Residual)) +
      geom_hline(yintercept = 0, linewidth = 0.35) +
      geom_boxplot(outlier.alpha = 0.45) +
      labs(
        x = NULL,
        y = "Residual",
        title = "Residuals by calendar month"
      ) +
      theme_minimal(base_size = 10)
  })

  output$structure_tests_dt <- DT::renderDT({
    d <- selected_residual_diagnostics()$tests |>
      filter(
        Domain %in% c(
          "Location",
          "Residual stationarity",
          "Sign randomness",
          "Drift",
          "Remaining seasonality"
        )
      )

    # Add explicit outlier count as a descriptive diagnostic.
    sm <- selected_residual_diagnostics()$summary

    outlier_row <- data.frame(
      Domain = "Outliers",
      Test = "|standardized residual| > 3",
      Statistic = sm$Outlier3SD_n[1],
      DF_or_lag = sm$Residual_N[1],
      p_value = NA_real_,
      Null = "Descriptive threshold; no formal null",
      Interpretation = paste0(
        sm$Outlier3SD_n[1],
        " residual(s) exceed the ±3 SD descriptive threshold."
      ),
      stringsAsFactors = FALSE
    )

    dt_table(
      fmt_num_df(bind_rows(d, outlier_row), 4),
      page_length = 12,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE
    )
  }, server = FALSE)

  output$actual_pred_plot <- renderPlot({
    h <- selected_holdout_diagnostics()$frame
    req(nrow(h) > 0)

    ggplot(h, aes(Actual, Predicted)) +
      geom_point(alpha = 0.70, size = 2.0) +
      geom_abline(
        slope = 1,
        intercept = 0,
        linetype = "dashed"
      ) +
      labs(
        x = "Actual holdout rainfall",
        y = "Predicted holdout rainfall",
        title = paste(
          "Actual vs predicted —",
          selected_diag_model()$name
        ),
        subtitle = "Dashed line = perfect point calibration"
      ) +
      theme_minimal(base_size = 11)
  })

  output$holdout_error_plot <- renderPlot({
    h <- selected_holdout_diagnostics()$frame
    req(nrow(h) > 0)

    ggplot(h, aes(Date, Error)) +
      geom_hline(yintercept = 0, linewidth = 0.4) +
      geom_col(width = 20) +
      labs(
        x = NULL,
        y = "Forecast error (actual - predicted)",
        title = "Final-holdout forecast errors"
      ) +
      theme_minimal(base_size = 11)
  })

  output$holdout_interval_plot <- renderPlot({
    h <- selected_holdout_diagnostics()$frame |>
      filter(
        is.finite(Lo95),
        is.finite(Hi95)
      )

    if (!nrow(h)) {
      return(
        ggplot() +
          annotate(
            "text",
            x = 0,
            y = 0,
            label = "Prediction intervals unavailable."
          ) +
          theme_void()
      )
    }

    ggplot(h, aes(Date, Actual)) +
      geom_ribbon(
        aes(
          ymin = Lo95,
          ymax = Hi95
        ),
        alpha = 0.20
      ) +
      geom_line(aes(y = Predicted), linewidth = 0.65) +
      geom_point(
        aes(shape = Covered95),
        size = 2.0
      ) +
      labs(
        x = NULL,
        y = rv$target,
        shape = "Inside 95% PI",
        title = "Holdout interval calibration"
      ) +
      theme_minimal(base_size = 11) +
      theme(legend.position = "top")
  })

  output$holdout_diagnostic_dt <- DT::renderDT({
    d <- selected_holdout_diagnostics()$summary

    dt_table(
      fmt_num_df(d, 4),
      page_length = 10,
      filter = "none",
      buttons = TRUE,
      scroll_x = TRUE,
      caption = "Untouched final-holdout error and interval diagnostics."
    )
  }, server = FALSE)

  # --------------------------------------------------------------------------
  # Comparison / ensemble
  # --------------------------------------------------------------------------
  comparison_data <- reactive({
    m <- models_with_ensemble()
    req(length(m) > 0)

    tab <- bind_rows(lapply(m, function(x) {
      cbind(
        Model = x$name,
        Family = x$family,
        x$metrics[
          c("RMSE", "MAE", "MASE", "RMSSE", "sMAPE", "WAPE", "R2", "Bias")
        ],
        x$interval_metrics[c("Coverage", "Width", "Winkler")],
        Validation_RMSE = x$val_rmse
      )
    }))

    base_rmse <- tab$RMSE[tab$Model == "SNaive"][1]
    tab$RMSE_Skill_vs_SNaive_pct <- if (length(base_rmse) && is.finite(base_rmse)) {
      100 * (1 - tab$RMSE / base_rmse)
    } else NA_real_

    tab$Rank <- rank(tab$RMSE, ties.method = "min")
    tab |>
      arrange(Rank, RMSE)
  })

  output$comparison_table <- renderTable({
    comparison_data()
  }, digits = 3, striped = TRUE, bordered = TRUE)


  model_ledger_data <- reactive({
    m <- models_with_ensemble()
    req(length(m) > 0)

    bind_rows(lapply(m, function(x) {
      interval_method <- if (x$name == "Ensemble") {
        "Validation-calibrated conformal-style"
      } else if (grepl("^Torch-", x$name)) {
        "Validation-calibrated conformal-style"
      } else if (x$name == "Prophet") {
        "Prophet simulated uncertainty"
      } else {
        if (isTRUE(input$bootstrap_pi)) "Bootstrap forecast interval" else "Model-based forecast interval"
      }

      data.frame(
        Model = x$name,
        Family = x$family,
        External_regressors = ifelse(isTRUE(x$use_xreg), "Yes", "No"),
        Validation_RMSE = x$val_rmse,
        Test_RMSE = x$metrics$RMSE,
        Interval_method = interval_method,
        Residual_N = length(x$fit_residuals),
        Notes = x$notes %||% "",
        stringsAsFactors = FALSE
      )
    }))
  })

  model_decision_data <- reactive({
    tab <- comparison_data()
    diag <- bind_rows(lapply(
      models_with_ensemble(),
      model_diagnostic_row,
      train_df = rv$train,
      alpha = as.numeric(input$diag_alpha %||% 0.05),
      max_lag = as.integer(input$diag_max_lag %||% 24L),
      arch_lag = as.integer(input$diag_arch_lag %||% 6L)
    ))

    out <- left_join(
      tab,
      diag |>
        select(
          Model,
          LjungBox_p,
          SqResidual_LjungBox_p,
          ARCH_LM_p,
          HAC_Mean_p,
          Residual_Trend_p,
          Residual_Month_p
        ),
      by = "Model"
    )

    out$Coverage_gap_pp <- abs(out$Coverage - 95)
    out$Beats_SNaive <- ifelse(
      is.finite(out$RMSE_Skill_vs_SNaive_pct) & out$RMSE_Skill_vs_SNaive_pct > 0,
      "Yes", "No"
    )
    out$MASE_below_1 <- ifelse(is.finite(out$MASE) & out$MASE < 1, "Yes", "No")
    diag_alpha <- as.numeric(input$diag_alpha %||% 0.05)

    out$Residual_whiteness <- ifelse(
      is.finite(out$LjungBox_p) & out$LjungBox_p >= diag_alpha,
      "No detectable autocorrelation",
      ifelse(
        is.finite(out$LjungBox_p),
        "Residual autocorrelation flagged",
        "Insufficient residuals"
      )
    )

    out$Decision <- ifelse(
      out$Rank == 1 & out$Beats_SNaive == "Yes" & out$MASE_below_1 == "Yes",
      "Leading candidate",
      ifelse(
        out$Beats_SNaive == "Yes" & out$MASE_below_1 == "Yes",
        "Competitive",
        "Does not clearly beat seasonal baseline"
      )
    )

    out |>
      select(
        Rank, Model, Family, Decision,
        RMSE, RMSE_Skill_vs_SNaive_pct, MAE, MASE, RMSSE,
        sMAPE, WAPE, R2, Bias,
        Coverage, Coverage_gap_pp, Width, Winkler,
        Validation_RMSE,
        HAC_Mean_p, LjungBox_p, SqResidual_LjungBox_p, ARCH_LM_p,
        Residual_Trend_p, Residual_Month_p,
        Residual_whiteness
      ) |>
      arrange(Rank, RMSE)
  })

  output$model_decision_dt <- DT::renderDT({
    x <- fmt_num_df(model_decision_data(), 3)
    w <- dt_table(x, page_length = 20, filter = "top")
    DT::formatStyle(
      w, "Decision",
      fontWeight = "bold",
      backgroundColor = DT::styleEqual(
        c("Leading candidate", "Competitive", "Does not clearly beat seasonal baseline"),
        c("#dcfce7", "#dbeafe", "#fef3c7")
      )
    )
  }, server = FALSE)

  output$model_ledger_dt <- DT::renderDT({
    x <- fmt_num_df(model_ledger_data(), 3)
    dt_table(x, page_length = 20, filter = "top")
  }, server = FALSE)

  output$ensemble_weights_dt <- DT::renderDT({
    e <- ensemble_model()

    if (is.null(e)) {
      x <- data.frame(
        Model = "Not available",
        Weight = NA_real_,
        Note = "At least two fitted models are required."
      )
    } else {
      x <- data.frame(
        Model = names(e$weights),
        Weight = as.numeric(e$weights),
        Weight_pct = 100 * as.numeric(e$weights),
        Validation_RMSE = e$val_rmse,
        stringsAsFactors = FALSE
      ) |>
        arrange(desc(Weight))
    }

    dt_table(fmt_num_df(x, 4), page_length = 20, filter = "none")
  }, server = FALSE)

  output$ensemble_weights_ui <- renderUI({
    e <- ensemble_model()
    if (is.null(e)) return(NULL)

    div(
      class = "info",
      tags$b("Ensemble weights: "),
      paste(
        paste0(names(e$weights), "=", sprintf("%.3f", e$weights)),
        collapse = " | "
      ),
      br(),
      "Validation RMSE: ", fmt(e$val_rmse, 3)
    )
  })

  output$ensemble_equation <- renderUI({
    e <- ensemble_model()

    if (is.null(e)) return(NULL)

    render_model_equation_ui(
      e,
      external_names = rv$external,
      ensemble_models = all_models()
    )
  })

  output$comparison_test_plot <- renderPlot({
    m <- models_with_ensemble()
    req(length(m) > 0)

    actual <- data.frame(
      date = rv$test$date,
      value = rv$test[[rv$target]],
      model = "Actual"
    )

    pred <- bind_rows(lapply(m, function(x) {
      n <- min(length(x$pred_test), nrow(rv$test))
      data.frame(
        date = rv$test$date[seq_len(n)],
        value = x$pred_test[seq_len(n)],
        model = x$name
      )
    }))

    bind_rows(actual, pred) |>
      ggplot(aes(date, value, colour = model)) +
      geom_line(linewidth = 0.65) +
      labs(x = NULL, y = rv$target, colour = NULL, title = "Held-out comparison") +
      theme_minimal(base_size = 11) +
      theme(legend.position = "top")
  })

  output$comparison_future_plot <- renderPlot({
    m <- models_with_ensemble()
    req(length(m) > 0)

    dates <- future_months(max(rv$df$date), input$future_h)

    pred <- bind_rows(lapply(m, function(x) {
      n <- min(length(x$pred_future), length(dates))
      data.frame(
        date = dates[seq_len(n)],
        value = x$pred_future[seq_len(n)],
        model = x$name
      )
    }))

    ggplot(pred, aes(date, value, colour = model)) +
      geom_line(linewidth = 0.7) +
      labs(x = NULL, y = rv$target, colour = NULL, title = "Future forecasts") +
      theme_minimal(base_size = 11) +
      theme(legend.position = "top")
  })

  # --------------------------------------------------------------------------
  # Enhanced forecast decision workspace
  # --------------------------------------------------------------------------
  forecast_default_model_name <- reactive({
    m <- models_with_ensemble()
    req(length(m) > 0)

    # 1) Prefer the training-only rolling-CV winner when it exists.
    if (
      !is.null(rv$cv) &&
      !is.null(rv$cv$summary) &&
      nrow(rv$cv$summary)
    ) {
      cv_name <- as.character(
        rv$cv$summary$model[
          which.min(rv$cv$summary$RMSE)
        ]
      )

      if (cv_name %in% names(m)) {
        return(cv_name)
      }
    }

    # 2) Otherwise prefer a validation-derived ensemble when its weighting
    # method does not use the final holdout.
    if (
      "Ensemble" %in% names(m) &&
      input$ensemble_method %in%
        c("stack", "irmse", "equal")
    ) {
      return("Ensemble")
    }

    # 3) Stable classical fallback.
    if ("AutoARIMA" %in% names(m)) {
      return("AutoARIMA")
    }

    names(m)[1]
  })

  output$forecast_model_ui <- renderUI({
    m <- models_with_ensemble()
    req(length(m) > 0)

    default_model <- forecast_default_model_name()

    selected <- input$forecast_model

    if (
      is.null(selected) ||
      !(selected %in% names(m))
    ) {
      selected <- default_model
    }

    selectInput(
      "forecast_model",
      "Forecast model",
      choices = names(m),
      selected = selected
    )
  })

  selected_forecast_model <- reactive({
    m <- models_with_ensemble()
    req(length(m) > 0)

    nm <- input$forecast_model

    if (
      is.null(nm) ||
      !(nm %in% names(m))
    ) {
      nm <- forecast_default_model_name()
    }

    m[[nm]]
  })

  output$forecast_horizon_ui <- renderUI({
    m <- selected_forecast_model()
    n <- length(m$pred_future)
    req(n >= 1L)

    current <- input$forecast_display_h

    if (
      is.null(current) ||
      !is.finite(current)
    ) {
      current <- n
    }

    current <- max(
      1L,
      min(as.integer(current), n)
    )

    sliderInput(
      "forecast_display_h",
      "Displayed future horizon",
      min = 1,
      max = n,
      value = current,
      step = 1,
      post = " months"
    )
  })

  forecast_display_h <- reactive({
    m <- selected_forecast_model()
    n <- length(m$pred_future)

    h <- input$forecast_display_h %||% n

    max(
      1L,
      min(as.integer(h), n)
    )
  })

  selected_future_forecast_data <- reactive({
    selected_forecast_frame(
      selected_forecast_model(),
      rv$df,
      rv$target,
      horizon = forecast_display_h()
    )
  })

  selected_holdout_forecast_data <- reactive({
    m <- selected_forecast_model()

    n <- min(
      length(m$pred_test),
      nrow(rv$test)
    )

    req(n >= 1L)

    actual <- as.numeric(
      rv$test[[rv$target]][seq_len(n)]
    )
    pred <- as.numeric(
      m$pred_test[seq_len(n)]
    )

    lo <- hi <- rep(NA_real_, n)

    if (!is.null(m$test_ci)) {
      k <- min(
        n,
        length(m$test_ci$lower),
        length(m$test_ci$upper)
      )

      if (k > 0L) {
        lo[seq_len(k)] <- as.numeric(
          m$test_ci$lower[seq_len(k)]
        )
        hi[seq_len(k)] <- as.numeric(
          m$test_ci$upper[seq_len(k)]
        )
      }
    }

    data.frame(
      Date = rv$test$date[seq_len(n)],
      Actual = actual,
      Predicted = pred,
      Lo95 = lo,
      Hi95 = hi,
      Error = actual - pred,
      AbsError = abs(actual - pred),
      Covered95 = ifelse(
        is.finite(lo) & is.finite(hi),
        actual >= lo & actual <= hi,
        NA
      ),
      stringsAsFactors = FALSE
    )
  })

  forecast_consensus_data <- reactive({
    # Agreement is computed across standalone candidate models only.
    # The ensemble is a deterministic combination of those models and would
    # otherwise double-count member information in median/IQR summaries.
    z <- forecast_consensus_frame(
      all_models(),
      rv$df,
      horizon = forecast_display_h()
    )

    selected <- selected_future_forecast_data() |>
      select(
        Horizon,
        Selected_Forecast = Forecast
      )

    z$summary <- z$summary |>
      left_join(
        selected,
        by = "Horizon"
      ) |>
      mutate(
        Selected_Model = selected_forecast_model()$name,
        Selected_minus_Median =
          Selected_Forecast - Median,
        Selected_vs_Median_pct = ifelse(
          is.finite(Median),
          100 * Selected_minus_Median /
            pmax(abs(Median), 1),
          NA_real_
        )
      )

    z
  })

  forecast_risk_data <- reactive({
    forecast_threshold_frame(
      selected_future_forecast_data(),
      rv$df[[rv$target]],
      probability = as.numeric(
        input$forecast_threshold_prob %||% 0.95
      )
    )
  })

  selected_forecast_xreg_exposure <- reactive({
    forecast_model_xreg_exposure(
      selected_forecast_model(),
      all_models()
    )
  })

  selected_forecast_xreg_data <- reactive({
    exposure <- selected_forecast_xreg_exposure()

    if (
      !isTRUE(exposure$uses) ||
      !length(rv$external)
    ) {
      return(
        data.frame(
          Note = "The selected forecast does not use selected external regressors."
        )
      )
    }

    x <- forecast_model_stored_xreg(
      selected_forecast_model(),
      all_models(),
      horizon = forecast_display_h()
    )

    if (is.null(x) || !nrow(x)) {
      return(
        data.frame(
          Note = paste(
            "The model uses external regressors, but its stored future-regressor path",
            "is unavailable (for example, for a model fitted before v5.7)."
          )
        )
      )
    }

    dates <- future_months(
      max(rv$df$date),
      nrow(x)
    )

    data.frame(
      Date = dates,
      x,
      check.names = FALSE
    )
  })

  output$forecast_model_status <- renderUI({
    m <- selected_forecast_model()
    tab <- comparison_data()
    row <- tab[
      tab$Model == m$name,
      ,
      drop = FALSE
    ]

    exposure <- selected_forecast_xreg_exposure()

    rank_txt <- if (nrow(row)) {
      paste0(
        "holdout rank ",
        row$Rank[1],
        " of ",
        nrow(tab),
        " | RMSE ",
        fmt(row$RMSE[1], 2)
      )
    } else {
      "holdout ranking unavailable"
    }

    xreg_txt <- if (identical(m$name, "Ensemble")) {
      if (isTRUE(exposure$uses)) {
        paste0(
          " | exogenous-model ensemble weight ",
          fmt(100 * exposure$weight, 1),
          "%"
        )
      } else {
        " | no weighted exogenous-model exposure"
      }
    } else if (isTRUE(exposure$uses)) {
      " | uses selected external regressors"
    } else {
      " | univariate / no external regressors"
    }

    config_current <- isTRUE(
      applied_configuration_current()
    )

    div(
      class = if (config_current) "good" else "warn",
      tags$b(m$name),
      " — ",
      rank_txt,
      xreg_txt,
      br(),
      tags$small(
        "Default-display policy: training-only rolling-CV winner when available; otherwise validation/no-test-tuning fallback. ",
        "The final holdout rank shown above is an audit statistic."
      ),
      if (!config_current) {
        tagList(
          br(),
          tags$b("Data configuration has changed since these forecasts were fitted. "),
          "Reapply the Data configuration and refit optional models before treating the forecast as current."
        )
      }
    )
  })

  forecast_interval_method <- reactive({
    m <- selected_forecast_model()

    forecast_interval_method_label(
      m,
      bootstrap_requested = isTRUE(
        m$bootstrap_requested %||% FALSE
      )
    )
  })

  forecast_period_summary_data <- reactive({
    forecast_period_summary(
      selected_future_forecast_data()
    )
  })

  forecast_assumptions_data <- reactive({
    m <- selected_forecast_model()
    tab <- comparison_data()

    row <- tab[
      tab$Model == m$name,
      ,
      drop = FALSE
    ]

    exposure <- selected_forecast_xreg_exposure()

    scenario_source <- forecast_model_stored_xreg_source(
      m,
      all_models()
    )


    ensemble_xreg <- if (
      identical(m$name, "Ensemble") &&
      isTRUE(exposure$uses)
    ) {
      paste0(
        fmt(100 * exposure$weight, 1),
        "% of ensemble weight is assigned to exogenous model(s): ",
        paste(exposure$models, collapse = ", ")
      )
    } else {
      ""
    }

    data.frame(
      Item = c(
        "Selected forecast model",
        "Model family",
        "Displayed horizon",
        "Full fitted future horizon",
        "Forecast origin",
        "Applied Data configuration current",
        "95% interval method",
        "Holdout rank",
        "Holdout RMSE",
        "Validation RMSE",
        "External regressors used",
        "Selected external regressors",
        "Future-regressor source",
        "Ensemble exogenous exposure",
        "Future-regressor uncertainty propagated",
        "Point forecast non-negativity",
        "Cross-model disagreement interpretation"
      ),
      Value = c(
        m$name,
        m$family,
        paste0(
          forecast_display_h(),
          " month(s)"
        ),
        paste0(
          length(m$pred_future),
          " month(s)"
        ),
        as.character(max(rv$df$date)),
        if (isTRUE(applied_configuration_current())) "Yes" else "No — reapply/refit recommended",
        forecast_interval_method(),
        if (nrow(row)) row$Rank[1] else NA,
        if (nrow(row)) fmt(row$RMSE[1], 3) else NA,
        fmt(m$val_rmse, 3),
        if (isTRUE(exposure$uses)) "Yes" else "No",
        if (length(rv$external)) {
          paste(rv$external, collapse = ", ")
        } else {
          "None"
        },
        scenario_source,
        ensemble_xreg,
        "No",
        "Yes; rainfall forecasts are clipped at zero where applicable",
        "Descriptive model spread only; not a prediction interval"
      ),
      stringsAsFactors = FALSE
    )
  })

  output$forecast_kpis <- renderUI({
    d <- selected_future_forecast_data()
    req(nrow(d) > 0)

    risk <- forecast_risk_data()
    model <- selected_forecast_model()

    peak_i <- which.max(
      replace(
        d$Forecast,
        !is.finite(d$Forecast),
        -Inf
      )
    )

    trough_i <- which.min(
      replace(
        d$Forecast,
        !is.finite(d$Forecast),
        Inf
      )
    )

    point_threshold_n <- sum(
      risk$Point_Above_Threshold,
      na.rm = TRUE
    )

    avg_width <- finite_mean(d$PI_Width)

    tags$div(
      fluidRow(
        column(
          3,
          div(
            class = "db",
            h4("Selected model"),
            tags$b(model$name),
            br(),
            paste(
              forecast_display_h(),
              "month horizon"
            )
          )
        ),
        column(
          3,
          div(
            class = "db",
            h4("Point total"),
            tags$b(
              fmt(
                sum(d$Forecast, na.rm = TRUE),
                2
              )
            ),
            br(),
            "Sum of monthly point forecasts"
          )
        ),
        column(
          3,
          div(
            class = "db",
            h4("Peak month"),
            tags$b(
              paste0(
                format(
                  d$Date[peak_i],
                  "%Y-%m"
                ),
                ": ",
                fmt(
                  d$Forecast[peak_i],
                  2
                )
              )
            ),
            br(),
            "Highest point forecast"
          )
        ),
        column(
          3,
          div(
            class = "db",
            h4("Average PI width"),
            tags$b(
              fmt(avg_width, 2)
            ),
            br(),
            forecast_interval_method()
          )
        )
      ),

      fluidRow(
        column(
          3,
          div(
            class = "db",
            h4("Average forecast"),
            tags$b(
              fmt(
                mean(
                  d$Forecast,
                  na.rm = TRUE
                ),
                2
              )
            )
          )
        ),
        column(
          3,
          div(
            class = "db",
            h4("Lowest month"),
            tags$b(
              paste0(
                format(
                  d$Date[trough_i],
                  "%Y-%m"
                ),
                ": ",
                fmt(
                  d$Forecast[trough_i],
                  2
                )
              )
            )
          )
        ),
        column(
          3,
          div(
            class = "db",
            h4("Mean climatology anomaly"),
            tags$b(
              fmt(
                finite_mean(
                  d$Climatology_Anomaly
                ),
                2
              )
            ),
            br(),
            "Forecast minus same-month historical mean"
          )
        ),
        column(
          3,
          div(
            class = if (
              point_threshold_n > 0
            ) "warn" else "db",
            h4("High-threshold months"),
            tags$b(point_threshold_n),
            br(),
            paste0(
              "Point forecast > historical ",
              round(
                100 *
                  as.numeric(
                    input$forecast_threshold_prob
                  )
              ),
              "th percentile"
            )
          )
        )
      )
    )
  })

  output$forecast_model_equation <- renderUI({
    m <- selected_forecast_model()

    render_model_equation_ui(
      m,
      external_names = if (
        isTRUE(
          selected_forecast_xreg_exposure()$uses
        )
      ) {
        rv$external
      } else {
        character()
      },
      ensemble_models = all_models()
    )
  })

  output$forecast_main_plot <- renderPlot({
    d <- selected_future_forecast_data()
    req(nrow(d) > 0)

    history_n <- as.integer(
      input$forecast_history_n %||% 36L
    )

    hist <- rv$df

    if (
      is.finite(history_n) &&
      history_n > 0
    ) {
      hist <- tail(
        hist,
        min(history_n, nrow(hist))
      )
    }

    g <- ggplot() +
      geom_line(
        data = hist,
        aes(
          date,
          .data[[rv$target]]
        ),
        linewidth = 0.65
      )

    if (
      any(
        is.finite(d$Lo95) &
          is.finite(d$Hi95)
      )
    ) {
      g <- g +
        geom_ribbon(
          data = d,
          aes(
            Date,
            ymin = Lo95,
            ymax = Hi95
          ),
          alpha = 0.18
        )
    }

    g <- g +
      geom_line(
        data = d,
        aes(
          Date,
          Forecast
        ),
        linewidth = 0.9
      ) +
      geom_point(
        data = d,
        aes(
          Date,
          Forecast
        ),
        size = 1.9
      ) +
      geom_vline(
        xintercept = as.numeric(
          max(rv$df$date)
        ),
        linetype = "dashed",
        linewidth = 0.55
      )

    if (
      isTRUE(
        input$forecast_show_climatology
      )
    ) {
      g <- g +
        geom_line(
          data = d,
          aes(
            Date,
            Historical_Mean
          ),
          linetype = "dotted",
          linewidth = 0.75
        )
    }

    g +
      labs(
        x = NULL,
        y = rv$target,
        title = paste(
          selected_forecast_model()$name,
          "future forecast"
        ),
        subtitle = paste0(
          "Solid future line = point forecast; shaded area = 95% interval; ",
          if (
            isTRUE(
              input$forecast_show_climatology
            )
          ) {
            "dotted line = same-month historical mean; "
          } else "",
          "vertical dashed line = forecast origin"
        )
      ) +
      theme_minimal(base_size = 11)
  })

  output$forecast_interpretation <- renderUI({
    d <- selected_future_forecast_data()
    req(nrow(d) > 0)

    m <- selected_forecast_model()
    tab <- comparison_data()
    row <- tab[
      tab$Model == m$name,
      ,
      drop = FALSE
    ]

    risk <- forecast_risk_data()
    consensus <- forecast_consensus_data()$summary

    peak_i <- which.max(
      replace(
        d$Forecast,
        !is.finite(d$Forecast),
        -Inf
      )
    )

    anomaly_mean <- finite_mean(
      d$Climatology_Anomaly
    )

    anomaly_pct <- finite_mean(
      d$Climatology_Anomaly_pct
    )

    width_first <- d$PI_Width[1]
    width_last <- tail(d$PI_Width, 1)

    width_txt <- if (
      is.finite(width_first) &&
      is.finite(width_last) &&
      width_first > 0
    ) {
      paste0(
        "Prediction-interval width changes from ",
        fmt(width_first, 2),
        " at horizon 1 to ",
        fmt(width_last, 2),
        " at horizon ",
        nrow(d),
        " (",
        fmt(
          100 *
            (width_last - width_first) /
            width_first,
          1
        ),
        "% change)."
      )
    } else {
      "A horizon-to-horizon interval-width comparison is unavailable."
    }

    agreement_high <- sum(
      consensus$Disagreement == "High",
      na.rm = TRUE
    )

    cv_h <- forecast_cv_horizon_data()

    cv_txt <- if (
      nrow(cv_h) &&
      m$name %in% cv_h$model
    ) {
      z <- cv_h |>
        filter(model == m$name) |>
        arrange(horizon)

      paste0(
        "Training-only rolling CV is available for this model through horizon ",
        max(z$horizon),
        ". RMSE ranges from ",
        fmt(min(z$RMSE, na.rm = TRUE), 2),
        " to ",
        fmt(max(z$RMSE, na.rm = TRUE), 2),
        " across those lead times."
      )
    } else if (nrow(cv_h)) {
      paste0(
        "Rolling-CV horizon diagnostics exist for the classical benchmark models, but not for ",
        m$name,
        "."
      )
    } else {
      "Rolling-origin CV has not been run, so multi-origin horizon reliability is not yet available."
    }

    threshold_n <- sum(
      risk$Point_Above_Threshold,
      na.rm = TRUE
    )

    threshold_pi_n <- sum(
      risk$PI_Reaches_Threshold,
      na.rm = TRUE
    )

    model_txt <- if (nrow(row)) {
      paste0(
        "The selected model is ranked ",
        row$Rank[1],
        " of ",
        nrow(tab),
        " on final-holdout RMSE (RMSE = ",
        fmt(row$RMSE[1], 2),
        ", skill vs seasonal naïve = ",
        fmt(
          row$RMSE_Skill_vs_SNaive_pct[1],
          1
        ),
        "%). "
      )
    } else ""

    climatology_txt <- if (
      is.finite(anomaly_mean)
    ) {
      paste0(
        "Across the displayed horizon, the average forecast is ",
        if (anomaly_mean >= 0) "above" else "below",
        " the corresponding historical monthly climatology by ",
        fmt(abs(anomaly_mean), 2),
        " units",
        if (is.finite(anomaly_pct)) {
          paste0(
            " (mean relative anomaly ",
            fmt(anomaly_pct, 1),
            "%)"
          )
        } else "",
        ". "
      )
    } else {
      "Climatological anomaly could not be summarized. "
    }

    div(
      div(
        class = "db",
        h4("Forecast magnitude and seasonality"),
        p(
          model_txt,
          "The highest point forecast is ",
          fmt(
            d$Forecast[peak_i],
            2
          ),
          " in ",
          format(
            d$Date[peak_i],
            "%Y-%m"
          ),
          ". ",
          climatology_txt
        )
      ),

      div(
        class = "db",
        h4("Uncertainty"),
        p(
          width_txt,
          " The interval method is: ",
          forecast_interval_method(),
          ". Pointwise forecast intervals do not provide a joint probability interval for the cumulative rainfall total."
        )
      ),

      div(
        class = "db",
        h4("Horizon reliability"),
        p(cv_txt)
      ),

      div(
        class = if (
          threshold_n > 0 ||
          threshold_pi_n > 0
        ) "warn" else "db",
        h4("Historical threshold context"),
        p(
          threshold_n,
          " displayed month(s) have a point forecast above the selected historical threshold, while ",
          threshold_pi_n,
          " month(s) have a 95% interval that reaches that threshold. ",
          "These are threshold comparisons, not forecast exceedance probabilities."
        )
      ),

      div(
        class = if (
          agreement_high > 0
        ) "warn" else "db",
        h4("Cross-model robustness"),
        p(
          agreement_high,
          " displayed horizon(s) are classified as high cross-model disagreement. ",
          "Large disagreement means the future trajectory is sensitive to model specification even if the selected model's own interval is narrow."
        )
      ),

      div(
        class = "warn",
        h4("Conditional nature of the forecast"),
        p(
          if (
            isTRUE(
              selected_forecast_xreg_exposure()$uses
            )
          ) {
            paste0(
              "This forecast depends on selected external-regressor paths. ",
              forecast_model_stored_xreg_source(
                selected_forecast_model(),
                all_models()
              ),
              ". Their own uncertainty is not propagated through the displayed prediction interval."
            )
          } else {
            "The selected forecast does not directly use the selected external regressors."
          }
        )
      )
    )
  })

  output$selected_future_forecast_dt <- DT::renderDT({
    d <- selected_future_forecast_data()

    out <- d |>
      transmute(
        Horizon,
        Date = format(Date, "%Y-%m"),
        Month,
        Forecast,
        Lo95,
        Hi95,
        PI_Width,
        Relative_PI_Width_pct,
        Cumulative_Point_Forecast,
        Historical_Mean,
        Climatology_Anomaly,
        Climatology_Anomaly_pct,
        Forecast_Historical_Percentile
      )

    dt_table(
      fmt_num_df(out, 3),
      page_length = 18,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE,
      caption = paste(
        "Detailed selected-model forecast:",
        selected_forecast_model()$name
      )
    )
  }, server = FALSE)

  output$forecast_period_summary_dt <- DT::renderDT({
    d <- forecast_period_summary_data()

    if (nrow(d)) {
      d$Start <- format(d$Start, "%Y-%m")
      d$End <- format(d$End, "%Y-%m")
    }

    dt_table(
      fmt_num_df(d, 3),
      page_length = 12,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE,
      caption = "Calendar-year aggregation of monthly point forecasts; partial years are explicitly labelled."
    )
  }, server = FALSE)

  output$forecast_climatology_plot <- renderPlot({
    d <- selected_future_forecast_data()
    req(nrow(d) > 0)

    g <- ggplot(
      d,
      aes(
        Date,
        Forecast
      )
    ) +
      geom_ribbon(
        aes(
          ymin = Historical_P10,
          ymax = Historical_P90
        ),
        alpha = 0.16
      ) +
      geom_line(
        aes(
          y = Historical_Mean
        ),
        linetype = "dashed",
        linewidth = 0.7
      ) +
      geom_line(
        linewidth = 0.9
      ) +
      geom_point(
        size = 2
      ) +
      labs(
        x = NULL,
        y = rv$target,
        title = "Forecast versus same-month historical climatology",
        subtitle = "Ribbon = historical P10–P90; dashed line = historical monthly mean; solid line = forecast"
      ) +
      theme_minimal(base_size = 11)

    g
  })

  output$forecast_context_dt <- DT::renderDT({
    d <- selected_future_forecast_data() |>
      transmute(
        Horizon,
        Date = format(Date, "%Y-%m"),
        Month,
        Forecast,
        Historical_N,
        Historical_Mean,
        Historical_Median,
        Historical_P10,
        Historical_P90,
        Historical_P95,
        Climatology_Anomaly,
        Climatology_Anomaly_pct,
        Forecast_Historical_Percentile,
        Context = ifelse(
          Forecast > Historical_P90,
          "Above historical same-month P90",
          ifelse(
            Forecast < Historical_P10,
            "Below historical same-month P10",
            "Within historical same-month P10–P90"
          )
        )
      )

    dt_table(
      fmt_num_df(d, 3),
      page_length = 18,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE
    )
  }, server = FALSE)

  output$forecast_agreement_plot <- renderPlot({
    z <- forecast_consensus_data()
    req(nrow(z$long) > 0)

    g <- ggplot(
      z$long,
      aes(
        Date,
        Forecast,
        group = Model
      )
    ) +
      geom_line(
        alpha = 0.50,
        linewidth = 0.65
      ) +
      geom_ribbon(
        data = z$summary,
        aes(
          Date,
          ymin = P25,
          ymax = P75
        ),
        inherit.aes = FALSE,
        alpha = 0.15
      ) +
      geom_line(
        data = z$summary,
        aes(
          Date,
          Median
        ),
        inherit.aes = FALSE,
        linewidth = 1.0
      ) +
      geom_line(
        data = z$summary,
        aes(
          Date,
          Selected_Forecast
        ),
        inherit.aes = FALSE,
        linetype = "dashed",
        linewidth = 1.0
      ) +
      labs(
        x = NULL,
        y = rv$target,
        title = "Cross-model point-forecast agreement",
        subtitle = "Thin lines = standalone models; ribbon = model IQR; thick solid = model median; thick dashed = selected model"
      ) +
      theme_minimal(base_size = 11)

    g
  })

  output$forecast_consensus_dt <- DT::renderDT({
    d <- forecast_consensus_data()$summary

    out <- d |>
      transmute(
        Horizon,
        Date = format(Date, "%Y-%m"),
        Models,
        Mean,
        Median,
        SD,
        P25,
        P75,
        IQR,
        Minimum,
        Model_Minimum,
        Maximum,
        Model_Maximum,
        Range,
        Range_vs_Median_pct,
        Selected_Model,
        Selected_Forecast,
        Selected_minus_Median,
        Selected_vs_Median_pct,
        Disagreement
      )

    w <- dt_table(
      fmt_num_df(out, 3),
      page_length = 18,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE
    )

    DT::formatStyle(
      w,
      "Disagreement",
      fontWeight = "bold",
      backgroundColor = DT::styleEqual(
        c(
          "Low",
          "Moderate",
          "High",
          "Unavailable"
        ),
        c(
          "#dcfce7",
          "#fef3c7",
          "#fee2e2",
          "#f1f5f9"
        )
      )
    )
  }, server = FALSE)

  forecast_cv_horizon_data <- reactive({
    if (
      is.null(rv$cv) ||
      is.null(rv$cv$by_horizon) ||
      !nrow(rv$cv$by_horizon)
    ) {
      return(data.frame())
    }

    rv$cv$by_horizon |>
      arrange(model, horizon)
  })

  output$forecast_horizon_reliability_status <- renderUI({
    d <- forecast_cv_horizon_data()
    m <- selected_forecast_model()

    if (!nrow(d)) {
      return(
        div(
          class = "warn",
          tags$b("Rolling-origin CV has not been run. "),
          "Use the Rolling CV section to estimate accuracy across multiple historical forecast origins."
        )
      )
    }

    if (m$name %in% d$model) {
      x <- d |>
        filter(model == m$name) |>
        arrange(horizon)

      first_rmse <- x$RMSE[1]
      last_rmse <- tail(x$RMSE, 1)

      change <- if (
        is.finite(first_rmse) &&
        first_rmse > 1e-12 &&
        is.finite(last_rmse)
      ) {
        100 * (last_rmse - first_rmse) / first_rmse
      } else NA_real_

      return(
        div(
          class = "good",
          tags$b(m$name, " is included in rolling-origin CV. "),
          "RMSE changes from ",
          fmt(first_rmse, 2),
          " at horizon ",
          x$horizon[1],
          " to ",
          fmt(last_rmse, 2),
          " at horizon ",
          tail(x$horizon, 1),
          if (is.finite(change)) {
            paste0(
              " (",
              if (change >= 0) "+" else "",
              fmt(change, 1),
              "%)."
            )
          } else {
            "."
          }
        )
      )
    }

    div(
      class = "warn",
      tags$b(m$name, " is not included in the current rolling-CV benchmark routine. "),
      "The table still shows horizon-specific reliability for SNaive, ETS, Theta and AutoARIMA as reference models."
    )
  })

  output$forecast_cv_horizon_plot <- renderPlot({
    d <- forecast_cv_horizon_data()

    if (!nrow(d)) {
      return(
        ggplot() +
          annotate(
            "text",
            x = 0,
            y = 0,
            label = "Run rolling-origin CV to populate horizon reliability."
          ) +
          theme_void()
      )
    }

    ggplot(
      d,
      aes(
        horizon,
        RMSE,
        group = model,
        linetype = model
      )
    ) +
      geom_line(linewidth = 0.8) +
      geom_point(size = 1.8) +
      labs(
        x = "Forecast horizon",
        y = "Rolling-CV RMSE",
        linetype = "Model",
        title = "Accuracy degradation by forecast lead time",
        subtitle = "Training-only rolling-origin cross-validation"
      ) +
      theme_minimal(base_size = 11) +
      theme(legend.position = "top")
  })

  output$forecast_cv_horizon_dt <- DT::renderDT({
    d <- forecast_cv_horizon_data()

    if (!nrow(d)) {
      d <- data.frame(
        Note = "Rolling-origin CV has not been run."
      )
    } else {
      d <- d |>
        group_by(horizon) |>
        mutate(
          Best_RMSE_at_Horizon = min(RMSE, na.rm = TRUE),
          RMSE_vs_Best_pct = ifelse(
            Best_RMSE_at_Horizon > 1e-12,
            100 * (
              RMSE / Best_RMSE_at_Horizon - 1
            ),
            NA_real_
          )
        ) |>
        ungroup() |>
        arrange(horizon, RMSE)
    }

    dt_table(
      fmt_num_df(d, 3),
      page_length = 24,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE,
      caption = "Training-only rolling-origin error by model and forecast lead."
    )
  }, server = FALSE)

  output$forecast_risk_plot <- renderPlot({
    d <- forecast_risk_data()
    req(nrow(d) > 0)

    threshold <- d$Historical_Threshold[1]
    q <- d$Threshold_Probability[1]

    ggplot(
      d,
      aes(
        Date,
        Forecast
      )
    ) +
      geom_ribbon(
        aes(
          ymin = Lo95,
          ymax = Hi95
        ),
        alpha = 0.18
      ) +
      geom_hline(
        yintercept = threshold,
        linetype = "dashed",
        linewidth = 0.7
      ) +
      geom_line(
        linewidth = 0.9
      ) +
      geom_point(
        aes(
          shape = Threshold_Status
        ),
        size = 2.4
      ) +
      labs(
        x = NULL,
        y = rv$target,
        shape = NULL,
        title = paste0(
          "Forecast relative to historical ",
          round(100 * q),
          "th-percentile threshold"
        ),
        subtitle = paste0(
          "Threshold = ",
          fmt(threshold, 2),
          "; flags are descriptive, not exceedance probabilities"
        )
      ) +
      theme_minimal(base_size = 11) +
      theme(legend.position = "top")
  })

  output$forecast_risk_dt <- DT::renderDT({
    d <- forecast_risk_data() |>
      transmute(
        Horizon,
        Date = format(Date, "%Y-%m"),
        Forecast,
        Lo95,
        Hi95,
        Historical_Threshold,
        Point_Above_Threshold,
        PI_Reaches_Threshold,
        PI_Entirely_Above_Threshold,
        Threshold_Status
      )

    w <- dt_table(
      fmt_num_df(d, 3),
      page_length = 18,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE
    )

    DT::formatStyle(
      w,
      "Threshold_Status",
      fontWeight = "bold"
    )
  }, server = FALSE)

  output$forecast_holdout_plot <- renderPlot({
    d <- selected_holdout_forecast_data()
    req(nrow(d) > 0)

    ggplot() +
      geom_ribbon(
        data = d,
        aes(
          Date,
          ymin = Lo95,
          ymax = Hi95
        ),
        alpha = 0.16
      ) +
      geom_line(
        data = d,
        aes(
          Date,
          Actual
        ),
        linewidth = 0.8
      ) +
      geom_point(
        data = d,
        aes(
          Date,
          Actual
        ),
        size = 1.8
      ) +
      geom_line(
        data = d,
        aes(
          Date,
          Predicted
        ),
        linetype = "dashed",
        linewidth = 0.8
      ) +
      labs(
        x = NULL,
        y = rv$target,
        title = paste(
          selected_forecast_model()$name,
          "final-holdout audit"
        ),
        subtitle = "Solid = actual; dashed = forecast; ribbon = 95% forecast interval"
      ) +
      theme_minimal(base_size = 11)
  })

  output$forecast_holdout_dt <- DT::renderDT({
    d <- selected_holdout_forecast_data()
    d$Date <- format(
      d$Date,
      "%Y-%m"
    )

    dt_table(
      fmt_num_df(d, 3),
      page_length = 18,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE,
      caption = "Selected-model final-holdout audit."
    )
  }, server = FALSE)

  output$forecast_assumptions_dt <- DT::renderDT({
    dt_table(
      forecast_assumptions_data(),
      page_length = 20,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE
    )
  }, server = FALSE)

  output$forecast_xreg_dt <- DT::renderDT({
    d <- selected_forecast_xreg_data()

    if (
      "Date" %in% names(d) &&
      inherits(d$Date, "Date")
    ) {
      d$Date <- format(
        d$Date,
        "%Y-%m"
      )
    }

    dt_table(
      fmt_num_df(d, 4),
      page_length = 18,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE
    )
  }, server = FALSE)

  # ------------------------------------------------------------------------
  # Existing all-model audit tables retained
  # ------------------------------------------------------------------------
  test_forecast_data <- reactive({
    m <- models_with_ensemble()
    req(length(m) > 0)

    d <- data.frame(
      Date = format(rv$test$date, "%Y-%m"),
      Actual = rv$test[[rv$target]],
      stringsAsFactors = FALSE
    )

    for (nm in names(m)) {
      x <- m[[nm]]
      n <- min(length(x$pred_test), nrow(d))

      pred <- lo <- hi <- err <- ae <- covered <-
        rep(NA_real_, nrow(d))

      pred[seq_len(n)] <-
        x$pred_test[seq_len(n)]

      err[seq_len(n)] <-
        pred[seq_len(n)] -
        d$Actual[seq_len(n)]

      ae[seq_len(n)] <-
        abs(err[seq_len(n)])

      if (!is.null(x$test_ci)) {
        lo[seq_len(n)] <-
          x$test_ci$lower[seq_len(n)]

        hi[seq_len(n)] <-
          x$test_ci$upper[seq_len(n)]

        covered[seq_len(n)] <-
          as.numeric(
            d$Actual[seq_len(n)] >=
              lo[seq_len(n)] &
              d$Actual[seq_len(n)] <=
              hi[seq_len(n)]
          )
      }

      d[[paste0(nm, "_Pred")]] <- pred
      d[[paste0(nm, "_Lo95")]] <- lo
      d[[paste0(nm, "_Hi95")]] <- hi
      d[[paste0(nm, "_Error")]] <- err
      d[[paste0(nm, "_AbsError")]] <- ae
      d[[paste0(nm, "_Covered95")]] <- covered
    }

    d
  })

  future_forecast_data <- reactive({
    m <- models_with_ensemble()
    req(length(m) > 0)

    fitted_h <- max(
      vapply(
        m,
        function(x) length(x$pred_future),
        integer(1)
      )
    )

    dates <- future_months(
      max(rv$df$date),
      fitted_h
    )

    d <- data.frame(
      Date = format(
        dates,
        "%Y-%m"
      ),
      stringsAsFactors = FALSE
    )

    for (nm in names(m)) {
      x <- m[[nm]]
      n <- min(
        length(x$pred_future),
        nrow(d)
      )

      p <- lo <- hi <- width <-
        rep(NA_real_, nrow(d))

      p[seq_len(n)] <-
        x$pred_future[seq_len(n)]

      if (!is.null(x$ci_future)) {
        lo[seq_len(n)] <-
          x$ci_future$lower[seq_len(n)]

        hi[seq_len(n)] <-
          x$ci_future$upper[seq_len(n)]

        width[seq_len(n)] <-
          hi[seq_len(n)] -
          lo[seq_len(n)]
      }

      d[[paste0(nm, "_Forecast")]] <- p
      d[[paste0(nm, "_Lo95")]] <- lo
      d[[paste0(nm, "_Hi95")]] <- hi
      d[[paste0(nm, "_PI_Width")]] <- width
    }

    d
  })

  output$test_forecast_table <- DT::renderDT({
    dt_table(
      fmt_num_df(
        test_forecast_data(),
        3
      ),
      page_length = 12,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE,
      caption = paste(
        "Held-out predictions, uncertainty, signed errors,",
        "absolute errors and interval coverage."
      )
    )
  }, server = FALSE)

  output$future_forecast_table <- DT::renderDT({
    dt_table(
      fmt_num_df(
        future_forecast_data(),
        3
      ),
      page_length = 12,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE,
      caption = paste(
        "Future forecasts with 95% prediction intervals",
        "and interval widths for every fitted model."
      )
    )
  }, server = FALSE)

  # --------------------------------------------------------------------------
  # Conclusions
  # --------------------------------------------------------------------------
  conclusion_context <- reactive({
    req(rv$df)

    tab <- comparison_data()
    req(nrow(tab) > 0)

    models <- models_with_ensemble()
    stat <- rv$stats

    stat_alpha <- if (
      !is.null(rv$stats_detail) &&
      is.finite(rv$stats_detail$alpha)
    ) {
      as.numeric(rv$stats_detail$alpha)
    } else {
      0.05
    }

    best <- tab[1, , drop = FALSE]
    second <- if (nrow(tab) >= 2L) tab[2, , drop = FALSE] else NULL

    best_name <- as.character(best$Model[1])
    best_model <- models[[best_name]]

    srow <- tab[tab$Model == "SNaive", , drop = FALSE]
    ensemble_row <- tab[tab$Model == "Ensemble", , drop = FALSE]
    standalone <- tab[tab$Model != "Ensemble", , drop = FALSE]
    best_standalone <- if (nrow(standalone)) standalone[1, , drop = FALSE] else NULL

    # -----------------------------------------------------------------------
    # Core predictive evidence
    # -----------------------------------------------------------------------
    skill <- if (nrow(srow) && is.finite(srow$RMSE[1]) && srow$RMSE[1] > 0) {
      100 * (1 - best$RMSE[1] / srow$RMSE[1])
    } else NA_real_

    runner_gap_pct <- if (
      !is.null(second) &&
      is.finite(second$RMSE[1]) &&
      is.finite(best$RMSE[1]) &&
      best$RMSE[1] > 0
    ) {
      100 * (second$RMSE[1] - best$RMSE[1]) / best$RMSE[1]
    } else NA_real_

    close_race <- is.finite(runner_gap_pct) && runner_gap_pct < 2

    test_mean <- mean(rv$test[[rv$target]], na.rm = TRUE)
    bias_pct <- if (
      is.finite(best$Bias[1]) &&
      is.finite(test_mean) &&
      abs(test_mean) > 1e-12
    ) {
      100 * best$Bias[1] / test_mean
    } else NA_real_

    coverage_gap <- if (is.finite(best$Coverage[1])) {
      abs(best$Coverage[1] - 95)
    } else NA_real_

    # -----------------------------------------------------------------------
    # Residual diagnostics
    # -----------------------------------------------------------------------
    diag <- bind_rows(lapply(
      models,
      model_diagnostic_row,
      train_df = rv$train,
      alpha = as.numeric(input$diag_alpha %||% 0.05),
      max_lag = as.integer(input$diag_max_lag %||% 24L),
      arch_lag = as.integer(input$diag_arch_lag %||% 6L)
    ))
    best_diag <- diag[diag$Model == best_name, , drop = FALSE]

    lb_p <- if (nrow(best_diag)) best_diag$LjungBox_p[1] else NA_real_
    lb2_p <- if (nrow(best_diag)) best_diag$SqResidual_LjungBox_p[1] else NA_real_
    arch_p <- if (nrow(best_diag)) best_diag$ARCH_LM_p[1] else NA_real_
    bias_resid_p <- if (nrow(best_diag)) best_diag$HAC_Mean_p[1] else NA_real_
    resid_trend_p <- if (nrow(best_diag)) best_diag$Residual_Trend_p[1] else NA_real_
    resid_month_p <- if (nrow(best_diag)) best_diag$Residual_Month_p[1] else NA_real_

    diag_alpha <- as.numeric(input$diag_alpha %||% 0.05)

    residual_state <- if (!is.finite(lb_p)) {
      "Residual-whiteness evidence is unavailable or based on too few residuals."
    } else if (lb_p >= diag_alpha) {
      paste0(
        "The Ljung-Box diagnostic does not detect residual autocorrelation at alpha = ",
        fmt(diag_alpha, 2),
        " (p = ", signif(lb_p, 3), ")."
      )
    } else {
      paste0(
        "Residual autocorrelation remains detectable (Ljung-Box p = ",
        signif(lb_p, 3),
        "), so the model may be leaving forecastable temporal structure unexplained."
      )
    }

    variance_state <- paste0(
      if (!is.finite(lb2_p)) {
        "Squared-residual serial dependence could not be assessed reliably. "
      } else if (lb2_p >= diag_alpha) {
        paste0(
          "Squared-residual Ljung-Box does not detect serial dependence (p = ",
          signif(lb2_p, 3), "). "
        )
      } else {
        paste0(
          "Squared residuals are serially dependent (Ljung-Box p = ",
          signif(lb2_p, 3), "). "
        )
      },
      if (!is.finite(arch_p)) {
        "ARCH-LM is unavailable or underpowered for the available residual sample."
      } else if (arch_p >= diag_alpha) {
        paste0(
          "ARCH-LM does not detect an ARCH effect at the selected alpha (p = ",
          signif(arch_p, 3), ")."
        )
      } else {
        paste0(
          "ARCH-LM detects conditional heteroskedasticity (p = ",
          signif(arch_p, 3),
          "), so time-varying uncertainty should be considered."
        )
      }
    )

    residual_structure_state <- paste0(
      if (!is.finite(bias_resid_p)) {
        "HAC residual-mean inference is unavailable or underpowered. "
      } else if (
        bias_resid_p < diag_alpha
      ) {
        paste0(
          "HAC residual-mean testing detects systematic bias (p = ",
          signif(bias_resid_p, 3), "). "
        )
      } else {
        paste0(
          "No HAC-detectable residual mean bias is present at alpha = ",
          fmt(diag_alpha, 2),
          " (p = ", signif(bias_resid_p, 3), "). "
        )
      },
      if (
        is.finite(resid_trend_p) &&
        resid_trend_p < as.numeric(input$diag_alpha %||% 0.05)
      ) {
        paste0(
          "Residual drift is detected over time (p = ",
          signif(resid_trend_p, 3), "). "
        )
      } else "",
      if (
        is.finite(resid_month_p) &&
        resid_month_p < as.numeric(input$diag_alpha %||% 0.05)
      ) {
        paste0(
          "A residual calendar-month effect remains (p = ",
          signif(resid_month_p, 3),
          "), indicating incomplete seasonal adjustment."
        )
      } else ""
    )

    # -----------------------------------------------------------------------
    # Data quality and climatological structure
    # -----------------------------------------------------------------------
    quality <- data_quality_table(rv$df, rv$target, rv$external)
    fail_n <- sum(quality$Status == "FAIL")
    warn_n <- sum(quality$Status == "WARN")

    season_effect <- if (is.finite(stat$Friedman_KendallW)) {
      if (stat$Friedman_KendallW >= 0.50) {
        "strong"
      } else if (stat$Friedman_KendallW >= 0.30) {
        "moderate-to-strong"
      } else if (stat$Friedman_KendallW >= 0.10) {
        "small-to-moderate"
      } else {
        "weak"
      }
    } else "not estimable"

    season_test_txt <- if (is.finite(stat$Friedman_p)) {
      paste0(
        "The year-blocked Friedman test gives p = ", signif(stat$Friedman_p, 3),
        " with Kendall's W = ", fmt(stat$Friedman_KendallW, 3),
        " (", season_effect, " seasonal effect by a practical effect-size heuristic)."
      )
    } else {
      paste0(
        "A year-blocked Friedman test could not be computed, usually because too few complete calendar years are available. ",
        "The unblocked Kruskal-Wallis result should therefore be treated only as a sensitivity analysis."
      )
    }

    season_txt <- paste0(
      "STL seasonality strength = ", fmt(stat$Season_strength, 3),
      " and lag-12 autocorrelation = ", fmt(stat$ACF12, 3), ". ",
      season_test_txt
    )

    annual <- annual_summary_table(rv$df, rv$target)
    complete_annual <- annual[annual$Months == 12, , drop = FALSE]
    mean_annual_total <- if (nrow(complete_annual)) {
      mean(complete_annual$Total, na.rm = TRUE)
    } else NA_real_

    annual_slope_pct <- if (
      is.finite(stat$Annual_slope) &&
      is.finite(mean_annual_total) &&
      abs(mean_annual_total) > 1e-12
    ) {
      100 * stat$Annual_slope / mean_annual_total
    } else NA_real_

    advanced_trend <- if (!is.null(rv$stats_detail)) {
      rv$stats_detail$annual_trend$table
    } else NULL

    sen_row <- if (!is.null(advanced_trend)) {
      advanced_trend[
        advanced_trend$Diagnostic == "Theil-Sen slope",
        ,
        drop = FALSE
      ]
    } else data.frame()

    hac_row <- if (!is.null(advanced_trend)) {
      advanced_trend[
        advanced_trend$Diagnostic == "HAC-robust annual slope",
        ,
        drop = FALSE
      ]
    } else data.frame()

    cp_row <- if (!is.null(advanced_trend)) {
      advanced_trend[
        advanced_trend$Diagnostic == "Pettitt change-point year",
        ,
        drop = FALSE
      ]
    } else data.frame()

    trend_txt <- paste0(
      if (
        is.finite(stat$Annual_trend_p) &&
        stat$Annual_trend_p < stat_alpha
      ) {
        paste0(
          "Complete-year annual totals show evidence of a monotonic trend: Spearman rho = ",
          fmt(stat$Annual_Spearman_rho, 3),
          ", p = ", signif(stat$Annual_trend_p, 3), ". "
        )
      } else {
        paste0(
          "The complete-year monotonic-trend test is not significant at alpha = ",
          fmt(stat_alpha, 2),
          if (is.finite(stat$Annual_Spearman_rho)) {
            paste0(
              " (Spearman rho = ",
              fmt(stat$Annual_Spearman_rho, 3),
              ", p = ",
              signif(stat$Annual_trend_p, 3),
              "). "
            )
          } else ". "
        )
      },
      if (nrow(sen_row)) {
        paste0(
          "Robust Theil-Sen slope = ",
          fmt(sen_row$Estimate, 3),
          " target units/year. "
        )
      } else "",
      if (
        nrow(hac_row) &&
        is.finite(hac_row$Estimate) &&
        is.finite(hac_row$p_value)
      ) {
        paste0(
          "HAC-robust linear slope = ",
          fmt(hac_row$Estimate, 3),
          " (p = ",
          signif(hac_row$p_value, 3),
          "). "
        )
      } else "",
      if (
        nrow(cp_row) &&
        is.finite(cp_row$Estimate) &&
        is.finite(cp_row$p_value)
      ) {
        paste0(
          "The exploratory Pettitt screen identifies its strongest single shift near ",
          round(cp_row$Estimate),
          " (p ≈ ",
          signif(cp_row$p_value, 3),
          "). "
        )
      } else "",
      "Trend and change-point evidence is descriptive and does not establish causal climate attribution."
    )

    stationarity_txt <- paste0(
      "Automatic differencing diagnostics suggest d = ", stat$ndiffs,
      " and seasonal D = ", stat$nsdiffs, ". ",
      if (is.finite(stat$ADF_seasdiff_p) && is.finite(stat$KPSS_seasdiff_p)) {
        paste0(
          "After seasonal differencing, ADF p = ", signif(stat$ADF_seasdiff_p, 3),
          " and KPSS p = ", signif(stat$KPSS_seasdiff_p, 3), ". ",
          if (stat$ADF_seasdiff_p < stat_alpha && stat$KPSS_seasdiff_p >= stat_alpha) {
            "Both diagnostics are broadly consistent with stationarity after seasonal adjustment."
          } else if (stat$ADF_seasdiff_p >= stat_alpha && stat$KPSS_seasdiff_p < stat_alpha) {
            "Both diagnostics raise concern that residual non-stationarity remains."
          } else {
            "The stationarity tests give mixed evidence, so differencing should be judged jointly with model fit and residual diagnostics."
          }
        )
      } else {
        "ADF/KPSS diagnostics are unavailable unless the optional tseries package is installed and sufficient history exists."
      }
    )

    tail_txt <- paste0(
      "The series has CV = ", fmt(stat$CV_pct, 1), "%, zero-rainfall frequency = ",
      fmt(stat$Zero_pct, 1), "%, P95 = ", fmt(stat$P95, 2),
      ", P99 = ", fmt(stat$P99, 2), " and ", stat$Extreme_IQR_n,
      " robust IQR extreme flag(s). ",
      if (is.finite(stat$Zero_pct) && stat$Zero_pct >= 20) {
        "The substantial zero mass makes ordinary percentage-error metrics especially fragile and strengthens the case for intermittent/hurdle-style sensitivity analyses."
      } else {
        "Mean forecast accuracy still does not describe the upper tail; extreme rainfall should be audited separately."
      }
    )

    # -----------------------------------------------------------------------
    # Rolling-origin validation evidence
    # -----------------------------------------------------------------------
    cv_txt <- NULL
    cv_agreement <- NA

    if (!is.null(rv$cv) && nrow(rv$cv$summary)) {
      cv_best <- as.character(rv$cv$summary$model[which.min(rv$cv$summary$RMSE)])
      cv_best_rmse <- min(rv$cv$summary$RMSE)

      if (best_name %in% rv$cv$summary$model) {
        best_cv_rmse <- rv$cv$summary$RMSE[
          match(best_name, rv$cv$summary$model)
        ]
        cv_rank <- rank(rv$cv$summary$RMSE, ties.method = "min")[
          match(best_name, rv$cv$summary$model)
        ]
        cv_agreement <- identical(best_name, cv_best)

        cv_txt <- paste0(
          "Training-only rolling-origin CV ranks ", cv_best,
          " first among the classical benchmark models (aggregate RMSE = ",
          fmt(cv_best_rmse, 2), "). The holdout winner ", best_name,
          " ranks ", cv_rank, " within that classical CV set (RMSE = ",
          fmt(best_cv_rmse, 2), "). ",
          if (isTRUE(cv_agreement)) {
            "The rolling-CV and final-holdout rankings therefore agree for this model."
          } else {
            "The rolling-CV and final-holdout rankings do not fully agree, so model superiority is less stable across forecast origins."
          }
        )
      } else {
        cv_txt <- paste0(
          "Training-only rolling-origin CV ranks ", cv_best,
          " first among the classical benchmarks (aggregate RMSE = ",
          fmt(cv_best_rmse, 2), "). The overall holdout winner ", best_name,
          " is not included in this rolling-CV routine, so its apparent advantage has not received the same multi-origin validation."
        )
      }
    } else {
      cv_best <- NA_character_
      cv_best_rmse <- NA_real_
      cv_txt <- paste0(
        "Rolling-origin CV has not yet been run. The current ranking is therefore based mainly on one untouched holdout path plus the internal validation window. ",
        "Run the Rolling CV tab before making a deployment decision."
      )
    }

    # -----------------------------------------------------------------------
    # Interval calibration and accuracy interpretation
    # -----------------------------------------------------------------------
    interval_txt <- if (is.finite(best$Coverage[1])) {
      paste0(
        "Observed 95% interval coverage is ", fmt(best$Coverage[1], 1),
        "%, a ", fmt(coverage_gap, 1),
        " percentage-point deviation from nominal coverage. Mean interval width is ",
        fmt(best$Width[1], 2), " and the Winkler score is ",
        fmt(best$Winkler[1], 2), ". ",
        if (best$Coverage[1] < 85) {
          "This is material under-coverage and the uncertainty distribution is too narrow for the observed holdout."
        } else if (best$Coverage[1] < 90) {
          "Coverage is below the nominal target and should be recalibrated before risk-sensitive use."
        } else if (best$Coverage[1] <= 99) {
          "Coverage is reasonably close to the nominal target for a small holdout, although sampling uncertainty remains substantial."
        } else {
          "Coverage is extremely high, suggesting conservative intervals; check whether the interval width is operationally useful."
        }
      )
    } else {
      "A reliable empirical interval-coverage estimate is unavailable for the selected model."
    }

    r2_txt <- if (is.finite(best$R2[1])) {
      if (best$R2[1] < 0) {
        paste0(
          "Holdout R² = ", fmt(best$R2[1], 3),
          ", which is negative; relative to predicting the holdout mean, the point forecasts perform poorly on squared error."
        )
      } else {
        paste0(
          "Holdout R² = ", fmt(best$R2[1], 3),
          ". This is a descriptive out-of-sample fit statistic and should not replace scale-free error or baseline-skill measures."
        )
      }
    } else {
      "Holdout R² is not estimable for this test sample."
    }

    # -----------------------------------------------------------------------
    # Exogenous-regressor evidence
    # -----------------------------------------------------------------------
    reg_txt <- if (length(rv$external)) {
      raw_rt <- external_regressor_table(
        rv$df,
        rv$target,
        rv$external
      )

      adv_rt <- if (
        !is.null(rv$stats_detail) &&
        !is.null(rv$stats_detail$external) &&
        "Regressor" %in% names(rv$stats_detail$external$table)
      ) {
        rv$stats_detail$external$table
      } else NULL

      max_vif <- suppressWarnings(
        max(
          raw_rt$VIF[is.finite(raw_rt$VIF)],
          na.rm = TRUE
        )
      )
      if (!is.finite(max_vif)) max_vif <- NA_real_

      marginal_sentence <- ""
      if (
        "Regressor" %in% names(raw_rt) &&
        nrow(raw_rt)
      ) {
        abs_rho <- abs(raw_rt$Spearman_rho)

        j <- if (any(is.finite(abs_rho))) {
          which.max(
            replace(
              abs_rho,
              !is.finite(abs_rho),
              -Inf
            )
          )
        } else NA_integer_

        if (is.finite(j)) {
          marginal_sentence <- paste0(
            "The strongest marginal Spearman association is for ",
            raw_rt$Regressor[j],
            " (rho = ",
            fmt(raw_rt$Spearman_rho[j], 3),
            ", p = ",
            signif(raw_rt$Spearman_p[j], 3),
            "). "
          )
        }
      }

      adjusted_sentence <- ""
      if (!is.null(adv_rt) && nrow(adv_rt)) {
        abs_adj <- abs(adv_rt$Adjusted_Spearman_rho)

        j2 <- if (any(is.finite(abs_adj))) {
          which.max(
            replace(
              abs_adj,
              !is.finite(abs_adj),
              -Inf
            )
          )
        } else NA_integer_

        sig_n <- sum(
          adv_rt$Adjusted_Spearman_significant == "Yes",
          na.rm = TRUE
        )

        if (is.finite(j2)) {
          adjusted_sentence <- paste0(
            "After removing month effects and a linear time trend from both series, the strongest adjusted Spearman association is ",
            adv_rt$Regressor[j2],
            " (rho = ",
            fmt(adv_rt$Adjusted_Spearman_rho[j2], 3),
            ", Holm-adjusted p = ",
            signif(
              adv_rt$Adjusted_Spearman_p_Holm[j2],
              3
            ),
            "). ",
            sig_n,
            " selected regressor(s) remain significant after Holm correction at the current statistical alpha. "
          )
        }
      }

      vif_sentence <- if (is.finite(max_vif)) {
        paste0(
          "Maximum VIF = ",
          fmt(max_vif, 2),
          ". ",
          if (max_vif >= 10) {
            "This indicates severe multicollinearity among at least some regressors; individual coefficient interpretation is unstable. "
          } else if (max_vif >= 5) {
            "Meaningful multicollinearity is present and should be monitored. "
          } else {
            "No severe VIF-based collinearity is evident. "
          }
        )
      } else ""

      operational_sentence <- if (
        identical(input$xreg_eval_mode, "observed")
      ) {
        paste0(
          "Holdout evaluation uses observed future regressor values, so exogenous-model accuracy is conditional on those values being known and may be optimistic for operations. ",
          "Future forecasts use an uploaded scenario when supplied; otherwise they use ",
          fallback_strategy_label(
            input$xreg_fallback_strategy
          ),
          ". "
        )
      } else {
        paste0(
          "Holdout evaluation extrapolates external regressors from training history using ",
          fallback_strategy_label(
            input$xreg_fallback_strategy
          ),
          ", which better reflects an operational setting where future covariates are not observed. "
        )
      }

      paste0(
        marginal_sentence,
        adjusted_sentence,
        vif_sentence,
        operational_sentence,
        "Association—even after seasonal/trend adjustment—does not establish causality and does not guarantee incremental out-of-sample forecast skill."
      )
    } else {
      "No external regressors are used; the current models rely on rainfall history and deterministic seasonal structure."
    }

    # -----------------------------------------------------------------------
    # Ensemble evidence
    # -----------------------------------------------------------------------
    ensemble_txt <- if (nrow(ensemble_row)) {
      e <- ensemble_model()

      if (!is.null(e)) {
        max_w <- max(e$weights)
        max_name <- names(e$weights)[which.max(e$weights)]

        standalone_improvement <- if (
          !is.null(best_standalone) &&
          is.finite(best_standalone$RMSE[1]) &&
          best_standalone$RMSE[1] > 0
        ) {
          100 * (1 - ensemble_row$RMSE[1] / best_standalone$RMSE[1])
        } else NA_real_

        paste0(
          "The leakage-safe ensemble assigns its largest weight to ", max_name,
          " (", fmt(100 * max_w, 1), "%). ",
          if (is.finite(standalone_improvement) && standalone_improvement > 0) {
            paste0(
              "Against the best standalone model, the ensemble improves holdout RMSE by ",
              fmt(standalone_improvement, 1), "%."
            )
          } else if (is.finite(standalone_improvement)) {
            paste0(
              "It does not improve holdout RMSE over the best standalone model (relative change ",
              fmt(standalone_improvement, 1), "%)."
            )
          } else {
            "Its incremental value relative to the best standalone model could not be quantified."
          },
          " Ensemble weights are learned only from the training-validation window, not from the final holdout."
        )
      } else {
        "An ensemble row exists, but ensemble details are unavailable."
      }
    } else {
      "No ensemble is available because fewer than two eligible fitted models are present."
    }

    # -----------------------------------------------------------------------
    # Deep-learning evidence
    # -----------------------------------------------------------------------
    deep_txt <- if (is.null(rv$deep)) {
      paste0(
        "No torch model has been fitted. For monthly rainfall datasets with only dozens or a few hundred observations, ",
        "a recurrent network should not be preferred merely because it is more flexible; it should demonstrate reproducible validation gains over seasonal-naive, ETS and ARIMA baselines."
      )
    } else {
      deep_row <- tab[tab$Model == rv$deep$name, , drop = FALSE]
      deep_skill <- if (nrow(deep_row) && nrow(srow) && srow$RMSE[1] > 0) {
        100 * (1 - deep_row$RMSE[1] / srow$RMSE[1])
      } else NA_real_

      paste0(
        rv$deep$name, " uses a ", rv$deep$lookback, "-month lookback, ",
        rv$deep$hidden, " hidden units and ", rv$deep$layers,
        " recurrent layer(s)",
        if (isTRUE(rv$deep$attention)) " with temporal attention" else "",
        if (isTRUE(rv$deep$bidirectional)) " and bidirectional encoding" else "",
        ", with early stopping at epoch ", rv$deep$best_epoch, ". ",
        if (identical(rv$deep$objective, "hurdle")) {
          paste0(
            "It separately models wet-month occurrence at threshold ",
            rv$deep$wet_threshold,
            " and conditional positive amount. "
          )
        } else {
          "It models continuous rainfall amount directly. "
        },
        if (is.finite(deep_skill)) {
          paste0(
            "Its holdout RMSE skill versus seasonal naïve is ",
            fmt(deep_skill, 1), "%. "
          )
        } else "",
        "Its intervals are validation-calibrated conformal-style intervals rather than a residual-SD × sqrt(h) heuristic. ",
        if (
          !is.null(rv$deep_cv) &&
          identical(
            rv$deep_cv$config_signature %||% "",
            rv$deep$config_signature %||% ""
          )
        ) {
          paste0(
            "The dedicated training-only deep rolling CV reports RMSE ",
            fmt(rv$deep_cv$summary$RMSE[1], 3),
            " across ", rv$deep_cv$summary$Folds[1],
            " origins. This audits the configured architecture but does not constitute nested hyperparameter selection."
          )
        } else if (nrow(deep_row) && deep_row$Rank[1] == 1) {
          "It currently leads the holdout ranking, but the dedicated deep rolling-CV audit has not yet been run."
        } else {
          "It should be retained only if its accuracy/calibration trade-off justifies the added computational complexity."
        }
      )
    }

    # -----------------------------------------------------------------------
    # Future forecast summary for the selected model
    # -----------------------------------------------------------------------
    future_txt <- "Future forecast summary is unavailable."

    if (!is.null(best_model) && length(best_model$pred_future)) {
      h <- length(best_model$pred_future)
      fd <- future_months(max(rv$df$date), h)
      fp <- as.numeric(best_model$pred_future)

      ok <- is.finite(fp)
      if (any(ok)) {
        peak_i <- which.max(replace(fp, !ok, -Inf))
        low_i <- which.min(replace(fp, !ok, Inf))

        avg_width <- NA_real_
        if (!is.null(best_model$ci_future)) {
          lo <- best_model$ci_future$lower
          hi <- best_model$ci_future$upper
          k <- min(length(lo), length(hi), length(fp))
          if (k > 0) {
            wd <- hi[seq_len(k)] - lo[seq_len(k)]
            avg_width <- finite_mean(wd)
          }
        }

        future_txt <- paste0(
          "Across the next ", h, " month(s), ", best_name,
          " forecasts an average rainfall of ", fmt(mean(fp[ok]), 2),
          ", ranging from ", fmt(min(fp[ok]), 2), " to ", fmt(max(fp[ok]), 2),
          ". The highest point forecast occurs in ", format(fd[peak_i], "%Y-%m"),
          " (", fmt(fp[peak_i], 2), ") and the lowest in ",
          format(fd[low_i], "%Y-%m"), " (", fmt(fp[low_i], 2), "). ",
          if (is.finite(avg_width)) {
            paste0(
              "The mean future 95% prediction-interval width is ",
              fmt(avg_width, 2), ". "
            )
          } else "",
          "These are conditional forecasts: uncertainty in future external regressors, structural breaks and rare extremes may not be fully represented."
        )
      }
    }

    # -----------------------------------------------------------------------
    # Decision status
    # -----------------------------------------------------------------------
    baseline_ok <- is.finite(skill) && skill > 0
    mase_ok <- is.finite(best$MASE[1]) && best$MASE[1] < 1
    calibration_ok <- !is.finite(coverage_gap) || coverage_gap <= 10
    residual_ok <- all(c(
      !is.finite(lb_p) || lb_p >= diag_alpha,
      !is.finite(arch_p) || arch_p >= diag_alpha,
      !is.finite(bias_resid_p) || bias_resid_p >= diag_alpha
    ))

    # If a non-classical model wins, it has not received the same rolling-CV
    # treatment. That reduces confidence rather than automatically rejecting it.
    multi_origin_ok <- if (!is.null(rv$cv) && best_name %in% rv$cv$summary$model) {
      isTRUE(cv_agreement)
    } else {
      FALSE
    }

    evidence_score <- sum(
      c(baseline_ok, mase_ok, calibration_ok, residual_ok, !close_race),
      na.rm = TRUE
    )

    deployment_status <- if (!baseline_ok || !mase_ok) {
      "NOT READY — baseline superiority is not established"
    } else if (!calibration_ok || !residual_ok) {
      "PROMISING BUT REQUIRES MODEL REVISION/CALIBRATION"
    } else if (multi_origin_ok && !close_race && evidence_score >= 4) {
      "CANDIDATE FOR CONTROLLED OPERATIONAL PILOT"
    } else {
      "PROMISING — ADDITIONAL VALIDATION RECOMMENDED"
    }

    deployment_class <- if (grepl("^CANDIDATE", deployment_status)) {
      "good"
    } else if (grepl("^NOT READY", deployment_status)) {
      "bad"
    } else {
      "warn"
    }

    recommendation_txt <- paste0(
      "Decision status: ", deployment_status, ". ",
      if (!baseline_ok) {
        "The selected model has not demonstrated positive RMSE skill over the seasonal-naive benchmark. "
      } else {
        paste0(
          "It improves RMSE over seasonal naïve by ", fmt(skill, 1), "%. "
        )
      },
      if (!mase_ok) {
        paste0("MASE = ", fmt(best$MASE[1], 3), " is not below 1. ")
      } else {
        paste0("MASE = ", fmt(best$MASE[1], 3), " is below 1. ")
      },
      if (!calibration_ok) {
        "Prediction-interval calibration is outside the ±10 percentage-point tolerance used here. "
      },
      if (!residual_ok) {
        "At least one primary residual adequacy check (mean bias, autocorrelation, or ARCH-LM) is flagged. "
      },
      if (close_race) {
        paste0(
          "The runner-up is only ", fmt(runner_gap_pct, 2),
          "% worse on holdout RMSE, so the apparent ranking is practically close. "
        )
      },
      if (is.null(rv$cv)) {
        "Training-only rolling-origin CV should be run before deployment. "
      } else if (!(best_name %in% rv$cv$summary$model)) {
        "The winning model has not undergone the same rolling-origin benchmark validation as the classical models. "
      },
      "For operational use, monitor error, bias, interval coverage and residual structure as each new month arrives, and trigger retraining/reselection when degradation is persistent."
    )

    list(
      tab = tab,
      stat = stat,
      best = best,
      second = second,
      best_name = best_name,
      best_model = best_model,
      skill = skill,
      runner_gap_pct = runner_gap_pct,
      close_race = close_race,
      bias_pct = bias_pct,
      coverage_gap = coverage_gap,
      lb_p = lb_p,
      lb2_p = lb2_p,
      fail_n = fail_n,
      warn_n = warn_n,
      season_effect = season_effect,
      season_txt = season_txt,
      trend_txt = trend_txt,
      stationarity_txt = stationarity_txt,
      tail_txt = tail_txt,
      residual_state = residual_state,
      variance_state = variance_state,
      residual_structure_state = residual_structure_state,
      arch_p = arch_p,
      bias_resid_p = bias_resid_p,
      resid_trend_p = resid_trend_p,
      resid_month_p = resid_month_p,
      resid_adf_p = if (nrow(best_diag)) best_diag$Residual_ADF_p[1] else NA_real_,
      resid_kpss_p = if (nrow(best_diag)) best_diag$Residual_KPSS_p[1] else NA_real_,
      cv_txt = cv_txt,
      cv_best = cv_best,
      cv_best_rmse = cv_best_rmse,
      interval_txt = interval_txt,
      r2_txt = r2_txt,
      reg_txt = reg_txt,
      ensemble_txt = ensemble_txt,
      deep_txt = deep_txt,
      future_txt = future_txt,
      deployment_status = deployment_status,
      deployment_class = deployment_class,
      recommendation_txt = recommendation_txt,
      mean_annual_total = mean_annual_total,
      annual_slope_pct = annual_slope_pct,
      stat_alpha = stat_alpha,
      diag_alpha = diag_alpha
    )
  })

  conclusion_extended_context <- reactive({
    c <- conclusion_context()
    tab <- c$tab

    operational_model <- selected_forecast_model()
    operational_name <- operational_model$name

    operational_row <- tab[
      tab$Model == operational_name,
      ,
      drop = FALSE
    ]

    if (!nrow(operational_row)) {
      operational_row <- c$best
      operational_model <- c$best_model
      operational_name <- c$best_name
    }

    snaive_row <- tab[
      tab$Model == "SNaive",
      ,
      drop = FALSE
    ]

    operational_skill <- if (
      nrow(snaive_row) &&
      is.finite(snaive_row$RMSE[1]) &&
      snaive_row$RMSE[1] > 1e-12 &&
      is.finite(operational_row$RMSE[1])
    ) {
      100 * (
        1 -
          operational_row$RMSE[1] /
          snaive_row$RMSE[1]
      )
    } else {
      NA_real_
    }

    diag_alpha <- as.numeric(
      input$diag_alpha %||%
        0.05
    )

    operational_residual <- residual_diagnostic_bundle(
      operational_model,
      train_df = rv$train,
      alpha = diag_alpha,
      max_lag = as.integer(
        input$diag_max_lag %||%
          24L
      ),
      arch_lag = as.integer(
        input$diag_arch_lag %||%
          6L
      )
    )

    operational_holdout <- holdout_diagnostic_bundle(
      operational_model,
      test_df = rv$test,
      target = rv$target,
      alpha = diag_alpha
    )

    ods <- operational_residual$summary

    op_lb_p <- if (nrow(ods)) {
      ods$LjungBox_p[1]
    } else {
      NA_real_
    }

    op_arch_p <- if (nrow(ods)) {
      ods$ARCH_LM_p[1]
    } else {
      NA_real_
    }

    op_bias_p <- if (nrow(ods)) {
      ods$HAC_Mean_p[1]
    } else {
      NA_real_
    }

    op_jb_p <- if (nrow(ods)) {
      ods$JB_p[1]
    } else {
      NA_real_
    }

    op_shapiro_p <- if (nrow(ods)) {
      ods$Shapiro_p[1]
    } else {
      NA_real_
    }

    op_runs_p <- if (nrow(ods)) {
      ods$Runs_p[1]
    } else {
      NA_real_
    }

    op_resid_trend_p <- if (nrow(ods)) {
      ods$Residual_Trend_p[1]
    } else {
      NA_real_
    }

    op_resid_month_p <- if (nrow(ods)) {
      ods$Residual_Month_p[1]
    } else {
      NA_real_
    }

    op_resid_adf_p <- if (nrow(ods)) {
      ods$Residual_ADF_p[1]
    } else {
      NA_real_
    }

    op_resid_kpss_p <- if (nrow(ods)) {
      ods$Residual_KPSS_p[1]
    } else {
      NA_real_
    }

    op_scale_p <- if (
      nrow(ods) &&
      "Scale_Fitted_p" %in% names(ods)
    ) {
      ods$Scale_Fitted_p[1]
    } else {
      NA_real_
    }

    ohs <- operational_holdout$summary

    op_coverage <- if (
      nrow(operational_row) &&
      is.finite(
        operational_row$Coverage[1]
      )
    ) {
      operational_row$Coverage[1]
    } else {
      NA_real_
    }

    op_coverage_gap <- if (
      is.finite(op_coverage)
    ) {
      abs(
        op_coverage -
          95
      )
    } else {
      NA_real_
    }

    coverage_ci_lo <- if (
      nrow(ohs) &&
      "Coverage_CI_Lo" %in%
        names(ohs)
    ) {
      ohs$Coverage_CI_Lo[1]
    } else {
      NA_real_
    }

    coverage_ci_hi <- if (
      nrow(ohs) &&
      "Coverage_CI_Hi" %in%
        names(ohs)
    ) {
      ohs$Coverage_CI_Hi[1]
    } else {
      NA_real_
    }

    coverage_binom_p <- if (
      nrow(ohs) &&
      "Coverage_Binom_p" %in%
        names(ohs)
    ) {
      ohs$Coverage_Binom_p[1]
    } else {
      NA_real_
    }

    # ------------------------------------------------------------------------
    # Data provenance and statistical structure
    # ------------------------------------------------------------------------
    source_txt <- if (
      identical(
        input$data_source,
        "sample"
      )
    ) {
      "Generated demonstration/sample data"
    } else {
      paste0(
        source_file_type(
          input$data_file
        ),
        " file: ",
        input$data_file$name %||%
          "uploaded file",
        if (
          source_file_extension(
            input$data_file
          ) %in%
            c("xlsx", "xls")
        ) {
          paste0(
            "; worksheet = ",
            input$excel_sheet %||%
              "first worksheet"
          )
        } else {
          ""
        }
      )
    }

    complete_years <- nrow(
      complete_year_matrix(
        rv$df,
        rv$target
      )
    )

    monthly_detail <- if (
      !is.null(rv$stats_detail)
    ) {
      rv$stats_detail$monthly
    } else {
      data.frame()
    }

    wettest_month <- driest_month <- NA_character_
    wettest_mean <- driest_mean <- NA_real_

    if (
      nrow(monthly_detail) &&
      "Mean" %in%
        names(monthly_detail)
    ) {
      jj_hi <- which.max(
        replace(
          monthly_detail$Mean,
          !is.finite(
            monthly_detail$Mean
          ),
          -Inf
        )
      )

      jj_lo <- which.min(
        replace(
          monthly_detail$Mean,
          !is.finite(
            monthly_detail$Mean
          ),
          Inf
        )
      )

      wettest_month <- as.character(
        monthly_detail$Month[jj_hi]
      )
      wettest_mean <- monthly_detail$Mean[jj_hi]

      driest_month <- as.character(
        monthly_detail$Month[jj_lo]
      )
      driest_mean <- monthly_detail$Mean[jj_lo]
    }

    pairwise_sig_n <- NA_integer_

    if (
      !is.null(rv$stats_detail) &&
      !is.null(
        rv$stats_detail$pairwise_months
      ) &&
      nrow(
        rv$stats_detail$pairwise_months
      )
    ) {
      pairwise_sig_n <- sum(
        rv$stats_detail$
          pairwise_months$
          Significant == "Yes",
        na.rm = TRUE
      )
    }

    dominant_period <- if (
      !is.null(rv$stats_detail) &&
      !is.null(
        rv$stats_detail$dependence
      )
    ) {
      rv$stats_detail$
        dependence$
        dominant_period_months
    } else {
      NA_real_
    }

    selected_extreme <- if (
      !is.null(rv$stats_detail) &&
      !is.null(
        rv$stats_detail$extremes
      ) &&
      nrow(
        rv$stats_detail$extremes
      )
    ) {
      q <- rv$stats_detail$
        extreme_prob

      z <- rv$stats_detail$
        extremes

      j <- which.min(
        abs(
          z$Quantile -
            q
        )
      )

      z[j, , drop = FALSE]
    } else {
      data.frame()
    }

    # ------------------------------------------------------------------------
    # Forecast-model selection distinction
    # ------------------------------------------------------------------------
    selected_differs <- !identical(
      operational_name,
      c$best_name
    )

    model_selection_txt <- if (
      selected_differs
    ) {
      paste0(
        "The final-holdout RMSE winner is ",
        c$best_name,
        ", whereas the Forecast workspace is currently using ",
        operational_name,
        ". This distinction is intentional: the holdout is an audit set, ",
        "while the operational forecast choice may follow rolling-CV/validation evidence or a manual expert selection."
      )
    } else {
      paste0(
        "The Forecast workspace currently uses ",
        operational_name,
        ", which is also the lowest-RMSE model on the final holdout. ",
        "That agreement is supportive but should not be interpreted as independent confirmation when the model choice was influenced by the same holdout."
      )
    }

    # ------------------------------------------------------------------------
    # Rolling-CV evidence for the operational model
    # ------------------------------------------------------------------------
    main_cv_available <- !is.null(rv$cv) &&
      !is.null(rv$cv$summary) &&
      nrow(rv$cv$summary)

    matching_deep_cv <- identical(
      operational_model$family %||% "",
      "Deep learning"
    ) &&
      !is.null(rv$deep_cv) &&
      !is.null(rv$deep) &&
      identical(
        rv$deep_cv$config_signature %||% "",
        rv$deep$config_signature %||% ""
      )

    cv_available <- main_cv_available || matching_deep_cv

    cv_operational_included <- FALSE
    cv_operational_rank <- NA_integer_
    cv_operational_rmse <- NA_real_
    cv_operational_best <- NA_character_
    cv_operational_best_rmse <- NA_real_

    if (main_cv_available) {
      cv_operational_best <- as.character(
        rv$cv$summary$model[
          which.min(
            rv$cv$summary$RMSE
          )
        ]
      )

      cv_operational_best_rmse <- min(
        rv$cv$summary$RMSE,
        na.rm = TRUE
      )

      cv_operational_included <-
        operational_name %in%
        rv$cv$summary$model

      if (cv_operational_included) {
        j <- match(
          operational_name,
          rv$cv$summary$model
        )

        cv_operational_rmse <-
          rv$cv$summary$RMSE[j]

        cv_operational_rank <-
          rank(
            rv$cv$summary$RMSE,
            ties.method = "min"
          )[j]
      }
    }

    if (matching_deep_cv) {
      deep_rmse <- rv$deep_cv$summary$RMSE[1]
      snaive_rmse <- rv$deep_cv$summary$SNaive_RMSE[1]
      cv_operational_included <- TRUE
      cv_operational_rmse <- deep_rmse
      cv_operational_rank <- rank(
        c(deep_rmse, snaive_rmse),
        ties.method = "min"
      )[1]
      if (deep_rmse <= snaive_rmse) {
        cv_operational_best <- operational_name
        cv_operational_best_rmse <- deep_rmse
      } else {
        cv_operational_best <- "SNaive"
        cv_operational_best_rmse <- snaive_rmse
      }
    }

    cv_h <- forecast_cv_horizon_data()

    cv_h_max <- if (
      nrow(cv_h) &&
      operational_name %in%
        cv_h$model
    ) {
      max(
        cv_h$horizon[
          cv_h$model ==
            operational_name
        ],
        na.rm = TRUE
      )
    } else {
      NA_real_
    }

    # ------------------------------------------------------------------------
    # Future forecast and model-disagreement evidence
    # ------------------------------------------------------------------------
    future <- selected_future_forecast_data()
    risk <- forecast_risk_data()
    agreement <- forecast_consensus_data()$
      summary
    periods <- forecast_period_summary_data()

    future_total <- if (
      nrow(future)
    ) {
      sum(
        future$Forecast,
        na.rm = TRUE
      )
    } else {
      NA_real_
    }

    future_mean <- if (
      nrow(future)
    ) {
      mean(
        future$Forecast,
        na.rm = TRUE
      )
    } else {
      NA_real_
    }

    future_peak <- future_trough <-
      NA_real_
    future_peak_date <- future_trough_date <-
      as.Date(NA)

    if (nrow(future)) {
      peak_i <- which.max(
        replace(
          future$Forecast,
          !is.finite(
            future$Forecast
          ),
          -Inf
        )
      )

      trough_i <- which.min(
        replace(
          future$Forecast,
          !is.finite(
            future$Forecast
          ),
          Inf
        )
      )

      future_peak <-
        future$Forecast[peak_i]

      future_peak_date <-
        future$Date[peak_i]

      future_trough <-
        future$Forecast[trough_i]

      future_trough_date <-
        future$Date[trough_i]
    }

    mean_anomaly <- if (
      nrow(future)
    ) {
      finite_mean(
        future$Climatology_Anomaly
      )
    } else {
      NA_real_
    }

    mean_anomaly_pct <- if (
      nrow(future)
    ) {
      finite_mean(
        future$
          Climatology_Anomaly_pct
      )
    } else {
      NA_real_
    }

    average_pi_width <- if (
      nrow(future)
    ) {
      finite_mean(
        future$PI_Width
      )
    } else {
      NA_real_
    }

    threshold_point_n <- if (
      nrow(risk)
    ) {
      sum(
        risk$Point_Above_Threshold,
        na.rm = TRUE
      )
    } else {
      0L
    }

    threshold_pi_n <- if (
      nrow(risk)
    ) {
      sum(
        risk$PI_Reaches_Threshold,
        na.rm = TRUE
      )
    } else {
      0L
    }

    threshold_full_n <- if (
      nrow(risk)
    ) {
      sum(
        risk$PI_Entirely_Above_Threshold,
        na.rm = TRUE
      )
    } else {
      0L
    }

    disagreement_high_n <- if (
      nrow(agreement)
    ) {
      sum(
        agreement$Disagreement ==
          "High",
        na.rm = TRUE
      )
    } else {
      0L
    }

    disagreement_moderate_n <- if (
      nrow(agreement)
    ) {
      sum(
        agreement$Disagreement ==
          "Moderate",
        na.rm = TRUE
      )
    } else {
      0L
    }

    max_disagreement_pct <- if (
      nrow(agreement)
    ) {
      suppressWarnings(
        max(
          agreement$
            Range_vs_Median_pct,
          na.rm = TRUE
        )
      )
    } else {
      NA_real_
    }

    if (
      !is.finite(
        max_disagreement_pct
      )
    ) {
      max_disagreement_pct <-
        NA_real_
    }

    exposure <-
      selected_forecast_xreg_exposure()

    xreg_path_available <- !(
      "Note" %in%
        names(
          selected_forecast_xreg_data()
        )
    )

    # ------------------------------------------------------------------------
    # Evidence maturity: transparent heuristic, not statistical confidence
    # ------------------------------------------------------------------------
    config_current <- isTRUE(
      applied_configuration_current()
    )

    data_pass <- c$fail_n == 0L

    baseline_pass <- is.finite(
      operational_skill
    ) &&
      operational_skill > 0

    mase_pass <- is.finite(
      operational_row$MASE[1]
    ) &&
      operational_row$MASE[1] < 1

    primary_residual_p <- c(
      op_bias_p,
      op_lb_p,
      op_arch_p
    )

    residual_primary_assessed <- any(
      is.finite(
        primary_residual_p
      )
    )

    residual_primary_fail <-
      residual_primary_assessed &&
      any(
        primary_residual_p[
          is.finite(
            primary_residual_p
          )
        ] < diag_alpha
      )

    residual_primary_pass <-
      residual_primary_assessed &&
      !residual_primary_fail

    calibration_assessed <-
      is.finite(
        op_coverage_gap
      )

    calibration_fail <-
      calibration_assessed &&
      op_coverage_gap > 10

    calibration_pass <-
      calibration_assessed &&
      !calibration_fail

    cv_pass <- cv_available &&
      cv_operational_included &&
      is.finite(
        cv_operational_rank
      ) &&
      cv_operational_rank <= 2L

    agreement_pass <-
      disagreement_high_n == 0L

    ranking_pass <- !c$close_race

    foundational_pass <- c(
      data_pass,
      config_current,
      baseline_pass,
      mase_pass
    )

    critical_fail_n <- sum(
      !foundational_pass
    ) +
      as.integer(
        residual_primary_fail
      ) +
      as.integer(
        calibration_fail
      )

    support_score <- sum(
      c(
        foundational_pass,
        residual_primary_pass,
        calibration_pass,
        cv_pass,
        agreement_pass,
        ranking_pass
      )
    )

    evidence_maturity <- if (
      critical_fail_n == 0L &&
      support_score >= 9L &&
      cv_pass
    ) {
      "HIGH — convergent evidence for a controlled pilot"
    } else if (
      critical_fail_n == 0L
    ) {
      "MODERATE — promising evidence with unresolved validation uncertainty"
    } else if (
      !data_pass ||
      !config_current ||
      !baseline_pass ||
      !mase_pass
    ) {
      "LOW — foundational evidence is insufficient"
    } else {
      "LOW-TO-MODERATE — model revision/calibration is required"
    }

    evidence_class <- if (
      grepl(
        "^HIGH",
        evidence_maturity
      )
    ) {
      "good"
    } else if (
      grepl(
        "^LOW",
        evidence_maturity
      )
    ) {
      "bad"
    } else {
      "warn"
    }

    operational_status <- if (
      !config_current
    ) {
      "NOT CURRENT — Data configuration changed after fitting"
    } else if (
      !data_pass
    ) {
      "NOT READY — unresolved data-quality failure"
    } else if (
      !baseline_pass ||
      !mase_pass
    ) {
      "NOT READY — baseline superiority is not established"
    } else if (
      residual_primary_fail ||
      calibration_fail
    ) {
      "REQUIRES MODEL REVISION / INTERVAL RECALIBRATION"
    } else if (
      cv_pass &&
      residual_primary_pass &&
      calibration_pass &&
      agreement_pass &&
      ranking_pass
    ) {
      "CANDIDATE FOR CONTROLLED OPERATIONAL PILOT"
    } else {
      "PROMISING — ADDITIONAL VALIDATION RECOMMENDED"
    }

    operational_class <- if (
      grepl(
        "^CANDIDATE",
        operational_status
      )
    ) {
      "good"
    } else if (
      grepl(
        "^NOT READY|^NOT CURRENT",
        operational_status
      )
    ) {
      "bad"
    } else {
      "warn"
    }

    list(
      base = c,
      operational_model =
        operational_model,
      operational_name =
        operational_name,
      operational_row =
        operational_row,
      operational_skill =
        operational_skill,
      selected_differs =
        selected_differs,
      model_selection_txt =
        model_selection_txt,
      source_txt =
        source_txt,
      complete_years =
        complete_years,
      wettest_month =
        wettest_month,
      wettest_mean =
        wettest_mean,
      driest_month =
        driest_month,
      driest_mean =
        driest_mean,
      pairwise_sig_n =
        pairwise_sig_n,
      dominant_period =
        dominant_period,
      selected_extreme =
        selected_extreme,
      operational_residual =
        operational_residual,
      operational_holdout =
        operational_holdout,
      op_lb_p =
        op_lb_p,
      op_arch_p =
        op_arch_p,
      op_bias_p =
        op_bias_p,
      op_jb_p =
        op_jb_p,
      op_shapiro_p =
        op_shapiro_p,
      op_runs_p =
        op_runs_p,
      op_resid_trend_p =
        op_resid_trend_p,
      op_resid_month_p =
        op_resid_month_p,
      op_resid_adf_p =
        op_resid_adf_p,
      op_resid_kpss_p =
        op_resid_kpss_p,
      op_scale_p =
        op_scale_p,
      op_coverage =
        op_coverage,
      op_coverage_gap =
        op_coverage_gap,
      coverage_ci_lo =
        coverage_ci_lo,
      coverage_ci_hi =
        coverage_ci_hi,
      coverage_binom_p =
        coverage_binom_p,
      cv_available =
        cv_available,
      cv_operational_included =
        cv_operational_included,
      cv_operational_rank =
        cv_operational_rank,
      cv_operational_rmse =
        cv_operational_rmse,
      cv_operational_best =
        cv_operational_best,
      cv_operational_best_rmse =
        cv_operational_best_rmse,
      cv_h_max =
        cv_h_max,
      future =
        future,
      risk =
        risk,
      agreement =
        agreement,
      periods =
        periods,
      future_total =
        future_total,
      future_mean =
        future_mean,
      future_peak =
        future_peak,
      future_peak_date =
        future_peak_date,
      future_trough =
        future_trough,
      future_trough_date =
        future_trough_date,
      mean_anomaly =
        mean_anomaly,
      mean_anomaly_pct =
        mean_anomaly_pct,
      average_pi_width =
        average_pi_width,
      threshold_point_n =
        threshold_point_n,
      threshold_pi_n =
        threshold_pi_n,
      threshold_full_n =
        threshold_full_n,
      disagreement_high_n =
        disagreement_high_n,
      disagreement_moderate_n =
        disagreement_moderate_n,
      max_disagreement_pct =
        max_disagreement_pct,
      exposure =
        exposure,
      xreg_path_available =
        xreg_path_available,
      config_current =
        config_current,
      data_pass =
        data_pass,
      baseline_pass =
        baseline_pass,
      mase_pass =
        mase_pass,
      residual_primary_assessed =
        residual_primary_assessed,
      residual_primary_fail =
        residual_primary_fail,
      residual_primary_pass =
        residual_primary_pass,
      calibration_assessed =
        calibration_assessed,
      calibration_fail =
        calibration_fail,
      calibration_pass =
        calibration_pass,
      cv_pass =
        cv_pass,
      agreement_pass =
        agreement_pass,
      ranking_pass =
        ranking_pass,
      evidence_maturity =
        evidence_maturity,
      evidence_class =
        evidence_class,
      operational_status =
        operational_status,
      operational_class =
        operational_class
    )
  })

  conclusion_readiness_data <- reactive({
    z <- conclusion_extended_context()
    c <- z$base
    b <- z$operational_row
    alpha <- c$diag_alpha

    status_row <- function(
        domain,
        criterion,
        status,
        evidence,
        implication,
        priority
    ) {
      data.frame(
        Domain = domain,
        Criterion = criterion,
        Status = status,
        Evidence = evidence,
        Implication = implication,
        Priority = priority,
        stringsAsFactors = FALSE
      )
    }

    bind_rows(
      status_row(
        "Data",
        "No unresolved data-quality FAIL",
        if (c$fail_n == 0L) {
          if (c$warn_n == 0L) "PASS" else "CAUTION"
        } else {
          "FAIL"
        },
        paste0(
          c$fail_n,
          " FAIL; ",
          c$warn_n,
          " WARN"
        ),
        if (c$fail_n == 0L) {
          "No blocking integrity failure is present; warnings still require contextual review."
        } else {
          "Forecast evidence should not be trusted until blocking data failures are corrected."
        },
        if (c$fail_n > 0L) "Critical" else "Routine"
      ),

      status_row(
        "Configuration",
        "Forecasts correspond to current Data configuration",
        if (z$config_current) "PASS" else "FAIL",
        if (z$config_current) {
          "Applied signature matches current controls"
        } else {
          "Data controls changed after fitting"
        },
        if (z$config_current) {
          "Displayed forecasts and diagnostics correspond to the applied modelling configuration."
        } else {
          "Reapply Data configuration and refit models before operational interpretation."
        },
        if (z$config_current) "Routine" else "Critical"
      ),

      status_row(
        "History",
        "Complete annual blocks available",
        if (z$complete_years >= 4L) "PASS" else "CAUTION",
        paste0(
          z$complete_years,
          " complete calendar year(s)"
        ),
        if (z$complete_years >= 4L) {
          "Blocked seasonal inference is feasible."
        } else {
          "Year-blocked seasonality and annual-trend inference are weak or unavailable."
        },
        if (z$complete_years >= 4L) "Routine" else "High"
      ),

      status_row(
        "Baseline skill",
        "Positive RMSE skill versus seasonal naive",
        if (z$baseline_pass) "PASS" else "FAIL",
        paste0(
          "Skill = ",
          fmt(
            z$operational_skill,
            2
          ),
          "%"
        ),
        if (z$baseline_pass) {
          "The operational model adds point-forecast value beyond an annual-repeat baseline on the holdout."
        } else {
          "The operational model has not established incremental value over the minimum seasonal benchmark."
        },
        if (z$baseline_pass) "Routine" else "Critical"
      ),

      status_row(
        "Scale-free accuracy",
        "MASE below 1",
        if (z$mase_pass) "PASS" else "FAIL",
        paste0(
          "MASE = ",
          fmt(
            b$MASE[1],
            3
          )
        ),
        if (z$mase_pass) {
          "Average absolute error is below the seasonal scaling benchmark."
        } else {
          "Scale-free absolute error does not beat the seasonal benchmark."
        },
        if (z$mase_pass) "Routine" else "Critical"
      ),

      status_row(
        "Ranking",
        "Practical separation from runner-up",
        if (z$ranking_pass) "PASS" else "CAUTION",
        paste0(
          "Holdout winner gap = ",
          fmt(
            c$runner_gap_pct,
            2
          ),
          "%"
        ),
        if (z$ranking_pass) {
          "The holdout ranking has at least modest numerical separation."
        } else {
          "The leading models are practically close; winner identity is unstable to small error changes."
        },
        if (z$ranking_pass) "Routine" else "Medium"
      ),

      status_row(
        "Multi-origin validation",
        "Operational model represented in rolling CV",
        if (!z$cv_available) {
          "NOT ASSESSED"
        } else if (!z$cv_operational_included) {
          "CAUTION"
        } else if (z$cv_pass) {
          "PASS"
        } else {
          "CAUTION"
        },
        if (!z$cv_available) {
          "Rolling CV not run"
        } else if (!z$cv_operational_included) {
          paste0(
            z$operational_name,
            " is outside the classical rolling-CV routine"
          )
        } else {
          paste0(
            "CV rank = ",
            z$cv_operational_rank,
            "; RMSE = ",
            fmt(
              z$cv_operational_rmse,
              3
            )
          )
        },
        if (z$cv_pass) {
          "Performance is supported across multiple historical forecast origins."
        } else {
          "Operational robustness across forecast origins remains incompletely established."
        },
        if (z$cv_pass) "Routine" else "High"
      ),

      status_row(
        "Residual bias",
        "HAC mean residual test",
        if (!is.finite(z$op_bias_p)) {
          "NOT ASSESSED"
        } else if (z$op_bias_p >= alpha) {
          "PASS"
        } else {
          "FAIL"
        },
        paste0(
          "p = ",
          signif(
            z$op_bias_p,
            4
          )
        ),
        if (!is.finite(z$op_bias_p)) {
          "Insufficient evidence to assess systematic residual mean bias."
        } else if (z$op_bias_p >= alpha) {
          "No systematic mean residual bias is detected at the selected alpha."
        } else {
          "Persistent mean forecast bias is detected."
        },
        if (
          is.finite(z$op_bias_p) &&
          z$op_bias_p < alpha
        ) {
          "High"
        } else {
          "Routine"
        }
      ),

      status_row(
        "Residual whiteness",
        "Ljung-Box residual autocorrelation",
        if (!is.finite(z$op_lb_p)) {
          "NOT ASSESSED"
        } else if (z$op_lb_p >= alpha) {
          "PASS"
        } else {
          "FAIL"
        },
        paste0(
          "p = ",
          signif(
            z$op_lb_p,
            4
          )
        ),
        if (!is.finite(z$op_lb_p)) {
          "Residual whiteness could not be assessed reliably."
        } else if (z$op_lb_p >= alpha) {
          "No residual autocorrelation is detected through the tested lag window."
        } else {
          "Forecastable temporal structure remains in the residual process."
        },
        if (
          is.finite(z$op_lb_p) &&
          z$op_lb_p < alpha
        ) {
          "High"
        } else {
          "Routine"
        }
      ),

      status_row(
        "Conditional variance",
        "ARCH-LM",
        if (!is.finite(z$op_arch_p)) {
          "NOT ASSESSED"
        } else if (z$op_arch_p >= alpha) {
          "PASS"
        } else {
          "FAIL"
        },
        paste0(
          "p = ",
          signif(
            z$op_arch_p,
            4
          )
        ),
        if (!is.finite(z$op_arch_p)) {
          "Conditional heteroskedasticity could not be assessed reliably."
        } else if (z$op_arch_p >= alpha) {
          "No ARCH-type variance clustering is detected at the selected lag order."
        } else {
          "Forecast-error variance is dynamically structured; fixed-width assumptions need review."
        },
        if (
          is.finite(z$op_arch_p) &&
          z$op_arch_p < alpha
        ) {
          "High"
        } else {
          "Routine"
        }
      ),

      status_row(
        "Interval calibration",
        "Observed 95% coverage near nominal",
        if (!is.finite(z$op_coverage_gap)) {
          "NOT ASSESSED"
        } else if (z$op_coverage_gap <= 10) {
          "PASS"
        } else {
          "FAIL"
        },
        paste0(
          "Coverage = ",
          fmt(
            z$op_coverage,
            1
          ),
          "%; gap = ",
          fmt(
            z$op_coverage_gap,
            1
          ),
          " pp"
        ),
        if (!is.finite(z$op_coverage_gap)) {
          "Calibration is unavailable."
        } else if (z$op_coverage_gap <= 10) {
          "Observed coverage is within the application's ±10 percentage-point operational tolerance."
        } else {
          "Prediction intervals are materially miscalibrated on the holdout."
        },
        if (
          is.finite(z$op_coverage_gap) &&
          z$op_coverage_gap > 10
        ) {
          "High"
        } else {
          "Routine"
        }
      ),

      status_row(
        "Model uncertainty",
        "No high cross-model disagreement",
        if (z$agreement_pass) "PASS" else "CAUTION",
        paste0(
          z$disagreement_high_n,
          " high-disagreement horizon(s); max range/median = ",
          fmt(
            z$max_disagreement_pct,
            1
          ),
          "%"
        ),
        if (z$agreement_pass) {
          "Standalone models do not show high heuristic disagreement across the displayed horizon."
        } else {
          "Future trajectory is materially sensitive to model specification at one or more horizons."
        },
        if (z$agreement_pass) "Routine" else "Medium"
      ),

      status_row(
        "External regressors",
        "Future-regressor path operationally available",
        if (!isTRUE(z$exposure$uses)) {
          "NOT APPLICABLE"
        } else if (z$xreg_path_available) {
          "CONDITIONAL"
        } else {
          "FAIL"
        },
        if (!isTRUE(z$exposure$uses)) {
          "Operational model is not directly exogenous"
        } else {
          forecast_model_stored_xreg_source(
            z$operational_model,
            all_models()
          )
        },
        if (!isTRUE(z$exposure$uses)) {
          "No future exogenous path is required by the selected forecast."
        } else if (z$xreg_path_available) {
          "Forecast is conditional on the supplied/extrapolated covariate path; covariate uncertainty is not propagated."
        } else {
          "The fitted exogenous model cannot be audited against a stored future-regressor path."
        },
        if (!isTRUE(z$exposure$uses)) "Routine" else "Medium"
      )
    )
  })

  conclusion_actions_data <- reactive({
    z <- conclusion_extended_context()
    c <- z$base
    b <- z$operational_row
    alpha <- c$diag_alpha

    rows <- list()

    add_action <- function(
        priority,
        trigger,
        action,
        rationale
    ) {
      rows[[length(rows) + 1L]] <<-
        data.frame(
          Priority = priority,
          Trigger_or_evidence = trigger,
          Recommended_action = action,
          Rationale = rationale,
          stringsAsFactors = FALSE
        )
    }

    if (c$fail_n > 0L) {
      add_action(
        "1 — Critical",
        paste0(
          c$fail_n,
          " data-quality FAIL flag(s)"
        ),
        "Correct the source data and rerun the full workflow before interpreting model results.",
        "Model adequacy cannot compensate for invalid dates, missing target values, non-finite observations or other blocking integrity failures."
      )
    }

    if (!z$config_current) {
      add_action(
        "1 — Critical",
        "Data controls changed after the fitted forecasts were created",
        "Apply the current Data configuration and refit all optional models.",
        "Forecasts, equations, diagnostics and regressor paths must correspond to the same applied configuration."
      )
    }

    if (
      !z$baseline_pass ||
      !z$mase_pass
    ) {
      add_action(
        "1 — Critical",
        paste0(
          "RMSE skill vs SNaive = ",
          fmt(
            z$operational_skill,
            2
          ),
          "%; MASE = ",
          fmt(
            b$MASE[1],
            3
          )
        ),
        "Do not deploy the current operational model; revisit specification, transformations, regressors and benchmark choice.",
        "A production model should demonstrate reproducible value beyond a credible seasonal baseline."
      )
    }

    if (!z$cv_available) {
      add_action(
        "2 — High",
        "Rolling-origin validation has not been run",
        "Run training-only rolling-origin CV before operational deployment.",
        "One final holdout episode does not characterize performance across historical forecast origins."
      )
    } else if (!z$cv_operational_included) {
      matching_deep_cv <- identical(z$operational_model$family, "Deep learning") &&
        !is.null(rv$deep_cv) &&
        !is.null(rv$deep) &&
        identical(
          rv$deep_cv$config_signature %||% "",
          rv$deep$config_signature %||% ""
        )

      if (matching_deep_cv) {
        add_action(
          "3 — Medium",
          paste0(
            "Dedicated deep rolling CV skill vs seasonal naive = ",
            fmt(rv$deep_cv$summary$RMSE_skill_vs_SNaive_pct[1], 2),
            "%"
          ),
          "Retain the deep rolling-origin audit and add nested hyperparameter validation before any high-stakes deployment.",
          "The current audit tests the configured architecture across origins but does not include architecture search inside every fold."
        )
      } else {
        add_action(
          "2 — High",
          paste0(
            z$operational_name,
            " is not included in the current rolling-CV routine"
          ),
          "Implement nested/multi-origin validation for the operational model family or select a model with comparable CV evidence.",
          "Non-classical models should not receive weaker validation simply because their training is more expensive."
        )
      }
    }

    if (
      is.finite(z$op_lb_p) &&
      z$op_lb_p < alpha
    ) {
      add_action(
        "2 — High",
        paste0(
          "Residual Ljung-Box p = ",
          signif(
            z$op_lb_p,
            4
          )
        ),
        "Revisit lag/seasonal structure, transformations and omitted predictors; refit and retest residual whiteness.",
        "Residual autocorrelation indicates temporal information remains unexplained."
      )
    }

    if (
      is.finite(z$op_arch_p) &&
      z$op_arch_p < alpha
    ) {
      add_action(
        "2 — High",
        paste0(
          "ARCH-LM p = ",
          signif(
            z$op_arch_p,
            4
          )
        ),
        "Evaluate time-varying variance or stronger distribution-free interval calibration.",
        "Conditional variance clustering can make fixed-variance uncertainty statements unreliable."
      )
    }

    if (
      is.finite(z$op_bias_p) &&
      z$op_bias_p < alpha
    ) {
      add_action(
        "2 — High",
        paste0(
          "HAC residual-mean p = ",
          signif(
            z$op_bias_p,
            4
          )
        ),
        "Investigate systematic over/underprediction and consider bias correction only after identifying the source.",
        "Persistent bias can accumulate materially in operational water-balance decisions."
      )
    }

    if (
      is.finite(z$op_coverage_gap) &&
      z$op_coverage_gap > 10
    ) {
      add_action(
        "2 — High",
        paste0(
          "95% coverage = ",
          fmt(
            z$op_coverage,
            1
          ),
          "%"
        ),
        "Recalibrate prediction intervals using validation/rolling-origin errors and re-audit coverage and Winkler score.",
        "Risk-sensitive use requires calibration and sharpness, not point accuracy alone."
      )
    }

    if (z$disagreement_high_n > 0L) {
      add_action(
        "3 — Medium",
        paste0(
          z$disagreement_high_n,
          " future horizon(s) show high model disagreement"
        ),
        "Report model-sensitivity scenarios and avoid presenting the selected trajectory as uniquely determined.",
        "Large spread across credible models represents specification uncertainty not contained in a single model's interval."
      )
    }

    if (isTRUE(z$exposure$uses)) {
      add_action(
        "3 — Medium",
        forecast_model_stored_xreg_source(
          z$operational_model,
          all_models()
        ),
        "Create multiple plausible future-regressor scenarios or jointly forecast the covariates and propagate their uncertainty.",
        "Current prediction intervals are conditional on one exogenous path."
      )
    }

    if (
      is.finite(c$stat$Zero_pct) &&
      c$stat$Zero_pct >= 20
    ) {
      add_action(
        "3 — Medium",
        paste0(
          "Zero-rainfall frequency = ",
          fmt(
            c$stat$Zero_pct,
            1
          ),
          "%"
        ),
        if (!is.null(rv$deep) && identical(rv$deep$objective, "hurdle")) {
          "Use the fitted neural hurdle results as one sensitivity analysis and compare them with Tweedie or other intermittent-rainfall formulations."
        } else {
          "Compare hurdle/two-part, Tweedie or other intermittent-rainfall formulations."
        },
        "A substantial point mass at zero can be poorly represented by continuous Gaussian-style error assumptions; occurrence skill should be audited separately from amount error."
      )
    }

    if (
      is.finite(c$stat$P99)
    ) {
      add_action(
        "4 — Objective dependent",
        paste0(
          "Historical P99 = ",
          fmt(
            c$stat$P99,
            2
          )
        ),
        "If rare-event magnitude, flood risk or return period matters, add a dedicated EVT analysis (POT/GPD or GEV with appropriate diagnostics).",
        "Central forecast metrics and 95% intervals do not establish upper-tail adequacy."
      )
    }

    add_action(
      "5 — Ongoing",
      "Every new observed month",
      "Update rolling RMSE/MAE, signed bias, interval coverage, residual ACF/ARCH diagnostics and benchmark skill.",
      "Operational monitoring detects calibration drift and regime change earlier than periodic full retraining alone."
    )

    add_action(
      "5 — Ongoing",
      "Persistent degradation or structural change",
      "Trigger model reselection/retraining rather than automatically retaining the historical winner.",
      "The best historical model need not remain optimal after a climate, measurement or operational regime shift."
    )

    bind_rows(rows) |>
      distinct(
        Trigger_or_evidence,
        Recommended_action,
        .keep_all = TRUE
      )
  })

  conclusion_evidence_data <- reactive({
    z <- conclusion_extended_context()
    c <- z$base
    b <- z$operational_row
    alpha <- c$diag_alpha

    evidence_row <- function(
        domain,
        evidence,
        value,
        assessment,
        interpretation
    ) {
      data.frame(
        Domain = domain,
        Evidence = evidence,
        Value = as.character(value),
        Assessment = assessment,
        Interpretation = interpretation,
        stringsAsFactors = FALSE
      )
    }

    rs <- z$operational_residual$summary
    hs <- z$operational_holdout$summary

    sq_lb_p <- if (
      nrow(rs) &&
      "SqResidual_LjungBox_p" %in%
        names(rs)
    ) {
      rs$SqResidual_LjungBox_p[1]
    } else {
      NA_real_
    }

    outlier_n <- if (
      nrow(rs) &&
      "Outlier3SD_n" %in%
        names(rs)
    ) {
      rs$Outlier3SD_n[1]
    } else {
      NA_real_
    }

    extreme_txt <- if (
      nrow(z$selected_extreme)
    ) {
      paste0(
        "Q",
        round(
          100 *
            z$selected_extreme$
              Quantile[1]
        ),
        " threshold = ",
        fmt(
          z$selected_extreme$
            Threshold[1],
          3
        ),
        "; exceedances = ",
        z$selected_extreme$
          Exceedances[1]
      )
    } else {
      "Unavailable"
    }

    bind_rows(
      evidence_row(
        "Data provenance",
        "Source",
        z$source_txt,
        if (
          identical(
            input$data_source,
            "sample"
          )
        ) {
          "Demonstration source"
        } else {
          "User-provided source"
        },
        "Source provenance should be retained with exported results."
      ),

      evidence_row(
        "Data integrity",
        "Observations / span",
        paste0(
          nrow(rv$df),
          " months; ",
          format(
            min(rv$df$date),
            "%Y-%m"
          ),
          " to ",
          format(
            max(rv$df$date),
            "%Y-%m"
          )
        ),
        if (
          nrow(rv$df) >= 60L
        ) {
          "Substantial monthly history"
        } else {
          "Short monthly history"
        },
        "History length affects seasonal, trend, tail and validation precision."
      ),

      evidence_row(
        "Data integrity",
        "Complete calendar years",
        z$complete_years,
        if (
          z$complete_years >= 4L
        ) {
          "Blocked seasonal inference available"
        } else {
          "Limited annual-block inference"
        },
        "Partial first/last years are excluded from annual-trend inference."
      ),

      evidence_row(
        "Data integrity",
        "Train / final holdout",
        paste0(
          nrow(rv$train),
          " / ",
          nrow(rv$test),
          " months"
        ),
        "Chronological split",
        "The final holdout is not used for model fitting or ensemble-weight estimation."
      ),

      evidence_row(
        "Data integrity",
        "Quality audit",
        paste0(
          c$fail_n,
          " FAIL; ",
          c$warn_n,
          " WARN"
        ),
        if (
          c$fail_n > 0L
        ) {
          "Blocking failure"
        } else if (
          c$warn_n > 0L
        ) {
          "Pass with warnings"
        } else {
          "Pass"
        },
        "Any FAIL should be resolved before operational interpretation."
      ),

      evidence_row(
        "Configuration",
        "Applied configuration current",
        if (
          z$config_current
        ) {
          "Yes"
        } else {
          "No"
        },
        if (
          z$config_current
        ) {
          "Current"
        } else {
          "Stale"
        },
        "A stale configuration means the displayed fitted results do not correspond to the current Data controls."
      ),

      evidence_row(
        "Distribution",
        "CV / zero months",
        paste0(
          fmt(
            c$stat$CV_pct,
            1
          ),
          "% / ",
          fmt(
            c$stat$Zero_pct,
            1
          ),
          "%"
        ),
        if (
          is.finite(
            c$stat$Zero_pct
          ) &&
          c$stat$Zero_pct >= 20
        ) {
          "Intermittency concern"
        } else {
          "Continuous-dominant"
        },
        "Large CV and a substantial zero mass influence model and metric choice."
      ),

      evidence_row(
        "Seasonality",
        "STL strength / lag-12 ACF",
        paste0(
          fmt(
            c$stat$Season_strength,
            3
          ),
          " / ",
          fmt(
            c$stat$ACF12,
            3
          )
        ),
        paste0(
          c$season_effect,
          " seasonal structure"
        ),
        "Seasonal recurrence should be reflected in both benchmark and candidate models."
      ),

      evidence_row(
        "Seasonality",
        "Friedman p / Kendall W",
        paste0(
          signif(
            c$stat$Friedman_p,
            4
          ),
          " / ",
          fmt(
            c$stat$Friedman_KendallW,
            3
          )
        ),
        if (
          is.finite(
            c$stat$Friedman_p
          ) &&
          c$stat$Friedman_p <
            c$stat_alpha
        ) {
          "Month effect detected"
        } else {
          "No blocked month effect detected / unavailable"
        },
        "Friedman blocks on year; pairwise month tests use Holm correction."
      ),

      evidence_row(
        "Seasonality",
        "Wettest / driest climatological month",
        paste0(
          z$wettest_month,
          " (",
          fmt(
            z$wettest_mean,
            2
          ),
          ") / ",
          z$driest_month,
          " (",
          fmt(
            z$driest_mean,
            2
          ),
          ")"
        ),
        paste0(
          z$pairwise_sig_n,
          " Holm-significant month pair(s)"
        ),
        "Same-month climatology is more informative than an all-month average for seasonal rainfall."
      ),

      evidence_row(
        "Dependence",
        "Dominant spectral period",
        paste0(
          fmt(
            z$dominant_period,
            2
          ),
          " months"
        ),
        "Descriptive spectral evidence",
        "The periodogram is exploratory and should be interpreted with the ACF and seasonal structure."
      ),

      evidence_row(
        "Trend",
        "Annual Spearman rho / p / slope",
        paste0(
          fmt(
            c$stat$
              Annual_Spearman_rho,
            3
          ),
          " / ",
          signif(
            c$stat$
              Annual_trend_p,
            4
          ),
          " / ",
          fmt(
            c$stat$
              Annual_slope,
            3
          )
        ),
        if (
          is.finite(
            c$stat$
              Annual_trend_p
          ) &&
          c$stat$
            Annual_trend_p <
            c$stat_alpha
        ) {
          "Historical monotonic trend detected"
        } else {
          "No monotonic trend detected / unavailable"
        },
        "Trend evidence is historical association, not causal attribution or guaranteed extrapolation."
      ),

      evidence_row(
        "Stationarity",
        "Suggested regular / seasonal differences",
        paste0(
          c$stat$ndiffs,
          " / ",
          c$stat$nsdiffs
        ),
        "Model-design guidance",
        "Differencing diagnostics should be reconciled with residual diagnostics rather than applied mechanically."
      ),

      evidence_row(
        "Extremes",
        "P95 / P99 / selected threshold",
        paste0(
          fmt(
            c$stat$P95,
            2
          ),
          " / ",
          fmt(
            c$stat$P99,
            2
          ),
          " / ",
          extreme_txt
        ),
        "Tail audit only",
        "Central forecasting metrics do not establish extreme-value adequacy."
      ),

      evidence_row(
        "External regressors",
        "Selected variables",
        if (
          length(rv$external)
        ) {
          paste(
            rv$external,
            collapse = ", "
          )
        } else {
          "None"
        },
        if (
          length(rv$external)
        ) {
          "Association / forecast-timing review required"
        } else {
          "Univariate setting"
        },
        c$reg_txt
      ),

      evidence_row(
        "Model selection",
        "Final-holdout RMSE winner",
        c$best_name,
        "Audit winner",
        paste0(
          "RMSE = ",
          fmt(
            c$best$RMSE[1],
            3
          ),
          "; runner-up gap = ",
          fmt(
            c$runner_gap_pct,
            2
          ),
          "%."
        )
      ),

      evidence_row(
        "Model selection",
        "Operational forecast model",
        z$operational_name,
        if (
          z$selected_differs
        ) {
          "Different from holdout winner"
        } else {
          "Same as holdout winner"
        },
        z$model_selection_txt
      ),

      evidence_row(
        "Point accuracy",
        "Operational RMSE / MAE",
        paste0(
          fmt(
            b$RMSE[1],
            3
          ),
          " / ",
          fmt(
            b$MAE[1],
            3
          )
        ),
        paste0(
          "Holdout rank ",
          b$Rank[1]
        ),
        "Absolute-error measures should be interpreted alongside scale-free benchmark skill."
      ),

      evidence_row(
        "Point accuracy",
        "Skill vs SNaive / MASE",
        paste0(
          fmt(
            z$operational_skill,
            2
          ),
          "% / ",
          fmt(
            b$MASE[1],
            3
          )
        ),
        if (
          z$baseline_pass &&
          z$mase_pass
        ) {
          "Baseline value established on holdout"
        } else {
          "Baseline value not established"
        },
        "Positive RMSE skill and MASE < 1 are complementary evidence of improvement over seasonal naive."
      ),

      evidence_row(
        "Point accuracy",
        "RMSSE / sMAPE / WAPE",
        paste0(
          fmt(
            b$RMSSE[1],
            3
          ),
          " / ",
          fmt(
            b$sMAPE[1],
            2
          ),
          "% / ",
          fmt(
            b$WAPE[1],
            2
          ),
          "%"
        ),
        "Supporting accuracy metrics",
        "No single error metric should determine model selection."
      ),

      evidence_row(
        "Point accuracy",
        "R2 / signed bias",
        paste0(
          fmt(
            b$R2[1],
            3
          ),
          " / ",
          fmt(
            b$Bias[1],
            3
          )
        ),
        if (
          is.finite(
            b$R2[1]
          ) &&
          b$R2[1] < 0
        ) {
          "Negative R2 warning"
        } else {
          "Descriptive holdout fit"
        },
        "Bias is prediction minus actual; positive values indicate overprediction."
      ),

      evidence_row(
        "Validation",
        "Rolling-CV operational-model status",
        if (
          !z$cv_available
        ) {
          "Not run"
        } else if (
          !z$cv_operational_included
        ) {
          "Operational model not included"
        } else {
          paste0(
            "Rank ",
            z$cv_operational_rank,
            "; RMSE ",
            fmt(
              z$cv_operational_rmse,
              3
            )
          )
        },
        if (
          z$cv_pass
        ) {
          "Multi-origin support"
        } else {
          "Additional validation required"
        },
        "Rolling-origin CV provides evidence across historical forecast origins rather than one terminal episode."
      ),

      evidence_row(
        "Uncertainty",
        "95% coverage / exact CI",
        paste0(
          fmt(
            z$op_coverage,
            1
          ),
          "% / [",
          fmt(
            z$coverage_ci_lo,
            1
          ),
          ", ",
          fmt(
            z$coverage_ci_hi,
            1
          ),
          "]%"
        ),
        if (
          z$calibration_pass
        ) {
          "Operational tolerance met"
        } else {
          "Calibration concern"
        },
        paste0(
          "Exact binomial calibration p = ",
          signif(
            z$coverage_binom_p,
            4
          ),
          "; a small holdout can produce a wide coverage confidence interval."
        )
      ),

      evidence_row(
        "Uncertainty",
        "Width / Winkler",
        paste0(
          fmt(
            b$Width[1],
            3
          ),
          " / ",
          fmt(
            b$Winkler[1],
            3
          )
        ),
        "Sharpness-calibration trade-off",
        "Coverage without sharpness can be operationally uninformative."
      ),

      evidence_row(
        "Residuals",
        "Residual source / N",
        if (
          nrow(rs)
        ) {
          paste0(
            rs$Residual_Source[1],
            " / ",
            rs$Residual_N[1]
          )
        } else {
          "Unavailable"
        },
        "Source-aware diagnostic sample",
        "Model-fit residuals and validation errors should not be treated as identical objects."
      ),

      evidence_row(
        "Residuals",
        "HAC mean-bias p",
        signif(
          z$op_bias_p,
          4
        ),
        if (
          is.finite(
            z$op_bias_p
          ) &&
          z$op_bias_p <
            alpha
        ) {
          "Bias flagged"
        } else {
          "No bias detected / unavailable"
        },
        "The HAC mean test allows short-range serial dependence in residuals."
      ),

      evidence_row(
        "Residuals",
        "Ljung-Box / squared Ljung-Box p",
        paste0(
          signif(
            z$op_lb_p,
            4
          ),
          " / ",
          signif(
            sq_lb_p,
            4
          )
        ),
        if (
          is.finite(
            z$op_lb_p
          ) &&
          z$op_lb_p <
            alpha
        ) {
          "Residual dependence flagged"
        } else {
          "No residual autocorrelation detected / unavailable"
        },
        "Squared-residual dependence is a separate volatility diagnostic."
      ),

      evidence_row(
        "Residuals",
        "ARCH-LM / scale-vs-fitted p",
        paste0(
          signif(
            z$op_arch_p,
            4
          ),
          " / ",
          signif(
            z$op_scale_p,
            4
          )
        ),
        if (
          is.finite(
            z$op_arch_p
          ) &&
          z$op_arch_p <
            alpha
        ) {
          "Conditional variance flagged"
        } else {
          "No ARCH effect detected / unavailable"
        },
        "Scale-vs-fitted tests whether residual magnitude changes with forecast level."
      ),

      evidence_row(
        "Residuals",
        "Jarque-Bera / Shapiro p",
        paste0(
          signif(
            z$op_jb_p,
            4
          ),
          " / ",
          signif(
            z$op_shapiro_p,
            4
          )
        ),
        "Supporting distribution diagnostic",
        "Normality is not a point-forecast requirement and is not used as the deployment gate."
      ),

      evidence_row(
        "Residuals",
        "ADF / KPSS p",
        paste0(
          signif(
            z$op_resid_adf_p,
            4
          ),
          " / ",
          signif(
            z$op_resid_kpss_p,
            4
          )
        ),
        "Joint stationarity evidence",
        "ADF and KPSS use opposite null hypotheses and should be interpreted jointly."
      ),

      evidence_row(
        "Residuals",
        "Runs / drift / month-effect p",
        paste0(
          signif(
            z$op_runs_p,
            4
          ),
          " / ",
          signif(
            z$op_resid_trend_p,
            4
          ),
          " / ",
          signif(
            z$op_resid_month_p,
            4
          )
        ),
        paste0(
          "Outliers |z|>3 = ",
          outlier_n
        ),
        "These supporting tests look for sign persistence, temporal calibration drift and remaining calendar seasonality."
      ),

      evidence_row(
        "Forecast",
        "Displayed horizon / point total",
        paste0(
          nrow(z$future),
          " months / ",
          fmt(
            z$future_total,
            2
          )
        ),
        "Conditional point forecast",
        "The cumulative point total is not a joint cumulative prediction interval."
      ),

      evidence_row(
        "Forecast",
        "Peak / trough",
        paste0(
          format(
            z$future_peak_date,
            "%Y-%m"
          ),
          " = ",
          fmt(
            z$future_peak,
            2
          ),
          " / ",
          format(
            z$future_trough_date,
            "%Y-%m"
          ),
          " = ",
          fmt(
            z$future_trough,
            2
          )
        ),
        "Future seasonal profile",
        "Peak/trough values are point forecasts and should be read with their intervals."
      ),

      evidence_row(
        "Forecast",
        "Mean climatology anomaly",
        paste0(
          fmt(
            z$mean_anomaly,
            2
          ),
          " (",
          fmt(
            z$mean_anomaly_pct,
            1
          ),
          "%)"
        ),
        if (
          is.finite(
            z$mean_anomaly
          ) &&
          z$mean_anomaly > 0
        ) {
          "Above same-month climatology"
        } else if (
          is.finite(
            z$mean_anomaly
          ) &&
          z$mean_anomaly < 0
        ) {
          "Below same-month climatology"
        } else {
          "Near climatology / unavailable"
        },
        "Anomaly is calculated relative to the historical mean for the corresponding calendar month."
      ),

      evidence_row(
        "Forecast",
        "Historical-threshold flags",
        paste0(
          z$threshold_point_n,
          " point; ",
          z$threshold_pi_n,
          " PI reaches; ",
          z$threshold_full_n,
          " PI fully above"
        ),
        "Descriptive threshold context",
        "These flags are not exceedance probabilities."
      ),

      evidence_row(
        "Forecast",
        "Cross-model disagreement",
        paste0(
          z$disagreement_high_n,
          " high; ",
          z$disagreement_moderate_n,
          " moderate; max range/median = ",
          fmt(
            z$max_disagreement_pct,
            1
          ),
          "%"
        ),
        if (
          z$agreement_pass
        ) {
          "No high disagreement"
        } else {
          "Specification sensitivity"
        },
        "Cross-model spread is a heuristic model-uncertainty diagnostic, not a prediction interval."
      ),

      evidence_row(
        "Forecast",
        "External-regressor forecast source",
        if (
          isTRUE(
            z$exposure$uses
          )
        ) {
          forecast_model_stored_xreg_source(
            z$operational_model,
            all_models()
          )
        } else {
          "Not applicable"
        },
        if (
          isTRUE(
            z$exposure$uses
          )
        ) {
          "Conditional exogenous forecast"
        } else {
          "No direct exogenous dependency"
        },
        "Future-regressor uncertainty is not propagated through the current forecast interval."
      ),

      evidence_row(
        "Decision",
        "Evidence maturity",
        z$evidence_maturity,
        "Heuristic synthesis",
        "This label summarizes convergence of diagnostics and validation evidence; it is not a posterior probability or confidence level."
      ),

      evidence_row(
        "Decision",
        "Operational status",
        z$operational_status,
        "Decision synthesis",
        "The status integrates current configuration, baseline skill, residual adequacy, calibration, multi-origin validation and model disagreement."
      )
    )
  })

  output$conclusion_evidence_dt <- DT::renderDT({
    x <- conclusion_evidence_data()
    z <- conclusion_extended_context()

    w <- dt_table(
      x,
      page_length = 35,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE,
      caption = paste0(
        "Comprehensive decision evidence | operational forecast model: ",
        z$operational_name,
        " | final-holdout RMSE winner: ",
        z$base$best_name
      )
    )

    w <- DT::formatStyle(
      w,
      "Domain",
      fontWeight = "bold"
    )

    DT::formatStyle(
      w,
      "Assessment",
      fontWeight = "bold"
    )
  }, server = FALSE)

  output$conclusion_executive_ui <- renderUI({
    z <- conclusion_extended_context()
    c <- z$base
    b <- z$operational_row
    readiness <- conclusion_readiness_data()

    strengths <- readiness |>
      filter(Status == "PASS")

    concerns <- readiness |>
      filter(
        !(Status %in% c(
          "PASS",
          "NOT APPLICABLE"
        ))
      )

    winner_gap_txt <- if (
      is.finite(c$runner_gap_pct)
    ) {
      paste0(
        fmt(
          c$runner_gap_pct,
          2
        ),
        "%"
      )
    } else {
      "NA"
    }

    cv_txt <- if (
      !z$cv_available
    ) {
      "not run"
    } else if (
      !z$cv_operational_included
    ) {
      "operational model not included"
    } else {
      paste0(
        "rank ",
        z$cv_operational_rank,
        " (RMSE ",
        fmt(
          z$cv_operational_rmse,
          2
        ),
        ")"
      )
    }

    tags$div(
      div(
        class = z$operational_class,
        h4("Operational decision"),
        tags$b(
          z$operational_status
        ),
        p(
          "Operational forecast model: ",
          tags$b(
            z$operational_name
          ),
          ". Final-holdout RMSE winner: ",
          tags$b(
            c$best_name
          ),
          ". ",
          z$model_selection_txt
        )
      ),

      div(
        class = z$evidence_class,
        h4("Evidence maturity"),
        tags$b(
          z$evidence_maturity
        ),
        p(
          "This label is a transparent synthesis of data integrity, current configuration, ",
          "benchmark skill, scale-free error, residual adequacy, interval calibration, ",
          "multi-origin validation and model disagreement. It is not a statistical confidence probability."
        )
      ),

      fluidRow(
        column(
          3,
          div(
            class = "db",
            h4("Operational RMSE"),
            tags$b(
              fmt(
                b$RMSE[1],
                3
              )
            ),
            br(),
            paste0(
              "Holdout rank ",
              b$Rank[1]
            )
          )
        ),

        column(
          3,
          div(
            class = if (
              z$baseline_pass &&
              z$mase_pass
            ) {
              "good"
            } else {
              "warn"
            },
            h4("Baseline value"),
            tags$b(
              paste0(
                fmt(
                  z$operational_skill,
                  1
                ),
                "% RMSE skill"
              )
            ),
            br(),
            paste0(
              "MASE = ",
              fmt(
                b$MASE[1],
                3
              )
            )
          )
        ),

        column(
          3,
          div(
            class = if (
              z$calibration_pass
            ) {
              "good"
            } else {
              "warn"
            },
            h4("95% coverage"),
            tags$b(
              paste0(
                fmt(
                  z$op_coverage,
                  1
                ),
                "%"
              )
            ),
            br(),
            paste0(
              "Exact CI ",
              fmt(
                z$coverage_ci_lo,
                1
              ),
              "–",
              fmt(
                z$coverage_ci_hi,
                1
              ),
              "%"
            )
          )
        ),

        column(
          3,
          div(
            class = if (
              z$residual_primary_pass
            ) {
              "good"
            } else {
              "warn"
            },
            h4("Residual adequacy"),
            tags$b(
              if (
                z$residual_primary_pass
              ) {
                "No primary failure"
              } else {
                "Primary check flagged"
              }
            ),
            br(),
            paste0(
              "LB/ARCH/bias p = ",
              signif(
                z$op_lb_p,
                3
              ),
              " / ",
              signif(
                z$op_arch_p,
                3
              ),
              " / ",
              signif(
                z$op_bias_p,
                3
              )
            )
          )
        )
      ),

      fluidRow(
        column(
          4,
          div(
            class = "db",
            h4("Ranking robustness"),
            p(
              "Runner-up holdout gap: ",
              tags$b(
                winner_gap_txt
              ),
              ". ",
              if (c$close_race) {
                "The leading holdout models are practically close."
              } else {
                "The holdout winner has some numerical separation."
              }
            )
          )
        ),

        column(
          4,
          div(
            class = "db",
            h4("Rolling-origin evidence"),
            p(
              "Operational-model CV status: ",
              tags$b(cv_txt),
              ". ",
              if (
                z$cv_pass
              ) {
                "Multi-origin evidence supports the current operational choice."
              } else {
                "Equivalent multi-origin support is incomplete."
              }
            )
          )
        ),

        column(
          4,
          div(
            class = if (
              z$agreement_pass
            ) {
              "db"
            } else {
              "warn"
            },
            h4("Future model agreement"),
            p(
              tags$b(
                z$disagreement_high_n
              ),
              " high-disagreement horizon(s); maximum standalone model range/median = ",
              fmt(
                z$max_disagreement_pct,
                1
              ),
              "%."
            )
          )
        )
      ),

      div(
        class = "db",
        h4("Integrated conclusion"),
        p(
          "The decision should not be based on the smallest RMSE alone. ",
          "For the current operational model, holdout RMSE = ",
          fmt(
            b$RMSE[1],
            3
          ),
          ", MAE = ",
          fmt(
            b$MAE[1],
            3
          ),
          ", MASE = ",
          fmt(
            b$MASE[1],
            3
          ),
          ", RMSSE = ",
          fmt(
            b$RMSSE[1],
            3
          ),
          ", sMAPE = ",
          fmt(
            b$sMAPE[1],
            2
          ),
          "%, WAPE = ",
          fmt(
            b$WAPE[1],
            2
          ),
          "% and signed bias = ",
          fmt(
            b$Bias[1],
            3
          ),
          ". RMSE skill relative to seasonal naive is ",
          fmt(
            z$operational_skill,
            1
          ),
          "%."
        ),
        p(
          "The most defensible operational interpretation combines those errors with residual whiteness, ",
          "conditional-variance diagnostics, exact holdout coverage uncertainty, rolling-origin stability, ",
          "forecast-time covariate assumptions and cross-model disagreement. ",
          "A model that is marginally best on one holdout but fails these other checks should not be treated as decisively superior."
        )
      ),

      div(
        class = "db",
        h4("Strongest supporting evidence"),
        if (nrow(strengths)) {
          tags$ul(
            lapply(
              seq_len(
                min(
                  6L,
                  nrow(strengths)
                )
              ),
              function(i) {
                tags$li(
                  tags$b(
                    strengths$Criterion[i]
                  ),
                  ": ",
                  strengths$Evidence[i],
                  "."
                )
              }
            )
          )
        } else {
          p(
            "No readiness criterion currently has a PASS classification."
          )
        }
      ),

      div(
        class = if (
          nrow(concerns)
        ) {
          "warn"
        } else {
          "good"
        },
        h4("Unresolved evidence / constraints"),
        if (nrow(concerns)) {
          tags$ul(
            lapply(
              seq_len(
                min(
                  8L,
                  nrow(concerns)
                )
              ),
              function(i) {
                tags$li(
                  tags$b(
                    concerns$Criterion[i]
                  ),
                  " [",
                  concerns$Status[i],
                  "]: ",
                  concerns$Implication[i]
                )
              }
            )
          )
        } else {
          p(
            "No unresolved readiness constraint is currently flagged by the application."
          )
        }
      ),

      div(
        class = "info",
        tags$b("Conclusion boundary: "),
        "the app can establish comparative predictive evidence under the observed sample and stated forecast assumptions. ",
        "It cannot establish causal climate attribution, guarantee future stationarity, prove a model is correctly specified, ",
        "or convert empirical threshold crossings into event probabilities without an explicit probabilistic tail model."
      )
    )
  })

  output$conclusion_readiness_dt <- DT::renderDT({
    x <- conclusion_readiness_data()

    w <- dt_table(
      x,
      page_length = 20,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE,
      caption = paste0(
        "Readiness matrix for operational forecast model: ",
        conclusion_extended_context()$
          operational_name
      )
    )

    w <- DT::formatStyle(
      w,
      "Status",
      fontWeight = "bold",
      backgroundColor = DT::styleEqual(
        c(
          "PASS",
          "CAUTION",
          "FAIL",
          "NOT ASSESSED",
          "NOT APPLICABLE",
          "CONDITIONAL"
        ),
        c(
          "#dcfce7",
          "#fef3c7",
          "#fee2e2",
          "#f1f5f9",
          "#f1f5f9",
          "#dbeafe"
        )
      )
    )

    DT::formatStyle(
      w,
      "Priority",
      fontWeight = "bold"
    )
  }, server = FALSE)

  output$conclusion_data_structure_ui <- renderUI({
    z <- conclusion_extended_context()
    c <- z$base

    month_pair_txt <- if (
      is.finite(
        z$pairwise_sig_n
      )
    ) {
      paste0(
        z$pairwise_sig_n,
        " of the 66 possible month-pair comparisons remain significant after Holm adjustment at alpha = ",
        fmt(
          c$stat_alpha,
          2
        ),
        "."
      )
    } else {
      "Pairwise month comparisons are unavailable because too few complete annual blocks are present."
    }

    dominant_txt <- if (
      is.finite(
        z$dominant_period
      )
    ) {
      paste0(
        "The smoothed periodogram's dominant period is approximately ",
        fmt(
          z$dominant_period,
          2
        ),
        " months. This is exploratory spectral evidence and should not be interpreted independently of the ACF/STL decomposition."
      )
    } else {
      "A dominant spectral period could not be estimated reliably."
    }

    extreme_txt <- if (
      nrow(z$selected_extreme)
    ) {
      paste0(
        "At the selected empirical ",
        round(
          100 *
            z$selected_extreme$
              Quantile[1]
        ),
        "th-percentile threshold (",
        fmt(
          z$selected_extreme$
            Threshold[1],
          2
        ),
        "), the historical record contains ",
        z$selected_extreme$
          Exceedances[1],
        " exceedance(s), with mean excess ",
        fmt(
          z$selected_extreme$
            Mean_excess[1],
          2
        ),
        " and median gap ",
        fmt(
          z$selected_extreme$
            Median_gap_months[1],
          1
        ),
        " month(s)."
      )
    } else {
      "Selected-threshold extreme diagnostics are unavailable."
    }

    tags$div(
      div(
        class = "db",
        h4("1. Data provenance and integrity"),
        p(
          "Source: ",
          tags$b(
            z$source_txt
          ),
          ". Target variable: ",
          tags$b(
            rv$target
          ),
          ". External regressors: ",
          if (
            length(rv$external)
          ) {
            paste(
              rv$external,
              collapse = ", "
            )
          } else {
            "none"
          },
          "."
        ),
        p(
          "The validated modelling table contains ",
          nrow(rv$df),
          " monthly observations spanning ",
          format(
            min(rv$df$date),
            "%Y-%m"
          ),
          " through ",
          format(
            max(rv$df$date),
            "%Y-%m"
          ),
          ", including ",
          z$complete_years,
          " complete calendar year(s). The data-quality audit reports ",
          c$fail_n,
          " FAIL and ",
          c$warn_n,
          " WARN flag(s)."
        ),
        p(
          "Monthly continuity, duplicate dates, missing/non-finite target values, negative rainfall and external-regressor completeness are checked before modelling. ",
          "A PASS on these checks establishes structural validity of the modelling table, not measurement accuracy of the original gauges/sensors."
        )
      ),

      div(
        class = "db",
        h4("2. Evaluation design and leakage safeguards"),
        p(
          "Training contains ",
          nrow(rv$train),
          " month(s), while the untouched final holdout contains ",
          nrow(rv$test),
          " month(s) from ",
          format(
            min(rv$test$date),
            "%Y-%m"
          ),
          " through ",
          format(
            max(rv$test$date),
            "%Y-%m"
          ),
          ". Ensemble weights are estimated on training-validation information rather than on the final holdout."
        ),
        p(
          "Target-derived rolling/lag features are diagnostic rather than unavailable future regressors; deep-learning scalers are learned from training history; ",
          "and rolling-origin CV is confined to the training period. These safeguards reduce optimistic leakage, but a small final holdout can still produce unstable model rankings."
        )
      ),

      div(
        class = "db",
        h4("3. Seasonal climatology and within-year structure"),
        p(
          c$season_txt
        ),
        p(
          "The highest historical same-month mean is ",
          z$wettest_month,
          " (",
          fmt(
            z$wettest_mean,
            2
          ),
          "), while the lowest is ",
          z$driest_month,
          " (",
          fmt(
            z$driest_mean,
            2
          ),
          "). ",
          month_pair_txt
        ),
        p(
          "The month-pair procedure uses paired Wilcoxon signed-rank tests across complete years and Holm correction across all comparisons. ",
          "Its location-shift interpretation is strongest when paired differences are reasonably symmetric. ",
          "The climatological confidence intervals resample complete years, preserving the 12-month pattern within each sampled year but not explicitly preserving dependence between adjacent years."
        ),
        p(
          dominant_txt
        )
      ),

      div(
        class = "db",
        h4("4. Long-run trend and structural-change evidence"),
        p(
          c$trend_txt
        ),
        p(
          "Complete years are used for annual totals so partial first/last years do not create artificial low annual totals. ",
          "The Theil-Sen slope provides a robust magnitude summary, while the HAC linear slope is a sensitivity analysis that allows short-range serial dependence."
        ),
        p(
          "The Pettitt result is explicitly exploratory: its approximate p-value can be distorted by serial dependence and a detected change point does not identify a physical cause. ",
          "Trend and structural-change evidence should therefore guide scenario analysis and monitoring rather than be mechanically extrapolated."
        )
      ),

      div(
        class = "db",
        h4("5. Stationarity, dependence and differencing"),
        p(
          c$stationarity_txt
        ),
        p(
          "Suggested differencing is ",
          c$stat$ndiffs,
          " regular difference(s) and ",
          c$stat$nsdiffs,
          " seasonal difference(s). ADF/PP and KPSS use different null hypotheses, so apparently conflicting p-values are informative rather than contradictory."
        ),
        p(
          "Stationarity is a working property of a transformed historical process, not a guarantee about the future. ",
          "Model residual diagnostics remain the decisive check for whether enough dependence has actually been removed."
        )
      ),

      div(
        class = "db",
        h4("6. Distribution, intermittency and extremes"),
        p(
          c$tail_txt
        ),
        p(
          extreme_txt
        ),
        p(
          "RMSE gives high weight to large misses, MAE is more resistant to isolated extremes, and MASE/RMSSE compare errors with seasonal scaling. ",
          "sMAPE and WAPE are retained because ordinary MAPE is unstable when rainfall is zero or near zero."
        ),
        p(
          "The empirical threshold diagnostics describe observed upper-tail behaviour only. ",
          "If the scientific objective is return level, flood-risk probability or rare-event severity, fit and validate a dedicated extreme-value model rather than inferring tail risk from central forecast metrics."
        )
      ),

      div(
        class = "db",
        h4("7. External regressors: association, timing and causality"),
        p(
          c$reg_txt
        ),
        p(
          "Marginal correlations, season/trend-adjusted correlations and lead-lag scans answer association questions; they do not establish causal effects. ",
          "The strongest scanned lead/lag correlation is exploratory because choosing the largest absolute correlation across many lags introduces selection effects."
        ),
        p(
          "Forecast value depends on whether a regressor is observable or forecastable at the actual forecast origin. ",
          "Conditional evaluation with observed future regressors can answer a scientific 'given these covariates' question but may overstate operational performance when those values are unknown in real time."
        )
      ),

      div(
        class = "info",
        tags$b("Statistical inference boundary: "),
        "p-values are interpreted at the configured alpha and are not treated as proof of an assumption. ",
        "The diagnostic families serve different purposes; significance does not imply practical importance, causality or guaranteed out-of-sample forecast improvement."
      )
    )
  })

  output$conclusion_model_evidence_ui <- renderUI({
    z <- conclusion_extended_context()
    c <- z$base
    b <- z$operational_row

    holdout_winner_txt <- if (
      c$close_race
    ) {
      paste0(
        c$best_name,
        " has the smallest final-holdout RMSE (",
        fmt(
          c$best$RMSE[1],
          3
        ),
        "), but the runner-up is only ",
        fmt(
          c$runner_gap_pct,
          2
        ),
        "% higher. The holdout ranking is therefore practically close."
      )
    } else {
      paste0(
        c$best_name,
        " has the smallest final-holdout RMSE (",
        fmt(
          c$best$RMSE[1],
          3
        ),
        "). The runner-up gap is ",
        fmt(
          c$runner_gap_pct,
          2
        ),
        "%."
      )
    }

    op_cv_txt <- if (
      !z$cv_available
    ) {
      "Training-only rolling-origin CV has not been run."
    } else if (
      !z$cv_operational_included
    ) {
      paste0(
        "Rolling-origin CV identifies ",
        z$cv_operational_best,
        " as the best classical benchmark (RMSE ",
        fmt(
          z$cv_operational_best_rmse,
          3
        ),
        "), but ",
        z$operational_name,
        " is not included in that routine."
      )
    } else {
      paste0(
        "Within rolling-origin CV, ",
        z$operational_name,
        " ranks ",
        z$cv_operational_rank,
        " with RMSE ",
        fmt(
          z$cv_operational_rmse,
          3
        ),
        "; the best CV model is ",
        z$cv_operational_best,
        "."
      )
    }

    tags$div(
      div(
        class = "db",
        h4("8. Holdout winner versus operational forecast choice"),
        p(
          holdout_winner_txt
        ),
        p(
          z$model_selection_txt
        ),
        p(
          "The final holdout should primarily audit a model-selection process rather than become another tuning set. ",
          "Accordingly, the Forecast workspace defaults to training-only rolling-CV evidence when available, then to validation-derived choices, with manual expert selection still possible."
        )
      ),

      div(
        class = "db",
        h4("9. Operational point-forecast performance"),
        p(
          z$operational_name,
          " has holdout RMSE = ",
          fmt(
            b$RMSE[1],
            3
          ),
          ", MAE = ",
          fmt(
            b$MAE[1],
            3
          ),
          ", MASE = ",
          fmt(
            b$MASE[1],
            3
          ),
          ", RMSSE = ",
          fmt(
            b$RMSSE[1],
            3
          ),
          ", sMAPE = ",
          fmt(
            b$sMAPE[1],
            2
          ),
          "%, WAPE = ",
          fmt(
            b$WAPE[1],
            2
          ),
          "%, R² = ",
          fmt(
            b$R2[1],
            3
          ),
          " and signed bias = ",
          fmt(
            b$Bias[1],
            3
          ),
          "."
        ),
        p(
          "RMSE skill versus seasonal naive is ",
          fmt(
            z$operational_skill,
            1
          ),
          "%. ",
          if (
            z$baseline_pass &&
            z$mase_pass
          ) {
            "Both positive RMSE skill and MASE < 1 support incremental value over the seasonal baseline on this holdout."
          } else {
            "The operational model has not established convincing baseline superiority on this holdout."
          }
        ),
        p(
          "R² is retained as a descriptive holdout fit statistic. A negative value is an important warning, but R² should not replace error magnitude, scale-free skill or calibration when comparing forecast models."
        )
      ),

      div(
        class = "db",
        h4("10. Multi-origin validation and ranking stability"),
        p(
          op_cv_txt
        ),
        p(
          c$cv_txt
        ),
        p(
          "Rolling-origin CV and the final holdout answer complementary questions: CV tests robustness across many historical origins, while the final holdout tests one recent episode. ",
          "Agreement strengthens evidence; disagreement suggests regime dependence, horizon sensitivity, sampling variation or model-selection uncertainty."
        ),
        if (
          !is.null(rv$cv) &&
          !is.null(rv$cv$dm) &&
          nrow(rv$cv$dm)
        ) {
          p(
            "The Diebold-Mariano comparisons against seasonal naive provide one-step supporting inference. ",
            "They should not be generalized automatically to every forecast horizon, metric or model family."
          )
        }
      ),

      div(
        class = "db",
        h4("11. Ensemble evidence"),
        p(
          c$ensemble_txt
        ),
        p(
          "A useful ensemble requires complementary member errors. Concentrated weights indicate that validation evidence supports little diversification; ",
          "diffuse weights may indicate useful complementarity but do not by themselves prove improved generalization."
        )
      ),

      div(
        class = "db",
        h4("12. Prophet and deep-learning complexity"),
        if (!is.null(rv$prophet)) {
          p(
            "Prophet is available as an additive trend/seasonality model with optional external regressors. ",
            "Its holdout and validation performance should be compared with simpler seasonal benchmarks rather than justified by model popularity or flexibility."
          )
        },
        p(
          c$deep_txt
        ),
        p(
          "For recurrent neural networks, parameter count can be large relative to monthly sample size. ",
          "Early stopping, training-only scaling and validation-calibrated intervals reduce some risks, but equivalent nested multi-origin validation remains desirable before preferring a deep model operationally."
        )
      ),

      div(
        class = "db",
        h4("13. Mathematical specification and fitted parameters"),
        p(
          "The symbolic and fitted numerical equations below correspond to the operational forecast model. ",
          "For compact statistical models, fitted coefficients are substituted directly. For recurrent networks, the full parameter tensors are summarized because expanding thousands of weights into one equation would not be interpretable."
        ),
        render_model_equation_ui(
          z$operational_model,
          external_names = if (
            isTRUE(
              z$exposure$uses
            )
          ) {
            rv$external
          } else {
            character()
          },
          ensemble_models = all_models()
        )
      )
    )
  })

  output$conclusion_model_dt <- DT::renderDT({
    x <- model_decision_data()

    w <- dt_table(
      fmt_num_df(
        x,
        4
      ),
      page_length = 20,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE,
      caption = paste0(
        "All-model holdout decision evidence. Operational forecast model = ",
        conclusion_extended_context()$
          operational_name,
        "."
      )
    )

    DT::formatStyle(
      w,
      "Decision",
      fontWeight = "bold"
    )
  }, server = FALSE)

  output$conclusion_diagnostics_ui <- renderUI({
    z <- conclusion_extended_context()
    c <- z$base
    rs <- z$operational_residual$summary
    hs <- z$operational_holdout$summary

    interpretation <- diagnostic_interpretation(
      z$operational_residual,
      z$operational_holdout,
      alpha = c$diag_alpha
    )

    residual_source <- if (
      nrow(rs)
    ) {
      rs$Residual_Source[1]
    } else {
      "Unavailable"
    }

    outlier_n <- if (
      nrow(rs)
    ) {
      rs$Outlier3SD_n[1]
    } else {
      NA_integer_
    }

    coverage_txt <- if (
      nrow(hs)
    ) {
      paste0(
        "Observed 95% coverage = ",
        fmt(
          hs$Coverage95[1],
          1
        ),
        "% with exact binomial 95% CI ",
        fmt(
          hs$Coverage_CI_Lo[1],
          1
        ),
        "% to ",
        fmt(
          hs$Coverage_CI_Hi[1],
          1
        ),
        "% and calibration-test p = ",
        signif(
          hs$Coverage_Binom_p[1],
          4
        ),
        ". Mean interval width = ",
        fmt(
          hs$Mean_PI_Width[1],
          3
        ),
        "."
      )
    } else {
      "Holdout calibration summary is unavailable."
    }

    tags$div(
      div(
        class = if (
          z$residual_primary_pass
        ) {
          "good"
        } else {
          "warn"
        },
        h4("14. Residual adequacy verdict"),
        tags$b(
          interpretation$status
        ),
        p(
          "Residual source: ",
          residual_source,
          ". Diagnostics based on training-validation errors can have much smaller N than classical model-fit residuals, ",
          "so test power and comparability differ across model families."
        )
      ),

      div(
        class = "db",
        h4("15. Mean bias and serial dependence"),
        p(
          interpretation$paragraphs[1]
        ),
        p(
          interpretation$paragraphs[3]
        ),
        p(
          "Ljung-Box is the primary residual-whiteness check. For ARIMA-family models, fitted AR/MA degrees of freedom are accounted for. ",
          "A non-significant result means autocorrelation was not detected through the tested lags; it does not prove independence."
        )
      ),

      div(
        class = "db",
        h4("16. Conditional variance and scale dependence"),
        p(
          interpretation$paragraphs[2]
        ),
        p(
          "Squared-residual Ljung-Box, ARCH-LM and the scale-vs-fitted LM diagnostic examine different manifestations of heteroskedasticity. ",
          "A variance failure matters especially for interval forecasts even when point RMSE remains competitive."
        )
      ),

      div(
        class = "db",
        h4("17. Residual distribution and outliers"),
        p(
          interpretation$paragraphs[4]
        ),
        p(
          "The residual screen identifies ",
          outlier_n,
          " observation(s) beyond the descriptive |z| > 3 threshold. ",
          "Such observations should be investigated, not automatically removed."
        ),
        p(
          "Jarque-Bera and Shapiro-Wilk are supporting diagnostics only. ",
          "Gaussian residuals are not required for unbiased point forecasts; normality matters mainly when analytic Gaussian uncertainty assumptions are being used."
        )
      ),

      div(
        class = "db",
        h4("18. Residual stationarity, drift, sign persistence and remaining seasonality"),
        p(
          interpretation$paragraphs[5]
        ),
        p(
          interpretation$paragraphs[6]
        ),
        p(
          "ADF and KPSS are interpreted jointly because they use opposite null hypotheses. ",
          "The runs test detects persistent sequences of over/underprediction; the residual-time Spearman test screens calibration drift; ",
          "and the month-effect test checks whether seasonal structure remains after fitting."
        )
      ),

      div(
        class = "db",
        h4("19. Final-holdout calibration"),
        p(
          coverage_txt
        ),
        p(
          interpretation$paragraphs[
            length(
              interpretation$paragraphs
            )
          ]
        ),
        p(
          "Coverage and sharpness must be considered jointly. A very wide interval can achieve high coverage without being useful, ",
          "while a narrow under-covering interval is overconfident. The Winkler score combines these aspects."
        )
      ),

      div(
        class = "info",
        tags$b("Multiplicity and interpretation: "),
        "the residual p-values are not adjusted as one large hypothesis-testing family. ",
        "HAC mean bias, Ljung-Box and ARCH-LM are treated as primary adequacy checks; distribution, runs, drift, month-effect and stationarity tests provide supporting evidence. ",
        "No single non-significant test proves model correctness."
      )
    )
  })

  output$conclusion_residual_tests_dt <- DT::renderDT({
    z <- conclusion_extended_context()

    dt_table(
      fmt_num_df(
        z$operational_residual$tests,
        5
      ),
      page_length = 20,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE,
      caption = paste0(
        "Residual tests for operational forecast model: ",
        z$operational_name
      )
    )
  }, server = FALSE)

  output$conclusion_holdout_diag_dt <- DT::renderDT({
    z <- conclusion_extended_context()

    dt_table(
      fmt_num_df(
        z$operational_holdout$summary,
        5
      ),
      page_length = 10,
      filter = "none",
      buttons = TRUE,
      scroll_x = TRUE,
      caption = paste0(
        "Final-holdout calibration diagnostics for ",
        z$operational_name
      )
    )
  }, server = FALSE)

  output$conclusion_forecast_operations_ui <- renderUI({
    z <- conclusion_extended_context()
    c <- z$base

    threshold_prob <- as.numeric(
      input$forecast_threshold_prob %||%
        0.95
    )

    cv_h_txt <- if (
      is.finite(z$cv_h_max)
    ) {
      paste0(
        "Rolling-origin horizon-specific evidence is available for ",
        z$operational_name,
        " through lead ",
        z$cv_h_max,
        "."
      )
    } else if (
      z$cv_available
    ) {
      paste0(
        "Rolling-origin horizon diagnostics exist for the classical benchmark set but not for ",
        z$operational_name,
        "."
      )
    } else {
      "Rolling-origin horizon diagnostics are not available because CV has not been run."
    }

    xreg_txt <- if (
      isTRUE(
        z$exposure$uses
      )
    ) {
      paste0(
        "The operational forecast depends on external-regressor paths. ",
        forecast_model_stored_xreg_source(
          z$operational_model,
          all_models()
        ),
        ". The path stored at fit time is used for audit consistency. ",
        "Uncertainty in those future regressors is not propagated into the displayed rainfall intervals."
      )
    } else {
      "The operational forecast does not directly depend on the selected external regressors."
    }

    tags$div(
      div(
        class = "db",
        h4("20. Future point-forecast trajectory"),
        p(
          z$operational_name,
          " is displayed for ",
          nrow(z$future),
          " future month(s). The sum of monthly point forecasts is ",
          fmt(
            z$future_total,
            2
          ),
          " and the mean monthly forecast is ",
          fmt(
            z$future_mean,
            2
          ),
          "."
        ),
        p(
          "The highest point forecast occurs in ",
          format(
            z$future_peak_date,
            "%Y-%m"
          ),
          " at ",
          fmt(
            z$future_peak,
            2
          ),
          "; the lowest occurs in ",
          format(
            z$future_trough_date,
            "%Y-%m"
          ),
          " at ",
          fmt(
            z$future_trough,
            2
          ),
          ". Average pointwise 95% interval width is ",
          fmt(
            z$average_pi_width,
            2
          ),
          "."
        ),
        p(
          "The cumulative value is the sum of point forecasts only. ",
          "Pointwise monthly lower/upper limits cannot simply be summed and called a cumulative 95% interval because forecast errors across horizons are dependent."
        )
      ),

      div(
        class = "db",
        h4("21. Forecast relative to historical climatology"),
        p(
          "Across the displayed horizon, mean forecast anomaly relative to the corresponding calendar-month historical mean is ",
          fmt(
            z$mean_anomaly,
            2
          ),
          " units (",
          fmt(
            z$mean_anomaly_pct,
            1
          ),
          "% on average where the historical mean is non-zero)."
        ),
        p(
          "This same-month comparison separates ordinary seasonal variation from an unusually wet or dry forecast. ",
          "Historical percentile placement is descriptive and does not by itself estimate a future-event probability."
        )
      ),

      div(
        class = if (
          z$threshold_point_n > 0L ||
          z$threshold_pi_n > 0L
        ) {
          "warn"
        } else {
          "db"
        },
        h4("22. Historical threshold context"),
        p(
          "Using the historical ",
          round(
            100 *
              threshold_prob
          ),
          "th percentile, ",
          z$threshold_point_n,
          " month(s) have point forecasts above the threshold, ",
          z$threshold_pi_n,
          " month(s) have a 95% interval reaching it, and ",
          z$threshold_full_n,
          " month(s) have the entire 95% interval above it."
        ),
        p(
          "These are threshold flags, not exceedance probabilities. ",
          "Probability of rare rainfall extremes requires a forecast distribution/tail model specifically calibrated for that objective."
        )
      ),

      div(
        class = if (
          z$agreement_pass
        ) {
          "db"
        } else {
          "warn"
        },
        h4("23. Cross-model specification uncertainty"),
        p(
          "Among standalone candidate models, ",
          z$disagreement_high_n,
          " horizon(s) are classified as high disagreement and ",
          z$disagreement_moderate_n,
          " as moderate disagreement. Maximum forecast range relative to the standalone-model median is ",
          fmt(
            z$max_disagreement_pct,
            1
          ),
          "%."
        ),
        p(
          "Cross-model spread is deliberately not labelled a prediction interval. ",
          "It measures sensitivity to fitted model specification; a narrow interval from one model can coexist with substantial disagreement across plausible models."
        )
      ),

      div(
        class = "db",
        h4("24. Forecast-horizon reliability"),
        p(
          cv_h_txt
        ),
        p(
          "Longer-horizon forecasts should not inherit short-horizon accuracy claims automatically. ",
          "Where rolling-CV error by lead is available, it is the preferred evidence for how reliability changes with horizon."
        )
      ),

      div(
        class = if (
          isTRUE(
            z$exposure$uses
          )
        ) {
          "warn"
        } else {
          "db"
        },
        h4("25. Forecast-time assumptions and external drivers"),
        p(
          xreg_txt
        ),
        p(
          "The current interval method is ",
          forecast_interval_method(),
          ". Rainfall point forecasts are constrained to non-negative values where applicable. ",
          "That constraint is physically sensible but changes the forecast-error distribution near zero and should be remembered when interpreting bias and interval behaviour."
        )
      ),

      div(
        class = "info",
        tags$b("Operational interpretation: "),
        "future forecasts are conditional statements under the fitted model, the historical training regime and any supplied/extrapolated covariate paths. ",
        "They are not deterministic future rainfall observations."
      )
    )
  })

  output$conclusion_forecast_dt <- DT::renderDT({
    z <- conclusion_extended_context()

    d <- z$future |>
      left_join(
        z$risk |>
          select(
            Horizon,
            Threshold_Status
          ),
        by = "Horizon"
      ) |>
      transmute(
        Horizon,
        Date = format(
          Date,
          "%Y-%m"
        ),
        Month,
        Forecast,
        Lo95,
        Hi95,
        PI_Width,
        Cumulative_Point_Forecast,
        Historical_Mean,
        Climatology_Anomaly,
        Climatology_Anomaly_pct,
        Forecast_Historical_Percentile,
        Threshold_Status
      )

    dt_table(
      fmt_num_df(
        d,
        4
      ),
      page_length = 18,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE,
      caption = paste0(
        "Future conclusion audit for operational model: ",
        z$operational_name
      )
    )
  }, server = FALSE)

  output$conclusion_agreement_dt <- DT::renderDT({
    z <- conclusion_extended_context()

    d <- z$agreement |>
      transmute(
        Horizon,
        Date = format(
          Date,
          "%Y-%m"
        ),
        Models,
        Median,
        IQR,
        Minimum,
        Model_Minimum,
        Maximum,
        Model_Maximum,
        Range,
        Range_vs_Median_pct,
        Selected_Model,
        Selected_Forecast,
        Selected_minus_Median,
        Selected_vs_Median_pct,
        Disagreement
      )

    w <- dt_table(
      fmt_num_df(
        d,
        4
      ),
      page_length = 18,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE
    )

    DT::formatStyle(
      w,
      "Disagreement",
      fontWeight = "bold",
      backgroundColor = DT::styleEqual(
        c(
          "Low",
          "Moderate",
          "High",
          "Unavailable"
        ),
        c(
          "#dcfce7",
          "#fef3c7",
          "#fee2e2",
          "#f1f5f9"
        )
      )
    )
  }, server = FALSE)

  output$conclusion_assumptions_dt <- DT::renderDT({
    dt_table(
      forecast_assumptions_data(),
      page_length = 25,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE,
      caption = "Forecast-time assumptions associated with the operational model."
    )
  }, server = FALSE)

  output$conclusion_limitations_ui <- renderUI({
    z <- conclusion_extended_context()
    c <- z$base

    tags$div(
      div(
        class = "warn",
        h4("26. Scope of evidence"),
        p(
          "The final holdout contains ",
          nrow(rv$test),
          " month(s). A single terminal path cannot establish universal model superiority, ",
          "especially when leading RMSE values are close. Rolling-origin evidence should therefore carry substantial weight in operational selection."
        )
      ),

      div(
        class = "db",
        h4("27. Statistical-testing limitations"),
        p(
          "Statistical significance is not practical importance. Non-significance is not proof of no effect. ",
          "Most residual diagnostic p-values are intentionally not pooled into one multiple-testing family because they test different adequacy domains; ",
          "month-pair comparisons are Holm-adjusted because they constitute a clearly defined family of 66 comparisons."
        ),
        p(
          "The year-block bootstrap preserves dependence among months within a year but assumes sampled years are sufficiently exchangeable; ",
          "it does not explicitly preserve serial dependence across adjacent years. For strongly autocorrelated annual regimes, a multi-year moving/stationary bootstrap would be a stronger sensitivity analysis."
        )
      ),

      div(
        class = "db",
        h4("28. Trend and structural-break limitations"),
        p(
          "Spearman, Theil-Sen and HAC linear slopes summarize historical change using different assumptions. ",
          "Pettitt supplies an exploratory single-change-point screen whose nominal p-value is sensitive to serial dependence. ",
          "None of these analyses identifies a causal climate mechanism."
        )
      ),

      div(
        class = "db",
        h4("29. Model-specification limitations"),
        p(
          "Every forecasting model is conditional on its functional form, transformation, seasonal representation and training regime. ",
          "Cross-model disagreement helps expose specification sensitivity but is not a calibrated uncertainty distribution."
        ),
        p(
          "Automatic model selection can optimize within the candidate family but does not guarantee that the family itself is adequate. ",
          "Model equations and fitted numerical parameters should therefore be interpreted together with residual and out-of-sample evidence."
        )
      ),

      div(
        class = "db",
        h4("30. External-regressor limitations"),
        p(
          "Association with rainfall—even after month/trend adjustment—does not establish causality. ",
          "Future covariates may be unknown, forecast with error or subject to scenario uncertainty. ",
          "The current rainfall intervals do not propagate that covariate uncertainty."
        )
      ),

      div(
        class = "db",
        h4("31. Probabilistic-forecast limitations"),
        p(
          "The displayed 95% intervals are marginal horizon-specific intervals. ",
          "They do not provide a joint path probability and should not be summed to obtain a cumulative 95% rainfall interval."
        ),
        p(
          "Empirical holdout coverage is itself uncertain when the holdout is short; the exact binomial confidence interval is therefore reported. ",
          "Calibration should be re-audited as new observations arrive."
        )
      ),

      div(
        class = "db",
        h4("32. Extreme-rainfall limitations"),
        p(
          "Central-error metrics, ordinary residual diagnostics and 95% intervals are not substitutes for extreme-value validation. ",
          "A forecast system intended for flood warning, design return levels or rare-event probabilities needs dedicated POT/GPD or GEV-style modelling, threshold diagnostics, and potentially declustering/non-stationary tail covariates."
        )
      ),

      div(
        class = "db",
        h4("33. Deep-learning validation limitations"),
        p(
          "Torch RNN/GRU/LSTM models use mini-batch AdamW, early stopping, leakage-safe scaling and validation-calibrated intervals. ",
          if (
            is.null(rv$deep_cv) ||
            is.null(rv$deep) ||
            !identical(
              rv$deep_cv$config_signature %||% "",
              rv$deep$config_signature %||% ""
            )
          ) {
            "The dedicated deep rolling-origin audit has not been run, so temporal generalization remains weakly established. "
          } else {
            "A dedicated training-only deep rolling-origin audit is available, but it evaluates the configured architecture rather than performing fully nested hyperparameter selection. "
          },
          "A deep model should therefore require a larger and reproducible performance margin before its extra complexity is considered operationally justified."
        )
      ),

      div(
        class = "db",
        h4("34. Operational monitoring and model lifecycle"),
        p(
          "Forecast quality is not a permanent property. Changes in climate regime, station instrumentation, data processing, external-regressor availability or operational objectives can degrade a previously successful model."
        ),
        p(
          "Monitoring should distinguish random short-term error from persistent degradation. ",
          "Sustained baseline-skill loss, bias, under-coverage, residual dependence or model-ranking changes should trigger investigation and model reselection."
        )
      ),

      div(
        class = z$operational_class,
        h4("35. Final decision statement"),
        tags$b(
          z$operational_status
        ),
        p(
          "Evidence maturity: ",
          tags$b(
            z$evidence_maturity
          ),
          ". The prioritized table below converts the statistical findings into concrete actions."
        )
      )
    )
  })

  output$conclusion_actions_dt <- DT::renderDT({
    x <- conclusion_actions_data()

    w <- dt_table(
      x,
      page_length = 20,
      filter = "top",
      buttons = TRUE,
      scroll_x = TRUE,
      caption = paste0(
        "Prioritized action plan for operational model: ",
        conclusion_extended_context()$
          operational_name
      )
    )

    DT::formatStyle(
      w,
      "Priority",
      fontWeight = "bold",
      backgroundColor = DT::styleEqual(
        c(
          "1 — Critical",
          "2 — High",
          "3 — Medium",
          "4 — Objective dependent",
          "5 — Ongoing"
        ),
        c(
          "#fee2e2",
          "#fef3c7",
          "#dbeafe",
          "#f1f5f9",
          "#dcfce7"
        )
      )
    )
  }, server = FALSE)

  # --------------------------------------------------------------------------
  # Downloads
  # --------------------------------------------------------------------------
  output$download_selected_forecast <- downloadHandler(
    filename = function() {
      paste0(
        "rainfall_selected_forecast_",
        gsub(
          "[^A-Za-z0-9_-]+",
          "_",
          selected_forecast_model()$name
        ),
        "_",
        Sys.Date(),
        ".csv"
      )
    },
    content = function(file) {
      d <- selected_future_forecast_data()
      d$Date <- format(
        d$Date,
        "%Y-%m-%d"
      )
      write.csv(
        d,
        file,
        row.names = FALSE
      )
    }
  )

  output$download_test <- downloadHandler(
    filename = function() paste0("rainfall_test_predictions_detailed_", Sys.Date(), ".csv"),
    content = function(file) {
      write.csv(test_forecast_data(), file, row.names = FALSE)
    }
  )

  output$download_future <- downloadHandler(
    filename = function() paste0("rainfall_future_forecasts_detailed_", Sys.Date(), ".csv"),
    content = function(file) {
      write.csv(future_forecast_data(), file, row.names = FALSE)
    }
  )

  output$download_report <- downloadHandler(
    filename = function() paste0("rainfall_model_report_", Sys.Date(), ".md"),
    content = function(file) {
      tab <- comparison_data()
      stat <- rv$stats

      quality_tab <- data_quality_table(rv$df, rv$target, rv$external)
      split_tab <- split_summary_table(rv$train, rv$test, rv$target)
      monthly_tab <- monthly_climatology_table(rv$df, rv$target)
      annual_tab <- annual_summary_table(rv$df, rv$target)
      reg_tab <- external_regressor_table(rv$df, rv$target, rv$external)
      extreme_tab <- extreme_events_table(rv$df, rv$target, n_top = min(10L, nrow(rv$df)))

      md_from_df <- function(x, digits = 3) {
        x <- fmt_num_df(x, digits)
        x[] <- lapply(x, function(z) {
          z <- as.character(z)
          gsub("\\|", "\\\\|", z)
        })
        header <- paste0("| ", paste(names(x), collapse = " | "), " |")
        sep <- paste0("|", paste(rep("---", ncol(x)), collapse = "|"), "|")
        body <- apply(x, 1, function(r) paste0("| ", paste(r, collapse = " | "), " |"))
        c(header, sep, body)
      }

      lines <- c(
        "# Rainfall Forecasting Report",
        "",
        paste0("Generated: ", Sys.time()),
        paste0(
          "Data source: ",
          if (identical(input$data_source, "sample")) {
            "Generated sample data"
          } else {
            paste0(
              source_file_type(input$data_file),
              " — ",
              input$data_file$name %||% "uploaded file",
              if (
                source_file_extension(input$data_file) %in% c("xlsx", "xls")
              ) {
                paste0(
                  " — worksheet: ",
                  input$excel_sheet %||% "first worksheet"
                )
              } else ""
            )
          }
        ),
        paste0("Target: ", rv$target),
        paste0(
          "Selected external regressors: ",
          if (length(rv$external)) paste(rv$external, collapse = ", ") else "none"
        ),
        paste0(
          "External-regressor fallback: ",
          fallback_strategy_label(input$xreg_fallback_strategy)
        ),
        paste0(
          "Applied data configuration current: ",
          if (isTRUE(applied_configuration_current())) "yes" else "no"
        ),
        paste0("Observations: ", nrow(rv$df)),
        paste0("Training months: ", nrow(rv$train)),
        paste0("Held-out test months: ", nrow(rv$test)),
        paste0("Future horizon: ", input$future_h),
        "",
        "## Statistical diagnostics",
        "",
        paste0("- STL seasonality strength: ", fmt(stat$Season_strength, 3)),
        paste0("- STL trend strength: ", fmt(stat$Trend_strength, 3)),
        paste0("- Friedman month-effect p-value: ", signif(stat$Friedman_p, 4)),
        paste0("- Friedman Kendall's W: ", fmt(stat$Friedman_KendallW, 3)),
        paste0("- Kruskal-Wallis month p-value (unblocked sensitivity): ", signif(stat$Kruskal_p, 4)),
        paste0("- Annual Spearman trend p-value: ", signif(stat$Annual_trend_p, 4)),
        paste0("- 95th percentile: ", fmt(stat$P95, 2)),
        paste0("- 99th percentile: ", fmt(stat$P99, 2)),
        "",
        "## Data quality",
        "",
        md_from_df(quality_tab),
        "",
        "## Training / final holdout split",
        "",
        md_from_df(split_tab),
        "",
        "## Monthly climatology",
        "",
        md_from_df(monthly_tab),
        "",
        "## Annual summary",
        "",
        md_from_df(annual_tab),
        "",
        "## External-regressor diagnostics",
        "",
        md_from_df(reg_tab),
        "",
        "## Most extreme months",
        "",
        md_from_df(extreme_tab),
        "",
        "## Advanced statistical diagnostics",
        "",
        "### Statistical overview",
        "",
        md_from_df(stats_overview_data()),
        "",
        "### Monthly climatology with block-bootstrap intervals",
        "",
        md_from_df(rv$stats_detail$monthly),
        "",
        "### Annual trend and change diagnostics",
        "",
        md_from_df(rv$stats_detail$annual_trend$table),
        "",
        "### Stationarity tests",
        "",
        md_from_df(rv$stats_detail$stationarity$tests),
        "",
        "### Differencing recommendations",
        "",
        md_from_df(rv$stats_detail$stationarity$differencing),
        "",
        "### Threshold exceedance diagnostics",
        "",
        md_from_df(rv$stats_detail$extremes),
        "",
        "### External association diagnostics",
        "",
        md_from_df(rv$stats_detail$external$table),
        "",
        "## Holdout model comparison",
        "",
        "| Model | RMSE | MAE | MASE | sMAPE | WAPE | R2 | 95% coverage | Validation RMSE |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|"
      )

      for (i in seq_len(nrow(tab))) {
        x <- tab[i, ]
        lines <- c(
          lines,
          paste0(
            "| ", x$Model,
            " | ", fmt(x$RMSE, 3),
            " | ", fmt(x$MAE, 3),
            " | ", fmt(x$MASE, 3),
            " | ", fmt(x$sMAPE, 2),
            " | ", fmt(x$WAPE, 2),
            " | ", fmt(x$R2, 3),
            " | ", fmt(x$Coverage, 1),
            " | ", fmt(x$Validation_RMSE, 3), " |"
          )
        )
      }

      cc <- conclusion_context()
      cz <- conclusion_extended_context()
      evidence_tab <- conclusion_evidence_data()
      readiness_tab <- conclusion_readiness_data()
      actions_tab <- conclusion_actions_data()

      selected_fc_report <- selected_future_forecast_data()
      selected_fc_report$Date <- format(
        selected_fc_report$Date,
        "%Y-%m"
      )

      forecast_consensus_report <-
        forecast_consensus_data()$summary

      forecast_consensus_report$Date <- format(
        forecast_consensus_report$Date,
        "%Y-%m"
      )

      lines <- c(
        lines,
        "",
        "## Forecast decision workspace",
        "",
        paste0(
          "- Forecast model selected in Forecast tab: ",
          selected_forecast_model()$name
        ),
        paste0(
          "- Displayed forecast horizon: ",
          forecast_display_h(),
          " months"
        ),
        paste0(
          "- Interval method: ",
          forecast_interval_method()
        ),
        paste0(
          "- Historical threshold: ",
          round(
            100 *
              as.numeric(
                input$forecast_threshold_prob %||% 0.95
              )
          ),
          "th percentile"
        ),
        "",
        "### Selected model mathematical form",
        "",
        paste0(
          "Symbolic and fitted numerical model equations are rendered with MathJax in the Shiny interface. ",
          "Numerical coefficients use the full-data refit that generates the future forecast whenever available. ",
          "Selected model: ",
          selected_forecast_model()$name,
          "."
        ),
        "",
        "### Selected future forecast",
        "",
        md_from_df(selected_fc_report),
        "",
        "### Calendar-period forecast summary",
        "",
        md_from_df(forecast_period_summary_data()),
        "",
        "### Cross-model forecast agreement",
        "",
        md_from_df(forecast_consensus_report),
        "",
        "### Forecast assumptions",
        "",
        md_from_df(forecast_assumptions_data()),
        "",
        "### Horizon-specific rolling-CV reliability",
        "",
        md_from_df(
          if (nrow(forecast_cv_horizon_data())) {
            forecast_cv_horizon_data()
          } else {
            data.frame(Note = "Rolling-origin CV has not been run.")
          }
        ),
        "",
        "### Future external-regressor path",
        "",
        md_from_df(selected_forecast_xreg_data())
      )

      lines <- c(
        lines,
        "",
        "## Comprehensive conclusion",
        "",
        paste0(
          "**Operational forecast status: ",
          cz$operational_status,
          "**"
        ),
        paste0(
          "**Evidence maturity: ",
          cz$evidence_maturity,
          "**"
        ),
        "",
        "### 1. Decision synthesis",
        "",
        paste0(
          "- Operational forecast model: ",
          cz$operational_name
        ),
        paste0(
          "- Final-holdout RMSE winner: ",
          cc$best_name
        ),
        paste0(
          "- Operational holdout rank: ",
          cz$operational_row$Rank[1]
        ),
        paste0(
          "- Operational RMSE: ",
          fmt(
            cz$operational_row$RMSE[1],
            3
          )
        ),
        paste0(
          "- Operational MAE: ",
          fmt(
            cz$operational_row$MAE[1],
            3
          )
        ),
        paste0(
          "- RMSE skill vs seasonal naive: ",
          fmt(
            cz$operational_skill,
            2
          ),
          "%"
        ),
        paste0(
          "- MASE / RMSSE: ",
          fmt(
            cz$operational_row$MASE[1],
            3
          ),
          " / ",
          fmt(
            cz$operational_row$RMSSE[1],
            3
          )
        ),
        paste0(
          "- sMAPE / WAPE: ",
          fmt(
            cz$operational_row$sMAPE[1],
            2
          ),
          "% / ",
          fmt(
            cz$operational_row$WAPE[1],
            2
          ),
          "%"
        ),
        paste0(
          "- Signed bias: ",
          fmt(
            cz$operational_row$Bias[1],
            3
          )
        ),
        paste0(
          "- Runner-up holdout RMSE gap: ",
          fmt(
            cc$runner_gap_pct,
            2
          ),
          "%"
        ),
        "",
        cz$model_selection_txt,
        "",
        "### 2. Data provenance, integrity and evaluation design",
        "",
        paste0(
          "- Data source: ",
          cz$source_txt
        ),
        paste0(
          "- Target: ",
          rv$target
        ),
        paste0(
          "- Observations: ",
          nrow(rv$df),
          " monthly rows from ",
          format(
            min(rv$df$date),
            "%Y-%m"
          ),
          " through ",
          format(
            max(rv$df$date),
            "%Y-%m"
          )
        ),
        paste0(
          "- Complete calendar years: ",
          cz$complete_years
        ),
        paste0(
          "- Training / final holdout months: ",
          nrow(rv$train),
          " / ",
          nrow(rv$test)
        ),
        paste0(
          "- Data-quality audit: ",
          cc$fail_n,
          " FAIL; ",
          cc$warn_n,
          " WARN"
        ),
        paste0(
          "- Applied configuration current: ",
          if (
            cz$config_current
          ) {
            "yes"
          } else {
            "no"
          }
        ),
        "",
        "The final holdout is excluded from model fitting and ensemble-weight estimation. ",
        "Rolling-origin CV is training-only. Target-derived diagnostic features are not used as unavailable future information. ",
        "These safeguards reduce optimistic leakage but do not eliminate uncertainty caused by a short final holdout or regime change.",
        "",
        "### 3. Seasonal structure and climatology",
        "",
        paste0("- ", cc$season_txt),
        paste0(
          "- Wettest same-month historical mean: ",
          cz$wettest_month,
          " = ",
          fmt(
            cz$wettest_mean,
            3
          )
        ),
        paste0(
          "- Driest same-month historical mean: ",
          cz$driest_month,
          " = ",
          fmt(
            cz$driest_mean,
            3
          )
        ),
        paste0(
          "- Holm-significant paired month comparisons: ",
          cz$pairwise_sig_n
        ),
        paste0(
          "- Dominant spectral period: ",
          fmt(
            cz$dominant_period,
            2
          ),
          " months"
        ),
        "",
        "The Friedman test is the preferred blocked month-effect test when sufficient complete years exist. ",
        "Pairwise month comparisons are Holm-adjusted; the signed-rank location-shift interpretation is strongest when paired differences are reasonably symmetric. ",
        "Whole-year bootstrap climatology intervals preserve within-year seasonality but do not explicitly preserve dependence between adjacent years.",
        "",
        "### 4. Trend, change and stationarity",
        "",
        paste0("- ", cc$trend_txt),
        paste0("- ", cc$stationarity_txt),
        "",
        "Annual trend inference uses complete years only. Theil-Sen provides a robust slope magnitude and the HAC linear slope is a serial-dependence sensitivity analysis. ",
        "Pettitt is an exploratory single-change-point screen; its approximate p-value can be affected by serial dependence and it does not identify a causal mechanism. ",
        "Stationarity diagnostics describe historical transformed behaviour and cannot guarantee future stability.",
        "",
        "### 5. Distribution, intermittency and extremes",
        "",
        paste0("- ", cc$tail_txt),
        "",
        "RMSE emphasizes large errors, MAE is less dominated by isolated extremes, MASE/RMSSE assess scale-free performance relative to seasonal scaling, ",
        "and sMAPE/WAPE are preferred to ordinary MAPE when zero or near-zero rainfall occurs. ",
        "Central forecast metrics and ordinary 95% intervals are not evidence of adequate rare-event modelling; flood-risk or return-level objectives require dedicated EVT analysis.",
        "",
        "### 6. External regressors",
        "",
        paste0("- ", cc$reg_txt),
        "",
        "Association does not establish causality. Forecast usefulness also depends on whether covariates are observable or forecastable at the real forecast origin. ",
        "When future external variables are extrapolated or supplied as one scenario, rainfall prediction intervals remain conditional on that path and do not include covariate-scenario uncertainty.",
        "",
        "### 7. Model comparison and validation",
        "",
        md_from_df(model_decision_data()),
        "",
        paste0("- ", cc$cv_txt),
        paste0("- ", cc$ensemble_txt),
        paste0("- ", cc$deep_txt),
        "",
        "The final holdout should audit a selection process rather than become another tuning set. ",
        "Multi-origin rolling validation is therefore stronger evidence of model stability than a small advantage on one terminal holdout episode. ",
        "Non-classical models that are not included in the current rolling-CV routine require equivalent nested/multi-origin validation before their added complexity is considered fully supported.",
        "",
        "### 8. Residual adequacy",
        "",
        paste0(
          "- Operational residual source: ",
          if (
            nrow(
              cz$operational_residual$summary
            )
          ) {
            cz$operational_residual$
              summary$
              Residual_Source[1]
          } else {
            "unavailable"
          }
        ),
        paste0(
          "- HAC residual-mean p: ",
          signif(
            cz$op_bias_p,
            4
          )
        ),
        paste0(
          "- Ljung-Box p: ",
          signif(
            cz$op_lb_p,
            4
          )
        ),
        paste0(
          "- ARCH-LM p: ",
          signif(
            cz$op_arch_p,
            4
          )
        ),
        paste0(
          "- Jarque-Bera / Shapiro p: ",
          signif(
            cz$op_jb_p,
            4
          ),
          " / ",
          signif(
            cz$op_shapiro_p,
            4
          )
        ),
        paste0(
          "- Residual ADF / KPSS p: ",
          signif(
            cz$op_resid_adf_p,
            4
          ),
          " / ",
          signif(
            cz$op_resid_kpss_p,
            4
          )
        ),
        paste0(
          "- Runs / residual-drift / month-effect p: ",
          signif(
            cz$op_runs_p,
            4
          ),
          " / ",
          signif(
            cz$op_resid_trend_p,
            4
          ),
          " / ",
          signif(
            cz$op_resid_month_p,
            4
          )
        ),
        "",
        md_from_df(
          cz$operational_residual$tests
        ),
        "",
        "HAC mean bias, Ljung-Box and ARCH-LM are treated as the primary adequacy checks. ",
        "Distribution, stationarity, sign-run, drift and remaining-seasonality tests are supporting diagnostics. ",
        "A non-significant test means a violation was not detected at the configured alpha; it does not prove model correctness.",
        "",
        "### 9. Holdout uncertainty calibration",
        "",
        paste0(
          "- Observed 95% coverage: ",
          fmt(
            cz$op_coverage,
            2
          ),
          "%"
        ),
        paste0(
          "- Exact binomial 95% coverage CI: ",
          fmt(
            cz$coverage_ci_lo,
            2
          ),
          "% to ",
          fmt(
            cz$coverage_ci_hi,
            2
          ),
          "%"
        ),
        paste0(
          "- Exact coverage-calibration p: ",
          signif(
            cz$coverage_binom_p,
            4
          )
        ),
        "",
        md_from_df(
          cz$operational_holdout$summary
        ),
        "",
        "Coverage measures calibration and interval width measures sharpness. ",
        "A very wide interval can cover frequently while remaining operationally uninformative; a narrow interval that under-covers is overconfident. ",
        "A short holdout makes empirical coverage noisy, which is why the exact binomial interval is retained.",
        "",
        "### 10. Future forecast implications",
        "",
        paste0(
          "- Operational model: ",
          cz$operational_name
        ),
        paste0(
          "- Displayed horizon: ",
          nrow(cz$future),
          " month(s)"
        ),
        paste0(
          "- Sum of monthly point forecasts: ",
          fmt(
            cz$future_total,
            3
          )
        ),
        paste0(
          "- Mean monthly point forecast: ",
          fmt(
            cz$future_mean,
            3
          )
        ),
        paste0(
          "- Peak: ",
          format(
            cz$future_peak_date,
            "%Y-%m"
          ),
          " = ",
          fmt(
            cz$future_peak,
            3
          )
        ),
        paste0(
          "- Trough: ",
          format(
            cz$future_trough_date,
            "%Y-%m"
          ),
          " = ",
          fmt(
            cz$future_trough,
            3
          )
        ),
        paste0(
          "- Mean same-month climatology anomaly: ",
          fmt(
            cz$mean_anomaly,
            3
          ),
          " (",
          fmt(
            cz$mean_anomaly_pct,
            2
          ),
          "%)"
        ),
        paste0(
          "- Average pointwise 95% interval width: ",
          fmt(
            cz$average_pi_width,
            3
          )
        ),
        paste0(
          "- Historical-threshold flags: ",
          cz$threshold_point_n,
          " point forecast(s) above; ",
          cz$threshold_pi_n,
          " interval(s) reach threshold; ",
          cz$threshold_full_n,
          " interval(s) fully above"
        ),
        "",
        "The cumulative point total is not a cumulative 95% interval. Horizon errors are dependent, so monthly interval limits cannot be summed to create a valid joint-path interval. ",
        "Historical threshold flags and percentiles are descriptive comparisons, not exceedance probabilities.",
        "",
        "### 11. Model disagreement and horizon reliability",
        "",
        paste0(
          "- High / moderate disagreement horizons: ",
          cz$disagreement_high_n,
          " / ",
          cz$disagreement_moderate_n
        ),
        paste0(
          "- Maximum standalone-model range relative to median: ",
          fmt(
            cz$max_disagreement_pct,
            2
          ),
          "%"
        ),
        paste0(
          "- Operational-model rolling-CV horizon evidence through lead: ",
          fmt(
            cz$cv_h_max,
            0
          )
        ),
        "",
        md_from_df(
          cz$agreement
        ),
        "",
        "Cross-model spread measures specification sensitivity rather than calibrated probabilistic uncertainty. ",
        "Where available, horizon-specific rolling-CV error is the preferred evidence for degradation with forecast lead.",
        "",
        "### 12. Forecast-time assumptions",
        "",
        md_from_df(
          forecast_assumptions_data()
        ),
        "",
        "Future external-regressor uncertainty is not propagated. Rainfall point forecasts are clipped at zero where applicable, ",
        "which is physically sensible but changes the near-zero error distribution and should be remembered when interpreting bias and calibration.",
        "",
        "### 13. Readiness matrix",
        "",
        md_from_df(readiness_tab),
        "",
        "### 14. Prioritized action plan",
        "",
        md_from_df(actions_tab),
        "",
        "### 15. Comprehensive evidence matrix",
        "",
        md_from_df(evidence_tab),
        "",
        "## Methodological safeguards",
        "",
        "- Target-derived lag/rolling features are diagnostic only and are not used as unavailable future regressors.",
        "- Ensemble weights are estimated only on the training-validation window.",
        "- Test data are held out from model fitting and ensemble-weight estimation.",
        paste0(
          "- Seasonal-naive backend: ",
          if (HAS_RW_MODEL) "forecast::rw_model()." else "forecast::snaive() compatibility mode."
        ),
        "- Deep-learning scaling is estimated from each training history only.",
        "- Deep-learning intervals are validation-calibrated split-conformal-style intervals.",
        "- MAPE is not used as the primary rainfall metric because zeros make it unstable.",
        "",
        "## Caveats",
        "",
        "- A single holdout split does not establish statistical superiority.",
        "- Exogenous associations are not causal effects.",
        "- Future exogenous scenarios carry uncertainty that should be propagated where possible.",
        "- Extreme rainfall risk requires dedicated tail modelling."
      )

      if (!is.null(rv$cv)) {
        lines <- c(
          lines,
          "",
          "## Training-only rolling-origin CV",
          "",
          paste(capture.output(print(rv$cv$summary)), collapse = "\n")
        )
      }

      writeLines(lines, file)
    }
  )

  # --------------------------------------------------------------------------
  # Focused deep-learning application: additional scientific outputs
  # --------------------------------------------------------------------------
  deep_baseline_data <- reactive({
    req(rv$deep)

    deep_metric <- function(name) {
      value <- rv$deep$metrics[[name]]
      if (is.null(value) || !length(value)) NA_real_ else as.numeric(value[1])
    }

    baseline <- rv$benchmarks$SNaive %||% NULL
    baseline_metric <- function(name) {
      if (is.null(baseline)) return(NA_real_)
      value <- baseline$metrics[[name]]
      if (is.null(value) || !length(value)) NA_real_ else as.numeric(value[1])
    }

    deep_rmse <- deep_metric("RMSE")
    baseline_rmse <- baseline_metric("RMSE")
    skill <- if (
      is.finite(deep_rmse) && is.finite(baseline_rmse) && baseline_rmse > 0
    ) {
      100 * (1 - deep_rmse / baseline_rmse)
    } else {
      NA_real_
    }

    data.frame(
      Model = c(rv$deep$name, "Seasonal naive benchmark"),
      RMSE = c(deep_rmse, baseline_rmse),
      MAE = c(deep_metric("MAE"), baseline_metric("MAE")),
      MASE = c(deep_metric("MASE"), baseline_metric("MASE")),
      sMAPE = c(deep_metric("sMAPE"), baseline_metric("sMAPE")),
      Bias = c(deep_metric("Bias"), baseline_metric("Bias")),
      RMSE_skill_vs_SNaive_pct = c(skill, 0),
      stringsAsFactors = FALSE,
      check.names = FALSE
    )
  })

  output$deep_baseline_table <- renderTable({
    fmt_num_df(deep_baseline_data(), 4)
  }, digits = 4, striped = TRUE, bordered = TRUE, spacing = "xs")

  output$deep_occurrence_plot <- renderPlot({
    req(rv$deep, rv$test, rv$target)

    threshold <- as.numeric(rv$deep$wet_threshold %||% 1)
    actual_wet <- rv$test[[rv$target]] >= threshold
    probability <- as.numeric(rv$deep$wet_probability_test)
    predicted_amount <- as.numeric(rv$deep$pred_test)

    if (length(probability) < length(actual_wet)) {
      probability <- c(
        probability,
        rep(NA_real_, length(actual_wet) - length(probability))
      )
    }

    predicted_wet <- ifelse(
      is.finite(probability[seq_along(actual_wet)]),
      probability[seq_along(actual_wet)] >= 0.5,
      predicted_amount[seq_along(actual_wet)] >= threshold
    )

    d <- as.data.frame(
      table(
        Observed = factor(
          ifelse(actual_wet, "Wet", "Dry"),
          levels = c("Wet", "Dry")
        ),
        Predicted = factor(
          ifelse(predicted_wet, "Wet", "Dry"),
          levels = c("Wet", "Dry")
        )
      ),
      stringsAsFactors = FALSE
    )

    ggplot(d, aes(Predicted, Observed, fill = Freq)) +
      geom_tile(colour = "white", linewidth = 1.2) +
      geom_text(aes(label = Freq), size = 6, fontface = "bold") +
      scale_fill_gradient(low = "#ecfeff", high = "#0f766e") +
      coord_equal() +
      labs(
        title = "Wet/dry holdout confusion matrix",
        subtitle = paste0(
          "Wet threshold = ", fmt(threshold, 2),
          "; probability decision threshold = 0.50"
        ),
        fill = "Months"
      ) +
      theme_minimal(base_size = 12) +
      theme(panel.grid = element_blank())
  })

  deep_residual_bundle <- reactive({
    req(rv$deep, rv$test, rv$target)

    actual <- as.numeric(rv$test[[rv$target]])
    fitted <- as.numeric(rv$deep$pred_test)
    dates <- as.Date(rv$test$date)
    n_common <- min(length(actual), length(fitted), length(dates))
    validate(need(n_common >= 2L, "At least two holdout residuals are required."))

    d <- data.frame(
      Date = dates[seq_len(n_common)],
      Actual = actual[seq_len(n_common)],
      Fitted = fitted[seq_len(n_common)],
      stringsAsFactors = FALSE
    )
    d$Residual <- d$Actual - d$Fitted
    d <- d[
      is.finite(d$Actual) & is.finite(d$Fitted) & is.finite(d$Residual),
      , drop = FALSE
    ]
    validate(need(nrow(d) >= 2L, "Finite holdout residuals are unavailable."))

    residual <- d$Residual
    n_residual <- length(residual)
    alpha <- 0.05
    mean_test <- if (n_residual >= 2L && stats::sd(residual) > 0) {
      tryCatch(stats::t.test(residual, mu = 0), error = function(e) NULL)
    } else {
      NULL
    }

    lb_lag <- if (n_residual >= 4L) {
      min(12L, max(1L, floor(n_residual / 3L)), n_residual - 1L)
    } else {
      NA_integer_
    }
    lb_test <- if (is.finite(lb_lag)) {
      tryCatch(
        stats::Box.test(residual, lag = lb_lag, type = "Ljung-Box", fitdf = 0),
        error = function(e) NULL
      )
    } else {
      NULL
    }

    shapiro_test <- if (
      n_residual >= 3L && n_residual <= 5000L &&
        length(unique(residual)) >= 3L
    ) {
      tryCatch(stats::shapiro.test(residual), error = function(e) NULL)
    } else {
      NULL
    }

    arch_lag <- if (n_residual >= 8L) {
      min(6L, max(1L, floor(n_residual / 5L)))
    } else {
      NA_integer_
    }
    arch_stat <- arch_p <- NA_real_
    if (is.finite(arch_lag) && n_residual > arch_lag + 2L) {
      sq <- residual^2
      response_index <- seq.int(arch_lag + 1L, n_residual)
      arch_data <- data.frame(y = sq[response_index])
      for (j in seq_len(arch_lag)) {
        arch_data[[paste0("lag", j)]] <- sq[response_index - j]
      }
      arch_fit <- tryCatch(
        stats::lm(y ~ ., data = arch_data),
        error = function(e) NULL
      )
      if (!is.null(arch_fit)) {
        arch_r2 <- summary(arch_fit)$r.squared
        arch_stat <- nrow(arch_data) * arch_r2
        arch_p <- stats::pchisq(arch_stat, df = arch_lag, lower.tail = FALSE)
      }
    }

    variance_stat <- variance_p <- NA_real_
    if (n_residual >= 6L && length(unique(d$Fitted)) >= 3L) {
      variance_fit <- tryCatch(
        stats::lm(I(Residual^2) ~ Fitted, data = d),
        error = function(e) NULL
      )
      if (!is.null(variance_fit)) {
        variance_r2 <- summary(variance_fit)$r.squared
        variance_stat <- n_residual * variance_r2
        variance_p <- stats::pchisq(variance_stat, df = 1L, lower.tail = FALSE)
      }
    }

    lag1 <- if (n_residual >= 3L) {
      suppressWarnings(stats::cor(residual[-n_residual], residual[-1L]))
    } else {
      NA_real_
    }
    dw_ratio <- if (sum(residual^2) > 0) {
      sum(diff(residual)^2) / sum(residual^2)
    } else {
      NA_real_
    }

    p_or_na <- function(x) {
      if (is.null(x) || is.null(x$p.value)) NA_real_ else as.numeric(x$p.value)
    }
    statistic_or_na <- function(x) {
      if (is.null(x) || is.null(x$statistic)) NA_real_ else as.numeric(x$statistic[1])
    }
    reading <- function(p_value, detected, not_detected) {
      if (!is.finite(p_value)) return("Not estimable with this holdout")
      if (p_value < alpha) detected else not_detected
    }

    mean_p <- p_or_na(mean_test)
    lb_p <- p_or_na(lb_test)
    shapiro_p <- p_or_na(shapiro_test)
    tests <- data.frame(
      Diagnostic = c(
        "Mean residual (actual - forecast)",
        paste0("Ljung-Box independence (lag ", ifelse(is.finite(lb_lag), lb_lag, "NA"), ")"),
        "Shapiro-Wilk normality",
        paste0("Squared-residual ARCH-LM screen (lag ", ifelse(is.finite(arch_lag), arch_lag, "NA"), ")"),
        "Variance-pattern LM screen versus fitted",
        "Lag-1 residual autocorrelation",
        "Durbin-Watson ratio"
      ),
      Statistic = c(
        mean(residual),
        statistic_or_na(lb_test),
        statistic_or_na(shapiro_test),
        arch_stat,
        variance_stat,
        lag1,
        dw_ratio
      ),
      p_value = c(mean_p, lb_p, shapiro_p, arch_p, variance_p, NA_real_, NA_real_),
      Interpretation = c(
        reading(
          mean_p,
          if (mean(residual) > 0) "Systematic underforecast signal" else "Systematic overforecast signal",
          "No strong mean-bias evidence"
        ),
        reading(lb_p, "Residual autocorrelation detected", "No strong autocorrelation evidence"),
        reading(shapiro_p, "Residual distribution departs from normality", "No strong normality departure"),
        reading(arch_p, "Conditional variance clustering detected", "No strong variance-clustering evidence"),
        reading(variance_p, "Residual variance changes with fitted level", "No strong fitted-level variance pattern"),
        if (is.finite(lag1)) "Descriptive dependence measure" else "Not estimable with this holdout",
        if (is.finite(dw_ratio)) "Values near 2 suggest weak first-order dependence" else "Not estimable with this holdout"
      ),
      stringsAsFactors = FALSE,
      check.names = FALSE
    )

    list(
      data = d,
      tests = tests,
      n = n_residual,
      alpha = alpha,
      lb_lag = lb_lag,
      mean_p = mean_p,
      lb_p = lb_p,
      arch_p = arch_p,
      variance_p = variance_p
    )
  })

  output$deep_residual_summary_ui <- renderUI({
    bundle <- deep_residual_bundle()
    flagged <- c(
      mean_bias = is.finite(bundle$mean_p) && bundle$mean_p < bundle$alpha,
      autocorrelation = is.finite(bundle$lb_p) && bundle$lb_p < bundle$alpha,
      variance_clustering = is.finite(bundle$arch_p) && bundle$arch_p < bundle$alpha,
      fitted_variance_pattern = is.finite(bundle$variance_p) && bundle$variance_p < bundle$alpha
    )
    flag_names <- c(
      mean_bias = "mean bias",
      autocorrelation = "serial dependence",
      variance_clustering = "variance clustering",
      fitted_variance_pattern = "variance changing with forecast level"
    )

    tagList(
      div(
        class = if (any(flagged)) "warn" else "good",
        tags$b("Residual audit: "),
        if (any(flagged)) {
          paste(
            "The 5% screens flag",
            paste(unname(flag_names[names(flagged)[flagged]]), collapse = ", "),
            "."
          )
        } else {
          "The available 5% screens do not flag mean bias, serial dependence or variance instability."
        }
      ),
      if (bundle$n < 24L) {
        div(
          class = "info",
          paste0(
            "Only ", bundle$n,
            " holdout residuals are available. Diagnostic tests have low power; use the plots and rolling-origin evidence together."
          )
        )
      }
    )
  })

  output$deep_residual_time_plot <- renderPlot({
    bundle <- deep_residual_bundle()
    d <- bundle$data
    ggplot(d, aes(Date, Residual)) +
      geom_hline(yintercept = 0, colour = "#475569", linewidth = 0.7) +
      geom_line(colour = "#0f766e", linewidth = 0.8) +
      geom_point(aes(colour = Residual >= 0), size = 2.5) +
      scale_colour_manual(
        values = c(`TRUE` = "#2563eb", `FALSE` = "#dc2626"),
        labels = c(`TRUE` = "Underforecast", `FALSE` = "Overforecast")
      ) +
      labs(
        title = "Holdout residuals through time",
        subtitle = "Residual = actual rainfall - neural forecast",
        x = NULL, y = "Residual", colour = "Direction"
      ) +
      theme_minimal(base_size = 11)
  })

  output$deep_residual_fitted_plot <- renderPlot({
    bundle <- deep_residual_bundle()
    d <- bundle$data
    p <- ggplot(d, aes(Fitted, Residual)) +
      geom_hline(yintercept = 0, colour = "#475569", linewidth = 0.7) +
      geom_point(colour = "#0f766e", size = 2.6, alpha = 0.85)
    if (nrow(d) >= 6L && length(unique(d$Fitted)) >= 4L) {
      p <- p + geom_smooth(
        method = "loess", formula = y ~ x, se = FALSE,
        colour = "#ea580c", linewidth = 0.9
      )
    }
    p +
      labs(
        title = "Residuals versus fitted rainfall",
        subtitle = "A flat, pattern-free cloud around zero is desirable",
        x = "Neural fitted value", y = "Residual"
      ) +
      theme_minimal(base_size = 11)
  })

  output$deep_residual_distribution_plot <- renderPlot({
    bundle <- deep_residual_bundle()
    d <- bundle$data
    bins <- min(12L, max(5L, ceiling(sqrt(nrow(d)))))
    p <- ggplot(d, aes(Residual)) +
      geom_histogram(
        aes(y = after_stat(density)), bins = bins,
        fill = "#99f6e4", colour = "white"
      ) +
      geom_vline(xintercept = 0, colour = "#475569", linewidth = 0.7)
    if (nrow(d) >= 4L && stats::sd(d$Residual) > 0) {
      p <- p + geom_density(colour = "#0f766e", linewidth = 1)
    }
    p +
      labs(
        title = "Residual distribution",
        subtitle = "Inspect skewness, heavy tails and displacement from zero",
        x = "Residual", y = "Density"
      ) +
      theme_minimal(base_size = 11)
  })

  output$deep_residual_qq_plot <- renderPlot({
    bundle <- deep_residual_bundle()
    ggplot(bundle$data, aes(sample = Residual)) +
      stat_qq(colour = "#0f766e", size = 2.3) +
      stat_qq_line(colour = "#ea580c", linewidth = 0.8) +
      labs(
        title = "Normal Q-Q diagnostic",
        subtitle = "Tail departures matter more than minor centre deviations",
        x = "Theoretical quantile", y = "Observed residual quantile"
      ) +
      theme_minimal(base_size = 11)
  })

  output$deep_residual_acf_plot <- renderPlot({
    bundle <- deep_residual_bundle()
    residual <- bundle$data$Residual
    lag_max <- min(24L, length(residual) - 1L)
    validate(need(lag_max >= 1L, "Too few residuals for an ACF diagnostic."))
    acf_object <- stats::acf(residual, plot = FALSE, lag.max = lag_max)
    acf_data <- data.frame(
      Lag = as.numeric(acf_object$lag)[-1L],
      ACF = as.numeric(acf_object$acf)[-1L]
    )
    limit <- 1.96 / sqrt(length(residual))
    ggplot(acf_data, aes(Lag, ACF)) +
      geom_hline(yintercept = 0, colour = "#475569") +
      geom_hline(
        yintercept = c(-limit, limit), linetype = "dashed",
        colour = "#dc2626"
      ) +
      geom_segment(
        aes(xend = Lag, y = 0, yend = ACF),
        colour = "#0f766e", linewidth = 0.9
      ) +
      geom_point(colour = "#0f766e", size = 2) +
      scale_x_continuous(breaks = seq(1L, lag_max, by = max(1L, floor(lag_max / 6L)))) +
      labs(
        title = "Residual autocorrelation",
        subtitle = "Dashed limits are approximate 95% white-noise bounds",
        x = "Lag (months)", y = "ACF"
      ) +
      theme_minimal(base_size = 11)
  })

  output$deep_residual_tests_table <- renderTable({
    bundle <- deep_residual_bundle()
    fmt_num_df(bundle$tests, 5)
  }, digits = 5, striped = TRUE, bordered = TRUE, spacing = "xs")

  output$download_deep_residuals_csv <- downloadHandler(
    filename = function() {
      paste0("deep_learning_holdout_residuals_", Sys.Date(), ".csv")
    },
    content = function(file) {
      utils::write.csv(
        deep_residual_bundle()$data,
        file,
        row.names = FALSE,
        na = ""
      )
    },
    contentType = "text/csv"
  )

  output$deep_readiness_ui <- renderUI({
    data_ready <- !is.null(rv$df)
    model_ready <- !is.null(rv$deep)
    cv_ready <- !is.null(rv$deep_cv)

    item <- function(label, ready, detail) {
      div(
        class = if (ready) "good" else "warn",
        tags$b(paste0(label, ": ")),
        detail
      )
    }

    tagList(
      item(
        "Data",
        data_ready,
        if (data_ready) {
          paste(
            nrow(rv$df), "monthly observations;",
            nrow(rv$train), "training and", nrow(rv$test), "holdout months."
          )
        } else {
          "Apply a sample or uploaded monthly dataset."
        }
      ),
      item(
        "Neural fit",
        model_ready,
        if (model_ready) {
          paste(
            rv$deep$name, "trained with",
            format(round(rv$deep$parameter_count), big.mark = ","),
            "parameters."
          )
        } else {
          "Configure and train the rainfall network."
        }
      ),
      item(
        "Temporal validation",
        cv_ready,
        if (cv_ready) {
          paste(
            rv$deep_cv$summary$Folds[1],
            "rolling origins completed against seasonal naive."
          )
        } else {
          "Run deep rolling-origin validation before operational use."
        }
      )
    )
  })

  deep_paper_evidence <- reactive({
    req(
      rv$deep, rv$df, rv$train, rv$test, rv$target,
      rv$stats, rv$stats_detail
    )

    s <- rv$stats
    d <- rv$stats_detail
    alpha <- as.numeric(d$alpha %||% 0.05)
    residual <- deep_residual_bundle()
    baseline <- deep_baseline_data()
    quality <- data_quality_table(rv$df, rv$target, rv$external)
    future <- deep_future_table_data()

    num1 <- function(x) {
      z <- suppressWarnings(as.numeric(x))
      if (length(z)) z[1] else NA_real_
    }
    model_metric <- function(name) {
      value <- rv$deep$metrics[[name]]
      if (is.null(value) || !length(value)) NA_real_ else num1(value)
    }
    event_metric <- function(name) {
      value <- rv$deep$event_metrics[[name]]
      if (is.null(value) || !length(value)) NA_real_ else num1(value)
    }
    row_value <- function(tab, key_column, key_value, value_column) {
      if (
        is.null(tab) || !is.data.frame(tab) ||
          !all(c(key_column, value_column) %in% names(tab))
      ) return(NA_real_)
      index <- which(as.character(tab[[key_column]]) == key_value)
      if (!length(index)) return(NA_real_)
      num1(tab[[value_column]][index[1]])
    }
    p_label <- function(p_value) {
      if (is.finite(p_value)) format(signif(p_value, 4), scientific = FALSE) else "unavailable"
    }
    decision_from_p <- function(p_value, detected, not_detected) {
      if (!is.finite(p_value)) return("Not estimable")
      if (p_value < alpha) detected else not_detected
    }

    distribution_value <- function(label) {
      row_value(d$distribution, "Diagnostic", label, "Value")
    }
    trend_value <- function(label, column = "Estimate") {
      row_value(d$annual_trend$table, "Diagnostic", label, column)
    }
    stationarity_value <- function(transformation, test, column = "p_value") {
      tab <- d$stationarity$tests
      if (is.null(tab) || !nrow(tab)) return(NA_real_)
      index <- which(
        tab$Transformation == transformation & tab$Test == test
      )
      if (!length(index)) return(NA_real_)
      num1(tab[[column]][index[1]])
    }

    zero_pct <- distribution_value("Zero months (%)")
    skewness <- distribution_value("Skewness")
    excess_kurtosis <- distribution_value("Excess kurtosis")
    p95 <- distribution_value("P95")
    p99 <- distribution_value("P99")
    season_strength <- num1(s$Season_strength)
    friedman_p <- num1(s$Friedman_p)
    kendall_w <- num1(s$Friedman_KendallW)
    kruskal_p <- num1(s$Kruskal_p)
    kruskal_epsilon <- num1(s$Kruskal_epsilon2)
    acf12 <- num1(s$ACF12)

    raw_adf_p <- stationarity_value("Raw", "ADF")
    raw_kpss_p <- stationarity_value("Raw", "KPSS")
    raw_pp_p <- stationarity_value("Raw", "PP")
    stl_lb_p <- row_value(
      d$dependence$ljung_box, "Series", "STL remainder", "p_value"
    )
    stl_lb_lag <- row_value(
      d$dependence$ljung_box, "Series", "STL remainder", "LjungBox_lag"
    )

    hac_slope <- trend_value("HAC-robust annual slope")
    hac_p <- trend_value("HAC-robust annual slope", "p_value")
    sen_slope <- trend_value("Theil-Sen slope")
    sen_decade_pct <- trend_value("Theil-Sen change per decade (%)")
    pettitt_year <- trend_value("Pettitt change-point year")
    pettitt_p <- trend_value("Pettitt change-point year", "p_value")

    extreme_rows <- d$extremes
    extreme_row <- if (!is.null(extreme_rows) && nrow(extreme_rows)) {
      extreme_rows[
        which.min(abs(extreme_rows$Quantile - d$extreme_prob)),
        , drop = FALSE
      ]
    } else {
      data.frame()
    }
    extreme_quantile <- if (nrow(extreme_row)) num1(extreme_row$Quantile) else NA_real_
    extreme_threshold <- if (nrow(extreme_row)) num1(extreme_row$Threshold) else NA_real_
    extreme_count <- if (nrow(extreme_row)) num1(extreme_row$Exceedances) else NA_real_

    monthly <- d$monthly
    wettest_month <- driest_month <- "unavailable"
    wettest_mean <- driest_mean <- NA_real_
    if (!is.null(monthly) && nrow(monthly) && any(is.finite(monthly$Mean))) {
      wet_index <- which.max(replace(monthly$Mean, !is.finite(monthly$Mean), -Inf))
      dry_index <- which.min(replace(monthly$Mean, !is.finite(monthly$Mean), Inf))
      wettest_month <- as.character(monthly$Month[wet_index])
      driest_month <- as.character(monthly$Month[dry_index])
      wettest_mean <- num1(monthly$Mean[wet_index])
      driest_mean <- num1(monthly$Mean[dry_index])
    }

    external_sig <- 0L
    if (
      length(rv$external) &&
        !is.null(d$external$table) &&
        "Adjusted_Spearman_significant" %in% names(d$external$table)
    ) {
      external_sig <- sum(
        d$external$table$Adjusted_Spearman_significant == "Yes",
        na.rm = TRUE
      )
    }

    holdout_skill <- num1(baseline$RMSE_skill_vs_SNaive_pct[1])
    cv_available <- !is.null(rv$deep_cv) && nrow(rv$deep_cv$summary) > 0L
    cv_skill <- if (cv_available) {
      num1(rv$deep_cv$summary$RMSE_skill_vs_SNaive_pct[1])
    } else {
      NA_real_
    }
    cv_rmse <- if (cv_available) num1(rv$deep_cv$summary$RMSE[1]) else NA_real_
    cv_folds <- if (cv_available) num1(rv$deep_cv$summary$Folds[1]) else NA_real_

    generalization_gap <- if (
      is.finite(num1(rv$deep$best_training_loss)) &&
        num1(rv$deep$best_training_loss) > 1e-12
    ) {
      100 * (
        num1(rv$deep$best_validation_loss) -
          num1(rv$deep$best_training_loss)
      ) / num1(rv$deep$best_training_loss)
    } else {
      NA_real_
    }

    residual_flags <- c(
      mean_bias = is.finite(residual$mean_p) && residual$mean_p < alpha,
      serial_dependence = is.finite(residual$lb_p) && residual$lb_p < alpha,
      variance_clustering = is.finite(residual$arch_p) && residual$arch_p < alpha,
      fitted_level_variance = is.finite(residual$variance_p) && residual$variance_p < alpha
    )
    residual_flag_names <- c(
      mean_bias = "mean bias",
      serial_dependence = "serial dependence",
      variance_clustering = "variance clustering",
      fitted_level_variance = "variance changing with the fitted level"
    )
    flagged_residual_text <- if (any(residual_flags)) {
      paste(unname(residual_flag_names[names(residual_flags)[residual_flags]]), collapse = ", ")
    } else {
      "none of the screened defects"
    }

    quality_failures <- sum(quality$Status == "FAIL", na.rm = TRUE)
    quality_warnings <- sum(quality$Status == "WARN", na.rm = TRUE)
    mase <- model_metric("MASE")
    coverage <- num1(rv$deep$interval_metrics$Coverage)

    evidence_grade <- if (
      is.finite(holdout_skill) && holdout_skill > 0 &&
        is.finite(mase) && mase < 1 &&
        is.finite(cv_skill) && cv_skill > 0 &&
        !any(residual_flags)
    ) {
      "Favourable but conditional"
    } else if (
      (is.finite(holdout_skill) && holdout_skill > 0) ||
        (is.finite(cv_skill) && cv_skill > 0)
    ) {
      "Promising but incomplete or mixed"
    } else {
      "Insufficient evidence for operational advantage"
    }

    distribution_statement <- paste0(
      "The rainfall distribution has ", fmt(zero_pct, 1),
      "% zero months, skewness ", fmt(skewness, 2),
      " and excess kurtosis ", fmt(excess_kurtosis, 2),
      ". This supports robust error measures and separate wet/dry and positive-amount evaluation."
    )
    seasonality_statement <- paste0(
      "Robust STL seasonality strength is ", fmt(season_strength, 3),
      ". The year-blocked Friedman test gives p = ", p_label(friedman_p),
      " with Kendall's W = ", fmt(kendall_w, 3),
      "; the Kruskal-Wallis sensitivity analysis gives p = ",
      p_label(kruskal_p), " and epsilon-squared = ",
      fmt(kruskal_epsilon, 3), "."
    )
    stationarity_statement <- if (
      is.finite(raw_adf_p) && is.finite(raw_kpss_p)
    ) {
      paste0(
        "For the raw series, ADF p = ", p_label(raw_adf_p),
        ", PP p = ", p_label(raw_pp_p),
        " and KPSS p = ", p_label(raw_kpss_p), ". ",
        if (raw_adf_p < alpha && raw_kpss_p >= alpha) {
          "The ADF/KPSS directions are jointly compatible with level stationarity."
        } else if (raw_adf_p >= alpha && raw_kpss_p < alpha) {
          "The ADF/KPSS directions jointly raise a non-stationarity concern."
        } else {
          "The unit-root and stationarity tests give mixed evidence, so transformations and temporal validation must be judged jointly."
        }
      )
    } else {
      "ADF, PP or KPSS evidence is incomplete; stationarity claims should therefore remain cautious."
    }
    dependence_statement <- paste0(
      "Lag-12 autocorrelation is ", fmt(acf12, 3),
      ". The STL-remainder Ljung-Box test at lag ", fmt(stl_lb_lag, 0),
      " gives p = ", p_label(stl_lb_p), ". ",
      decision_from_p(
        stl_lb_p,
        "Temporal dependence remains after STL adjustment and must be modelled.",
        "No strong remaining STL-remainder dependence is detected at the tested lags."
      )
    )
    trend_statement <- paste0(
      "The HAC-robust annual slope is ", fmt(hac_slope, 3),
      " units/year (p = ", p_label(hac_p),
      "); the Theil-Sen slope is ", fmt(sen_slope, 3),
      " units/year, equivalent to ", fmt(sen_decade_pct, 2),
      "% per decade relative to the complete-year mean. The exploratory Pettitt screen identifies ",
      if (is.finite(pettitt_year)) paste0("a candidate shift near ", round(pettitt_year)) else "no usable candidate shift year",
      " (p = ", p_label(pettitt_p), ")."
    )
    external_statement <- if (length(rv$external)) {
      paste0(
        external_sig, " of ", length(rv$external),
        " selected predictors retain a Holm-adjusted season-and-trend adjusted Spearman association at alpha = ",
        fmt(alpha, 2), ". These are predictive associations, not causal effects."
      )
    } else {
      "No external predictors were selected; the neural model therefore relies on rainfall history and calendar structure."
    }

    objective_label <- if (identical(rv$deep$objective, "hurdle")) {
      "a two-part wet/dry occurrence plus positive-amount objective"
    } else {
      "a continuous non-negative rainfall-amount objective"
    }
    model_statement <- paste0(
      "The selected model is ", rv$deep$name, " with ", objective_label,
      ", a ", rv$deep$lookback, "-month lookback, ",
      rv$deep$layers, " recurrent layer(s), ", rv$deep$hidden,
      " hidden units, ",
      if (isTRUE(rv$deep$attention)) "temporal attention" else "a final-state readout",
      ", dropout ", rv$deep$dropout, " and ",
      format(round(rv$deep$parameter_count), big.mark = ","),
      " trainable parameters. AdamW and chronological early stopping selected epoch ",
      rv$deep$best_epoch, " of ", rv$deep$stopped_epoch, "."
    )
    result_statement <- paste0(
      "On the untouched holdout, RMSE = ", fmt(model_metric("RMSE"), 3),
      ", MAE = ", fmt(model_metric("MAE"), 3),
      ", MASE = ", fmt(mase, 3),
      ", RMSSE = ", fmt(model_metric("RMSSE"), 3),
      ", sMAPE = ", fmt(model_metric("sMAPE"), 2),
      "%, WAPE = ", fmt(model_metric("WAPE"), 2),
      "% and prediction-minus-actual bias = ", fmt(model_metric("Bias"), 3),
      ". RMSE skill relative to seasonal naive is ", fmt(holdout_skill, 2), "%."
    )
    occurrence_statement <- paste0(
      "At wet threshold ", fmt(rv$deep$wet_threshold, 2),
      ", occurrence accuracy = ", fmt(event_metric("Accuracy_pct"), 2),
      "%, balanced accuracy = ", fmt(event_metric("Balanced_accuracy_pct"), 2),
      "%, F1 = ", fmt(event_metric("F1_pct"), 2),
      "%, Brier score = ", fmt(event_metric("Brier"), 4),
      " and ROC AUC = ", fmt(event_metric("AUC"), 4), "."
    )
    residual_statement <- paste0(
      "The ", residual$n, " holdout residuals are defined as actual minus forecast and have mean ",
      fmt(mean(residual$data$Residual), 3),
      ". Mean-bias p = ", p_label(residual$mean_p),
      ", Ljung-Box p = ", p_label(residual$lb_p),
      ", ARCH-LM screen p = ", p_label(residual$arch_p),
      " and fitted-level variance-screen p = ", p_label(residual$variance_p),
      ". The 5% screens flag ", flagged_residual_text, "."
    )
    temporal_statement <- if (cv_available) {
      paste0(
        "Deep rolling-origin validation used ", round(cv_folds),
        " forecast origins, producing RMSE = ", fmt(cv_rmse, 3),
        " and RMSE skill of ", fmt(cv_skill, 2),
        "% relative to seasonal naive."
      )
    } else {
      "Deep rolling-origin validation has not been completed; the final holdout alone cannot establish temporal generalization."
    }
    uncertainty_statement <- paste0(
      "The nominal 95% validation-calibrated interval achieved ",
      fmt(coverage, 2), "% empirical holdout coverage, mean width ",
      fmt(rv$deep$interval_metrics$Width[1], 3),
      " and mean Winkler score ",
      fmt(rv$deep$interval_metrics$Winkler[1], 3), "."
    )

    finite_forecast <- future$Forecast[is.finite(future$Forecast)]
    forecast_statement <- if (length(finite_forecast)) {
      paste0(
        "The operational refit forecasts ", nrow(future), " months from ",
        future$Date[1], " to ", future$Date[nrow(future)],
        ". Point forecasts range from ", fmt(min(finite_forecast), 3),
        " to ", fmt(max(finite_forecast), 3),
        " with mean ", fmt(mean(finite_forecast), 3),
        ". These are conditional forecasts because future external-predictor paths are scenarios or documented fallbacks."
      )
    } else {
      "A finite operational future-forecast path is unavailable."
    }

    final_conclusion <- paste0(
      "This study addressed the problem of forecasting intermittent, seasonal and right-skewed monthly rainfall while distinguishing whether a month is wet from how much rain falls. ",
      "The analysis first audited data integrity, distribution, extremes, seasonality, stationarity, temporal dependence, annual trend and structural change before fitting the neural model. ",
      model_statement, " ", result_statement, " ", occurrence_statement, " ",
      uncertainty_statement, " ", residual_statement, " ", temporal_statement, " ",
      "The overall evidence classification is ‘", evidence_grade, "’. ",
      if (identical(evidence_grade, "Favourable but conditional")) {
        "Accordingly, the selected neural specification is a defensible forecasting candidate for this dataset, but the conclusion remains conditional on the observed period, the future-predictor scenario, validation-calibration assumptions and continued monitoring."
      } else if (identical(evidence_grade, "Promising but incomplete or mixed")) {
        "Accordingly, the model may be retained as an experimental candidate, but the present evidence is not sufficient for an unqualified operational claim; flagged diagnostics or missing rolling-origin evidence must be resolved first."
      } else {
        "Accordingly, the current configuration should not be presented as superior to seasonal naive; architecture, predictors, sample size or training settings should be revised and re-evaluated on untouched temporal data."
      }
    )

    tests_table <- data.frame(
      Step = c(
        "Data integrity", "Distribution and intermittency", "Seasonality",
        "Stationarity", "Temporal dependence", "Trend and change",
        "External predictors", "Forecast accuracy", "Wet/dry occurrence",
        "Residual adequacy"
      ),
      `Analysis / test` = c(
        "Monthly gaps, duplicates, missingness, non-finite and negative values",
        "Zero mass, skewness, kurtosis and empirical extreme thresholds",
        "Robust STL, year-blocked Friedman/Kendall W; Kruskal-Wallis sensitivity",
        "ADF and PP unit-root tests with KPSS level-stationarity test",
        "ACF/PACF and Ljung-Box on the STL remainder",
        "Spearman, HAC slope, Theil-Sen slope and Pettitt screen",
        "Season/trend-adjusted correlations with Holm correction",
        "RMSE, MAE, MASE, RMSSE, sMAPE, WAPE and seasonal-naive skill",
        "Accuracy, balanced accuracy, F1, Brier score and ROC AUC",
        "Mean-bias, Ljung-Box, Q-Q, ARCH-LM and fitted-level variance screen"
      ),
      Result = c(
        paste0(quality_failures, " failed checks; ", quality_warnings, " warnings"),
        paste0("Zeros ", fmt(zero_pct, 1), "%; skewness ", fmt(skewness, 2), "; P95 ", fmt(p95, 2), "; P99 ", fmt(p99, 2)),
        paste0("STL strength ", fmt(season_strength, 3), "; Friedman p ", p_label(friedman_p), "; W ", fmt(kendall_w, 3)),
        paste0("Raw ADF p ", p_label(raw_adf_p), "; PP p ", p_label(raw_pp_p), "; KPSS p ", p_label(raw_kpss_p)),
        paste0("ACF12 ", fmt(acf12, 3), "; STL-remainder Ljung-Box p ", p_label(stl_lb_p)),
        paste0("HAC slope ", fmt(hac_slope, 3), " (p ", p_label(hac_p), "); Sen slope ", fmt(sen_slope, 3)),
        if (length(rv$external)) paste0(external_sig, "/", length(rv$external), " adjusted associations retained") else "Not applicable",
        paste0("RMSE ", fmt(model_metric("RMSE"), 3), "; MASE ", fmt(mase, 3), "; skill ", fmt(holdout_skill, 2), "%"),
        paste0("F1 ", fmt(event_metric("F1_pct"), 2), "%; AUC ", fmt(event_metric("AUC"), 3), "; Brier ", fmt(event_metric("Brier"), 4)),
        paste0("Bias p ", p_label(residual$mean_p), "; Ljung-Box p ", p_label(residual$lb_p), "; ARCH p ", p_label(residual$arch_p))
      ),
      Interpretation = c(
        if (quality_failures == 0L) "No blocking integrity failure" else "Correct data failures before inference",
        "Determines whether hurdle modelling and robust metrics are justified",
        decision_from_p(friedman_p, "A month effect is detected", "No global month effect is detected"),
        stationarity_statement,
        decision_from_p(stl_lb_p, "Dependence remains after STL", "No strong remaining STL dependence"),
        decision_from_p(hac_p, "A linear annual trend is detected", "No linear annual trend is detected"),
        external_statement,
        if (is.finite(holdout_skill) && holdout_skill > 0) "Neural RMSE is lower than seasonal naive" else "No neural RMSE advantage is established",
        "Occurrence skill must be interpreted separately from amount accuracy",
        if (any(residual_flags)) paste0("Flagged: ", flagged_residual_text) else "No screened defect is flagged"
      ),
      stringsAsFactors = FALSE,
      check.names = FALSE
    )

    decision_table <- data.frame(
      `Decision criterion` = c(
        "Blocking data-quality failures", "Holdout MASE below 1",
        "Positive holdout RMSE skill", "Positive rolling-origin RMSE skill",
        "Residual screens", "Nominal 95% interval coverage",
        "Overall evidence classification"
      ),
      Evidence = c(
        quality_failures,
        fmt(mase, 3),
        paste0(fmt(holdout_skill, 2), "%"),
        if (is.finite(cv_skill)) paste0(fmt(cv_skill, 2), "%") else "Not completed",
        if (any(residual_flags)) paste0("Flagged: ", flagged_residual_text) else "No 5% flag",
        paste0(fmt(coverage, 2), "% observed"),
        evidence_grade
      ),
      Assessment = c(
        if (quality_failures == 0L) "Adequate" else "Must be corrected",
        if (is.finite(mase) && mase < 1) "Favourable" else "Not favourable",
        if (is.finite(holdout_skill) && holdout_skill > 0) "Favourable" else "Not favourable",
        if (!is.finite(cv_skill)) "Incomplete" else if (cv_skill > 0) "Favourable" else "Not favourable",
        if (any(residual_flags)) "Diagnostic concern" else if (residual$n < 24L) "No flag, but low power" else "No strong defect detected",
        "Evaluate jointly with interval width and short-sample uncertainty",
        evidence_grade
      ),
      stringsAsFactors = FALSE,
      check.names = FALSE
    )

    list(
      alpha = alpha,
      quality = quality,
      quality_failures = quality_failures,
      quality_warnings = quality_warnings,
      zero_pct = zero_pct,
      skewness = skewness,
      p95 = p95,
      p99 = p99,
      wettest_month = wettest_month,
      wettest_mean = wettest_mean,
      driest_month = driest_month,
      driest_mean = driest_mean,
      extreme_quantile = extreme_quantile,
      extreme_threshold = extreme_threshold,
      extreme_count = extreme_count,
      holdout_skill = holdout_skill,
      cv_skill = cv_skill,
      cv_available = cv_available,
      generalization_gap = generalization_gap,
      residual = residual,
      residual_flags = residual_flags,
      evidence_grade = evidence_grade,
      distribution_statement = distribution_statement,
      seasonality_statement = seasonality_statement,
      stationarity_statement = stationarity_statement,
      dependence_statement = dependence_statement,
      trend_statement = trend_statement,
      external_statement = external_statement,
      model_statement = model_statement,
      result_statement = result_statement,
      occurrence_statement = occurrence_statement,
      residual_statement = residual_statement,
      temporal_statement = temporal_statement,
      uncertainty_statement = uncertainty_statement,
      forecast_statement = forecast_statement,
      final_conclusion = final_conclusion,
      tests_table = tests_table,
      decision_table = decision_table
    )
  })

  deep_report_lines <- reactive({
    e <- deep_paper_evidence()
    test_lines <- paste0(
      "- **", e$tests_table$Step, " — ", e$tests_table$`Analysis / test`,
      ".** Result: ", e$tests_table$Result,
      ". Interpretation: ", e$tests_table$Interpretation, "."
    )
    decision_lines <- paste0(
      "- **", e$decision_table$`Decision criterion`, ":** ",
      e$decision_table$Evidence, " — ", e$decision_table$Assessment, "."
    )

    c(
      "# Deep Learning Rainfall Prediction — Paper-Style Scientific Analysis",
      "",
      paste0("Generated: ", Sys.Date()),
      "",
      "## Recommended manuscript sequence",
      "",
      "1. State the rainfall-forecasting problem and its scientific importance.",
      "2. Define the research questions, objectives and testable expectations.",
      "3. Describe the data, variables, quality audit and chronological split.",
      "4. Characterize distribution, intermittency, seasonality, dependence, stationarity, trend and extremes.",
      "5. Report each statistical test with its null hypothesis, result and interpretation.",
      "6. Specify the neural architecture, training procedure and leakage safeguards.",
      "7. Explain holdout, benchmark, rolling-origin and uncertainty evaluation.",
      "8. Present amount, occurrence, interval and residual results separately.",
      "9. Interpret the future forecast as conditional on explicit predictor scenarios.",
      "10. Discuss limitations before writing the final evidence-bounded conclusion.",
      "",
      "## Step 1 — Research problem",
      "",
      "Monthly rainfall prediction is difficult because the series can combine dry months, a strongly right-skewed positive-amount distribution, annual seasonality, serial dependence, extremes and possible non-stationarity. A scientifically useful system must therefore predict rainfall amount, distinguish wet from dry occurrence, quantify uncertainty and demonstrate temporal skill without using future target information.",
      "",
      "## Step 2 — Research questions and objectives",
      "",
      "- What distributional, seasonal, dependence, trend and extreme-event structures characterize the rainfall series?",
      "- Does the selected recurrent neural network improve out-of-sample rainfall accuracy relative to seasonal naive?",
      "- If a hurdle objective is used, does the model provide useful wet/dry occurrence skill as well as amount accuracy?",
      "- Are the holdout residuals sufficiently unbiased, weakly dependent and variance-stable?",
      "- Does performance remain favourable across rolling historical origins?",
      "- How should future forecasts and their 95% intervals be interpreted under explicit predictor scenarios?",
      "",
      "## Step 3 — Data, integrity and temporal design",
      "",
      paste0("- Monthly observations: ", nrow(rv$df)),
      paste0("- Observation period: ", min(rv$df$date), " to ", max(rv$df$date)),
      paste0("- Chronological training observations: ", nrow(rv$train)),
      paste0("- Untouched final-holdout observations: ", nrow(rv$test)),
      paste0("- Target: ", rv$target),
      paste0(
        "- External regressors: ",
        if (length(rv$external)) paste(rv$external, collapse = ", ") else "none"
      ),
      paste0("- Blocking data-quality failures: ", e$quality_failures),
      paste0("- Data-quality warnings: ", e$quality_warnings),
      "- All fitted transformations, early stopping and model selection use training information only; the terminal holdout is not used for fitting.",
      "",
      "## Step 4 — Exploratory rainfall analysis",
      "",
      e$distribution_statement,
      "",
      e$seasonality_statement,
      "",
      paste0(
        "The wettest climatological month is ", e$wettest_month,
        " (mean ", fmt(e$wettest_mean, 3), ") and the driest is ",
        e$driest_month, " (mean ", fmt(e$driest_mean, 3), ")."
      ),
      paste0(
        "The selected ", fmt(100 * e$extreme_quantile, 0),
        "th-percentile threshold is ", fmt(e$extreme_threshold, 3),
        ", with ", fmt(e$extreme_count, 0), " observed exceedances."
      ),
      "",
      "## Step 5 — Required analyses and statistical tests",
      "",
      test_lines,
      "",
      "### Integrated statistical interpretation",
      "",
      e$stationarity_statement,
      e$dependence_statement,
      e$trend_statement,
      e$external_statement,
      "",
      "## Step 6 — Selected neural model and estimation",
      "",
      e$model_statement,
      "",
      paste0(
        "The internal best-training to best-validation loss gap is ",
        fmt(e$generalization_gap, 2),
        "%. This is a diagnostic of optimization generalization, not a substitute for untouched temporal evaluation."
      ),
      "",
      "## Step 7 — Forecast evaluation design",
      "",
      "The final holdout is evaluated once after model selection. Seasonal naive is retained as the minimum benchmark because monthly rainfall commonly contains an annual seasonal pattern. Deep rolling-origin validation, when completed, evaluates stability across multiple historical origins. Amount accuracy, wet/dry occurrence, interval calibration and residual adequacy are reported separately because no single metric answers all forecasting questions.",
      "",
      "## Step 8 — Model results",
      "",
      e$result_statement,
      "",
      e$occurrence_statement,
      "",
      e$uncertainty_statement,
      "",
      e$temporal_statement,
      "",
      "## Step 9 — Residual analysis",
      "",
      e$residual_statement,
      "",
      if (e$residual$n < 24L) {
        "The residual sample contains fewer than 24 months; non-rejection must not be interpreted as proof of perfect residual behaviour because the tests have low power."
      } else {
        "Residual test decisions are interpreted jointly with the time plot, residual-versus-fitted plot, distribution, Q-Q plot and ACF rather than as isolated p-values."
      },
      "",
      "## Step 10 — Future forecast interpretation",
      "",
      e$forecast_statement,
      "",
      "## Step 11 — Evidence-based decision",
      "",
      decision_lines,
      "",
      paste0("Overall evidence classification: **", e$evidence_grade, "**."),
      "",
      "## Step 12 — Discussion and limitations",
      "",
      "- Deep-learning performance can vary with random initialization and hyperparameters.",
      "- A short monthly record may be insufficient for a high-capacity recurrent network.",
      "- Future external-regressor scenarios are assumptions, not known future values.",
      "- Split-conformal-style intervals are validation calibrated and do not prove full time-series exchangeability.",
      "- Extreme-rainfall tail risk requires dedicated extreme-value analysis.",
      "- Statistical associations with external predictors do not establish causal climate effects.",
      "- A single favourable holdout does not establish universal or statistically significant model superiority.",
      "- Operational adoption should require positive rolling-origin skill, stable wet/dry performance and acceptable interval calibration.",
      "",
      "## Step 13 — Final conclusion",
      "",
      e$final_conclusion
    )
  })

  output$deep_paper_tests_table <- renderTable({
    deep_paper_evidence()$tests_table
  }, striped = TRUE, bordered = TRUE, spacing = "xs")

  output$deep_paper_decision_table <- renderTable({
    deep_paper_evidence()$decision_table
  }, striped = TRUE, bordered = TRUE, spacing = "xs")

  output$deep_report_ui <- renderUI({
    if (is.null(rv$deep)) {
      return(
        div(
          class = "warn",
          tags$b("Scientific report not yet available. "),
          "Apply data, train the neural rainfall model and preferably run rolling-origin validation."
        )
      )
    }
    e <- deep_paper_evidence()
    conclusion_class <- if (
      identical(e$evidence_grade, "Favourable but conditional")
    ) {
      "good"
    } else if (
      identical(e$evidence_grade, "Promising but incomplete or mixed")
    ) {
      "warn"
    } else {
      "bad"
    }
    paper_step <- function(number, title, ...) {
      div(
        class = "paper-step-card",
        div(
          class = "paper-step-heading",
          span(class = "paper-step-number", number),
          h3(title)
        ),
        div(class = "paper-step-body", ...)
      )
    }

    div(
      class = "deep-scientific-report",
      h2("Deep Learning Rainfall Prediction — Scientific Paper Analysis"),
      p(
        class = "lead",
        "A step-by-step, paper-ready interpretation from the research problem through analyses, tests, neural modelling, results, discussion and final conclusion."
      ),
      div(
        class = "paper-roadmap",
        h3("Recommended writing sequence"),
        tags$ol(
          tags$li("State the problem and research questions."),
          tags$li("Describe the data, quality audit and temporal design."),
          tags$li("Report exploratory analyses and statistical tests."),
          tags$li("Specify the selected neural architecture and training procedure."),
          tags$li("Present amount, occurrence, uncertainty and residual results."),
          tags$li("Discuss temporal generalization, forecast assumptions and limitations."),
          tags$li("Write a conclusion that follows directly from the evidence.")
        )
      ),
      paper_step(
        "1", "Research problem",
        p(
          "Monthly rainfall prediction is difficult because dry months, a right-skewed positive-amount distribution, annual seasonality, temporal dependence, extremes and possible non-stationarity may occur together. The scientific problem is therefore not only to estimate rainfall amount, but also to distinguish wet from dry occurrence, quantify uncertainty and establish out-of-sample temporal skill without leakage."
        )
      ),
      paper_step(
        "2", "Research questions and objectives",
        tags$ul(
          tags$li("Characterize rainfall distribution, intermittency, seasonality, dependence, trend, change and extremes."),
          tags$li("Determine whether the neural model improves holdout and rolling-origin accuracy relative to seasonal naive."),
          tags$li("Evaluate wet/dry occurrence separately from positive rainfall amount."),
          tags$li("Assess interval calibration and residual adequacy before interpreting future forecasts.")
        )
      ),
      paper_step(
        "3", "Data and chronological study design",
        p(
          nrow(rv$df), " monthly observations from ", min(rv$df$date),
          " to ", max(rv$df$date), " were divided into ", nrow(rv$train),
          " training observations and ", nrow(rv$test),
          " untouched final-holdout observations."
        ),
        p(
          "The quality audit records ", e$quality_failures,
          " blocking failures and ", e$quality_warnings,
          " warnings. Scaling, optimization and early stopping use training information only."
        )
      ),
      paper_step(
        "4", "Exploratory rainfall analysis",
        p(e$distribution_statement),
        p(e$seasonality_statement),
        p(
          "The wettest climatological month is ", e$wettest_month,
          " (mean ", fmt(e$wettest_mean, 3), ") and the driest is ",
          e$driest_month, " (mean ", fmt(e$driest_mean, 3), ")."
        ),
        p(
          "The selected extreme threshold is the ",
          fmt(100 * e$extreme_quantile, 0), "th percentile = ",
          fmt(e$extreme_threshold, 3), ", with ",
          fmt(e$extreme_count, 0), " exceedances."
        )
      ),
      paper_step(
        "5", "Required analyses, tests and interpretations",
        p(
          "The table links each scientific question to the required method, its observed result and the interpretation that should appear in the paper."
        ),
        div(class = "paper-table-scroll", tableOutput("deep_paper_tests_table")),
        h4("Integrated interpretation"),
        p(e$stationarity_statement),
        p(e$dependence_statement),
        p(e$trend_statement),
        p(e$external_statement)
      ),
      paper_step(
        "6", "Selected neural model and estimation",
        p(e$model_statement),
        p(
          "The internal best-training to best-validation loss gap is ",
          fmt(e$generalization_gap, 2),
          "%. This optimization diagnostic does not replace the untouched holdout or rolling-origin audit."
        )
      ),
      paper_step(
        "7", "Evaluation methodology",
        p(
          "The study evaluates the selected network on the untouched terminal holdout, compares RMSE with seasonal naive, and—when available—uses deep rolling-origin validation across several historical forecast origins. Amount accuracy, wet/dry occurrence, interval calibration and residual adequacy are interpreted separately."
        )
      ),
      paper_step(
        "8", "Model results",
        p(e$result_statement),
        p(e$occurrence_statement),
        p(e$uncertainty_statement),
        p(e$temporal_statement)
      ),
      paper_step(
        "9", "Residual analysis",
        p(e$residual_statement),
        div(
          class = if (any(e$residual_flags)) "warn" else "info",
          if (any(e$residual_flags)) {
            "At least one residual screen is flagged. The final paper must discuss the affected assumption and its forecasting consequence."
          } else if (e$residual$n < 24L) {
            "No strong residual defect is detected, but the short holdout gives the tests low power."
          } else {
            "The available screens do not identify a strong bias, dependence or variance-instability defect."
          }
        )
      ),
      paper_step(
        "10", "Future forecast interpretation",
        p(e$forecast_statement),
        p(
          "The future path should be presented as a conditional scenario, not as a deterministic prediction or causal climate projection."
        )
      ),
      paper_step(
        "11", "Evidence-based decision",
        div(class = "paper-table-scroll", tableOutput("deep_paper_decision_table")),
        div(
          class = conclusion_class,
          tags$b("Overall evidence classification: "),
          e$evidence_grade
        )
      ),
      paper_step(
        "12", "Discussion and limitations",
        tags$ul(
          tags$li("Deep-learning performance can vary with initialization and hyperparameters."),
          tags$li("A short monthly record may be insufficient for a high-capacity recurrent network."),
          tags$li("Future external-predictor scenarios are assumptions rather than known future values."),
          tags$li("Validation-calibrated intervals do not prove full time-series exchangeability."),
          tags$li("Extreme tail risk requires dedicated extreme-value analysis."),
          tags$li("Predictive associations do not establish causal climate effects."),
          tags$li("One favourable holdout does not establish universal model superiority.")
        )
      ),
      paper_step(
        "13", "Final scientific conclusion",
        div(
          class = paste("paper-final-conclusion", conclusion_class),
          p(e$final_conclusion)
        )
      ),
      div(
        class = "warn",
        tags$b("Scientific interpretation boundary: "),
        "The report distinguishes descriptive analysis, statistical testing and predictive validation. It does not convert non-rejection into proof, claim causal climate attribution, or infer universal superiority from a single dataset."
      )
    )
  })

  output$download_deep_report_md <- downloadHandler(
    filename = function() {
      paste0("deep_learning_rainfall_scientific_paper_", Sys.Date(), ".md")
    },
    content = function(file) {
      writeLines(deep_report_lines(), file, useBytes = TRUE)
    },
    contentType = "text/markdown"
  )
}

deep_only_css <- "
body{background:#f4f8fb;color:#172033}
.navbar-default{background:#0b2545;border:0;border-radius:0;box-shadow:0 2px 12px rgba(15,23,42,.18)}
.navbar-default .navbar-brand,.navbar-default .navbar-nav>li>a{color:#eaf6ff!important;font-weight:650}
.navbar-default .navbar-nav>.active>a,.navbar-default .navbar-nav>.active>a:focus,.navbar-default .navbar-nav>.active>a:hover{background:#116466!important;color:white!important}
.deep-only-hero{background:linear-gradient(125deg,#0b2545,#116466 66%,#2a9d8f);color:white;border-radius:18px;padding:24px 28px;margin:14px 0 20px;box-shadow:0 12px 30px rgba(11,37,69,.20)}
.deep-only-hero h2{margin:0 0 8px;font-weight:800;letter-spacing:-.02em}
.deep-only-hero p{margin:0;max-width:900px;font-size:16px;opacity:.94}
.deep-panel{background:white;border:1px solid #dbe7ef;border-radius:14px;padding:18px;margin-bottom:16px;box-shadow:0 5px 18px rgba(30,64,175,.06)}
.deep-panel h3,.deep-panel h4{color:#0b2545;font-weight:750}
.deep-step{display:inline-flex;align-items:center;justify-content:center;width:29px;height:29px;border-radius:50%;background:#116466;color:white;font-weight:800;margin-right:7px}
.sidebar{background:white;border:1px solid #dbe7ef;border-radius:14px;padding:16px;box-shadow:0 5px 18px rgba(30,64,175,.06)}
.deep-scientific-report{background:white;border:1px solid #dbe7ef;border-radius:16px;padding:24px;line-height:1.65}
.deep-scientific-report h2,.deep-scientific-report h3{color:#0b2545}
.deep-scientific-report h3{border-bottom:1px solid #dbe7ef;padding-bottom:7px;margin-top:24px}
.paper-roadmap{background:linear-gradient(135deg,#eff6ff,#ecfdf5);border:1px solid #bfdbfe;border-radius:14px;padding:18px 22px;margin:16px 0 22px}
.paper-roadmap h3{border:0;margin:0 0 10px;padding:0}
.paper-roadmap ol{margin-bottom:0;padding-left:24px;columns:2;column-gap:34px}
.paper-roadmap li{break-inside:avoid;margin-bottom:7px}
.paper-step-card{background:#fff;border:1px solid #dbe7ef;border-radius:14px;margin:16px 0;padding:0 20px 18px;box-shadow:0 4px 14px rgba(15,23,42,.05)}
.paper-step-heading{display:flex;align-items:center;gap:11px;border-bottom:1px solid #dbe7ef;padding:14px 0 10px}
.paper-step-heading h3{border:0!important;margin:0!important;padding:0!important;color:#0b2545}
.paper-step-number{display:inline-flex;align-items:center;justify-content:center;min-width:34px;height:34px;padding:0 8px;border-radius:18px;background:#116466;color:#fff;font-weight:800;font-variant-numeric:tabular-nums}
.paper-step-body{padding-top:13px;color:#263548}
.paper-step-body p:last-child,.paper-step-body ul:last-child{margin-bottom:0}
.paper-table-scroll{width:100%;overflow-x:auto;margin:10px 0 16px}
.paper-table-scroll table{min-width:900px;font-size:12px}
.paper-final-conclusion{border-radius:10px;padding:16px 18px;line-height:1.75}
.paper-final-conclusion p{margin:0;font-size:15px}
.deep-diagram-output{min-height:260px;margin-top:12px}
.deep-diagram-output .shiny-html-output{min-height:260px}
.tab-content{padding-top:8px}
.btn-success{background:#116466;border-color:#116466}
.btn-success:hover,.btn-success:focus{background:#0b4f51;border-color:#0b4f51}
@media(max-width:767px){.deep-only-hero{padding:18px}.deep-only-hero h2{font-size:25px}.paper-roadmap ol{columns:1}.paper-step-card{padding-left:13px;padding-right:13px}}
"

deep_diagram_js <- "
(function(){
  if (window.__deepDiagramViewerInstalled) return;
  window.__deepDiagramViewerInstalled = true;

  function applyZoom(input) {
    var viewer = input.closest('.deep-svg-viewer');
    if (!viewer) return;
    var viewport = viewer.querySelector('.deep-svg-viewport');
    var stage = viewer.querySelector('.deep-svg-stage');
    var value = viewer.querySelector('.deep-svg-zoom-value');
    if (!viewport || !stage) return;

    var oldWidth = Math.max(viewport.scrollWidth, 1);
    var oldHeight = Math.max(viewport.scrollHeight, 1);
    var centreX = (viewport.scrollLeft + viewport.clientWidth / 2) / oldWidth;
    var centreY = (viewport.scrollTop + viewport.clientHeight / 2) / oldHeight;
    var zoom = Math.max(50, Math.min(350, Number(input.value) || 100));

    stage.style.width = zoom + '%';
    if (value) value.textContent = zoom + '%';

    window.requestAnimationFrame(function(){
      viewport.scrollLeft = centreX * viewport.scrollWidth - viewport.clientWidth / 2;
      viewport.scrollTop = centreY * viewport.scrollHeight - viewport.clientHeight / 2;
    });
  }

  document.addEventListener('input', function(event){
    if (event.target && event.target.classList.contains('deep-svg-zoom-range')) {
      applyZoom(event.target);
    }
  });

  var drag = null;
  document.addEventListener('pointerdown', function(event){
    if (event.button !== 0) return;
    var viewport = event.target.closest('.deep-svg-viewport');
    if (!viewport || event.target.closest('a,button,input,label')) return;
    drag = {
      viewport: viewport,
      pointerId: event.pointerId,
      x: event.clientX,
      y: event.clientY,
      left: viewport.scrollLeft,
      top: viewport.scrollTop
    };
    viewport.classList.add('is-dragging');
    if (viewport.setPointerCapture) viewport.setPointerCapture(event.pointerId);
    event.preventDefault();
  });

  document.addEventListener('pointermove', function(event){
    if (!drag || event.pointerId !== drag.pointerId) return;
    drag.viewport.scrollLeft = drag.left - (event.clientX - drag.x);
    drag.viewport.scrollTop = drag.top - (event.clientY - drag.y);
    event.preventDefault();
  });

  function stopDrag(event) {
    if (!drag || (event.pointerId != null && event.pointerId !== drag.pointerId)) return;
    drag.viewport.classList.remove('is-dragging');
    if (drag.viewport.releasePointerCapture) {
      try { drag.viewport.releasePointerCapture(drag.pointerId); } catch (ignore) {}
    }
    drag = null;
  }

  document.addEventListener('pointerup', stopDrag);
  document.addEventListener('pointercancel', stopDrag);
})();
"

deep_only_ui <- fluidPage(
  tags$head(
    tags$style(HTML(css)),
    tags$style(HTML(deep_only_css)),
    tags$script(HTML(deep_diagram_js))
  ),

  navbarPage(
    "Deep Learning Rainfall Prediction v7",
    id = "deep_only_nav",
    collapsible = TRUE,

    tabPanel(
      "Workspace",
      icon = icon("database"),
      sidebarLayout(
        sidebarPanel(
          width = 3,
          class = "sidebar",
          h4(span(class = "deep-step", "1"), "Data source"),
          radioButtons(
            "data_source", NULL,
            choices = c(
              "Sample rainfall data" = "sample",
              "Upload CSV / Excel" = "file"
            ),
            selected = "sample"
          ),
          conditionalPanel(
            "input.data_source == 'sample'",
            selectInput(
              "climate", "Climate regime",
              c("temperate", "tropical", "arid", "monsoon")
            ),
            sliderInput("years", "Years", min = 8, max = 35, value = 18),
            numericInput("sample_seed", "Sample seed", 42, min = 1),
            checkboxGroupInput(
              "sample_external_cols", "External predictors",
              choices = c(
                "Temperature" = "temperature",
                "Pressure" = "pressure",
                "Humidity proxy" = "humidity_proxy",
                "ENSO index" = "enso_index",
                "NAO index" = "nao_index"
              ),
              selected = c(
                "temperature", "pressure", "humidity_proxy",
                "enso_index", "nao_index"
              )
            ),
            fluidRow(
              column(6, actionButton(
                "sample_select_all_xreg", "Select all",
                class = "btn-default btn-xs btn-block"
              )),
              column(6, actionButton(
                "sample_clear_xreg", "Clear",
                class = "btn-default btn-xs btn-block"
              ))
            )
          ),
          conditionalPanel(
            "input.data_source == 'file'",
            fileInput(
              "data_file", "Monthly rainfall data",
              accept = c(".csv", ".xlsx", ".xls")
            ),
            uiOutput("source_file_format_controls"),
            uiOutput("column_selector")
          ),
          hr(),
          h4(span(class = "deep-step", "2"), "Temporal design"),
          sliderInput("test_n", "Untouched holdout months", 6, 36, 12),
          sliderInput("val_n", "Training-validation months", 6, 24, 12),
          sliderInput("future_h", "Future horizon", 3, 48, 12),
          hr(),
          h4(span(class = "deep-step", "3"), "Future predictors"),
          selectInput(
            "xreg_eval_mode", "Holdout predictor availability",
            choices = c(
              "Operational: predictors unknown" = "scenario",
              "Conditional: observed predictors" = "observed"
            ),
            selected = "scenario"
          ),
          selectInput(
            "xreg_fallback_strategy", "Future-predictor fallback",
            choices = c(
              "Monthly climatology" = "climatology",
              "Repeat last 12 months" = "seasonal_last",
              "Last observed value" = "last",
              "Historical mean" = "mean"
            ),
            selected = "climatology"
          ),
          fileInput(
            "future_xreg_file", "Future-predictor scenario CSV (optional)",
            accept = ".csv"
          ),
          div(
            style = "display:none;",
            checkboxInput("bootstrap_pi", "Unused compatibility input", FALSE)
          ),
          uiOutput("config_dirty_status"),
          actionButton(
            "load_data", "Apply and audit data",
            class = "btn-primary btn-block", icon = icon("check")
          )
        ),
        mainPanel(
          width = 9,
          div(
            class = "deep-only-hero",
            h2("Deep Learning Rainfall Prediction Laboratory"),
            p(
              "A focused, leakage-aware workspace for intermittent monthly rainfall using LSTM, GRU or RNN networks, a wet/dry hurdle objective, temporal attention and rolling-origin validation."
            )
          ),
          uiOutput("deep_readiness_ui"),
          tabsetPanel(
            tabPanel(
              "Overview",
              br(),
              uiOutput("source_status"),
              uiOutput("data_status"),
              div(
                class = "deep-panel",
                plotOutput("data_plot", height = 350)
              ),
              div(
                class = "deep-panel",
                h4("Rainfall target summary"),
                tableOutput("data_summary")
              )
            ),
            tabPanel(
              "Dataset",
              br(),
              div(class = "deep-panel", DT::DTOutput("raw_data_table"))
            ),
            tabPanel(
              "Quality & Split",
              br(),
              h4("Data-quality audit"),
              DT::DTOutput("quality_table"),
              hr(),
              h4("Chronological split"),
              DT::DTOutput("split_table")
            ),
            tabPanel(
              "Predictors",
              br(),
              uiOutput("external_selection_status"),
              DT::DTOutput("selected_regressor_audit_dt"),
              hr(),
              plotOutput("external_plot", height = 340)
            ),
            tabPanel(
              "Environment",
              br(),
              verbatimTextOutput("package_status")
            )
          )
        )
      )
    ),

    tabPanel(
      "Rainfall Exploration",
      icon = icon("chart-line"),
      sidebarLayout(
        sidebarPanel(
          width = 3,
          class = "sidebar",
          h4("Analysis controls"),
          selectInput(
            "stats_alpha", "Significance level",
            choices = c("0.01" = 0.01, "0.05" = 0.05, "0.10" = 0.10),
            selected = 0.05
          ),
          selectInput(
            "stats_boot_reps", "Year-block bootstrap replicates",
            choices = c("250" = 250, "500" = 500, "1000" = 1000),
            selected = 500
          ),
          sliderInput(
            "stats_max_lag", "Maximum dependence lag",
            min = 12, max = 60, value = 36, step = 12
          ),
          selectInput(
            "stats_extreme_prob", "Extreme threshold",
            choices = c(
              "90th percentile" = 0.90,
              "95th percentile" = 0.95,
              "99th percentile" = 0.99
            ),
            selected = 0.95
          ),
          actionButton(
            "run_stats", "Recompute exploration",
            class = "btn-primary btn-block", icon = icon("calculator")
          ),
          br(),
          uiOutput("stats_status"),
          div(
            class = "info",
            "Exploration supports architecture selection; it does not use holdout targets to train the neural model."
          )
        ),
        mainPanel(
          width = 9,
          div(
            class = "deep-only-hero",
            h2("Rainfall structure before neural modelling"),
            p("Audit seasonality, intermittency, dependence, distributional asymmetry, extremes and trend before choosing network capacity and lookback.")
          ),
          tabsetPanel(
            tabPanel(
              "Seasonality",
              br(),
              fluidRow(
                column(6, plotOutput("stl_plot", height = 320)),
                column(6, plotOutput("monthly_plot", height = 320))
              ),
              plotOutput("monthly_ci_plot", height = 330),
              DT::DTOutput("monthly_stats_dt")
            ),
            tabPanel(
              "Distribution & Extremes",
              br(),
              fluidRow(
                column(6, plotOutput("distribution_plot", height = 330)),
                column(6, plotOutput("extreme_timeline_plot", height = 330))
              ),
              DT::DTOutput("distribution_stats_dt"),
              hr(),
              DT::DTOutput("extreme_threshold_dt")
            ),
            tabPanel(
              "Dependence",
              br(),
              fluidRow(
                column(6, plotOutput("acf_pacf_plot", height = 360)),
                column(6, plotOutput("spectrum_plot", height = 360))
              ),
              h4("Stationarity evidence"),
              DT::DTOutput("stationarity_dt"),
              h4("Autocorrelation evidence"),
              DT::DTOutput("dependence_dt")
            ),
            tabPanel(
              "Trend & Change",
              br(),
              plotOutput("annual_trend_plot", height = 370),
              DT::DTOutput("trend_change_dt")
            ),
            tabPanel(
              "Lag Features",
              br(),
              div(
                class = "warn",
                "Target-derived lag features are diagnostic only; future rainfall-derived regressors are never supplied to the forecast model."
              ),
              plotOutput("feature_cor_plot", height = 420),
              tableOutput("feature_preview")
            )
          )
        )
      )
    ),

    tabPanel(
      "Neural Model Studio",
      icon = icon("brain"),
      sidebarLayout(
        sidebarPanel(
          width = 3,
          class = "sidebar",
          uiOutput("torch_availability"),
          h4("Architecture preset"),
          selectInput(
            "deep_preset", "Preset",
            choices = c(
              "Small monthly dataset" = "small",
              "Balanced (recommended)" = "balanced",
              "Higher capacity" = "capacity"
            ),
            selected = "balanced"
          ),
          actionButton(
            "apply_deep_preset", "Apply preset",
            class = "btn-default btn-block", icon = icon("sliders-h")
          ),
          selectInput(
            "deep_cell", "Recurrent cell",
            c("LSTM", "GRU", "RNN"), selected = "LSTM"
          ),
          selectInput(
            "deep_objective", "Rainfall objective",
            choices = c(
              "Wet/dry + positive amount" = "hurdle",
              "Continuous amount only" = "amount"
            ),
            selected = "hurdle"
          ),
          conditionalPanel(
            "input.deep_objective == 'hurdle'",
            numericInput(
              "deep_wet_threshold", "Wet-month threshold",
              value = 1, min = 0, step = 0.5
            ),
            sliderInput(
              "deep_occurrence_weight", "Occurrence-loss weight",
              min = 0.1, max = 2, value = 0.5, step = 0.1
            )
          ),
          checkboxInput("deep_log", "log1p rainfall transform", TRUE),
          hr(),
          h4("Network"),
          sliderInput("deep_lookback", "Lookback months", 3, 36, 12),
          sliderInput("deep_hidden", "Hidden units", 8, 128, 32, step = 8),
          sliderInput("deep_layers", "Recurrent layers", 1, 3, 1),
          checkboxInput("deep_attention", "Temporal attention", TRUE),
          checkboxInput("deep_bidirectional", "Bidirectional past encoder", FALSE),
          sliderInput("deep_dropout", "Dropout", 0, 0.5, 0.15, step = 0.05),
          hr(),
          h4("Optimization"),
          selectInput(
            "deep_loss", "Amount loss",
            choices = c(
              "Huber / smooth-L1" = "huber",
              "Mean squared error" = "mse",
              "Mean absolute error" = "mae"
            ),
            selected = "huber"
          ),
          selectInput(
            "deep_batch_size", "Mini-batch size",
            choices = c(8, 16, 32, 64), selected = 16
          ),
          sliderInput(
            "deep_validation_fraction", "Internal validation fraction",
            min = 0.10, max = 0.30, value = 0.15, step = 0.05
          ),
          sliderInput("deep_epochs", "Maximum epochs", 30, 500, 220, step = 10),
          sliderInput("deep_patience", "Early-stopping patience", 5, 60, 25),
          numericInput("deep_lr", "Learning rate", 0.001, min = 0.00005, step = 0.0001),
          numericInput("deep_weight_decay", "AdamW weight decay", 0.001, min = 0, step = 0.0001),
          numericInput("deep_gradient_clip", "Gradient clipping norm", 1, min = 0.1, step = 0.1),
          selectInput(
            "deep_device", "Compute device",
            choices = c(
              "Safe automatic (CPU)" = "auto",
              "CPU" = "cpu",
              "CUDA GPU (advanced)" = "cuda"
            ),
            selected = "auto"
          ),
          numericInput("deep_seed", "Reproducibility seed", 42, min = 1),
          uiOutput("deep_configuration_advice"),
          actionButton(
            "fit_deep", "Train rainfall network",
            class = "btn-success btn-block", icon = icon("play")
          )
        ),
        mainPanel(
          width = 9,
          div(
            class = "deep-only-hero",
            h2("Rainfall Neural Model Studio"),
            p("Train a two-part occurrence/amount network or continuous rainfall model with leakage-safe scaling, mini-batch AdamW, early stopping and validation-calibrated uncertainty.")
          ),
          uiOutput("deep_status"),
          uiOutput("deep_error_panel"),
          uiOutput("deep_metric_cards"),
          tabsetPanel(
            tabPanel(
              "Forecast Evidence",
              br(),
              uiOutput("deep_equation"),
              h4("Holdout amount metrics"),
              tableOutput("deep_metrics"),
              h4("Deep model versus required benchmark"),
              tableOutput("deep_baseline_table"),
              h4("Wet/dry occurrence metrics"),
              fluidRow(
                column(
                  6,
                  tableOutput("deep_event_metrics"),
                  uiOutput("deep_event_metrics_note")
                ),
                column(6, plotOutput("deep_occurrence_plot", height = 390))
              ),
              fluidRow(
                column(6, plotOutput("deep_test_plot", height = 320)),
                column(6, plotOutput("deep_future_plot", height = 320))
              ),
              hr(),
              downloadButton(
                "download_deep_future_csv", "Download future forecast CSV"
              ),
              br(), br(),
              tableOutput("deep_future_table")
            ),
            tabPanel(
              "Training Diagnostics",
              br(),
              uiOutput("deep_generalization_ui"),
              fluidRow(
                column(7, plotOutput("deep_loss_plot", height = 350)),
                column(5, tableOutput("deep_training_summary"))
              ),
              DT::DTOutput("deep_training_history_dt")
            ),
            tabPanel(
              "Residual Analysis",
              br(),
              uiOutput("deep_residual_summary_ui"),
              downloadButton(
                "download_deep_residuals_csv", "Download residuals CSV"
              ),
              br(), br(),
              div(
                class = "info",
                "Residuals use actual minus forecast on the untouched holdout. Positive values indicate underforecasting; negative values indicate overforecasting."
              ),
              fluidRow(
                column(6, plotOutput("deep_residual_time_plot", height = 330)),
                column(6, plotOutput("deep_residual_fitted_plot", height = 330))
              ),
              fluidRow(
                column(6, plotOutput("deep_residual_distribution_plot", height = 330)),
                column(6, plotOutput("deep_residual_qq_plot", height = 330))
              ),
              plotOutput("deep_residual_acf_plot", height = 350),
              h4("Residual diagnostic tests and screens"),
              tableOutput("deep_residual_tests_table"),
              div(
                class = "warn",
                "Normality is not required for an accurate point forecast. Give greater weight to bias, remaining temporal dependence, changing variance, extreme residuals and rolling-origin stability."
              )
            ),
            tabPanel(
              "Attention & Parameters",
              br(),
              plotOutput("deep_attention_plot", height = 440),
              hr(),
              DT::DTOutput("deep_parameter_dt")
            )
          )
        )
      )
    ),

    tabPanel(
      "Temporal Validation",
      icon = icon("route"),
      sidebarLayout(
        sidebarPanel(
          width = 3,
          class = "sidebar",
          h4("Rolling-origin design"),
          sliderInput("deep_cv_folds", "Forecast origins", 3, 8, 4),
          sliderInput("deep_cv_h", "Horizon per origin", 1, 12, 3),
          sliderInput("deep_cv_initial", "Minimum history", 36, 180, 72, step = 12),
          actionButton(
            "run_deep_cv", "Run deep rolling validation",
            class = "btn-primary btn-block", icon = icon("sync-alt")
          ),
          div(
            class = "info",
            "Each origin remains inside the training partition. Seasonal naive is retained only as the minimum scientific benchmark."
          )
        ),
        mainPanel(
          width = 9,
          div(
            class = "deep-only-hero",
            h2("Temporal Generalization Audit"),
            p("Evaluate whether the configured neural architecture remains useful across historical forecast origins rather than relying on one favourable holdout.")
          ),
          uiOutput("deep_cv_status"),
          tableOutput("deep_cv_summary"),
          plotOutput("deep_cv_plot", height = 400),
          DT::DTOutput("deep_cv_errors_dt")
        )
      )
    ),

    tabPanel(
      "Architecture",
      icon = icon("project-diagram"),
      fluidPage(
        div(
          class = "deep-only-hero",
          h2("Neural Architecture & Data Flow"),
          p("Inspect, zoom and export the data-isolation pipeline, recursive forecast architecture and detailed selected recurrent network.")
        ),
        tabsetPanel(
          id = "deep_architecture_tab",
          tabPanel(
            "Pipeline overview",
            br(),
            downloadButton("download_deep_pipeline_svg", "Download SVG"),
            div(
              class = "deep-diagram-output",
              uiOutput("deep_pipeline_svg_ui")
            ),
            div(
              class = "diagram-guide",
              tags$b("Diagram guide: "),
              "the untouched holdout is isolated before fitting, and every scaling step uses training history only."
            )
          ),
          tabPanel(
            "Forecast architecture pipeline",
            br(),
            downloadButton("download_deep_forecast_svg", "Download SVG"),
            div(
              class = "deep-diagram-output",
              uiOutput("deep_forecast_svg_ui")
            ),
            div(
              class = "diagram-guide",
              tags$b("Diagram guide: "),
              "the network combines the evolving rainfall-history window with target-month predictor assumptions for recursive forecasting."
            ),
            h4("Stage-by-stage forecast contract"),
            tableOutput("deep_forecast_pipeline_table")
          ),
          tabPanel(
            "Detailed selected neural model",
            br(),
            uiOutput("deep_selected_model_status_ui"),
            downloadButton("download_deep_detailed_svg", "Download SVG"),
            div(
              class = "deep-diagram-output",
              uiOutput("deep_detailed_svg_ui")
            ),
            div(
              class = "diagram-guide",
              tags$b("Diagram guide: "),
              "the diagram reflects the current cell, depth, hidden width, directionality, attention and occurrence/amount heads."
            ),
            h4("Selected architecture specification"),
            tableOutput("deep_selected_model_spec_table")
          )
        )
      )
    ),

    tabPanel(
      "Scientific Paper",
      icon = icon("file-alt"),
      fluidPage(
        div(
          class = "deep-only-hero",
          h2("Paper-Style Analysis & Scientific Conclusion"),
          p("Write the analysis in a defensible sequence from the research problem through data diagnostics, tests, neural modelling, results, residuals, forecast interpretation, limitations and final conclusion.")
        ),
        downloadButton(
          "download_deep_report_md", "Download paper-style analysis (Markdown)"
        ),
        br(), br(),
        uiOutput("deep_report_ui"),
        div(
          class = "deep-panel",
          h3("Methodological safeguards"),
          tags$ul(
            tags$li("The final holdout is not used for scaling, optimization or early stopping."),
            tags$li("Wet/dry occurrence is evaluated separately from positive rainfall amount."),
            tags$li("Seasonal naive is used only as the minimum forecasting benchmark."),
            tags$li("Rolling-origin validation is required before claiming temporal generalization."),
            tags$li("Future external predictors are explicit scenarios or documented fallbacks."),
            tags$li("Extreme-event risk is not reduced to mean-error metrics.")
          )
        )
      )
    )
  )
)

ui <- deep_only_ui

shinyApp(ui, server)
