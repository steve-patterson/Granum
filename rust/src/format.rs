//! Claim-format errors: a malformed claim is refused before any checking.
//! This is a separate class from the 25 kernel [`ErrorCode`]s — a format error
//! is never a kernel verdict and never a pass.
//!
//! [`ErrorCode`]: crate::ErrorCode

use std::fmt;

/// A malformed JSON claim (missing/unexpected field, bad type, float token, etc.).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FormatError {
    /// What is wrong, in words.
    pub message: String,
}

impl FormatError {
    /// A format error with a message.
    pub fn new(message: impl Into<String>) -> Self {
        FormatError { message: message.into() }
    }

    /// Does the message mention `want` (case-insensitive, quotes ignored)? Used to
    /// match a suite's `expect_format_error` text.
    pub fn matches(&self, want: &str) -> bool {
        let norm = |s: &str| s.to_lowercase().replace(['\'', '"'], "");
        norm(&self.message).contains(&norm(want))
    }
}

impl fmt::Display for FormatError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "FormatError: {}", self.message)
    }
}

impl std::error::Error for FormatError {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn format_error_is_not_a_kernel_code() {
        let e = FormatError::new("exhaustive must be an object, got 3");
        assert!(e.matches("Exhaustive must be an object"));
        assert!(!e.matches("Overflow"));
        assert!(e.to_string().starts_with("FormatError"));
    }
}
