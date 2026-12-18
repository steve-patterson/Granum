//! Strict RFC 8259 JSON parser and value helpers (zero external dependencies).
//!
//! Rejects duplicate object keys, non-RFC numbers, invalid `\uXXXX` escapes or
//! lone UTF-16 surrogates, floats anywhere in a claim, and excessive nesting depth.

use std::collections::BTreeSet;

/// Maximum JSON nesting depth accepted by the strict parser.
pub const MAX_PARSE_DEPTH: usize = 128;

/// A parsed JSON value. Numbers are stored verbatim as strings so floats are
/// never rounded or coerced and arbitrary-precision integers stay exact.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum J {
    /// JSON `null`.
    Null,
    /// JSON boolean.
    Bool(bool),
    /// Exact JSON number literal text.
    Num(String),
    /// Decoded UTF-8 JSON string.
    Str(String),
    /// JSON array.
    Arr(Vec<J>),
    /// JSON object (insertion-ordered key/value pairs; duplicate keys rejected).
    Obj(Vec<(String, J)>),
}

impl J {
    /// Look up an object field by key.
    pub fn get(&self, k: &str) -> Option<&J> {
        match self {
            J::Obj(kv) => kv.iter().find(|(a, _)| a == k).map(|(_, v)| v),
            _ => None,
        }
    }

    /// Borrow array items if `J::Arr`.
    pub fn as_arr(&self) -> Option<&[J]> {
        match self {
            J::Arr(a) => Some(a),
            _ => None,
        }
    }

    /// Borrow object entries if `J::Obj`.
    pub fn as_obj(&self) -> Option<&[(String, J)]> {
        match self {
            J::Obj(o) => Some(o),
            _ => None,
        }
    }

    /// Borrow string contents if `J::Str`.
    pub fn as_str(&self) -> Option<&str> {
        match self {
            J::Str(s) => Some(s),
            _ => None,
        }
    }

    /// Exact integer value as `i128` iff `J::Num` with no decimal point or exponent.
    pub fn as_i128(&self) -> Option<i128> {
        match self {
            J::Num(s) if !s.contains(['.', 'e', 'E']) => s.parse::<i128>().ok(),
            _ => None,
        }
    }

    /// Exact integer value as `i64` iff `J::Num` with no decimal point or exponent.
    pub fn as_i64(&self) -> Option<i64> {
        match self {
            J::Num(s) if !s.contains(['.', 'e', 'E']) => s.parse::<i64>().ok(),
            _ => None,
        }
    }

    /// Exact integer value as `u64` iff `J::Num` with no decimal point or exponent.
    pub fn as_u64(&self) -> Option<u64> {
        match self {
            J::Num(s) if !s.contains(['.', 'e', 'E']) => s.parse::<u64>().ok(),
            _ => None,
        }
    }

    /// Exact integer value as `u32` iff `J::Num` with no decimal point or exponent.
    pub fn as_u32(&self) -> Option<u32> {
        match self {
            J::Num(s) if !s.contains(['.', 'e', 'E']) => s.parse::<u32>().ok(),
            _ => None,
        }
    }

    /// Exact integer value as `usize` iff `J::Num` with no decimal point or exponent.
    pub fn as_usize(&self) -> Option<usize> {
        match self {
            J::Num(s) if !s.contains(['.', 'e', 'E']) => s.parse::<usize>().ok(),
            _ => None,
        }
    }
}

struct Parser<'a> {
    b: &'a [u8],
    i: usize,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<u8> {
        self.b.get(self.i).copied()
    }

    fn ws(&mut self) {
        while let Some(c) = self.peek() {
            if matches!(c, b' ' | b'\t' | b'\r' | b'\n') {
                self.i = self.i.saturating_add(1);
            } else {
                break;
            }
        }
    }

    fn take(&mut self, c: u8) -> Result<(), String> {
        self.ws();
        match self.peek() {
            Some(got) if got == c => {
                self.i = self.i.saturating_add(1);
                Ok(())
            }
            Some(got) => Err(format!("expected '{}' at byte {}, got '{}'", c as char, self.i, got as char)),
            None => Err(format!("unexpected end of input (expected '{}')", c as char)),
        }
    }

    fn read_hex4(&mut self) -> Result<u16, String> {
        let mut val: u16 = 0;
        for _ in 0..4 {
            let Some(b) = self.peek() else {
                return Err("unterminated \\uXXXX escape".into());
            };
            let d = match b {
                b'0'..=b'9' => u16::from(b.saturating_sub(b'0')),
                b'a'..=b'f' => u16::from(b.saturating_sub(b'a')).saturating_add(10),
                b'A'..=b'F' => u16::from(b.saturating_sub(b'A')).saturating_add(10),
                _ => return Err(format!("invalid hex digit '{}' in \\uXXXX escape at byte {}", b as char, self.i)),
            };
            val = val.saturating_mul(16).saturating_add(d);
            self.i = self.i.saturating_add(1);
        }
        Ok(val)
    }

    fn string(&mut self) -> Result<String, String> {
        self.take(b'"')?;
        let mut s = String::new();
        while let Some(c) = self.peek() {
            self.i = self.i.saturating_add(1);
            if c == b'"' {
                return Ok(s);
            }
            if c < 0x20 {
                return Err(format!("unescaped control character 0x{c:02x} in string at byte {}", self.i));
            }
            if c == b'\\' {
                let Some(e) = self.peek() else {
                    return Err("unterminated escape sequence".into());
                };
                self.i = self.i.saturating_add(1);
                match e {
                    b'"' => s.push('"'),
                    b'\\' => s.push('\\'),
                    b'/' => s.push('/'),
                    b'b' => s.push('\u{0008}'),
                    b'f' => s.push('\u{000C}'),
                    b'n' => s.push('\n'),
                    b'r' => s.push('\r'),
                    b't' => s.push('\t'),
                    b'u' => {
                        let code = self.read_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            // High surrogate must be followed by \uXXXX low surrogate.
                            if self.peek() != Some(b'\\') || self.b.get(self.i.saturating_add(1)) != Some(&b'u') {
                                return Err(format!("lone high surrogate \\u{code:04X}"));
                            }
                            self.i = self.i.saturating_add(2);
                            let lo = self.read_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&lo) {
                                return Err(format!("invalid low surrogate \\u{lo:04X}"));
                            }
                            let hi_part = u32::from(code.saturating_sub(0xD800)).saturating_mul(0x400);
                            let lo_part = u32::from(lo.saturating_sub(0xDC00));
                            let cp = 0x10000u32.saturating_add(hi_part).saturating_add(lo_part);
                            let Some(ch) = char::from_u32(cp) else {
                                return Err(format!("invalid unicode scalar U+{cp:04X}"));
                            };
                            s.push(ch);
                        } else if (0xDC00..=0xDFFF).contains(&code) {
                            return Err(format!("lone low surrogate \\u{code:04X}"));
                        } else {
                            let Some(ch) = char::from_u32(u32::from(code)) else {
                                return Err(format!("invalid unicode scalar \\u{code:04X}"));
                            };
                            s.push(ch);
                        }
                    }
                    other => return Err(format!("invalid string escape '\\{}'", other as char)),
                }
            } else {
                // Copy full UTF-8 sequence starting at `self.i - 1`.
                let start = self.i.saturating_sub(1);
                let rest = core::str::from_utf8(self.b.get(start..).unwrap_or(&[]))
                    .map_err(|_| "invalid UTF-8 in string".to_string())?;
                let Some(ch) = rest.chars().next() else {
                    return Err("unexpected end of string".into());
                };
                s.push(ch);
                self.i = start.saturating_add(ch.len_utf8());
            }
        }
        Err("unterminated JSON string".into())
    }

    fn number(&mut self) -> Result<String, String> {
        let start = self.i;
        if self.peek() == Some(b'-') {
            self.i = self.i.saturating_add(1);
        }
        match self.peek() {
            Some(b'0') => {
                self.i = self.i.saturating_add(1);
                if self.peek().is_some_and(|c| c.is_ascii_digit()) {
                    return Err(format!("leading zero in JSON number at byte {start}"));
                }
            }
            Some(b'1'..=b'9') => {
                self.i = self.i.saturating_add(1);
                while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                    self.i = self.i.saturating_add(1);
                }
            }
            _ => return Err(format!("invalid JSON number at byte {start}")),
        }
        if self.peek() == Some(b'.') {
            self.i = self.i.saturating_add(1);
            if !self.peek().is_some_and(|c| c.is_ascii_digit()) {
                return Err(format!("missing fractional digits in JSON number at byte {start}"));
            }
            while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                self.i = self.i.saturating_add(1);
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.i = self.i.saturating_add(1);
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.i = self.i.saturating_add(1);
            }
            if !self.peek().is_some_and(|c| c.is_ascii_digit()) {
                return Err(format!("missing exponent digits in JSON number at byte {start}"));
            }
            while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                self.i = self.i.saturating_add(1);
            }
        }
        let slice = self.b.get(start..self.i).unwrap_or(&[]);
        core::str::from_utf8(slice)
            .map(str::to_string)
            .map_err(|_| "invalid UTF-8 in number".into())
    }

    fn val(&mut self) -> Result<J, String> {
        self.ws();
        let Some(c) = self.peek() else {
            return Err("unexpected end of JSON input".into());
        };
        match c {
            b'"' => Ok(J::Str(self.string()?)),
            b'[' => {
                self.depth = self.depth.saturating_add(1);
                if self.depth > MAX_PARSE_DEPTH {
                    return Err(format!("JSON nesting depth exceeds limit {MAX_PARSE_DEPTH}"));
                }
                self.i = self.i.saturating_add(1);
                let mut v = Vec::new();
                self.ws();
                if self.peek() == Some(b']') {
                    self.i = self.i.saturating_add(1);
                    self.depth = self.depth.saturating_sub(1);
                    return Ok(J::Arr(v));
                }
                loop {
                    v.push(self.val()?);
                    self.ws();
                    match self.peek() {
                        Some(b',') => self.i = self.i.saturating_add(1),
                        Some(b']') => {
                            self.i = self.i.saturating_add(1);
                            break;
                        }
                        _ => return Err(format!("expected ',' or ']' in array at byte {}", self.i)),
                    }
                }
                self.depth = self.depth.saturating_sub(1);
                Ok(J::Arr(v))
            }
            b'{' => {
                self.depth = self.depth.saturating_add(1);
                if self.depth > MAX_PARSE_DEPTH {
                    return Err(format!("JSON nesting depth exceeds limit {MAX_PARSE_DEPTH}"));
                }
                self.i = self.i.saturating_add(1);
                let mut kv = Vec::new();
                let mut seen: BTreeSet<String> = BTreeSet::new();
                self.ws();
                if self.peek() == Some(b'}') {
                    self.i = self.i.saturating_add(1);
                    self.depth = self.depth.saturating_sub(1);
                    return Ok(J::Obj(kv));
                }
                loop {
                    let k = self.string()?;
                    if !seen.insert(k.clone()) {
                        return Err(format!("duplicate JSON object key '{k}'"));
                    }
                    self.take(b':')?;
                    let v = self.val()?;
                    kv.push((k, v));
                    self.ws();
                    match self.peek() {
                        Some(b',') => self.i = self.i.saturating_add(1),
                        Some(b'}') => {
                            self.i = self.i.saturating_add(1);
                            break;
                        }
                        _ => return Err(format!("expected ',' or '}}' in object at byte {}", self.i)),
                    }
                }
                self.depth = self.depth.saturating_sub(1);
                Ok(J::Obj(kv))
            }
            b't' => self.lit(b"true", J::Bool(true)),
            b'f' => self.lit(b"false", J::Bool(false)),
            b'n' => self.lit(b"null", J::Null),
            b'-' | b'0'..=b'9' => Ok(J::Num(self.number()?)),
            other => Err(format!("unexpected character '{}' at byte {}", other as char, self.i)),
        }
    }

    fn lit(&mut self, word: &[u8], val: J) -> Result<J, String> {
        let end = self.i.saturating_add(word.len());
        if self.b.get(self.i..end) == Some(word) {
            self.i = end;
            Ok(val)
        } else {
            Err(format!("invalid JSON literal at byte {}", self.i))
        }
    }
}

/// Parse a strict RFC 8259 JSON document, rejecting trailing tokens, duplicate
/// keys, invalid numbers/escapes, and excessive recursion depth.
pub fn parse_json_strict(text: &str) -> Result<J, String> {
    let mut p = Parser { b: text.as_bytes(), i: 0, depth: 0 };
    let v = p.val()?;
    p.ws();
    if p.i != p.b.len() {
        return Err(format!("trailing characters after JSON value at byte {}", p.i));
    }
    Ok(v)
}

/// Reject any floating-point / scientific-notation JSON number anywhere in `j`.
pub fn no_floats(j: &J, path: &str) -> Result<(), String> {
    match j {
        J::Num(s) if s.contains(['.', 'e', 'E']) => {
            Err(format!("float literal '{s}' is not permitted at {path}"))
        }
        J::Arr(a) => {
            for (idx, x) in a.iter().enumerate() {
                no_floats(x, &format!("{path}[{idx}]"))?;
            }
            Ok(())
        }
        J::Obj(kv) => {
            for (k, v) in kv {
                no_floats(v, &format!("{path}.{k}"))?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

/// Escape a string as a double-quoted JSON string literal.
pub fn json_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len().saturating_add(2));
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let code = c as u32;
                out.push_str(&format!("\\u{code:04x}"));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
