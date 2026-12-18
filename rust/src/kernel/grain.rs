//! Explicit grains (units) and measure kinds.
//!
//! A grain is an element of the free abelian group on unit names, times a
//! positive rational scale: `px`, `px^2`, `tick/2`, `1`. Grains are normalised
//! (zero exponents dropped, scale reduced), so structural equality is grain
//! equality. There is no implicit conversion between grains.
//!
//! The kernel contains no hardcoded geometry presets: measure kinds are
//! parameterized by canonical [`FormId`] hashes, while spatial locality is
//! tracked via an orthogonal [`SiteId`].

use std::collections::BTreeMap;
use std::fmt;

use super::error::{err, overflow, ErrorCode, KResult};

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a.checked_rem(b).unwrap_or(0);
        a = b;
        b = r;
    }
    a
}

/// Site index in `Fin[m]`. Homogeneous spaces use `m = 1` and [`SiteId::HOMOGENEOUS`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SiteId(pub usize);

impl SiteId {
    /// The unique site of a homogeneous (`m = 1`) space.
    pub const HOMOGENEOUS: SiteId = SiteId(0);
}

impl fmt::Display for SiteId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "site({})", self.0)
    }
}

/// Canonical structural identity of a normalized grain-typed [`super::measure::Form`]
/// (deterministic SHA-256 over optional nominal tag, canonical axis grains,
/// canonical target grain, and normalized matrix entries).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FormId([u8; 32]);

impl FormId {
    /// Construct a `FormId` from a 32-byte SHA-256 digest.
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        FormId(bytes)
    }

    /// Raw 32-byte digest.
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl fmt::Display for FormId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for b in &self.0[..6] {
            write!(f, "{b:02x}")?;
        }
        Ok(())
    }
}

/// Zero-dependency SHA-256 (FIPS 180-4) for deterministic [`FormId`] hashing.
#[allow(clippy::indexing_slicing)] // fixed-size [u32; 64] schedule with loop-bounded indices
pub(crate) fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5, 0x3956_c25b, 0x59f1_11f1, 0x923f_82a4, 0xab1c_5ed5,
        0xd807_aa98, 0x1283_5b01, 0x2431_85be, 0x550c_7dc3, 0x72be_5d74, 0x80de_b1fe, 0x9bdc_06a7, 0xc19b_f174,
        0xe49b_69c1, 0xefbe_4786, 0x0fc1_9dc6, 0x240c_a1cc, 0x2de9_2c6f, 0x4a74_84aa, 0x5cb0_a9dc, 0x76f9_88da,
        0x983e_5152, 0xa831_c66d, 0xb003_27c8, 0xbf59_7fc7, 0xc6e0_0bf3, 0xd5a7_9147, 0x06ca_6351, 0x1429_2967,
        0x27b7_0a85, 0x2e1b_2138, 0x4d2c_6dfc, 0x5338_0d13, 0x650a_7354, 0x766a_0abb, 0x81c2_c92e, 0x9272_2c85,
        0xa2bf_e8a1, 0xa81a_664b, 0xc24b_8b70, 0xc76c_51a3, 0xd192_e819, 0xd699_0624, 0xf40e_3585, 0x106a_a070,
        0x19a4_c116, 0x1e37_6c08, 0x2748_774c, 0x34b0_bcb5, 0x391c_0cb3, 0x4ed8_aa4a, 0x5b9c_ca4f, 0x682e_6ff3,
        0x748f_82ee, 0x78a5_636f, 0x84c8_7814, 0x8cc7_0208, 0x90be_fffa, 0xa450_6ceb, 0xbef9_a3f7, 0xc671_78f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09_e667, 0xbb67_ae85, 0x3c6e_f372, 0xa54f_f53a,
        0x510e_527f, 0x9b05_688c, 0x1f83_d9ab, 0x5be0_cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = data.to_vec();
    msg.push(0x80);
    while msg.len().wrapping_rem(64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for (i, slot) in w.iter_mut().take(16).enumerate() {
            let off = i.wrapping_mul(4);
            let b0 = chunk.get(off).copied().unwrap_or(0);
            let b1 = chunk.get(off.wrapping_add(1)).copied().unwrap_or(0);
            let b2 = chunk.get(off.wrapping_add(2)).copied().unwrap_or(0);
            let b3 = chunk.get(off.wrapping_add(3)).copied().unwrap_or(0);
            *slot = u32::from_be_bytes([b0, b1, b2, b3]);
        }
        for i in 16usize..64 {
            let s0 = w[i.wrapping_sub(15)].rotate_right(7)
                ^ w[i.wrapping_sub(15)].rotate_right(18)
                ^ (w[i.wrapping_sub(15)] >> 3);
            let s1 = w[i.wrapping_sub(2)].rotate_right(17)
                ^ w[i.wrapping_sub(2)].rotate_right(19)
                ^ (w[i.wrapping_sub(2)] >> 10);
            w[i] = w[i.wrapping_sub(16)]
                .wrapping_add(s0)
                .wrapping_add(w[i.wrapping_sub(7)])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        let bytes = word.to_be_bytes();
        let off = i.wrapping_mul(4);
        out[off] = bytes[0];
        out[off.wrapping_add(1)] = bytes[1];
        out[off.wrapping_add(2)] = bytes[2];
        out[off.wrapping_add(3)] = bytes[3];
    }
    out
}

/// A normalised grain: `scale_num/scale_den · Π unitᵉ`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Grain {
    units: BTreeMap<String, i32>,
    scale_num: u64,
    scale_den: u64,
}

impl Grain {
    /// The dimensionless grain `1`.
    pub fn one() -> Grain {
        Grain { units: BTreeMap::new(), scale_num: 1, scale_den: 1 }
    }

    /// A named unit, e.g. `Grain::unit("px")`.
    /// Rejects empty names, names not starting with an ASCII letter, or names
    /// containing characters outside `[A-Za-z0-9_-]` (`NotCanonical`).
    pub fn unit(name: &str) -> KResult<Grain> {
        validate_unit_name(name)?;
        let mut units = BTreeMap::new();
        units.insert(name.to_string(), 1);
        Ok(Grain { units, scale_num: 1, scale_den: 1 })
    }

    fn normalise(mut self) -> Grain {
        self.units.retain(|_, e| *e != 0);
        let g = gcd(self.scale_num, self.scale_den).max(1);
        self.scale_num = self.scale_num.checked_div(g).unwrap_or(self.scale_num);
        self.scale_den = self.scale_den.checked_div(g).unwrap_or(self.scale_den);
        self
    }

    /// Is this the dimensionless grain `1`?
    pub fn is_one(&self) -> bool {
        self.units.is_empty() && self.scale_num == 1 && self.scale_den == 1
    }

    /// The scale as `(num, den)`.
    pub fn scale(&self) -> (u64, u64) {
        (self.scale_num, self.scale_den)
    }

    /// Length-prefixed canonical byte encoding for deterministic [`FormId`] hashing
    /// (independent of display formatting or factor order).
    pub(crate) fn encode_canonical(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.scale_num.to_be_bytes());
        out.extend_from_slice(&self.scale_den.to_be_bytes());
        out.extend_from_slice(&(self.units.len() as u64).to_be_bytes());
        for (name, exp) in &self.units {
            out.extend_from_slice(&(name.len() as u64).to_be_bytes());
            out.extend_from_slice(name.as_bytes());
            out.extend_from_slice(&exp.to_be_bytes());
        }
    }


    /// Exact square root of a grain if every unit exponent is even and scale num/den are perfect squares.
    pub fn sqrt_exact(&self) -> Option<Grain> {
        let isqrt = |v: u64| -> Option<u64> {
            let mut x = v;
            let mut y = x.saturating_add(1) / 2;
            while y < x {
                x = y;
                y = x.saturating_add(v.checked_div(x).unwrap_or(0)) / 2;
            }
            if x.checked_mul(x) == Some(v) { Some(x) } else { None }
        };
        let sn = isqrt(self.scale_num)?;
        let sd = isqrt(self.scale_den)?;
        let mut units = BTreeMap::new();
        for (k, &e) in &self.units {
            if e % 2 != 0 {
                return None;
            }
            units.insert(k.clone(), e / 2);
        }
        Some(Grain { units, scale_num: sn, scale_den: sd }.normalise())
    }

    /// `g · h` (cross-cancels `gcd` before multiplying scales to avoid spurious overflow).
    pub fn mul(&self, other: &Grain) -> KResult<Grain> {
        let mut units = self.units.clone();
        for (u, e) in &other.units {
            let slot = units.entry(u.clone()).or_insert(0);
            *slot = slot.checked_add(*e).ok_or_else(|| overflow("grain exponent"))?;
        }
        let g1 = gcd(self.scale_num, other.scale_den).max(1);
        let g2 = gcd(other.scale_num, self.scale_den).max(1);
        let sn1 = self.scale_num.checked_div(g1).unwrap_or(self.scale_num);
        let od1 = other.scale_den.checked_div(g1).unwrap_or(other.scale_den);
        let on2 = other.scale_num.checked_div(g2).unwrap_or(other.scale_num);
        let sd2 = self.scale_den.checked_div(g2).unwrap_or(self.scale_den);
        let scale_num = sn1.checked_mul(on2).ok_or_else(|| overflow("grain scale"))?;
        let scale_den = sd2.checked_mul(od1).ok_or_else(|| overflow("grain scale"))?;
        Ok(Grain { units, scale_num, scale_den }.normalise())
    }

    /// `g⁻¹`.
    pub fn inv(&self) -> KResult<Grain> {
        let mut units = BTreeMap::new();
        for (u, e) in &self.units {
            units.insert(u.clone(), e.checked_neg().ok_or_else(|| overflow("grain exponent"))?);
        }
        Ok(Grain { units, scale_num: self.scale_den, scale_den: self.scale_num }.normalise())
    }

    /// `g / h`.
    pub fn div(&self, other: &Grain) -> KResult<Grain> {
        self.mul(&other.inv()?)
    }

    /// `g^p` for integer exponent `p`, in `O(log |p|)` steps.
    pub fn pow(&self, p: i32) -> KResult<Grain> {
        if p == 0 {
            return Ok(Grain::one());
        }
        let mut units = BTreeMap::new();
        for (u, &e) in &self.units {
            let pe = e.checked_mul(p).ok_or_else(|| overflow("grain exponent"))?;
            if pe != 0 {
                units.insert(u.clone(), pe);
            }
        }
        let (bn, bd) = if p < 0 {
            (self.scale_den, self.scale_num)
        } else {
            (self.scale_num, self.scale_den)
        };
        let exp = p.unsigned_abs();
        let scale_num = pow_u64(bn, exp)?;
        let scale_den = pow_u64(bd, exp)?;
        Ok(Grain { units, scale_num, scale_den }.normalise())
    }

    /// `g / d` (finer grain by an integer factor `d ≥ 1`; `d == 0` is `DivisionByZero`).
    pub fn per(&self, d: u64) -> KResult<Grain> {
        if d == 0 {
            return err(ErrorCode::DivisionByZero, "grain scale 1/0");
        }
        let g = gcd(self.scale_num, d).max(1);
        let scale_num = self.scale_num.checked_div(g).unwrap_or(self.scale_num);
        let d_red = d.checked_div(g).unwrap_or(d);
        let scale_den = self.scale_den.checked_mul(d_red).ok_or_else(|| overflow("grain scale"))?;
        Ok(Grain { units: self.units.clone(), scale_num, scale_den }.normalise())
    }

    /// `g · m` (coarser grain by an integer factor `m ≥ 1`; `m == 0` is `NotInGrain`).
    pub fn times(&self, m: u64) -> KResult<Grain> {
        if m == 0 {
            return err(ErrorCode::NotInGrain, "grain scale 0");
        }
        let g = gcd(m, self.scale_den).max(1);
        let m_red = m.checked_div(g).unwrap_or(m);
        let scale_den = self.scale_den.checked_div(g).unwrap_or(self.scale_den);
        let scale_num = self.scale_num.checked_mul(m_red).ok_or_else(|| overflow("grain scale"))?;
        Ok(Grain { units: self.units.clone(), scale_num, scale_den }.normalise())
    }

    /// Parse a grain expression such as `"1"`, `"px"`, `"px^2/tick^2"`, `"px/2"`, or `"2*px*tick^-1"`.
    pub fn parse(s: &str) -> KResult<Grain> {
        let s = s.trim();
        if s.is_empty() {
            return err(ErrorCode::NotCanonical, "empty grain expression");
        }
        if s == "1" {
            return Ok(Grain::one());
        }
        let mut acc = Grain::one();
        let mut divide = false;
        let mut start = 0usize;
        let bytes = s.as_bytes();
        let mut idx = 0usize;
        while idx <= bytes.len() {
            let at_end = idx == bytes.len();
            let is_sep = !at_end && (bytes.get(idx) == Some(&b'*') || bytes.get(idx) == Some(&b'/'));
            if at_end || is_sep {
                let tok = s.get(start..idx).unwrap_or("").trim();
                if tok.is_empty() {
                    return err(ErrorCode::NotCanonical, format!("malformed grain '{s}'"));
                }
                let factor = parse_grain_factor(tok)?;
                acc = if divide { acc.div(&factor)? } else { acc.mul(&factor)? };
                if !at_end {
                    divide = bytes.get(idx) == Some(&b'/');
                }
                start = idx.saturating_add(1);
            }
            idx = idx.saturating_add(1);
        }
        Ok(acc)
    }

    /// Format as a canonical ASCII expression that round-trips through [`Grain::parse`]
    /// (e.g. `"1"`, `"px"`, `"2*px"`, `"px/2"`, `"3*px/2"`).
    pub fn to_ascii(&self) -> String {
        let mut parts: Vec<String> = Vec::new();
        for (u, e) in &self.units {
            parts.push(if *e == 1 { u.clone() } else { format!("{u}^{e}") });
        }
        if parts.is_empty() {
            return match (self.scale_num, self.scale_den) {
                (1, 1) => "1".to_string(),
                (n, 1) => format!("{n}"),
                (n, d) => format!("{n}/{d}"),
            };
        }
        let body = parts.join("*");
        match (self.scale_num, self.scale_den) {
            (1, 1) => body,
            (n, 1) => format!("{n}*{body}"),
            (1, d) => format!("{body}/{d}"),
            (n, d) => format!("{n}*{body}/{d}"),
        }
    }
}

fn pow_u64(mut base: u64, mut exp: u32) -> KResult<u64> {
    if base == 1 || exp == 0 {
        return Ok(1);
    }
    let mut acc: u64 = 1;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = acc.checked_mul(base).ok_or_else(|| overflow("grain scale"))?;
        }
        exp >>= 1;
        if exp > 0 {
            base = base.checked_mul(base).ok_or_else(|| overflow("grain scale"))?;
        }
    }
    Ok(acc)
}

fn validate_unit_name(name: &str) -> KResult<()> {
    let bytes = name.as_bytes();
    let Some(&first) = bytes.first() else {
        return err(ErrorCode::NotCanonical, "grain unit name must be non-empty");
    };
    if !first.is_ascii_alphabetic() {
        return err(ErrorCode::NotCanonical, format!("invalid grain unit name '{name}' (must start with ASCII letter)"));
    }
    if !bytes.iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_' || *b == b'-') {
        return err(ErrorCode::NotCanonical, format!("invalid grain unit name '{name}'"));
    }
    Ok(())
}

fn parse_grain_factor(tok: &str) -> KResult<Grain> {
    let (base, exp) = if let Some((b, e)) = tok.split_once('^') {
        let e_val: i32 = e.trim().parse().map_err(|_| {
            super::error::KernelError::new(ErrorCode::NotCanonical, format!("bad grain exponent '{tok}'"))
        })?;
        (b.trim(), e_val)
    } else {
        (tok, 1)
    };
    if base.is_empty() {
        return err(ErrorCode::NotCanonical, format!("empty grain factor '{tok}'"));
    }
    if base.starts_with('-') || base.starts_with('+') {
        return err(ErrorCode::NotCanonical, format!("signed grain scale or unit '{base}' is not allowed"));
    }
    if base.bytes().all(|b| b.is_ascii_digit()) {
        let n = base.parse::<u64>().map_err(|_| overflow("grain scale exceeds u64"))?;
        let g = Grain::one().times(n)?;
        return g.pow(exp);
    }
    Grain::unit(base)?.pow(exp)
}

impl fmt::Display for Grain {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut parts: Vec<String> = Vec::new();
        for (u, e) in &self.units {
            parts.push(if *e == 1 { u.clone() } else { format!("{u}^{e}") });
        }
        let body = if parts.is_empty() { "1".to_string() } else { parts.join("·") };
        match (self.scale_num, self.scale_den) {
            (1, 1) => write!(f, "{body}"),
            (n, 1) => write!(f, "{n}·{body}"),
            (1, d) => write!(f, "{body}/{d}"),
            (n, d) => write!(f, "{n}·{body}/{d}"),
        }
    }
}

/// Measure kind (`Copy`, zero hardcoded geometry presets).
/// Spatial site locality is tracked orthogonally via [`SiteId`] on scalars.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Kind {
    /// Unkinded scalar.
    None,
    /// Signed step count along axis `i`.
    Axis(usize),
    /// Taxicab lattice-path count.
    Path,
    /// Quadrance in the symmetric form identified by [`FormId`].
    Quad(FormId),
    /// Spread in the symmetric form identified by [`FormId`].
    Spread(FormId),
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    #[test]
    fn grain_group_laws() {
        let px = Grain::unit("px").unwrap();
        let px2 = px.mul(&px).unwrap();
        assert_eq!(px2.to_string(), "px^2");
        assert!(px2.div(&px2).unwrap().is_one());
        assert_eq!(px.per(2).unwrap().times(2).unwrap(), px);
        assert_ne!(px.per(2).unwrap(), px);
        assert_eq!(px.per(4).unwrap().to_string(), "px/4");
        assert_eq!(px.per(2).unwrap().inv().unwrap().to_string(), "2·px^-1");
        assert_ne!(Grain::unit("tick").unwrap(), px);
    }

    #[test]
    fn zero_scale_errors_and_cross_cancel() {
        let px = Grain::unit("px").unwrap();
        assert_eq!(px.per(0).unwrap_err().code, ErrorCode::DivisionByZero);
        assert_eq!(px.times(0).unwrap_err().code, ErrorCode::NotInGrain);
        let big: u64 = 1_000_000_000_000;
        let a = px.times(big).unwrap();
        let b = Grain::one().per(big).unwrap();
        assert_eq!(a.mul(&b).unwrap(), px);
        assert_eq!(a.per(big).unwrap(), px);
        assert_eq!(b.times(big).unwrap(), Grain::one());
    }

    #[test]
    fn grain_parse_and_sha256_canonical() {
        let g1 = Grain::parse("px^2/tick^2").unwrap();
        let g2 = Grain::unit("px").unwrap().pow(2).unwrap().div(&Grain::unit("tick").unwrap().pow(2).unwrap()).unwrap();
        assert_eq!(g1, g2);
        let a = Grain::parse("px*tick").unwrap();
        let b = Grain::parse("tick*px").unwrap();
        let mut ba = Vec::new();
        let mut bb = Vec::new();
        a.encode_canonical(&mut ba);
        b.encode_canonical(&mut bb);
        assert_eq!(ba, bb);
        // FIPS 180-4 empty-string SHA-256 test vector.
        let empty = sha256(b"");
        assert_eq!(empty[0], 0xe3);
        assert_eq!(empty[1], 0xb0);
        assert_eq!(empty[31], 0x55);
        // Strict validation & O(log |p|) pow.
        assert_eq!(Grain::unit("").unwrap_err().code, ErrorCode::NotCanonical);
        assert_eq!(Grain::unit("1").unwrap_err().code, ErrorCode::NotCanonical);
        assert_eq!(Grain::parse("-2*px").unwrap_err().code, ErrorCode::NotCanonical);
        assert_eq!(Grain::parse("18446744073709551616").unwrap_err().code, ErrorCode::Overflow);
        assert_eq!(Grain::one().pow(i32::MAX).unwrap(), Grain::one());
        assert_eq!(Grain::unit("px").unwrap().pow(i32::MAX).unwrap().to_string(), format!("px^{}", i32::MAX));
        assert_eq!(Grain::unit("px").unwrap().pow(i32::MIN).unwrap().to_string(), format!("px^{}", i32::MIN));
    }
}
