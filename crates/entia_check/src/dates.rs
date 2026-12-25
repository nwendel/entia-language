//! The texts that are decimals, dates and instants (SPEC.md §7.16.3).

/// A decimal as a run writes it (SPEC.md §12.8).
pub fn is_decimal(text: &str) -> bool {
    let digits = |part: &str| !part.is_empty() && part.bytes().all(|c| c.is_ascii_digit());
    let number = text.strip_prefix('-').unwrap_or(text);
    let (whole, part) = match number.split_once('.') {
        Some((whole, part)) => (whole, Some(part)),
        None => (number, None),
    };
    let zero = number.bytes().all(|c| matches!(c, b'0' | b'.'));
    digits(whole)
        && part.is_none_or(digits)
        && (whole == "0" || !whole.starts_with('0'))
        && !(zero && text.starts_with('-'))
}

/// `YYYY-MM-DD`, a date of the calendar (SPEC.md §7.16.3).
pub fn is_date(text: &str) -> bool {
    let b = text.as_bytes();
    if b.len() != 10 || b[4] != b'-' || b[7] != b'-' {
        return false;
    }
    let number = |range: std::ops::Range<usize>| -> Option<u32> {
        let digits = &text[range];
        if digits.bytes().all(|c| c.is_ascii_digit()) {
            digits.parse().ok()
        } else {
            None
        }
    };
    let (Some(year), Some(month), Some(day)) = (number(0..4), number(5..7), number(8..10)) else {
        return false;
    };
    let leap = (year % 4 == 0 && year % 100 != 0) || year % 400 == 0;
    let days = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if leap => 29,
        2 => 28,
        _ => return false,
    };
    (1..=days).contains(&day)
}

/// `YYYY-MM-DDThh:mm:ss[.fraction]Z` (SPEC.md §7.16.3).
pub fn is_instant(text: &str) -> bool {
    let Some(rest) = text.strip_suffix('Z') else {
        return false;
    };
    if !rest.is_ascii() || rest.len() < 19 || !is_date(&rest[..10]) || &rest[10..11] != "T" {
        return false;
    }
    let time = &rest.as_bytes()[11..19];
    let two = |i: usize| -> Option<u32> {
        if time[i].is_ascii_digit() && time[i + 1].is_ascii_digit() {
            Some(u32::from(time[i] - b'0') * 10 + u32::from(time[i + 1] - b'0'))
        } else {
            None
        }
    };
    let clock = time[2] == b':'
        && time[5] == b':'
        && matches!((two(0), two(3), two(6)), (Some(h), Some(m), Some(s)) if h < 24 && m < 60 && s < 60);
    let fraction = &rest[19..];
    clock
        && (fraction.is_empty()
            || (fraction.len() > 1
                && fraction.len() <= 10
                && fraction.starts_with('.')
                && fraction[1..].bytes().all(|c| c.is_ascii_digit())))
}

/// An instant as the one text that says that moment: a fraction ends with no
/// `0` and is not empty (SPEC.md §7.16.3), so that two texts are equal
/// exactly when the moments are.
pub fn one_way(instant: &str) -> String {
    let moment = instant.strip_suffix('Z').expect("an instant");
    match moment.contains('.') {
        true => format!("{}Z", moment.trim_end_matches('0').trim_end_matches('.')),
        false => instant.to_string(),
    }
}
