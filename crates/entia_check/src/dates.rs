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

/// The seconds of a day.
pub const DAY: i64 = 24 * 60 * 60;

/// The date or instant `text`, so many `seconds` later; `None` where that is
/// no year of four digits. A date moves by whole days.
pub fn later(text: &str, seconds: i64) -> Option<String> {
    let number = |at: std::ops::Range<usize>| text[at].parse::<i64>().ok();
    // The days of the years from March to February before this month, as if
    // from a year 0 (the calendar repeats after 400 years of 146097 days).
    let (year, month, day) = (number(0..4)?, number(5..7)?, number(8..10)?);
    let (year, month) = match month {
        1 | 2 => (year - 1, month + 9),
        _ => (year, month - 3),
    };
    let days = 365 * year + year.div_euclid(4) - year.div_euclid(100)
        + year.div_euclid(400)
        + (153 * month + 2) / 5
        + day
        - 1;
    let (clock, rest) = match text.len() {
        10 => (0, ""),
        _ => {
            let hours = 60 * number(11..13)? + number(14..16)?;
            (60 * hours + number(17..19)?, &text[19..])
        }
    };
    let all = days * DAY + clock + seconds;
    let (days, clock) = (all.div_euclid(DAY), all.rem_euclid(DAY));
    // The year is the last one that starts at or before the day.
    let of = days.rem_euclid(146_097);
    let years = (of - of / 1460 + of / 36_524 - of / 146_096) / 365;
    let left = of - (365 * years + years / 4 - years / 100);
    let month = (5 * left + 2) / 153;
    let day = left - (153 * month + 2) / 5 + 1;
    let (year, month) = match month {
        10 | 11 => (days.div_euclid(146_097) * 400 + years + 1, month - 9),
        _ => (days.div_euclid(146_097) * 400 + years, month + 3),
    };
    if !(0..=9999).contains(&year) {
        return None;
    }
    let date = format!("{year:04}-{month:02}-{day:02}");
    Some(match text.len() {
        10 => date,
        _ => format!(
            "{date}T{:02}:{:02}:{:02}{rest}",
            clock / 3600,
            clock / 60 % 60,
            clock % 60
        ),
    })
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_date_moves_by_days_through_every_month() {
        let mut date = "1999-12-31".to_string();
        let mut days = 0;
        while date != "2400-03-01" {
            let next = later(&date, DAY).expect("a year of four digits");
            assert!(is_date(&next) && next > date, "{date} {next}");
            assert_eq!(later(&next, -DAY).as_ref(), Some(&date));
            date = next;
            days += 1;
        }
        // From 2000-03-01 it is 400 years; before that January and February.
        assert_eq!(days, 146_097 + 1 + 31 + 29);
        assert_eq!(later("9999-12-31", DAY), None);
        assert_eq!(later("0000-01-01", -DAY), None);
    }

    #[test]
    fn an_instant_moves_by_seconds() {
        let later = |text, by| later(text, by).expect("a year of four digits");
        assert_eq!(later("2026-12-31T23:59:59.5Z", 1), "2027-01-01T00:00:00.5Z");
        assert_eq!(later("2026-01-01T00:00:00Z", -DAY), "2025-12-31T00:00:00Z");
    }
}
