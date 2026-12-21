//! What the tool is doing, on one line of stderr that is written over as
//! the work goes on and taken away before anything else is printed
//! (SPEC.md §12.1.1).
//!
//! The line is shown when stderr is a terminal; `ENTIA_PROGRESS=always`
//! shows it anyway and `ENTIA_PROGRESS=never` never does. Anything printed
//! goes through [`clear`] first, so the line never mixes with the output.

use std::io::{IsTerminal, Write};
use std::sync::Mutex;
use std::time::{Duration, Instant};

struct Line {
    /// When the tool started: the line says how long it has worked.
    start: Instant,
    /// How many characters the line on the screen has (0: none).
    shown: usize,
    /// What the line says, without the time.
    what: String,
    /// When it was last written, so that a fast run of updates does not
    /// flood the terminal.
    written: Option<Instant>,
}

static LINE: Mutex<Option<Line>> = Mutex::new(None);

/// Whether the line is shown.
fn enabled() -> bool {
    match std::env::var("ENTIA_PROGRESS").as_deref() {
        Ok("always") => true,
        Ok("never") => false,
        _ => std::io::stderr().is_terminal(),
    }
}

/// Starts showing what the tool does, when it is shown at all.
pub fn start() {
    if enabled() {
        *LINE.lock().unwrap_or_else(|e| e.into_inner()) = Some(Line {
            start: Instant::now(),
            shown: 0,
            what: String::new(),
            written: None,
        });
        // The time on the line goes on while one long step works, so
        // that the tool does not look stuck.
        std::thread::spawn(|| {
            loop {
                std::thread::sleep(Duration::from_millis(250));
                let mut guard = LINE.lock().unwrap_or_else(|e| e.into_inner());
                if let Some(line) = guard.as_mut()
                    && line.shown > 0
                {
                    let what = line.what.clone();
                    draw(line, &what);
                }
            }
        });
    }
}

/// Shows `what` (as `Proving 12 of 40`), with the time so far.
pub fn show(what: &str) {
    write(what, true);
}

/// Shows `what` unless the line was written a moment ago: for updates
/// that come many times a second.
pub fn update(what: &str) {
    write(what, false);
}

fn write(what: &str, always: bool) {
    let mut guard = LINE.lock().unwrap_or_else(|e| e.into_inner());
    let Some(line) = guard.as_mut() else {
        return;
    };
    if !always
        && line
            .written
            .is_some_and(|at| at.elapsed() < Duration::from_millis(100))
    {
        line.what = what.to_string();
        return;
    }
    draw(line, what);
}

/// Writes the line over the one before.
fn draw(line: &mut Line, what: &str) {
    let now = Instant::now();
    let text = format!(
        "{what}... {:.1} s",
        now.duration_since(line.start).as_secs_f64()
    );
    let length = text.chars().count();
    // Spaces over what is left of a longer line before.
    let padding = line.shown.saturating_sub(length);
    let mut err = std::io::stderr().lock();
    let _ = write!(err, "\r{text}{:padding$}", "");
    if padding > 0 {
        let _ = write!(err, "\r{text}");
    }
    let _ = err.flush();
    line.shown = length;
    line.what = what.to_string();
    line.written = Some(now);
}

/// Takes the line away, so that what is printed next starts at the
/// beginning of an empty line. The line comes back with the next
/// [`show`].
pub fn clear() {
    let mut guard = LINE.lock().unwrap_or_else(|e| e.into_inner());
    let Some(line) = guard.as_mut() else {
        return;
    };
    if line.shown > 0 {
        let mut err = std::io::stderr().lock();
        let _ = write!(err, "\r{:width$}\r", "", width = line.shown);
        let _ = err.flush();
        line.shown = 0;
        line.written = None;
    }
}

/// Takes the line away for good: the console belongs to a command or to
/// another program from here on, and nothing draws over it again.
pub fn stop() {
    clear();
    *LINE.lock().unwrap_or_else(|e| e.into_inner()) = None;
}
