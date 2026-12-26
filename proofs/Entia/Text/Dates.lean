import Entia.Text.Int

/-!
# Which texts are decimals, dates and instants (SPEC §7.16.3)

What a store reads of one of these types is a text from outside the program
(§7.28.6): only a text that is one is a value of the type, and an instant is
read as the one text that says its moment (`oneWay`).

TRUSTED DEFINITIONS: `digits`, `isDecimal`, `isDate`, `isInstant`, `oneWay`
(they are §7.16.3 and §12.8; `crates/entia_check/src/dates.rs` is the other
implementation).
-/

namespace Entia.Text

/-- One digit or more, and nothing else. -/
def digits (s : List Char) : Bool := !s.isEmpty && s.all Char.isDigit

/-- A decimal as a run writes it (SPEC §12.8). -/
def isDecimal (s : List Char) : Bool :=
  let negative := s.head? == some '-'
  let number := if negative then s.drop 1 else s
  let whole := number.takeWhile (· != '.')
  let rest := number.dropWhile (· != '.')
  digits whole && (rest.isEmpty || digits (rest.drop 1)) &&
    (whole == ['0'] || whole.head? != some '0') &&
    !(negative && number.all fun c => c == '0' || c == '.')

/-- `YYYY-MM-DD`, a date of the calendar. -/
def isDate : List Char → Bool
  | [y1, y2, y3, y4, '-', m1, m2, '-', d1, d2] =>
    let year := digitsValue [y1, y2, y3, y4]
    let month := digitsValue [m1, m2]
    let day := digitsValue [d1, d2]
    let leap := (year % 4 == 0 && year % 100 != 0) || year % 400 == 0
    let days := if [1, 3, 5, 7, 8, 10, 12].contains month then 31
      else if [4, 6, 9, 11].contains month then 30
      else if month == 2 then (if leap then 29 else 28)
      else 0
    [y1, y2, y3, y4, m1, m2, d1, d2].all Char.isDigit && 1 ≤ day && day ≤ days
  | _ => false

/-- `hh:mm:ss`. -/
def isClock : List Char → Bool
  | [h1, h2, ':', m1, m2, ':', s1, s2] =>
    [h1, h2, m1, m2, s1, s2].all Char.isDigit && digitsValue [h1, h2] < 24 &&
      digitsValue [m1, m2] < 60 && digitsValue [s1, s2] < 60
  | _ => false

/-- `YYYY-MM-DDThh:mm:ss[.fraction]Z`, the fraction of at most nine digits. -/
def isInstant (s : List Char) : Bool :=
  let moment := s.dropLast
  let fraction := moment.drop 19
  s.getLast? == some 'Z' && isDate (moment.take 10) && moment[10]? == some 'T' &&
    isClock ((moment.drop 11).take 8) &&
    (fraction.isEmpty ||
      (fraction.head? == some '.' && digits (fraction.drop 1) && fraction.length ≤ 10))

/-- The instant as the one text that says its moment: a fraction ends with no
`0` and is not empty. -/
def oneWay (s : List Char) : List Char :=
  let moment := s.dropLast
  if moment.contains '.' then
    ((moment.reverse.dropWhile (· == '0')).dropWhile (· == '.')).reverse ++ ['Z']
  else s

#guard ["0", "12.50", "-0.5", "10"].all fun s => isDecimal s.toList
#guard ["", "-", "01", "1.", ".5", "-0.0", "1.2.3", "+1", "1e3"].all fun s => !isDecimal s.toList
#guard ["2026-12-31", "2024-02-29", "2000-02-29"].all fun s => isDate s.toList
#guard ["2026-02-29", "1900-02-29", "2026-13-01", "2026-00-10", "2026-04-31", "2026-04-00", "2026-4-1", "x026-04-01"].all
  fun s => !isDate s.toList
#guard ["2026-12-31T23:59:59Z", "2026-12-31T23:59:59.5Z", "2026-12-31T23:59:59.123456789Z"].all
  fun s => isInstant s.toList
#guard ["2026-12-31T23:59:59", "2026-12-31T24:00:00Z", "2026-12-31T23:59:59.Z", "2026-12-31 23:59:59Z",
  "2026-12-31T23:59:59.1234567890Z", "2026-12-31T23:59:59x5Z", "2026-12-31T23:59Z", "Z"].all fun s => !isInstant s.toList
#guard String.mk (oneWay "2026-12-31T23:59:59.500Z".toList) == "2026-12-31T23:59:59.5Z"
#guard String.mk (oneWay "2026-12-31T23:59:50.000Z".toList) == "2026-12-31T23:59:50Z"
#guard String.mk (oneWay "2026-12-31T23:59:50Z".toList) == "2026-12-31T23:59:50Z"

end Entia.Text
