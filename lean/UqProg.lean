/-!
# structure/unique-or-repeated, Theorem 3(c): the program

No Mathlib, so that it can be compiled. `UqLow.lean` proves what the run means. A letter 1 is `false`,
a letter 2 is `true`.
-/
namespace Kol.Uq.Pg

/-- The word with run lengths w and first letter c, written in front of the reversed list. -/
def exA : Bool → List Bool → List Bool → List Bool
  | _, [], r => r.reverse
  | c, false::w, r => exA (!c) w (c::r)
  | c, true::w, r => exA (!c) w (c::c::r)

/-- Is the length even? -/
def evA : Bool → List Bool → Bool
  | b, [] => b
  | b, _::w => evA (!b) w

/-- Does the word fix some string of n digits? -/
def go : Nat → List Bool → Bool
  | 0, _ => true
  | n+1, w => evA true w && (go n (exA false w []) || go n (exA true w []))

/-- All tiles of height n. -/
def tiles : Nat → List (List Bool)
  | 0 => [[false],[true]]
  | n+1 => (tiles n).flatMap fun w => [exA false w [],exA true w []]

def ends : List Bool → List (List Bool)
  | [] => [[]]
  | a::l => (a::l)::ends l

def begs : List Bool → List (List Bool)
  | [] => [[]]
  | a::l => []::(begs l).map (a::·)

/-- At least two letters, the first equal to the last. -/
def ok (u : List Bool) : Bool := decide (2 ≤ u.length) && (u.head? == u.getLast?)

/-- The words between two sites of a tile of height n with equal letters. -/
def cand (n : Nat) : List (List Bool) :=
  ((((tiles n).flatMap fun t => (ends t).flatMap begs).filter ok).map List.dropLast).eraseDups

/-- No word of the list fixes a string of 27 digits. -/
def test : Bool := (cand 6).all fun w => !go 27 w

/-- The words of even length are 268, and exactly 2211212212112112 and 2211211212212112 fix a string of
26 digits. -/
def count : Bool :=
  ((cand 6).filter (evA true)).length == 268 && ((cand 6).filter (go 26)).length == 2 &&
  ((cand 6).filter (go 26)).contains
    [true,true,false,false,true,false,true,true,false,true,false,false,true,false,false,true] &&
  ((cand 6).filter (go 26)).contains
    [true,true,false,false,true,false,false,true,false,true,true,false,true,false,false,true]

end Kol.Uq.Pg
