/-!
# structure/fixed-columns, Theorem E: the program

No Mathlib, so that it can be compiled. `FxTab.lean` proves what a run means. A letter 1 is `false`,
a letter 2 is `true`.
-/
namespace Kol.Fxp

/-- I_c(w): the word with run lengths w and first letter c. -/
def ex : Bool → List Bool → List Bool
  | _, [] => []
  | c, false::w => c::ex (!c) w
  | c, true::w => c::c::ex (!c) w

/-- Is the length even? -/
def ev : List Bool → Bool
  | [] => true
  | _::w => !ev w

/-- Does the word fix some string of n digits? -/
def go : Nat → List Bool → Bool
  | 0, _ => true
  | n+1, w => ev w && (go n (ex false w) || go n (ex true w))

/-- All words of length n. -/
def ws : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (ws n).map (false::·)++(ws n).map (true::·)

/-- Run lengths of a word, the letter being `c` and the current run `n`. -/
def rls : Bool → Nat → List Bool → List Nat
  | _, n, [] => [n]
  | c, n, a::w => if a == c then rls c (n+1) w else n :: rls a 1 w

/-- Without the last entry, if that is 1. -/
def dropL : List Nat → List Nat
  | [] => []
  | [n] => if n == 1 then [] else [n]
  | n::m::l => n :: dropL (m::l)

def dropF : List Nat → List Nat
  | [] => []
  | n::l => if n == 1 then l else n::l

/-- f derivatives have no run longer than 2. -/
def sm : Nat → List Bool → Bool
  | 0, _ => true
  | _, [] => true
  | f+1, a::w =>
    let l := rls a 1 w
    if l.all (Nat.ble · 2) then sm f ((dropL (dropF l)).map (· == 2)) else false

/-- All smooth words of length n (and perhaps others): every tail passes 14 derivatives. -/
def sl : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => ((sl n).map (false::·)++(sl n).map (true::·)).filter (sm 14)

/-- The words 1111212122, 1111221212 and 1112111222. -/
def three : List (List Bool) :=
  [[false,false,false,false,true,false,true,false,true,true],
   [false,false,false,false,true,true,false,true,false,true],
   [false,false,false,true,false,false,false,true,true,true]]

/-- Their rotations. -/
def rots : List (List Bool) :=
  three.flatMap fun w => (List.range 10).map fun i => w.drop i++w.take i

/-- Part (c): the words of length 10 that fix a string of 21 digits. -/
def testC : Bool := (ws 10).all fun w => go 21 w == rots.elem w
end Kol.Fxp
