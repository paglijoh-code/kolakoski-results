import Std.Data.HashSet.Lemmas
/-!
# `structure/exact-birth`, inequality (1): the program

No Mathlib, so that it is compiled to native code. `XbRun.lean` runs it and `XbWidth.lean` proves
what a run means.

A word is kept as the number with these binary digits, together with its length.
-/
namespace Kol.XbP

/-- One row down: the runs have the lengths given by the letters (true is 2), the first letter is b. -/
def ex : Bool → List Bool → List Bool
  | _, [] => []
  | b, x :: w => if x then b :: b :: ex (!b) w else b :: ex (!b) w

def rows (w : List Bool) : List Bool → List Bool
  | [] => w
  | t :: ts => rows (ex t w) ts

/-- All words of length n. -/
def al : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (al n).flatMap fun w => [false :: w,true :: w]

def enc (w : List Bool) : Nat := w.foldl (fun a b => 2*a+b.toNat) 0

def tile (y : List Bool) : List Bool :=
  match y with
  | [] => []
  | c :: s => rows [c] s

def code (y : List Bool) : Nat × Nat := (enc (tile y),(tile y).length)

def wins (l : Nat) (q : Nat × Nat) : List Nat :=
  if l ≤ q.2 then (List.range (q.2-l+1)).map fun s => (q.1 >>> s) % 2^l else []

/-- How many U have no factor of length l in common with the other tiles, and more than l+7
letters. -/
def cnt (A B : List (Nat × Nat)) (l : Nat) : Nat :=
  let S := Std.HashSet.ofList (A.flatMap (wins l))
  (B.filter fun q => decide (l+7 < q.2) && (wins l q).all fun u => !S.contains u).length

def total (n a k : Nat) : Nat :=
  let A := (al n).map code
  let B := (al (n+1)).map code
  ((List.range k).map fun i => cnt A B (a+i)).sum

def logs (n : Nat) : Nat := ((al n).map fun y => (code y).2*(Nat.log2 ((code y).2^1024)+1)).sum

end Kol.XbP
