/-!
# `structure/height-four-cost`, appendix: the search program

No Mathlib, so that it is compiled to native code. `HfRun.lean` runs it and `HfSound.lean` proves
what a run means.

A state holds the next colour at each of h levels, the top level as the lowest bit; true is the
colour 2. An entry says what one more letter at the top does: the new state, the number of letters
at the bottom, the score, and whether the number of 2s at the bottom is odd.
-/
namespace Kol.Hf

structure Ent where
  nx : Nat
  ln : Nat
  sc : Int
  od : Bool

/-- The score of a run of colour c and length 1 or 2. -/
@[inline] def val (kind c a : Bool) : Int := if kind then 1 else if c then (if a then 0 else 1) else (if a then 2 else 1)

@[inline] def base (kind c a : Bool) : Ent := ⟨if c then 0 else 1,if a then 2 else 1,val kind c a,c && !a⟩

@[inline] def sg (b : Bool) (z : Int) : Int := if b then -z else z

@[inline] def Ent.up (c : Bool) (e : Ent) : Ent := ⟨2*e.nx+(if c then 0 else 1),e.ln,e.sc,e.od⟩

@[inline] def join (e f : Ent) : Ent := ⟨f.nx,e.ln+f.ln,e.sc+sg e.od f.sc,e.od ^^ f.od⟩

abbrev Tab := Array (Ent × Ent)

instance : Inhabited Ent := ⟨⟨0,0,0,false⟩⟩

@[inline] def get (t : Tab) (s : Nat) (a : Bool) : Ent := if a then t[s]!.2 else t[s]!.1

def row (t : Tab) (s : Nat) : Ent × Ent :=
  let c := s % 2 == 1
  let e := get t (s/2) c
  (e.up c,(join e (get t e.nx c)).up c)

/-- The table with h+1 levels. -/
def tab (kind : Bool) : Nat → Tab
  | 0 => #[(base kind false false,base kind false true),(base kind true false,base kind true true)]
  | h+1 => let t := tab kind h
           Array.ofFn (n := 2^(h+2)) fun s => row t s.1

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

/-- Every smooth continuation loses its positive excess. `w` is the word so far, backwards. -/
def go (p : Nat) (t : Tab) : Nat → Nat → Bool → Int → List Bool → Bool
  | 0, _, _, _, _ => false
  | f+1, s, n, x, w =>
    let r := t[s]!
    let one (a : Bool) (e : Ent) : Bool :=
      let y := x+sg n (1000*e.sc)-(p*e.ln : Nat)
      if y ≤ 0 then true else if sm 8 (a::w) then go p t f e.nx (n ^^ e.od) y (a::w) else true
    one false r.1 && one true r.2

def all (p : Nat) (t : Tab) : Nat → Bool
  | 0 => true
  | s+1 => go p t 64 s false 0 [] && go p t 64 s true 0 [] && all p t s

def test (kind : Bool) (h p : Nat) : Bool := all p (tab kind h) (2^(h+1))

end Kol.Hf
