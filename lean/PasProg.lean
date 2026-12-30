/-!
# `density/passage-complete`, Proposition 5: the program

No Mathlib, so that it is compiled to native code. `PasRun.lean` runs it and `PasEven.lean` proves
what a run means.

A state holds the next letter at each of h levels, the top level as the lowest bit; true is the
letter b, false is the letter 1. An entry says what one more letter at the top does: the new state,
the number of letters in row 1, and #b − #1 in row 1.
-/
namespace Kol.Pas

structure Ent where
  nx : Nat
  ln : Nat
  sc : Int

instance : Inhabited Ent := ⟨⟨0,0,0⟩⟩

abbrev Tab := Array (Ent × Ent)

@[inline] def get (t : Tab) (s : Nat) (a : Bool) : Ent := if a then t[s]!.2 else t[s]!.1

@[inline] def join (e f : Ent) : Ent := ⟨f.nx,e.ln+f.ln,e.sc+f.sc⟩

/-- m more letters c. -/
def rn (t : Tab) (c : Bool) : Nat → Ent → Ent
  | 0, e => e
  | m+1, e => rn t c m (join e (get t e.nx c))

@[inline] def up (c : Bool) (e : Ent) : Ent := ⟨2*e.nx+(if c then 0 else 1),e.ln,e.sc⟩

def row (b : Nat) (t : Tab) (s : Nat) : Ent × Ent :=
  let c := s%2 == 1
  let e := get t (s/2) c
  (up c e,up c (rn t c (b-1) e))

/-- The table with h levels. -/
def tab (b : Nat) : Nat → Tab
  | 0 => #[(⟨0,1,-1⟩,⟨0,1,1⟩)]
  | h+1 => let t := tab b h
           Array.ofFn (n := 2^(h+1)) fun s => row b t s.1

@[inline] def wt (p q : Nat) (e : Ent) : Int := q*e.sc-p*e.ln

/-- One sweep of the search for potentials; `true` if something changed. Nothing is proved about it. -/
def sweep (t : Tab) (p q n : Nat) (down : Bool) (v : Array Int) : Array Int × Bool := Id.run do
  let mut v := v
  let mut ch := false
  for k in [0:n] do
    let s := if down then n-1-k else k
    let r := t[s]!
    let x := v[s]!
    let y := x+wt p q r.1
    if v[r.1.nx]! < y then
      v := v.set! r.1.nx y
      ch := true
    let y := v[s]!+wt p q r.2
    if v[r.2.nx]! < y then
      v := v.set! r.2.nx y
      ch := true
  return (v,ch)

def relax (t : Tab) (p q n : Nat) : Nat → Bool → Array Int → Array Int
  | 0, _, v => v
  | f+1, down, v =>
    let r := sweep t p q n down v
    if r.2 then relax t p q n f (!down) r.1 else r.1

/-- The inequality (4) for the states below n. -/
def okay (t : Tab) (p q : Nat) (v : Array Int) : Nat → Bool
  | 0 => true
  | s+1 =>
    let one (e : Ent) : Bool := decide (v[s]!+wt p q e ≤ v[e.nx]!)
    if one t[s]!.1 && one t[s]!.2 then okay t p q v s else false

def test (b d p q : Nat) : Bool :=
  let t := tab b d
  okay t p q (relax t p q (2^d) 20000 false (Array.replicate (2^d) 0)) (2^d)

end Kol.Pas
