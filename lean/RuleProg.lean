
/-! rule-modulo-eight, Corollary 3: the count behind the constant 1/88 (`code/tiles.py`). -/
namespace Kol.Ru

/-- One step of the residue: m(t+1) = 2x_t - m(t) modulo 8. -/
def stp (u : Nat) (x : Bool) : Nat := (2*(if x then 2 else 1)+8-u)%8
/-- The residue after the word w. -/
def st (u : Nat) : List Bool → Nat
  | [] => u
  | x :: w => st (stp u x) w
/-- The number of the sites 1, …, |w| with the residue r. -/
def cnt (r u : Nat) : List Bool → Nat
  | [] => 0
  | x :: w => (if stp u x = r then 1 else 0)+cnt r (stp u x) w
/-- All eight numbers in base 2^16. -/
def row (u : Nat) : List Bool → Nat
  | [] => 0
  | x :: w => 65536^stp u x+row (stp u x) w

inductive Tr where
  | lf (l : Nat) (e : List (Nat × Nat))
  | nd (a b : Tr)

def ent (w : List Bool) : List (Nat × Nat) := (List.range 8).map fun (u : Nat) => (row u w,st u w)
def comb (e f : List (Nat × Nat)) : List (Nat × Nat) :=
  e.map fun p => let q := f.getD p.2 (0,0); (p.1+q.1,q.2)

/-- The tile tree after the phase change by one letter; the first argument is the height. -/
def perm : Nat → Bool → Tr → Tr
  | n+1, false, .nd a b => .nd (perm n false b) (perm n true a)
  | n+1, true, .nd a b => .nd (perm n false (perm n false b)) (perm n true (perm n true a))
  | _, _, a => a

def both : Tr → Tr → Tr
  | .lf l e, .lf k f => .lf (l+k) (comb e f)
  | .nd a b, .nd c d => .nd (both a c) (both b d)
  | a, _ => a

/-- The trees of the tiles of the letters 1 and 2, n rows high. -/
def tree : Nat → Tr × Tr
  | 0 => (.lf 1 (ent [false]),.lf 1 (ent [true]))
  | n+1 => let p := tree n
    (.nd p.1 p.2,.nd (both p.1 (perm n false p.1)) (both p.2 (perm n true p.2)))

def okl (K M : Nat) (l : Nat) (e : List (Nat × Nat)) : Bool :=
  (List.range 8).all fun (u : Nat) => (List.range 8).all fun (r : Nat) => (u+r)%2 == 1 ||
    Nat.ble (l+K) (88*((e.getD u (0,0)).1/65536^r%65536)+M)
def oka (K M : Nat) : Tr → Bool
  | .lf l e => okl K M l e
  | .nd a b => oka K M a && oka K M b

/-- The subtree after some phases. -/
def sub : Tr → List Bool → Tr
  | .nd a b, t :: ts => sub (if t then b else a) ts
  | a, _ => a
def tcheck (n : Nat) : Bool := let p := tree n; oka 0 47 p.1 && oka 95 0 p.2

end Kol.Ru
