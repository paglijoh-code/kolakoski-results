import ConstDefs

/-! Program for split-rank-drop: ranks of a word by the first ends of the subwords of rank ≥ s.
Only Init, so that it can be compiled as a plugin. -/
namespace Kol.RD

/-- First ends for the vectors 10, 01, 11, and the numbers of pairs for 00, 10, 01, 11. -/
structure St where
  a : Nat
  b : Nat
  c : Nat
  n0 : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat
  deriving DecidableEq

def hit (s : St) (x y : Bool) (q : Nat) : St :=
  match x, y with
  | false, false => { s with n0 := s.n0+1 }
  | true, false => { s with a := min s.a q, n1 := s.n1+1 }
  | false, true => { s with b := min s.b q, n2 := s.n2+1 }
  | true, true => { s with c := min s.c q, n3 := s.n3+1 }

def mid (s : St) : Nat := min (max s.a s.b) (min (max s.a s.c) (max s.b s.c))

/-- One start p with letter u: second starts j, letter counts x, y mod two of (p,j], common
prefix lengths M by distance, needed length d. -/
def inner (W : Array Bool) (p d : Nat) (u : Bool) :
    Nat → Nat → Bool → Bool → Array Nat → St → Array Nat × St
  | 0, _, _, _, M, s => (M,s)
  | k+1, j, x, y, M, s =>
    let c := W.getD j false
    let m := if c == u then M.getD (j-p) 0+1 else 0
    let M := M.setIfInBounds (j-p) m
    inner W p d u k (j+1) (x ^^ !c) (y ^^ c) M (if d ≤ m then hit s x y (j+d) else s)

def outer (W : Array Bool) (E : Array Nat) : Nat → Array Nat → St → List Nat → List Nat × St
  | 0, _, s, l => (l,s)
  | p+1, M, s, l =>
    let u := W.getD p false
    let r := inner W p (E.getD p 0-p) u (W.size-(p+1)) (p+1) (!u) u M s
    outer W E p r.1 r.2 (mid r.2 :: l)

def layer (W : Array Bool) (E : Array Nat) : List Nat × St :=
  let n := W.size
  outer W E n (Array.replicate (n+1) 0) ⟨n+1,n+1,n+1,0,0,0,0⟩ []

/-- First ends of the words with both letters. -/
def base (W : Array Bool) : Nat → Nat → List Nat → List Nat
  | 0, _, l => l
  | p+1, e, l =>
    let v := if p+1 < W.size && W.getD p false != W.getD (p+1) false then p+2 else e
    base W p v (v :: l)

def start (W : Array Bool) : Array Nat := (base W W.size (W.size+1) []).toArray

def go (W : Array Bool) : Nat → Array Nat → List (Nat × St)
  | 0, _ => []
  | k+1, E =>
    let r := layer W E
    (E.getD 0 0,r.2) :: go W k r.1.toArray

/-- For s < k: the first end of rank ≥ s from the first site, and the four counts. -/
def table (W : Array Bool) (k : Nat) : List (Nat × Nat × Nat × Nat × Nat) :=
  (go W k (start W)).map fun r => (r.1,r.2.n0,r.2.n1,r.2.n2,r.2.n3)

/-- The sum of the letters at sites i-m+1, …, i. -/
def psum (W : Array Bool) : Nat → Nat → Nat
  | 0, t => t
  | m+1, t => psum W m (if W.getD m false then t+2 else t+1)

def letters : Array Bool := Kol.CP.gen 33100

def cuts : List Nat := [2,3,5,7,10,15,23,34,50,75,113,170,255,382,574,863,1293,1937,2903,4353,
  6526,9789,14688,22029,33051,49577]

def cutsOk : Bool :=
  let W := letters
  decide (49577 ≤ W.size) && (List.range 25).all fun i =>
    psum W (cuts.getD i 0) 0 == cuts.getD (i+1) 0

/-- The table of the word between two cuts. -/
def between (a b k : Nat) : List (Nat × Nat × Nat × Nat × Nat) := table (letters.extract a b) k

/-- Rank exactly r, from the table: the first end exists and two return vectors are missing. -/
def exact (r : Nat) (t : List (Nat × Nat × Nat × Nat × Nat)) (n : Nat) : Bool :=
  match t[r]? with
  | none => false
  | some (e,_,p,q,s) => decide (e ≤ n) &&
    ((p == 0 && q == 0) || (p == 0 && s == 0) || (q == 0 && s == 0))

def small : Bool :=
  -- rank + 1, so that 0 stands for an unmixed word
  let single := [0,0,1,1,1,2,2,2,2,3,3,3,3,3,4,4,4,4,4,4,4]
  let double := [0,1,1,1,1,2,2,2,3,3,3,3,3,3,4,4,4,4,4,4,4]
  let W := letters
  let one := fun (a b r : Nat) =>
    let V := W.extract a b
    match r with
    | 0 => (table V 1).all fun t => decide (V.size < t.1)
    | r+1 => exact r (table V (r+1)) V.size
  (List.range 21).all fun i => one (cuts.getD i 0) (cuts.getD (i+1) 0) (single.getD i 0) &&
    (i == 0 || one (cuts.getD (i-1) 0) (cuts.getD (i+1) 0) (double.getD i 0))

/-- Two occurrences of a word of rank ≥ s with the given return vector. -/
def pair (a b s i j l : Nat) (v : Bool × Bool) : Bool :=
  let W := letters
  let U := W.extract (a+i) (a+i+l)
  let V := W.extract (a+i) (a+j)
  decide (i < j) && decide (a+j+l ≤ b) && U == W.extract (a+j) (a+j+l) &&
    (((V.toList.count false) % 2 == 1) == v.1) && (((V.toList.count true) % 2 == 1) == v.2) &&
    match (table U (s+1))[s]? with
    | none => false
    | some t => decide (t.1 ≤ U.size)

end Kol.RD
