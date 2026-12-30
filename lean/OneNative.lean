/-!
# The finite search of `returns/one-defect`: the program

No Mathlib, so that it is compiled to native code. `OneSound.lean` proves what a run means.

A list of maximal supplied intervals starts at a row `b`, the end of its first interval. Its width
is the start of its last interval minus `b`. Its label is `3 κ + j`: κ counts the contacts below
it and j the pairs of adjacent quiet gaps. A set of (label, width) pairs is one natural number,
with 320 bits for each of the six labels.
-/
namespace Kol.One

/-- Writes the run of cut `x` at `w` (letter `x mod 2`, length `1 + a[x]`) for `x = x₀, x₀+1, …`
until the write position passes `N`; `none` if the fuel runs out. -/
def gen (N : Nat) : Nat → Nat → Nat → ByteArray → Option ByteArray
  | 0, _, _, _ => none
  | f + 1, x, w, a =>
    if N < w then some a else
    let c : UInt8 := if x % 2 == 1 then 1 else 0
    let a := a.set! w c
    let two := a.get! x == 1
    let a := if two then a.set! (w + 1) c else a
    gen N f (x + 1) (if two then w + 2 else w + 1) a

/-- The first `N + 1` letters of K (at least), as bytes. -/
def kbytes (N : Nat) : Option ByteArray :=
  gen N (N + 2) 0 0 ⟨Array.replicate (N + 3) 0⟩

/-- Widths below 160 in field m. -/
def fld (m : Nat) : Nat := (2^160-1) <<< (320*m)
/-- The fields that p selects. -/
def pick (p : Nat → Bool) : Nat :=
  (if p 0 then fld 0 else 0) ||| (if p 1 then fld 1 else 0) ||| (if p 2 then fld 2 else 0) |||
  (if p 3 then fld 3 else 0) ||| (if p 4 then fld 4 else 0) ||| (if p 5 then fld 5 else 0)
/-- Labels that can be added to s. -/
def fits (s u : Nat) : Bool := decide (s/3+u/3 ≤ 1) && decide (s%3+u%3 ≤ 2)
def m1 : Nat := pick (fits 1)
def m2 : Nat := pick (fits 2)
def m3 : Nat := pick (fits 3)
def m4 : Nat := pick (fits 4)
def m5 : Nat := pick (fits 5)
def ones : Nat := 1 ||| 1 <<< 320 ||| 1 <<< 640 ||| 1 <<< 960 ||| 1 <<< 1280 ||| 1 <<< 1600

structure Row where
  /-- width of the quiet gap at this row, or 0 -/
  q : Nat
  /-- lists whose first gap is quiet -/
  Q : Nat
  /-- the other lists -/
  n : Nat
  /-- both -/
  u : Nat
  /-- what can follow a gap that ends here -/
  c : Nat
def none0 : Row := ⟨0,0,0,0,0⟩

/-- The two neighbours of a root of length one starting at c. -/
def sides (a : ByteArray) (c : Nat) : Bool := a.get! (c-1) != a.get! (c+1)

/-- The width of a quiet gap that starts at b, from its word and parity. -/
def word (a : ByteArray) (b : Nat) : Nat :=
  let w := (a.get! b).toNat*8+(a.get! (b+1)).toNat*4+(a.get! (b+2)).toNat*2+(a.get! (b+3)).toNat
  if w == 6 || (w == 12 && b%2 == 0) || (w == 3 && b%2 == 1) then 4
  else if w == 2 && (a.get! (b+4)).toNat == 0 && b%2 == 1 then 5 else 0

/-- One gap width g ≥ 4 is possible: its children have width h, in the set v. -/
def okg (pt : Array Nat) (last : Bool) (v hi b x g : Nat) : Bool :=
  decide (4 ≤ g) && decide (b+g ≤ hi) &&
    (let h := pt[b+g]!-1-x
     decide (h ≤ 158) && (last || v.testBit h))

/-- Lists that start with a gap of width below G. -/
def acc (pt : Array Nat) (last : Bool) (L : Nat → Row) (v hi b x : Nat) : Nat → Nat → Nat
  | 0, r => r
  | g+1, r => acc pt last L v hi b x g
      (if okg pt last v hi b x g then r ||| (L (b+g)).c <<< g else r)

/-- What the row after a root [c,c+1] gives. -/
def one (a : ByteArray) (L : Nat → Row) (hi c : Nat) (f : Row → Nat) : Nat :=
  if decide (c+1 ≤ hi) && sides a c then f (L (c+1)) else 0

/-- The width of a quiet gap from b that also exists in the next layer. -/
def qOf (a : ByteArray) (pt : Array Nat) (last : Bool) (R : Row) (hi b x : Nat) : Nat :=
  let q := word a b
  if q != 0 && decide (b+q ≤ hi) && (last || R.q == pt[b+q]!-1-x) then q else 0

/-- Lists that start with the quiet gap of width q. -/
def QOf (a : ByteArray) (L : Nat → Row) (hi b q : Nat) : Nat :=
  if q == 0 then 0 else
    let r := L (b+q)
    ones <<< q ||| r.n <<< q ||| ((r.Q &&& m1) <<< 320) <<< q ||| one a L hi (b+q) Row.n <<< (q+1)

/-- What follows a gap of width g ≤ 3. -/
def near (L : Nat → Row) (hi b g : Nat) : Nat := if decide (b+g ≤ hi) then (L (b+g)).c <<< g else 0

/-- The widths of the lists in field s. -/
def fieldOf (R : Row) (s : Nat) : Nat := (R.u >>> (320*s)) &&& (2^160-1)

/-- Lists that start with another gap; u1 is what follows a gap of width 0. -/
def nOf (pt : Array Nat) (last : Bool) (R : Row) (L : Nat → Row) (hi b x u1 : Nat) : Nat :=
  let go (s w r : Nat) := acc pt last L (fieldOf R s) hi b x (min w (hi-b)+1) r
  (go 1 44 0 &&& m1) <<< 320 ||| (go 2 83 0 &&& m2) <<< 640 |||
    (go 3 44 (u1 ||| near L hi b 1 ||| near L hi b 2 ||| near L hi b 3) &&& m3) <<< 960 |||
    (go 4 83 0 &&& m4) <<< 1280 ||| (go 5 122 0 &&& m5) <<< 1600

def mkRow (a : ByteArray) (pt : Array Nat) (last : Bool) (nx L : Nat → Row) (hi b : Nat) : Row :=
  let x := pt[b]!+1
  let R := nx x
  let u1 := ones ||| one a L hi b Row.u <<< 1
  let q := qOf a pt last R hi b x
  let Q := QOf a L hi b q
  let n := nOf pt last R L hi b x u1
  let u := Q ||| n
  ⟨q,Q,n,u,u1 ||| u⟩

/-- Rows hi, hi-1, … in this order. -/
def layer (a : ByteArray) (pt : Array Nat) (last : Bool) (nx : Array Row) (h2 hi : Nat) :
    Nat → Array Row → Array Row
  | 0, L => L
  | n+1, L => layer a pt last nx h2 hi n
      (L.push (mkRow a pt last (fun c => nx.getD (h2-c) none0) (fun c => L.getD (hi-c) none0) hi (hi-L.size)))

def run (a : ByteArray) (pt : Array Nat) : Nat → Nat → Nat → Array Row
  | 0, _, _ => #[]
  | T+1, lo, hi => if hi < lo then #[] else
    layer a pt (T == 0) (run a pt T (pt[lo]!+1) (pt[hi]!-1)) (pt[hi]!-1) hi (hi+1-lo) #[]

/-- All positions stay below M. -/
def inside (pt : Array Nat) (M : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | T+1, hi => decide (hi+6 < M) && inside pt M T (pt[hi]!-1)

/-- No list with the width required by a first interval from a to b. -/
def kill (a : ByteArray) (pt : Array Nat) (M x b T : Nat) : Bool :=
  let h := pt[x]!-1-b
  decide (0 < T) && inside pt M T (b+h) && decide (b+6 < M) && decide (x+6 < M) &&
    !(((run a pt T b (b+h)).getD h none0).u.testBit (1600+h))

/-- P 0, P 1, …, one after the other. -/
def ptabGo (a : ByteArray) : Nat → Nat → Nat → Array Nat → Array Nat
  | 0, _, _, t => t
  | f+1, x, s, t => let s := s+1+(a.get! x).toNat; ptabGo a f (x+1) s (t.push s)

/-- The number of levels used for the first intervals [a,a] and [a,a+1], a = 6, …, 482;
0 for those that need none and for the eight that remain. -/
def depth : Array Nat :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 27, 0, 25, 24, 21, 31, 23, 0, 19, 23, 23, 21, 21, 21, 20, 20,
    16, 0, 20, 0, 20, 20, 20, 16, 16, 0, 15, 0, 15, 13, 13, 13, 13, 14, 13, 16, 14, 0, 12, 12,
    11, 11, 11, 0, 12, 0, 12, 12, 10, 10, 9, 0, 10, 10, 10, 10, 10, 10, 10, 10, 10, 0, 10, 0,
    10, 10, 10, 10, 10, 0, 10, 0, 10, 10, 10, 10, 9, 0, 8, 10, 10, 9, 7, 8, 8, 8, 7, 0, 8, 9,
    8, 8, 8, 9, 8, 8, 8, 0, 7, 0, 7, 8, 7, 7, 7, 0, 7, 8, 8, 8, 6, 6, 6, 7, 7, 0, 7, 7, 7, 7,
    7, 0, 7, 0, 6, 6, 6, 6, 7, 0, 5, 0, 7, 6, 6, 6, 5, 6, 6, 7, 7, 0, 6, 7, 6, 6, 6, 6, 7, 7,
    6, 0, 5, 0, 5, 5, 5, 5, 5, 0, 5, 6, 5, 6, 5, 5, 5, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0,
    5, 0, 5, 5, 5, 5, 5, 0, 5, 0, 5, 5, 5, 5, 5, 0, 5, 5, 5, 5, 4, 4, 5, 5, 4, 0, 4, 4, 4, 4,
    4, 0, 5, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 5, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 0, 4, 4, 4, 4,
    4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 3, 4, 4, 4, 4, 4, 4, 0, 4, 0, 4, 4, 3, 4, 4, 0,
    4, 0, 4, 4, 4, 4, 3, 3, 3, 3, 4, 0, 3, 3, 3, 3, 3, 0, 3, 0, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3,
    3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 0, 4, 3, 3, 3, 3, 0, 3, 0, 3, 3, 3, 3,
    3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 0, 3, 3, 3, 3, 3, 0, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3,
    2, 0, 3, 3, 3, 3, 3, 0, 3, 0, 3, 3, 3, 3, 3, 0, 3, 0, 2, 2, 2, 3, 3, 2, 2, 2, 2, 0, 2, 2,
    2, 3, 3, 2, 2, 2, 2, 0, 3, 0, 3, 3, 3, 3, 2, 0, 3, 3, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2,
    2, 0, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 0,
    2, 0, 2, 2, 2, 2, 2, 0, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0,
    2, 0, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 0, 2, 0, 2, 2, 2, 2,
    2, 0, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 0, 2, 0, 2, 2, 2, 2, 2, 0, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 0, 2, 0, 2, 2, 2, 2, 2, 0, 2, 0, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 0, 2, 2, 2, 2, 2, 0, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 0, 2, 0, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- One candidate: excluded by the letters, by its width, or by the search. -/
def test (a : ByteArray) (pt : Array Nat) (M x b : Nat) : Bool :=
  (decide (b = x+1) && !sides a x) || decide (158 < pt[x]!-1-b) ||
    kill a pt M x b depth[2*(x-6)+(b-x)]!

def left8 : List (Nat × Nat) :=
  [(6,6),(7,7),(7,8),(8,8),(8,9),(9,9),(10,11),(11,12)]

/-- All candidates with lo ≤ a < lo+n, except the eight. -/
def tests (a : ByteArray) (pt : Array Nat) (M lo n : Nat) : Bool :=
  (List.range n).all fun i =>
    (left8.contains (lo+i,lo+i) || test a pt M (lo+i) (lo+i)) &&
    (left8.contains (lo+i,lo+i+1) || test a pt M (lo+i) (lo+i+1))

def partN (N lo n : Nat) : Bool :=
  match kbytes N with
  | none => false
  | some a => tests a (ptabGo a N 0 0 #[0]) N lo n

def size : Nat := 3300000

def part (lo n : Nat) : Bool := partN size lo n

end Kol.One
