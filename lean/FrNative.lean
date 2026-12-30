/-!
# The table of `structure/first-repeats`, §7: the program

No Mathlib, so that it is compiled to native code. `FrTab.lean` proves what a run means.

The first n digits of the column of a cut are the binary digits of one number, the first digit the
highest. The column of x+1 comes from that of x and the letter after x, by recursion over the first
digits and by tables for the last 20.
-/
namespace Kol.Frn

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

/-- The array of f 0, …, f (n-1). -/
def mk (n : Nat) (f : Nat → Nat) : Array Nat := Array.ofFn (n := n) fun i => f i.1

/-- The array, read with default 0. -/
@[inline] def at' (t : Array Nat) (i : Nat) : Nat := t.getD i 0

/-- Crossing a 1, crossing a 2, for columns of n+1 digits, N = 2^n. -/
def up (N : Nat) (t : Array Nat × Array Nat) : Array Nat × Array Nat :=
  (mk (N+N) fun i => if i < N then at' t.1 i+N else at' t.2 (i-N),
   mk (N+N) fun i => if i < N then at' t.1 (at' t.1 i)+N else at' t.2 (at' t.2 (i-N)))

def tab : Nat → Array Nat × Array Nat
  | 0 => (#[0],#[0])
  | n+1 => up (2^n) (tab n)

/-- Crossing the letter c, for n more digits than the tables have; h = 2^(all digits). -/
def step (t : Array Nat × Array Nat) : Nat → Nat → Bool → Nat → Nat
  | 0, _, c, x => if c then at' t.2 x else at' t.1 x
  | n+1, h, c, x =>
    let g := h/2
    let d := Nat.ble g x
    let r := if d then x-g else x
    let r := step t n g d r
    let r := if c then step t n g d r else r
    if d then r else r+g

/-- The numbers 2·(35 digits of the column)+(next letter - 1) of the cuts x, x+1, …, put before acc. -/
def go (t : Array Nat × Array Nat) (a : ByteArray) : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc
  | f+1, x, c, acc =>
    let l := a.get! x == 1
    go t a f (x+1) (step t 15 (2^35) l c) ((2*c+(if l then 1 else 0))::acc)

/-- Strictly increasing. -/
def inc : List Nat → Bool
  | a::b::l => if Nat.blt a b then inc (b::l) else false
  | _ => true

/-- Neighbours 2m, 2m+1. -/
def adj : List Nat → Nat → Nat
  | a::b::l, s => adj (b::l) (if Nat.beq (a/2) (b/2) && !Nat.beq a b then s+1 else s)
  | _, s => s

def sort (l : List Nat) : List Nat := l.mergeSort Nat.ble

/-- One row of the table: t, ρ, an earlier cut p, f, a cut y that forks with f at t, B. -/
structure Row where
  t : Nat
  r : Nat
  p : Nat
  f : Nat
  y : Nat
  b : Nat

def X : Nat := 435330

/-- l is the list of the cuts below M, the last cut first. -/
def row (M : Nat) (l : List Nat) (w : Row) : Bool :=
  let e (x : Nat) : Nat := l.getD (M-1-x) 0
  let a := 2^(36-w.t)
  let b := 2^(35-w.t)
  let F := l.drop (M-w.f)
  Nat.ble 1 w.t && Nat.ble w.t 34 && Nat.blt w.r M && Nat.blt w.f M && Nat.blt w.p w.r && Nat.blt w.y w.f &&
  Nat.beq (e w.p/a) (e w.r/a) && inc (sort ((l.drop (M-w.r)).map fun e => e/a)) &&
  Nat.beq (e w.y/a) (e w.f/a) && !Nat.beq (e w.y/b) (e w.f/b) &&
  Nat.beq (adj (sort (F.map fun e => e/b)) 0) 0 &&
  Nat.beq (adj (sort (F.dropLast.map fun e => 2*(e/a)+e%2)) 0) w.b

def rows : List Row := [
⟨1,2,0,2,0,0⟩,
⟨2,3,1,4,0,1⟩,
⟨3,3,1,3,1,0⟩,
⟨4,11,1,14,6,1⟩,
⟨5,11,1,11,1,0⟩,
⟨6,25,3,25,3,0⟩,
⟨7,27,1,27,1,0⟩,
⟨8,61,11,64,36,1⟩,
⟨9,61,11,99,25,4⟩,
⟨10,61,11,70,38,1⟩,
⟨11,61,11,61,11,0⟩,
⟨12,98,42,146,62,1⟩,
⟨13,98,42,98,42,0⟩,
⟨14,265,93,595,209,4⟩,
⟨15,265,93,396,140,1⟩,
⟨16,265,93,265,93,0⟩,
⟨17,839,471,1256,708,2⟩,
⟨18,839,471,839,471,0⟩,
⟨19,1320,892,1320,892,0⟩,
⟨20,4521,1763,4521,1763,0⟩,
⟨21,5737,91,5737,91,0⟩,
⟨22,6934,836,6934,836,0⟩,
⟨23,15311,10579,15311,10579,0⟩,
⟨24,24228,12884,32475,25647,4⟩,
⟨25,24228,12884,31377,15835,2⟩,
⟨26,24228,12884,26316,22812,1⟩,
⟨27,24228,12884,36345,19327,1⟩,
⟨28,24228,12884,24228,12884,0⟩,
⟨29,48821,1611,64899,8733,1⟩,
⟨30,48821,1611,48821,1611,0⟩,
⟨31,132267,4551,198414,6824,2⟩,
⟨32,132267,4551,132267,4551,0⟩,
⟨33,270957,114265,270957,114265,0⟩,
⟨34,435327,191067,435327,191067,0⟩]

def testN (M : Nat) : Bool :=
  match kbytes M with
  | none => false
  | some a => rows.all (row M (go (tab 20) a M 0 0 []))

def test : Bool := testN X

end Kol.Frn
