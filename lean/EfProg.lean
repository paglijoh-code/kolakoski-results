import Std.Data.HashMap

/-!
# The tables of `structure/early-forks`, §8: the program

No Mathlib, so that it is compiled to native code. `EfTab.lean` proves what a run means.

A word is replaced by the first cut at which it occurs. The numbers for n+1 letters come from those
for n letters and the next letters, those for 2n letters from pairs of numbers for n letters.
-/
namespace Kol.Efn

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

/-- The first x letters, minus 1, put before acc. -/
def lets (a : ByteArray) : Nat → List Nat → List Nat
  | 0, acc => acc
  | x+1, acc => lets a x ((if a.get! x == 1 then 1 else 0)::acc)

/-- P(x) + acc. -/
def ps (a : ByteArray) : Nat → Nat → Nat
  | 0, acc => acc
  | x+1, acc => ps a x (acc+(if a.get! x == 1 then 2 else 1))

/-- Each entry is replaced by the place of its first occurrence. -/
def firstsGo : List Nat → Nat → Std.HashMap Nat Nat → List Nat → List Nat
  | [], _, _, acc => acc.reverse
  | e::l, i, m, acc =>
    match m[e]? with
    | some j => firstsGo l (i+1) m (j::acc)
    | none => firstsGo l (i+1) (m.insert e i) (i::acc)

def firsts (l : List Nat) : List Nat := firstsGo l 0 ∅ []

/-- The first x at which the parity of the entry is not that of x. -/
def conf : List Nat → Nat → Option Nat
  | [], _ => none
  | e::l, x => if Nat.beq (e%2) (x%2) then conf l (x+1) else some x

/-- Among the next f cuts x: how often the edge is new and the word is not. -/
def cb : Nat → List Nat → List Nat → Nat → Nat → Nat
  | f+1, e::l, e'::l', x, c => cb f l l' (x+1) (if Nat.beq e' x && !Nat.beq e x then c+1 else c)
  | _, _, _, _, c => c

/-- Among the next f cuts x: how often a run of new entries begins. -/
def cr : Nat → List Nat → Nat → Bool → Nat → Nat
  | f+1, e::l, x, b, c => cr f l (x+1) (Nat.beq e x) (if Nat.beq e x && !b then c+1 else c)
  | _, _, _, _, c => c

/-- From n letters to n+1 letters; d are the letters from number n+1 on. -/
def next (F d : List Nat) : List Nat := firsts (List.zipWith (fun a b => 2*a+b) F d)

/-- From n letters to 2n letters. -/
def dbl (M n : Nat) (F : List Nat) : List Nat :=
  firsts (List.zipWith (fun a b => a*M+b) F (F.drop n))

/-- b(n) ≤ 6 for the next f lengths, and the sum of all b(n) is T, if T is given. -/
def small (T : Option Nat) : Nat → List Nat → List Nat → Nat → Bool
  | 0, _, _, s => match T with
    | none => true
    | some t => Nat.beq s t
  | f+1, F, d, s =>
    let G := next F d
    match conf F 0 with
    | none => false
    | some x =>
      let b := cb (x-1) F G 0 0
      Nat.ble b 6 && small T f G d.tail (s+b)

/-- One row: n, L(n), b(n), runs. -/
structure Row where
  n : Nat
  L : Nat
  b : Nat
  r : Nat

def check (F G : List Nat) (w : Row) : Bool :=
  match conf F 0 with
  | none => false
  | some x => Nat.beq (x+w.n) w.L && Nat.beq (cb (x-1) F G 0 0) w.b && Nat.beq (cr (x-1) G 0 false 0) w.r

def rows : List Row := [⟨16,91,1,2⟩,⟨64,1201,2,2⟩,⟨128,3863,6,7⟩,⟨256,5339,1,2⟩,⟨512,19155,0,1⟩,
  ⟨1024,148999,4,5⟩,⟨2048,174740,1,2⟩,⟨4096,1237018,2,3⟩]

/-- The rows for n, 2n, 4n, …; l are all letters. -/
def big (M : Nat) (l : List Nat) : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | f+1, n, F =>
    (if rows.any fun w => Nat.beq w.n n then
      let G := next F (l.drop n)
      rows.all fun w => !Nat.beq w.n n || check F G w
    else true) && big M l f (2*n) (dbl M n F)

def testBig (M : Nat) : Bool :=
  match kbytes M with
  | none => false
  | some a => let l := lets a M []; big M l 13 1 (firsts l)

/-- The lengths 3, …, f+2. -/
def testSmall (M f : Nat) (T : Option Nat) : Bool :=
  match kbytes M with
  | none => false
  | some a =>
    let l := lets a M []
    let F := next (next (firsts l) (l.drop 1)) (l.drop 2)
    small T f F (l.drop 3) 0

/-- The number of new entries. -/
def cn : List Nat → Nat → Nat → Nat
  | [], _, c => c
  | e::l, x, c => cn l (x+1) (if Nat.beq e x then c+1 else c)

/-- D₀, D₁, …: each is one more than P of the one before. -/
def Dl : List Nat := [1,2,4,7,11,18,28,43,65,99,150,226,340,511,768,1153,1728,2590,3885,5826,8742,13116,
  19674,29514,44280,66431]

def chainD (a : ByteArray) : List Nat → Bool
  | d::e::l => Nat.beq (ps a d 0+1) e && chainD a (e::l)
  | _ => true

def testD (M : Nat) : Bool :=
  match kbytes M with
  | none => false
  | some a => (Dl.all fun d => Nat.ble d M) && chainD a Dl

end Kol.Efn
