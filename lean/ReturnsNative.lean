import EntropyNative
import DensityNative

/-!
# The verified scans for `returns/prefix-returns`, Theorem 4: the programs

No Mathlib, so that it is compiled to native code. Correctness is proved in
`KolakoskiCore/ReturnsScan.lean`; the runs are in the separate library `ReturnsRun`.

Letters are bytes (`0` = 1, `1` = 2). A column of `d` phase bits is a natural number below `2 ^ d`,
lowest bit first; the transport table is `Kol.EN.raw d`.
-/

namespace Kol.RN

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

/-- `true` iff no cut `i` with `lo ≤ i` among the next `f` cuts has letter 2 and column `target`.
`y` is the column of the current cut `i`. -/
def scan (T : Array Nat) (a : ByteArray) (target lo : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | f + 1, i, y =>
    let c := a.get! i
    !(decide (lo ≤ i) && c == 1 && y == target) &&
      scan T a target lo f (i + 1) (T.getD (2 * y + c.toNat) 0)

/-- `x + #(letters 2 among the first x)`, i.e. `P x`. -/
def pv (a : ByteArray) : Nat → Nat
  | 0 => 0
  | x + 1 => pv a x + 1 + (a.get! x).toNat

/-- Same as `pv`, tail-recursive. -/
def pvAux (a : ByteArray) : Nat → Nat → Nat → Nat
  | 0, _, s => s
  | f + 1, x, s => pvAux a f (x + 1) (s + 1 + (a.get! x).toNat)

/-- `P^[n] x`. -/
def piter (a : ByteArray) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => piter a n (pvAux a x 0 0)

/-- The scan of Theorem 4: no `m` with `2 ≤ m ≤ N`, letter 2 and 26 phase bits all one, and
`P⁴⁸(2) = N`. -/
def scanOK (N : Nat) : Bool :=
  match kbytes N with
  | none => false
  | some a => scan (Kol.EN.raw 26) a (2 ^ 26 - 1) 2 (N + 1) 0 0 && piter a 48 2 == N

/-- `F^n x`, `F m = P m + 1`, on the bytes `a`. -/
def hiter (a : ByteArray) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => hiter a n (pvAux a x 0 0 + 1)

/-- The constant of (4.1): `P²⁸(2) = 167,388` and `H₂₆ = F²⁶(2) = 149,531`. -/
def gapChk : Option ByteArray → Bool
  | none => false
  | some a => piter a 28 2 == 167388 && hiter a 26 2 == 149531

/-- The check of `P²⁸(2)` and `H₂₆`. -/
def gapOK : Bool := gapChk (kbytes 167388)

/-! ### Lemma 4.2: the 23-level search

The machine is the density search's table (`Kol.DS.table`) with one counted row, the bottom one,
and letter weights `2499` (letter 1) and `−2501` (letter 2). -/

open Kol.DS in
/-- Biased weights of a letter 1 and a letter 2. -/
@[inline] def w1 : UInt64 := Kol.DS.bias + 2499
@[inline] def w2 : UInt64 := Kol.DS.bias - 2501

/-- The `j`-level table. -/
def tabL (j : Nat) : ByteArray := Kol.DS.table 1 w1 w2 j

/-- One child, as `Kol.DS.child`, but failing (`0`) when the new cost exceeds `Bm`. -/
@[inline] def childB (Bm : UInt64) (rec : UInt64 → UInt64 → UInt64 → UInt64)
    (v st e x : UInt64) : UInt64 :=
  let f := e >>> 28
  if f == Kol.DS.top then 0
  else if v + f ≤ Kol.DS.bias then 1
  else
    let q := Kol.DS.push 16 st x
    if q == 0 then 1
    else if Bm < v + f - Kol.DS.bias then 0
    else
      let k := rec (e &&& Kol.DS.msk) (v + f - Kol.DS.bias) q
      if k == 0 then 0 else k + 1

/-- Depth-first search below state `s` at cost `v` with smoothness stack `st`: `0` on failure
(fuel out, overflow, or a live node of cost above `Bm`), else live nodes strictly below + 1. -/
def goB (T : ByteArray) (Bm : UInt64) : Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0, _, _, _ => 0
  | n + 1, s, v, st =>
    let i := s <<< 1
    let p := childB Bm (fun s v st => goB T Bm n s v st) v st (Kol.DS.get64 T i) 0
    if p == 0 then 0
    else
      let q := childB Bm (fun s v st => goB T Bm n s v st) v st (Kol.DS.get64 T (i ||| 1)) 1
      if q == 0 then 0 else p + q - 1

/-- Total over the roots `s, s+1, …` (`n` of them). -/
def rootsB (T : ByteArray) (Bm : UInt64) (fuel : Nat) : Nat → UInt64 → UInt64 → UInt64
  | 0, _, acc => acc
  | n + 1, s, acc =>
    let k := goB T Bm fuel s 0 0
    if k == 0 then 0 else rootsB T Bm fuel n (s + 1) (acc + k - 1)

/-- The search over the `n·per` roots from `lo`, in `n` parallel tasks. -/
def searchB (Bm : UInt64) (fuel lo n per : Nat) : UInt64 :=
  let T := tabL 23
  Kol.DS.collect ((List.range n).map fun k =>
    Task.spawn fun _ => rootsB T Bm fuel per (UInt64.ofNat (lo + k * per)) 1) 1

/-- The Lemma 4.2 search: all `2^23` roots, cost bound `752253`, depth cap `768`. -/
def l42search : UInt64 := searchB 752253 768 0 64 (2 ^ 17)

/-! The peak table: entry `2·s + a` bounds the largest weight of a prefix (the empty one included)
of the bottom row of the tile of input letter `a` from state `s`. `sent` marks "no information". -/

@[inline] def sent : UInt64 := 0x4000000000000000

/-- The weight of the first lower tile: the letter's weight at level 0, else the table's cost. -/
@[inline] def wc (j : Nat) (x f : UInt64) : Int :=
  if j == 0 then (if x == 0 then 2499 else -2501) else (f.toNat : Int) - 2 ^ 35

/-- Peak of two tiles in a row: peaks `p1`, `p2`, the first tile's cost field `f` and weight `c`. -/
@[inline] def comb (p1 p2 f : UInt64) (c : Int) : UInt64 :=
  if p1 == sent || p2 == sent || f == Kol.DS.top || sent ≤ p2 + f then sent
  else
    let q : Int := c + p2.toNat
    if q ≤ p1.toNat then p1 else UInt64.ofNat q.toNat

/-- Entry `i` of the `(j+1)`-level peak table, from the `j`-level tables `T` and `Q`; `m = 2^j`. -/
@[inline] def pkStep (T Q : ByteArray) (j : Nat) (m i : UInt64) : UInt64 :=
  let a := i &&& 1
  let st := i >>> 1
  let x := if st < m then (0 : UInt64) else 1
  let s := if st < m then st else st - m
  let p1 := Kol.DS.get64 Q (s <<< 1 ||| x)
  if a == 0 then p1
  else
    let e := Kol.DS.get64 T (s <<< 1 ||| x)
    comb p1 (Kol.DS.get64 Q ((e &&& Kol.DS.msk) <<< 1 ||| x)) (e >>> 28) (wc j x (e >>> 28))

/-- The `j`-level peak table. -/
def pk : Nat → ByteArray
  | 0 => Kol.DS.fill (fun i => if i == 0 then 2499 else 0) 2 0 (ByteArray.emptyWithCapacity 16)
  | j + 1 => Kol.DS.fill (pkStep (tabL j) (pk j) j ((1 : UInt64) <<< UInt64.ofNat j)) (2 ^ (j + 2)) 0
      (ByteArray.emptyWithCapacity (2 ^ (j + 5)))

/-- `true` iff entries `i, …, i+n-1` of `Q` are all at most `B`. -/
def allLe (Q : ByteArray) (B : UInt64) : Nat → UInt64 → Bool
  | 0, _ => true
  | n + 1, i => Kol.DS.get64 Q i ≤ B && allLe Q B n (i + 1)

/-- The peak check: every entry of the 23-level peak table is at most `167273`. -/
def l42peak : Bool := allLe (pk 23) 167273 (2 ^ 24) 0

/-- The largest entry (for the log). -/
def maxE (Q : ByteArray) : Nat → UInt64 → UInt64 → UInt64
  | 0, _, acc => acc
  | n + 1, i, acc => maxE Q n (i + 1) (max acc (Kol.DS.get64 Q i))

/-! ### Theorem 6: the isolation search -/

/-- The 23-bit transport table. -/
def T23 : Array Nat := Kol.EN.raw 23

/-- One step of `Bf [c]` on an `n`-bit column (lowest bit first). -/
def stp (T : Array Nat) : Nat → Nat → Bool → Nat
  | 0, _, _ => 0
  | n + 1, x, c =>
    if n + 1 ≤ 23 then T.getD (2 * x + c.toNat) 0 % 2 ^ (n + 1)
    else
      let t := x % 2 == 1
      let z := stp T n (x / 2) t
      let z := if c then stp T n z t else z
      2 * z + (if t then 0 else 1)

/-- `Bf w` on an `n`-bit column. -/
def walk (T : Array Nat) (n : Nat) : List Bool → Nat → Nat
  | [], x => x
  | c :: w, x => walk T n w (stp T n x c)

/-- Does the row `w`, from the column `v` (`b` bits), reach the letter `a` with column `want`? -/
def hit (T : Array Nat) (a : Bool) (b want : Nat) : List Bool → Nat → Bool
  | [], _ => false
  | c :: w, v => (c == a && v == want) || hit T a b want w (stp T b v c)

/-- The note's sufficient depths `d_p`, `p = 1, …, 23`. -/
def dps : List Nat := [11, 13, 14, 15, 16, 18, 24, 24, 25, 25, 28, 28, 30, 33, 36, 37, 37, 37,
  39, 44, 44, 44, 45]

/-- At depth `d`, for each `p` with `d_p = d`: no ray's `p`-tile meets its own letter and first
`d − p` bits. -/
def pcheck (T : Array Nat) (a : Bool) (d : Nat) (rays : List Nat) : Bool :=
  (List.range 23).all fun i =>
    dps.getD i 0 != d || rays.all fun q =>
      !hit T a (d - (i + 1)) (q % 2 ^ (d - (i + 1))) (Kol.EN.tile (i + 1) q [a])
        (q / 2 ^ (i + 1) % 2 ^ (d - (i + 1)))

/-- Extend the columns fixed by `Bf u` one bit at a time, checking each depth. -/
def gapLoop (T : Array Nat) (u : List Bool) (a : Bool) : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | fuel + 1, d, rays =>
    let rays' := (rays.flatMap fun r => [r, r + 2 ^ d]).filter fun q => walk T (d + 1) u q == q
    if rays'.isEmpty then true
    else pcheck T a (d + 1) rays' && gapLoop T u a fuel (d + 1) rays'

/-- All gaps `W[i:k]` with `W[i] = W[k]` of the depth-7 tile `W` of the type `(a, x)`. -/
def tileOK (T : Array Nat) (a : Bool) (x : Nat) : Bool :=
  let W := Kol.EN.tile 7 x [a]
  (List.range W.length).all fun i => (List.range W.length).all fun k =>
    !(decide (i < k) && W.getD i false == W.getD k false) ||
      gapLoop T ((W.drop i).take (k - i)) (W.getD i false) 45 0 [0]

/-- **The isolation check**, over both letters and all 128 seven-bit columns, in 256 tasks. -/
def isoOK : Bool :=
  let T := T23
  ((List.range 256).map fun j => Task.spawn fun _ => tileOK T (j % 2 == 1) (j / 2)).all (·.get)

end Kol.RN
