import DensityNative

/-!
# Density search with a finite past: the program

This file imports only `DensityNative`, so it can be compiled to native code on its own.
Correctness is proved in `PpmSearch.lean`.

The machine has `L + 3` levels. The lower `L` levels are in a table; the three levels nearest the
input are computed on the fly, which keeps the table at `2^(L+4)` bytes. All levels are counted.
A letter costs `±A − 1`. Cost fields are exact: every overflow gives `top`, and `top` is a failure.

For every start state and every smooth word `u` of 6 letters the program reads `u`. If no suffix of
`u` has positive cost, it searches the words `v` with `u v` smooth whose nonempty prefixes all have
positive cost, and fails when one of them reaches the length bound.
-/

namespace Kol.Ppm
open Kol.DS

/-- Exact sum of two biased fields; `top` on overflow in either direction. -/
@[inline] def addX (f g : UInt64) : UInt64 :=
  if f == top || g == top then top
  else
    let s := f + g
    if s < bias then top
    else if s - bias < top then s - bias else top

/-- Entry `i` of the `(j+1)`-level table from the `j`-level table, as in `DensityNative.stepE`. -/
@[inline] def stepX (T : ByteArray) (m c1 c2 : UInt64) (i : UInt64) : UInt64 :=
  let a := i &&& 1
  let st := i >>> 1
  let x := if st < m then (0 : UInt64) else 1
  let s := if st < m then st else st - m
  let hi := if st < m then m else 0
  let c := if st < m then c1 else c2
  let u := get64 T (s <<< 1 ||| x)
  let fu := addX (u >>> 28) c
  if a == 0 then (hi + (u &&& msk)) ||| (fu <<< 28)
  else
    let v := get64 T ((u &&& msk) <<< 1 ||| x)
    (hi + (v &&& msk)) ||| (addX fu (addX (v >>> 28) c) <<< 28)

/-- The `j`-level table with every level counted. -/
def tableX (c1 c2 : UInt64) : Nat → ByteArray
  | 0 => fill (fun _ => bias <<< 28) 2 0 (ByteArray.emptyWithCapacity 16)
  | j + 1 =>
    let T := tableX c1 c2 j
    fill (stepX T ((1 : UInt64) <<< UInt64.ofNat j) c1 c2) (2 ^ (j + 2)) 0
      (ByteArray.emptyWithCapacity (2 ^ (j + 5)))

/-- Two levels fed with one letter: `i = 4·letter + 2·phase + phase'`. Bits 0–3 are the emitted
letters (first letter lowest), 4–6 their number, 7–8 the new phases, 28–63 the cost field, which
includes the fed letter. -/
def feedE (c1 c2 i : UInt64) : UInt64 :=
  let x := i >>> 2
  let p := (i >>> 1) &&& 1
  let r := i &&& 1
  let c := fun b : UInt64 => if b == 0 then c1 else c2
  let one := fun r : UInt64 => if p == 0 then r else r ||| (r <<< 1)
  let cone := fun r : UInt64 => if p == 0 then addX (c p) (c r) else addX (c p) (addX (c r) (c r))
  let n := p + 1
  if x == 0 then
    one r ||| (n <<< 4) ||| ((r ^^^ 1) <<< 7) ||| ((p ^^^ 1) <<< 8) ||| (addX c1 (cone r) <<< 28)
  else
    let r' := r ^^^ 1
    (one r ||| (one r' <<< n)) ||| ((2 * n) <<< 4) ||| (r <<< 7) ||| ((p ^^^ 1) <<< 8)
      ||| (addX c2 (addX (cone r) (cone r')) <<< 28)

/-- Feed `n` letters (lowest bit first) to the table machine; `e` packs state and cost so far. -/
def feed (T : ByteArray) : Nat → UInt64 → UInt64 → UInt64
  | 0, _, e => e
  | n + 1, w, e =>
    let g := get64 T ((e &&& msk) <<< 1 ||| (w &&& 1))
    feed T n (w >>> 1) ((g &&& msk) ||| (addX (e >>> 28) (g >>> 28) <<< 28))

/-- Read `1` and `2` from the state `S` (phases of the three upper levels above bit `L`) after the
word with smoothness stack `st`. A letter that breaks smoothness is skipped. Otherwise call `K` with
the new state, the cost field and the new stack; add up the results. `0` is a failure. -/
@[inline] def kids (T J : ByteArray) (L S st : UInt64)
    (K : UInt64 → UInt64 → UInt64 → UInt64) : UInt64 :=
  let u := S >>> L
  let c := u &&& 4
  let c' := (c ^^^ 4) <<< L
  let j1 := get64 J u
  let e1 := feed T ((j1 >>> 4) &&& 7 : UInt64).toNat (j1 &&& 15)
    ((S &&& (((1 : UInt64) <<< L) - (1 : UInt64))) ||| ((j1 >>> 28) <<< 28))
  let h1 := (j1 >>> 7) &&& 3
  let q1 := push 16 st 0
  let p := if q1 == 0 then 1 else K (c' ||| (h1 <<< L) ||| (e1 &&& msk)) (e1 >>> 28) q1
  if p == 0 then 0
  else
    let q2 := push 16 st 1
    if q2 == 0 then p
    else
      let j2 := get64 J (c ||| h1)
      let e2 := feed T ((j2 >>> 4) &&& 7 : UInt64).toNat (j2 &&& 15)
        ((e1 &&& msk) ||| (addX (e1 >>> 28) (j2 >>> 28) <<< 28))
      let q := K (c' ||| (((j2 >>> 7) &&& 3) <<< L) ||| (e2 &&& msk)) (e2 >>> 28) q2
      if q == 0 then 0 else p + q - 1

/-- Words after the cut: live nodes below, plus one; `0` if the length bound is reached. -/
def go (T J : ByteArray) (L : UInt64) : Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0, _, _, _ => 0
  | n + 1, S, v, st =>
    kids T J L S st fun S' f q =>
      if f == top then 0
      else if v + f ≤ bias then 1
      else
        let k := go T J L n S' (v + f - bias) q
        if k == 0 then 0 else k + 1

/-- Words before the cut: `n` letters are still to be read, `w` is the largest cost of a suffix of
what has been read (the empty suffix included). -/
def left (T J : ByteArray) (L : UInt64) (fuel : Nat) : Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0, S, w, st => if w == 0 then go T J L fuel S 0 st else 1
  | n + 1, S, w, st =>
    kids T J L S st fun S' f q =>
      if f == top then 0
      else left T J L fuel n S' (if w + f ≤ bias then 0 else w + f - bias) q

/-- The start states `s, s+1, …` (`n` of them). -/
def starts (T J : ByteArray) (L : UInt64) (fuel : Nat) : Nat → UInt64 → UInt64 → UInt64
  | 0, _, acc => acc
  | n + 1, s, acc =>
    let k := left T J L fuel 6 s 0 0
    if k == 0 then 0 else starts T J L fuel n (s + 1) (acc + k - 1)

/-- `n` dedicated threads, `per` start states each, beginning at `lo`. -/
def search (L A : Nat) (neg : Bool) (fuel lo n per : Nat) : UInt64 :=
  let c1 := if neg then up A else dn A
  let c2 := if neg then dn A else up A
  let T := tableX c1 c2 L
  let J := fill (feedE c1 c2) 8 0 (ByteArray.emptyWithCapacity 64)
  collect ((List.range n).map fun k =>
    Task.spawn (fun _ => starts T J (UInt64.ofNat L) fuel per (UInt64.ofNat (lo + k * per)) 1)
      Task.Priority.dedicated) 1

/-- The state and the cost field after one letter (`true` = 2), as computed in `kids`. -/
def nxt (T J : ByteArray) (L S : UInt64) (b : Bool) : UInt64 × UInt64 :=
  let u := S >>> L
  let c := u &&& 4
  let c' := (c ^^^ 4) <<< L
  let j1 := get64 J u
  let e1 := feed T ((j1 >>> 4) &&& 7 : UInt64).toNat (j1 &&& 15)
    ((S &&& (((1 : UInt64) <<< L) - (1 : UInt64))) ||| ((j1 >>> 28) <<< 28))
  let h1 := (j1 >>> 7) &&& 3
  if b then
    let j2 := get64 J (c ||| h1)
    let e2 := feed T ((j2 >>> 4) &&& 7 : UInt64).toNat (j2 &&& 15)
      ((e1 &&& msk) ||| (addX (e1 >>> 28) (j2 >>> 28) <<< 28))
    (c' ||| (((j2 >>> 7) &&& 3) <<< L) ||| (e2 &&& msk), e2 >>> 28)
  else (c' ||| (h1 <<< L) ||| (e1 &&& msk), e1 >>> 28)

/-- Read a word and check that none of its suffixes has positive cost. -/
def seed (T J : ByteArray) (L : UInt64) : List Bool → UInt64 → UInt64 → Bool
  | [], _, w => w == 0
  | b :: l, S, w =>
    let e := nxt T J L S b
    if e.2 == top then false
    else seed T J L l e.1 (if w + e.2 ≤ bias then 0 else w + e.2 - bias)

/-- From the state 0 read `skip`, then check the suffixes of `u`. -/
def seedRun (L A : Nat) (neg : Bool) (skip u : List Bool) : Bool :=
  let c1 := if neg then up A else dn A
  let c2 := if neg then dn A else up A
  let T := tableX c1 c2 L
  let J := fill (feedE c1 c2) 8 0 (ByteArray.emptyWithCapacity 64)
  seed T J (UInt64.ofNat L) u (skip.foldl (fun S b => (nxt T J (UInt64.ofNat L) S b).1) 0) 0

/-- One part of the run: `n` threads, `per` start states each, from `lo`. It prints the number of
live words (`dbgTrace` has no effect on the value). -/
def part (neg : Bool) (lo n per : Nat) : Bool :=
  let r := search 26 25000 neg 4096 lo n per
  dbgTrace ("live " ++ toString (r - 1).toNat) fun _ => r != 0

theorem of_part {neg : Bool} {lo n per : Nat} (h : part neg lo n per = true) :
    search 26 25000 neg 4096 lo n per ≠ 0 := by
  have h' : (search 26 25000 neg 4096 lo n per != 0) = true := h
  intro h0
  rw [h0] at h'
  exact absurd h' (by decide)

end Kol.Ppm
