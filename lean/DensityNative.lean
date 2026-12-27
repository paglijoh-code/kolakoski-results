/-!
# The verified density search: the program

This file imports nothing beyond the Lean prelude, so it can be compiled to native code on its own.
Correctness is proved in `DensitySearch.lean`; the runs are in the separate library `DensityRun`.

Costs are in units of 50 ppm·letters: an emitted letter in a counted row costs `σ·A·(±1) − 1`
with `A = 20000` (so the unit is `50` in the note's `10⁶·σ·D − 50·L`).

A table entry is a `UInt64`: bits 0–27 the target state, bits 28–63 the biased cost field
`f` (cost ≤ `f − bias`), where the field value `top` means "overflow: no information".
-/

namespace Kol.DS

/-- Bias of the cost field, `2^35`. -/
@[inline] def bias : UInt64 := 0x800000000
/-- Overflow marker of the cost field, `2^36 − 1`. -/
@[inline] def top : UInt64 := 0xFFFFFFFFF
/-- Mask of the target state, `2^28 − 1`. -/
@[inline] def msk : UInt64 := 0xFFFFFFF

theorem toNat_off {i : UInt64} (h : i < 0x20000000) : (i <<< 3).toUSize.toNat = i.toNat * 8 := by
  have h1 : i.toNat < 536870912 := h
  have h2 : (i <<< 3).toNat = i.toNat * 8 := by
    rw [UInt64.toNat_shiftLeft]
    show i.toNat <<< 3 % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl]; omega
  rw [UInt64.toNat_toUSize, h2]
  rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega

/-- Little-endian read of the `i`-th 64-bit word (`2^64 − 1`, i.e. overflow, out of range). -/
@[inline] def get64 (T : ByteArray) (i : UInt64) : UInt64 :=
  let o := (i <<< 3).toUSize
  if h : i < 0x20000000 ∧ o.toNat + 7 < T.size then
    have q (k : Nat) (hk : k < 8) : (o + USize.ofNat k).toNat < T.size := by
      have h2 : o.toNat + 7 < 2 ^ System.Platform.numBits := by
        have e : o.toNat = i.toNat * 8 := toNat_off h.1
        have h1 : i.toNat < 536870912 := h.1
        rcases System.Platform.numBits_eq with e' | e' <;> rw [e'] <;> omega
      have h3 : (USize.ofNat k).toNat = k := by
        apply USize.toNat_ofNat_of_lt'
        show k < 2 ^ System.Platform.numBits
        omega
      rw [USize.toNat_add, h3, Nat.mod_eq_of_lt (by omega)]; omega
    (T.uget o (by have := q 0 (by decide); omega)).toUInt64
    ||| ((T.uget (o + 1) (q 1 (by decide))).toUInt64 <<< 8)
    ||| ((T.uget (o + 2) (q 2 (by decide))).toUInt64 <<< 16)
    ||| ((T.uget (o + 3) (q 3 (by decide))).toUInt64 <<< 24)
    ||| ((T.uget (o + 4) (q 4 (by decide))).toUInt64 <<< 32)
    ||| ((T.uget (o + 5) (q 5 (by decide))).toUInt64 <<< 40)
    ||| ((T.uget (o + 6) (q 6 (by decide))).toUInt64 <<< 48)
    ||| ((T.uget (o + 7) (q 7 (by decide))).toUInt64 <<< 56)
  else 0xFFFFFFFFFFFFFFFF

/-- Append a 64-bit word, little-endian. -/
@[inline] def push64 (T : ByteArray) (e : UInt64) : ByteArray :=
  (((((((T.push e.toUInt8).push (e >>> 8).toUInt8).push (e >>> 16).toUInt8).push
    (e >>> 24).toUInt8).push (e >>> 32).toUInt8).push (e >>> 40).toUInt8).push
    (e >>> 48).toUInt8).push (e >>> 56).toUInt8

/-- Push `f i, f (i+1), …` (`n` words). -/
@[specialize] def fill (f : UInt64 → UInt64) : Nat → UInt64 → ByteArray → ByteArray
  | 0, _, T => T
  | n + 1, i, T => fill f n (i + 1) (push64 T (f i))

/-- Sum of two biased fields (truncated at 0, `top` on overflow). -/
@[inline] def addF (f g : UInt64) : UInt64 :=
  if f == top || g == top then top
  else
    let s := f + g
    if s < bias then 0
    else if s - bias < top then s - bias else top

/-- Entry `i = 2·(x·2^j + s) + a` of the `(j+1)`-level table, from the `j`-level table `T`.
`m = 2^j`; `c2`, `c1` are the biased costs of emitting one letter 2 / 1 in the new top row. -/
@[inline] def stepE (T : ByteArray) (m c1 c2 : UInt64) (i : UInt64) : UInt64 :=
  let a := i &&& 1
  let st := i >>> 1
  let x := if st < m then (0 : UInt64) else 1
  let s := if st < m then st else st - m
  let hi := if st < m then m else 0
  let c := if st < m then c1 else c2
  let u := get64 T (s <<< 1 ||| x)
  let fu := addF (u >>> 28) c
  if a == 0 then (hi + (u &&& msk)) ||| (fu <<< 28)
  else
    let v := get64 T ((u &&& msk) <<< 1 ||| x)
    (hi + (v &&& msk)) ||| (addF fu (addF (v >>> 28) c) <<< 28)

/-- The `j`-level table; the bottom `r` rows are counted, `c1`/`c2` as in `stepE`. -/
def table (r : Nat) (c1 c2 : UInt64) : Nat → ByteArray
  | 0 => fill (fun _ => bias <<< 28) 2 0 (ByteArray.emptyWithCapacity 16)
  | j + 1 =>
    let T := table r c1 c2 j
    let b1 := if j < r then c1 else bias
    let b2 := if j < r then c2 else bias
    fill (stepE T ((1 : UInt64) <<< UInt64.ofNat j) b1 b2) (2 ^ (j + 2)) 0
      (ByteArray.emptyWithCapacity (2 ^ (j + 5)))

/-- Online smoothness stack: one nibble per derivative level, lowest level in the low nibble.
Nibble bits: 1 = symbol, 2 = double, 4 = noninitial, 8 = nonempty. Returns `0` on rejection.
Only `n` levels are kept; a letter passed beyond them is accepted. -/
def push : Nat → UInt64 → UInt64 → UInt64
  | 0, _, _ => 1
  | n + 1, st, x =>
    let a := st &&& 15
    let r := st >>> 4
    if a == 0 then (r <<< 4) ||| (8 ||| x)
    else if a &&& 1 == x then
      if a &&& 2 != 0 then 0
      else
        let q := push n r 1
        if q == 0 then 0 else (q <<< 4) ||| (a ||| 2)
    else
      if a &&& 6 == 4 then
        let q := push n r 0
        if q == 0 then 0 else (q <<< 4) ||| (12 ||| x)
      else (r <<< 4) ||| (12 ||| x)

/-- Handle one child: `e` its table entry, `x` its letter, `rec` the search below it. Returns `0` on
failure, `1` if the child is dead or not smooth, else the number of live nodes in its subtree + 1. -/
@[inline] def child (rec : UInt64 → UInt64 → UInt64 → UInt64) (v st e x : UInt64) : UInt64 :=
  let f := e >>> 28
  if f == top then 0
  else if v + f ≤ bias then 1
  else
    let q := push 16 st x
    if q == 0 then 1
    else
      let k := rec (e &&& msk) (v + f - bias) q
      if k == 0 then 0 else k + 1

/-- Depth-first search. `s` state, `v` current cost (units; positive, or `0` at a root), `st`
smoothness stack. Returns `0` if the fuel runs out (or the table overflows), otherwise the number of
live nodes strictly below, plus one. -/
def go (T : ByteArray) : Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0, _, _, _ => 0
  | n + 1, s, v, st =>
    let i := s <<< 1
    let p := child (fun s v st => go T n s v st) v st (get64 T i) 0
    if p == 0 then 0
    else
      let q := child (fun s v st => go T n s v st) v st (get64 T (i ||| 1)) 1
      if q == 0 then 0 else p + q - 1

/-- Total over the roots `s, s+1, …` (`n` of them): `0` on failure, else live nodes + 1. -/
def roots (T : ByteArray) (fuel : Nat) : Nat → UInt64 → UInt64 → UInt64
  | 0, _, acc => acc
  | n + 1, s, acc =>
    let k := go T fuel s 0 0
    if k == 0 then 0 else roots T fuel n (s + 1) (acc + k - 1)

/-- Biased cost of a letter with discrepancy sign `+1` / `−1` in a counted row. -/
@[inline] def up (A : Nat) : UInt64 := bias + UInt64.ofNat A - 1
@[inline] def dn (A : Nat) : UInt64 := bias - UInt64.ofNat A - 1

/-- Combine task results: `0` on any failure, else total live nodes + 1. -/
def collect : List (Task UInt64) → UInt64 → UInt64
  | [], acc => acc
  | t :: ts, acc => let k := t.get; if k == 0 then 0 else collect ts (acc + k - 1)

/-- The search over the `n·per` roots starting at `lo`, in `n` parallel tasks, for the `d`-level
machine with `r` counted rows, letter weight `A`, sign `−1` iff `neg`. -/
def search (d r A : Nat) (neg : Bool) (fuel lo n per : Nat) : UInt64 :=
  let T := if neg then table r (up A) (dn A) d else table r (dn A) (up A) d
  collect ((List.range n).map fun k =>
    Task.spawn fun _ => roots T fuel per (UInt64.ofNat (lo + k * per)) 1) 1

/-- Chunk `k < 16` of the 50 ppm search: `2^24` of the `2^28` roots. -/
def chunk (neg : Bool) (k : Nat) : UInt64 :=
  search 28 15 20000 neg 2048 (k * 2 ^ 24) 4096 4096

end Kol.DS
