/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.TargetsCore

/-!
# Targets: the one-age walk tests for Dekking, and `Z_r`

* The ordinary unit-source signed walk `T` on the `k`-tiles of `I_{g−k}`, its
  scores `R_{g,m}` and `S_{g,m}` (with `δ = 1`, `p = r`), and the trace
  `h_{g,m} = tr(T^{2n})/N_g` with `n = m + 1`.
* `SingleAgeScore`: Theorem A (`DekkingSingle.lean`): (2) has unbounded excess.
* `RawScore`: the raw threshold (3) with the no-triples band `[4/3, 5/3]`, threshold `√5/(2+√5)`.
* `TraceTest10`, `TraceTest10'`: the trace tests (10) and (10′).
* `TraceTest16`: the trace test (16), for all `c > 1/2`.
* `ZDiverges`: `Z_r → ∞`, from `results/measures/keane-criteria`, Theorem 13.

The block partition is the genuine one (`k`-tiles of `I_{g−k}`, block bound `L = 2^k`), one of
the bounded partitions allowed in general, so each named test implies the general hypothesis.

Matrices on blocks are lists of rows over `ℚ` (exact). Block `a` is the cut `u (g−k) + a` of
`I_{g−k}`; its cuts in `I_g` are `[P^k z, P^k (z+1))`.
-/

namespace Kol.Tgt

open Kol Filter Topology List

/-! ### The walk `T` -/

/-- The next copy of the type `keyK m i` after `i` inside `I_g`. -/
def nextF (g m i : ℕ) : Option ℕ :=
  (List.range' (i + 1) (u (g + 1) - (i + 1))).find? fun j => keyK m j == keyK m i

/-- The previous copy of the type `keyK m i` before `i` inside `I_g`. -/
def prevF (g m i : ℕ) : Option ℕ :=
  ((List.range' (u g) (i - u g)).reverse).find? fun j => keyK m j == keyK m i

/-- The block (index in `I_{g−k}`) containing the cut `i` of `I_g`. -/
def blockOf (g k i : ℕ) : ℕ := parent k i - u (g - k)

/-- The cuts of `I_g` in block `a`. -/
def cutsOf (g k a : ℕ) : List ℕ :=
  let z := u (g - k) + a
  List.range' (P^[k] z) (P^[k] (z + 1) - P^[k] z)

/-- One move from cut `i`: the target block and the sign `z_m(i) z_m(j)`; a positive hold if
there is no visit in that direction. -/
def move (g m k i : ℕ) : Option ℕ → ℕ × ℚ
  | none => (blockOf g k i, 1)
  | some j => (blockOf g k j, if hb m i == hb m j then 1 else -1)

/-- Add `q` at position `b`. -/
def addAt (v : List ℚ) (b : ℕ) (q : ℚ) : List ℚ := v.set b (v.getD b 0 + q)

/-- The signed probability matrix `T` on blocks: from block `a`, a uniform cut `i` of it and a
uniform direction. -/
def Tmat (g m k : ℕ) : List (List ℚ) :=
  (List.range (N (g - k))).map fun a =>
    let cs := cutsOf g k a
    cs.foldl (fun v i =>
      [nextF g m i, prevF g m i].foldl (fun v o =>
        let e := move g m k i o
        addAt v e.1 (e.2 / (2 * cs.length))) v) (List.replicate (N (g - k)) 0)

/-- Matrix product of square list matrices. -/
def mmul (A B : List (List ℚ)) : List (List ℚ) :=
  A.map fun row => (List.range B.length).map fun j =>
    (row.zip B).foldl (fun s e => s + e.1 * e.2.getD j 0) 0

/-- The identity list matrix of size `n`. -/
def mid (n : ℕ) : List (List ℚ) :=
  (List.range n).map fun i => (List.range n).map fun j => if i = j then 1 else 0

/-- `A ^ n`. -/
def mpow (A : List (List ℚ)) (n : ℕ) : List (List ℚ) := (mmul A)^[n] (mid A.length)

/-- `r_{g,m}` on block `a`: `1 − Σ_B |(T^{n})_{a,B}|`, `n = m + 1`. -/
def rBlock (g m k : ℕ) : List ℚ :=
  (mpow (Tmat g m k) (m + 1)).map fun row => 1 - (row.map fun q => |q|).sum

/-- `R_{g,m} = E_g r_{g,m}` (uniform cut average over `I_g`). -/
def Rgm (g m k : ℕ) : ℚ :=
  ((rBlock g m k).zipIdx.map fun e => ((cutsOf g k e.2).length : ℚ) * e.1).sum / N g

/-- `S_{g,m} = ½ E_g[(1 + c_i/λ_g) r(i)]`, `λ_g = N_{g+1}/N_g` (with `δ = 1`, `p = r`). -/
def Sgm (g m k : ℕ) : ℚ :=
  ((rBlock g m k).zipIdx.map fun e => ((cutsOf g k e.2).map fun i =>
      (1 + (if Kol.k i then 2 else 1) * (N g : ℚ) / N (g + 1)) * e.1).sum).sum / (2 * N g)

/-- `h_{g,m} = tr(T^{2n})/N_g`, `n = m + 1`. -/
def hgm (g m k : ℕ) : ℚ :=
  ((mpow (Tmat g m k) (2 * (m + 1))).zipIdx.map fun e => e.1.getD e.2 0).sum / N g

/-- `K_{g,m}`: the number of distinct occupied types `(c_i, X_m(i))` on `I_g`. -/
def Kgm (g m : ℕ) : ℕ := ((List.range' (u g) (N g)).map (keyK m)).dedup.length

/-! ### The named tests -/

/-- **Theorem A.** If an anchor is absent, then
`Σ_{m≥1} [liminf_g S_{g,m} − 1/2]_+/(m+1) < ∞` (2). The test: for some block depth `k` the sum
is infinite (index `m + 1 ≥ 1`), which proves Dekking. -/
def SingleAgeScore : Prop :=
  ∃ k, ¬ Summable fun m : ℕ =>
    max 0 (liminf (fun g => (Sgm g (m + 1) k : ℝ)) atTop - 1 / 2) / (m + 2)

/-- **The raw threshold (3)** with the no-triples band `[a, b] = [4/3, 5/3]`, whose threshold is
`√b/(√a+√b) = √5/(2+√5)`. Omission gives a finite sum for every `ε > 0`; the test: some
`ε > 0` gives an infinite sum. -/
def RawScore : Prop :=
  ∃ k, ∃ ε > (0 : ℝ), ¬ Summable fun m : ℕ =>
    max 0 (liminf (fun g => (Rgm g (m + 1) k : ℝ)) atTop - √5 / (2 + √5) - ε) / (m + 2)

/-- A set of ages of divergent harmonic mass. -/
def HarmDiv (E : Set ℕ) : Prop := ¬ Summable (E.indicator fun m : ℕ => (1 : ℝ) / (m + 1))

/-- **The trace test (10)**: on a set `E` of ages of divergent
harmonic mass, `limsup_{m∈E} (limsup_g h_{g,m})^{1/m} ≤ 1/2`. Spelled with `ε, δ`. -/
def TraceTest10 : Prop :=
  ∃ k, ∃ E, HarmDiv E ∧ ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, m ∈ E → ∀ δ > (0 : ℝ),
    ∀ᶠ g in atTop, (hgm g m k : ℝ) ≤ (1 / 2 + ε) ^ m + δ

/-- **The trace test (10′)**: `limsup_g n(K_{g,m} + L) h_{g,m} ≤ 0.004` for `m` in a
set of divergent harmonic mass, `n = m + 1`, `L = 2^k`. -/
def TraceTest10' : Prop :=
  ∃ k, ∃ E, HarmDiv E ∧ ∀ m ∈ E, 1 ≤ m ∧ ∀ ε > (0 : ℝ),
    ∀ᶠ g in atTop, (((m + 1) * (Kgm g m + 2 ^ k) * hgm g m k : ℚ) : ℝ) ≤ 0.004 + ε

/-- **The trace test (16)**: `liminf_m (limsup_g h_{g,m})^{1/m} ≤ 1/2`,
spelled: for every `ε > 0` there are arbitrarily large `m` with `h_{g,m} ≤ (1/2+ε)^m` for all
large `g`. -/
def TraceTest16 : Prop :=
  ∃ k, ∀ ε > (0 : ℝ), ∀ M, ∃ m ≥ M, ∀ᶠ g in atTop, (hgm g m k : ℝ) ≤ (1 / 2 + ε) ^ m

/-! ### keane-criteria, Theorem 13: `Z_r` -/

/-- The bucket `s = ⌊log₂ min⌋` and spread `u = ⌊log₂ max⌋ − s` of two terminal lengths. -/
def bucket (a b : ℕ) : ℕ × ℕ := (Nat.log 2 (min a b), Nat.log 2 (max a b) - Nat.log 2 (min a b))

/-- The adjacent parents `(z, z+1)` at age `d + k` (both in `I_{r−d−k}`). -/
def adj (r d k : ℕ) : List ℕ := List.range' (u (r - d - k)) (N (r - d - k) - 1)

/-- The terminal boundary of the pair `(z, z+1)` at age `d + k` and its bucket. -/
def bdryOf (d k z : ℕ) : ℕ × ℕ :=
  (P^[d + k] (z + 1), (bucket (TL (d + k) z) (TL (d + k) (z + 1))).1)

/-- `h`: the number of tested ages `d' ≤ d` at which the boundary `b` appears in bucket `s`. -/
def appear (r k d : ℕ) (bs : ℕ × ℕ) : ℕ :=
  ((List.range' 1 d).filter fun d' => (adj r d' k).any fun z => bdryOf d' k z == bs).length

/-- `ρ = 2^{−2u}/[h(h+1)]`. -/
def rho (r d k z : ℕ) : ℚ :=
  let h := appear r k d (bdryOf d k z)
  1 / (4 ^ (bucket (TL (d + k) z) (TL (d + k) (z + 1))).2 * (h * (h + 1)))

/-- The spin `s_A = z_A p_{j,t(A)}` of a copy (cut `x` of `I_{r−j}`) at age `j`; `true` = `−1`. -/
def spin (p : ℕ → List Bool → Bool) (j x : ℕ) : Bool := hb (j - 1) x ^^ p j (keyK (j - 1) x)

/-- `M_A`: the `d`-children weight of the parent `z`. -/
def Mpar (r d k z : ℕ) : ℚ := ((row (r - d)).filter fun x => parent k x = z).sum (tQ d)

/-- The depth-`d` cost: vertical `Σ_i w_i 1{s_i ≠ s_A}` plus the boundary costs (F), over
`W = N_r V_d`. -/
def Zterm (r k : ℕ) (p : ℕ → List Bool → Bool) (d : ℕ) : ℚ :=
  (((row (r - d)).filter fun x => spin p d x ≠ spin p (d + k) (parent k x)).sum (tQ d) +
    ((adj r d k).filter fun z => spin p (d + k) z ≠ spin p (d + k) (z + 1)).foldl
      (fun s z => s + rho r d k z * min (Mpar r d k z) (Mpar r d k (z + 1))) 0) / NV r d

/-- The coupled cost of one spin family `p`: `Σ_{1≤d≤H−k}`, `H = ⌊r/4⌋`. -/
def Zcost (r k : ℕ) (p : ℕ → List Bool → Bool) : ℚ :=
  ∑ d ∈ Finset.Icc 1 (r / 4 - k), Zterm r k p d

/-- `Z_r`: the minimum over spin families (one spin per age and masked type, shared levels). -/
noncomputable def Zr (r k : ℕ) : ℝ := ⨅ p : ℕ → List Bool → Bool, (Zcost r k p : ℝ)

/-- **The hypothesis of keane-criteria, Theorem 13**: for some fixed `k ≥ 1`, `Z_r → ∞`. Then
`[D_r − 2^H/N_r]_+² Z_r ≤ 3k + 500` gives `D_r → 0`, hence Keane. -/
def ZDiverges : Prop := ∃ k ≥ 1, Tendsto (fun r => Zr r k) atTop atTop

/-! ### Executable checks -/

/-- The competitor of (G): `p_{j,t} = sign(x_{j,t})`, `sign 0 = 1`. -/
def pComp : ℕ → List Bool → Bool := fun _ t => decide (xt t < 0)

-- `T` is substochastic in absolute value, so `0 ≤ r ≤ 1`, `0 ≤ S ≤ 1`; `h ≥ 0`.
#guard (List.range' 2 6).all fun g => (List.range' 1 3).all fun m => (List.range 3).all fun k =>
  (rBlock g m k).all (fun q => 0 ≤ q && q ≤ 1) && 0 ≤ Sgm g m k && Sgm g m k ≤ 1 && 0 ≤ hgm g m k
-- The first inequality of (G), `½ Σ_d F ≤ Zcost p`, for the competitor and the constant spins.
#guard [8, 9].all fun r => [pComp, fun _ _ => false].all fun p =>
  (∑ d ∈ Finset.Icc 1 (r / 4 - 1), Frdk r d 1) / 2 ≤ Zcost r 1 p

/-! ### Averaged variants and the second inequality of (G) -/

/-- The average of `f g` over the rows `g ∈ [a, a + len)`. -/
def avgRows (f : ℕ → ℚ) (a len : ℕ) : ℚ := ((List.range' a len).map f).sum / len

/-- **Theorem A, averaged form**: the liminf in (2) replaced by the liminf of
averages over one common sequence of row intervals `[a j, a j + len j)` with `len j → ∞`. -/
def SingleAgeScoreAvg : Prop :=
  ∃ k, ∃ a len : ℕ → ℕ, Tendsto len atTop atTop ∧ ¬ Summable fun m : ℕ =>
    max 0 (liminf (fun j => (avgRows (fun g => Sgm g (m + 1) k) (a j) (len j) : ℝ)) atTop
      - 1 / 2) / (m + 2)

/-- **The trace test (16), averaged form**: `h_{g,m}` replaced by its averages over one common
sequence of row intervals whose lengths tend to infinity. -/
def TraceTest16Avg : Prop :=
  ∃ k, ∃ a len : ℕ → ℕ, Tendsto len atTop atTop ∧ ∀ ε > (0 : ℝ), ∀ M, ∃ m ≥ M,
    ∀ᶠ j in atTop, (avgRows (fun g => hgm g m k) (a j) (len j) : ℝ) ≤ (1 / 2 + ε) ^ m

/-- `D_r`: the largest absolute signed initial discrepancy of `I_r`, divided by `N_r`
(letters of the terminal row, `d = #2 − #1`). -/
def Dr (r : ℕ) : ℚ :=
  ((List.range (N r + 1)).map fun j => (|d (seg (u r) (u r + j))| : ℚ)).foldl max 0 / N r

/-- **keane-criteria (3.6), second inequality** (called (G)), proved in `KeaneG.lean` and `KeaneGram.lean`:
`[D_r − 2^H/N_r]_+² Z_r ≤ 3k + 500`, `H = ⌊r/4⌋`. -/
def GSecond (k : ℕ) : Prop :=
  ∀ r, ((max 0 (Dr r - 2 ^ (r / 4) / N r) : ℚ) : ℝ) ^ 2 * Zr r k ≤ 3 * k + 500

-- `D_r ∈ [0, 1]`.
#guard (List.range 12).all fun r => 0 ≤ Dr r && Dr r ≤ 1

end Kol.Tgt
