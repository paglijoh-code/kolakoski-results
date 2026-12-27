/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Topology.Algebra.Monoid

/-!
# Pisot numbers from integer sequences with `d (n + 1) - β d n → 0`

Let `d : ℕ → ℤ` be infinitely often nonzero and let `β` be a real algebraic integer with
`d (n + 1) - β * d n → 0`. Then every root `θ ≠ β` of the minimal polynomial of `β` satisfies
`‖θ‖ < 1`. With `β > 1` this says that `β` is a Pisot number. This is the classical
Pisot–Vijayaraghavan criterion in its sequence form.

The proof uses no Galois theory and no closed form for linear recurrences.

* Let `p` be the minimal polynomial and `S` the shift. Then `p(S) d = q(S) (S - β) d → 0`,
  and these are integers, so `p(S) d` vanishes from some index on.
* For a root `θ`, let `r = p / (X - θ)` and `L = r(S) d`. From that index on, `L (n + 1) = θ L n`.
* `L N = G(θ)` for an integer polynomial `G` of degree `< deg p` whose top coefficient is `d N`.
  So `G(θ) ≠ 0` once `d N ≠ 0`, because the minimal polynomial of `θ` over `ℚ` is `p`.
* `(S - β) L = r(S) (S - β) d → 0`, and `((S - β) L) (N + m) = (θ - β) θ ^ m L N`.

## Main results

* `Pisot.shift`, `Pisot.aeval_shift_apply`: polynomials in the shift act on sequences.
* `Pisot.norm_lt_one_of_tendsto_sub_mul`: the criterion.
-/

@[expose] public section

open Polynomial Filter Topology Finset

namespace Pisot

/-- The left shift on complex sequences. -/
noncomputable def shift : Module.End ℂ (ℕ → ℂ) := LinearMap.funLeft ℂ ℂ (· + 1)

theorem shift_pow_apply (i : ℕ) (s : ℕ → ℂ) (n : ℕ) : (shift ^ i) s n = s (n + i) := by
  induction i generalizing s n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    change (shift ^ i) (shift s) n = _
    rw [ih]
    simp [shift, add_assoc]

/-- A polynomial in the shift is a finite linear combination of shifts. -/
theorem aeval_shift_apply (P : ℂ[X]) {m : ℕ} (hm : P.natDegree < m) (s : ℕ → ℂ) (n : ℕ) :
    aeval shift P s n = ∑ i ∈ range m, P.coeff i * s (n + i) := by
  rw [aeval_eq_sum_range' hm]
  simp [LinearMap.sum_apply, Finset.sum_apply, shift_pow_apply]

theorem aeval_shift_X_sub_C (a : ℂ) (s : ℕ → ℂ) (n : ℕ) :
    aeval shift (X - C a) s n = s (n + 1) - a * s n := by
  simp [shift, Module.algebraMap_end_apply]

/-- A polynomial in the shift maps null sequences to null sequences. -/
theorem tendsto_aeval_shift (P : ℂ[X]) {s : ℕ → ℂ} (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (aeval shift P s) atTop (𝓝 0) := by
  have h : aeval shift P s = fun n => ∑ i ∈ range (P.natDegree + 1), P.coeff i * s (n + i) :=
    funext (aeval_shift_apply P (Nat.lt_succ_self _) s)
  rw [h]
  have := tendsto_finsetSum (range (P.natDegree + 1)) fun i _ =>
    (hs.comp (tendsto_add_atTop_nat i)).const_mul (P.coeff i)
  simpa using this

theorem aeval_shift_comm (P Q : ℂ[X]) (s : ℕ → ℂ) :
    aeval shift P (aeval shift Q s) = aeval shift Q (aeval shift P s) := by
  change (aeval shift P * aeval shift Q) s = (aeval shift Q * aeval shift P) s
  rw [← map_mul, mul_comm, map_mul]

/-- The integer polynomial `G` with `G(θ) = ((p /ₘ (X - θ))(S) d) N`. -/
noncomputable def projPoly (p : ℤ[X]) (d : ℕ → ℤ) (N : ℕ) : ℤ[X] :=
  ∑ j ∈ range p.natDegree,
    ∑ i ∈ Icc (j + 1) p.natDegree, C (d (N + j) * p.coeff i) * X ^ (i - (j + 1))

theorem projPoly_natDegree_le (p : ℤ[X]) (d : ℕ → ℤ) (N : ℕ) :
    (projPoly p d N).natDegree ≤ p.natDegree - 1 := by
  unfold projPoly
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have := (mem_Icc.1 hi).2
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem projPoly_coeff_top {p : ℤ[X]} (hp : p.Monic) (hk : 0 < p.natDegree) (d : ℕ → ℤ)
    (N : ℕ) : (projPoly p d N).coeff (p.natDegree - 1) = d N := by
  unfold projPoly
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single p.natDegree]
    · simp [hp.coeff_natDegree]
    · intro i hi hik
      have := mem_Icc.1 hi
      rw [ite_eq_right_iff]
      intro; omega
    · intro h; exact absurd (mem_Icc.2 ⟨by omega, le_rfl⟩) h
  · intro j _ hj
    refine Finset.sum_eq_zero fun i hi => ?_
    have := mem_Icc.1 hi
    rw [ite_eq_right_iff]
    intro; omega
  · intro h; exact absurd (mem_range.2 hk) h

theorem aeval_projPoly {p : ℤ[X]} (hp : p.Monic) (hk : 0 < p.natDegree) (d : ℕ → ℤ) (N : ℕ)
    (θ : ℂ) : aeval θ (projPoly p d N) =
      aeval shift ((p.map (algebraMap ℤ ℂ)) /ₘ (X - C θ)) (fun n => (d n : ℂ)) N := by
  have hmap : (p.map (algebraMap ℤ ℂ)).natDegree = p.natDegree := hp.natDegree_map _
  have hdeg : ((p.map (algebraMap ℤ ℂ)) /ₘ (X - C θ)).natDegree < p.natDegree := by
    rw [natDegree_divByMonic _ (monic_X_sub_C θ), natDegree_X_sub_C, hmap]
    omega
  rw [aeval_shift_apply _ hdeg]
  unfold projPoly
  simp_rw [coeff_divByMonic_X_sub_C, hmap]
  simp only [map_sum, aeval_X_pow, map_mul, algebraMap_int_eq, eq_intCast, coeff_map, sum_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp only [map_intCast]
  ring

/-- **Pisot–Vijayaraghavan criterion, sequence form.** Let `d : ℕ → ℤ` be nonzero infinitely
often and let `β` be a real algebraic integer with `d (n + 1) - β * d n → 0`. Then every root
`θ ≠ β` of the minimal polynomial of `β` lies in the open unit disc. -/
theorem norm_lt_one_of_tendsto_sub_mul {d : ℕ → ℤ} {β : ℝ} (hβ : IsIntegral ℤ β)
    (he : Tendsto (fun n => (d (n + 1) : ℝ) - β * d n) atTop (𝓝 0))
    (hd : ∀ N, ∃ n ≥ N, d n ≠ 0) {θ : ℂ} (hθ : aeval θ (minpoly ℤ β) = 0)
    (hθβ : θ ≠ (β : ℂ)) : ‖θ‖ < 1 := by
  set p := minpoly ℤ β with hpdef
  have hp : p.Monic := minpoly.monic hβ
  have hk : 0 < p.natDegree := minpoly.natDegree_pos hβ
  set pC := p.map (algebraMap ℤ ℂ) with hpC
  set dC : ℕ → ℂ := fun n => (d n : ℂ) with hdC
  have heC : Tendsto (aeval shift (X - C (β : ℂ)) dC) atTop (𝓝 0) := by
    have h1 : aeval shift (X - C (β : ℂ)) dC =
        fun n => (((d (n + 1) : ℝ) - β * d n : ℝ) : ℂ) := by
      funext n
      rw [aeval_shift_X_sub_C]
      push_cast
      rfl
    rw [h1]
    have := (Complex.continuous_ofReal.tendsto 0).comp he
    rwa [Complex.ofReal_zero] at this
  -- Step 1: `p(S) d` is an integer sequence tending to `0`, so it vanishes eventually.
  have hβroot : pC.IsRoot (β : ℂ) := by
    rw [IsRoot, hpC, eval_map_algebraMap,
      show (β : ℂ) = algebraMap ℝ ℂ β from rfl, aeval_algebraMap_apply, minpoly.aeval,
      map_zero]
  have hPd : Tendsto (aeval shift pC dC) atTop (𝓝 0) := by
    rw [← mul_divByMonic_eq_iff_isRoot.2 hβroot, map_mul]
    change Tendsto (aeval shift (X - C (β : ℂ)) (aeval shift (pC /ₘ (X - C (β : ℂ))) dC))
      atTop (𝓝 0)
    rw [aeval_shift_comm]
    exact tendsto_aeval_shift _ heC
  obtain ⟨N0, hN0⟩ : ∃ N0, ∀ n ≥ N0, aeval shift pC dC n = 0 := by
    have hint : ∀ n, aeval shift pC dC n =
        ((∑ i ∈ range (p.natDegree + 1), p.coeff i * d (n + i) : ℤ) : ℂ) := by
      intro n
      rw [aeval_shift_apply pC (m := p.natDegree + 1) (by rw [hpC, hp.natDegree_map]; omega)]
      push_cast
      simp [pC, coeff_map, dC]
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 hPd) 1 one_pos
    refine ⟨N0, fun n hn => ?_⟩
    have h := hN0 n hn
    rw [dist_zero_right, hint, Complex.norm_intCast] at h
    have h' : |∑ i ∈ range (p.natDegree + 1), p.coeff i * d (n + i)| < 1 := by exact_mod_cast h
    rw [hint, Int.abs_lt_one_iff.1 h', Int.cast_zero]
  -- Step 2: `L = (p / (X - θ))(S) d` is eventually geometric with ratio `θ`.
  have hθroot : pC.IsRoot θ := by
    rw [IsRoot, hpC, eval_map_algebraMap]
    exact hθ
  set r := pC /ₘ (X - C θ) with hr
  set L := aeval shift r dC with hLdef
  have hL : ∀ n ≥ N0, L (n + 1) = θ * L n := by
    intro n hn
    have h := hN0 n hn
    rw [← mul_divByMonic_eq_iff_isRoot.2 hθroot, map_mul] at h
    change aeval shift (X - C θ) L n = 0 at h
    rw [aeval_shift_X_sub_C] at h
    linear_combination h
  obtain ⟨N, hN, hdN⟩ := hd N0
  have hgeom : ∀ m, L (N + m) = θ ^ m * L N := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, hL _ (by omega), ih]
      ring
  -- Step 3: `L N = G(θ) ≠ 0`.
  have hLN : L N ≠ 0 := by
    rw [hLdef, hr, hpC, ← aeval_projPoly hp hk d N θ]
    intro h0
    have hβQ : IsIntegral ℚ β := hβ.tower_top
    have hpQ : minpoly ℚ β = p.map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ
    have hirr : Irreducible (p.map (algebraMap ℤ ℚ)) := hpQ ▸ minpoly.irreducible hβQ
    have hθQ : aeval θ (p.map (algebraMap ℤ ℚ)) = 0 := by
      rw [aeval_map_algebraMap]
      exact hθ
    have hmin : p.map (algebraMap ℤ ℚ) = minpoly ℚ θ :=
      minpoly.eq_of_irreducible_of_monic hirr hθQ (hp.map _)
    set G := (projPoly p d N).map (algebraMap ℤ ℚ) with hG
    have hG0 : G ≠ 0 := by
      intro hG0
      have := congrArg (fun q => q.coeff (p.natDegree - 1)) hG0
      simp only [hG, coeff_map, projPoly_coeff_top hp hk, coeff_zero, algebraMap_int_eq,
        eq_intCast, Int.cast_eq_zero] at this
      exact hdN this
    have hGθ : aeval θ G = 0 := by
      rw [hG, aeval_map_algebraMap]
      exact h0
    have hle := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ θ hG0 hGθ)
    rw [← hmin, hp.natDegree_map] at hle
    have : G.natDegree ≤ p.natDegree - 1 :=
      natDegree_map_le.trans (projPoly_natDegree_le p d N)
    omega
  -- Step 4: `((S - β) L) (N + m) = (θ - β) L N θ ^ m` tends to `0`.
  have hT : Tendsto (aeval shift (X - C (β : ℂ)) L) atTop (𝓝 0) := by
    rw [hLdef, aeval_shift_comm]
    exact tendsto_aeval_shift r heC
  have hT' : Tendsto (fun m => ((θ - β) * L N) * θ ^ m) atTop (𝓝 0) := by
    refine (hT.comp (tendsto_add_atTop_nat N)).congr fun m => ?_
    simp only [Function.comp_apply, aeval_shift_X_sub_C]
    rw [show m + N + 1 = N + (m + 1) by ring, show m + N = N + m by ring, hgeom, hgeom]
    ring
  by_contra hθ1
  push Not at hθ1
  have hc : 0 < ‖(θ - β) * L N‖ := norm_pos_iff.2 (mul_ne_zero (sub_ne_zero.2 hθβ) hLN)
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.1 hT') _ hc
  have h := hm m le_rfl
  rw [dist_zero_right, norm_mul _ (θ ^ m), norm_pow] at h
  exact absurd h (not_lt.2 (le_mul_of_one_le_right hc.le (one_le_pow₀ hθ1)))

end Pisot
