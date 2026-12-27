/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.PisotBandEnergy
import KolakoskiCore.PisotBandCheck

/-!
# From a Pisot number to an admissible integer sequence

Let `x > 1` be an algebraic integer all of whose other conjugates lie in the open unit disc, `P`
its minimal polynomial over `ℤ` and `Q` the reverse of `P`. The power series `F = P/Q` has
integer coefficients `uₙ`, and `F·(1 − xX) = (X − x)·h` where `h` is the finite Blaschke product
over the other roots. Its coefficients satisfy `∑ |hₙ|² ≤ 1` (`Kol.HM.blaschke_energy`), and
`hₙ = −accₙ/x` for the recursion of `Kol.HM.rOf`. So `u` (normalized to `u₀ = 1`) is admissible
(`Kol.HM.Good`) at `θ = x`.

When `x ∈ [1.499, 1.501]` the sequence is moreover not `1, 0, 0, …` (that would force `P = ±Q`,
hence degree at most 2, and no such quadratic or linear polynomial has a root in the band).
-/

namespace Kol.HM

open Polynomial Complex

/-! ### Reverse polynomials -/

lemma reverse_X_sub_C' {R : Type*} [CommRing R] [Nontrivial R] (a : R) :
    reverse (X - C a) = 1 - C a * X := by
  rw [sub_eq_add_neg, ← C_neg, reverse_add_C]
  have : reverse (X : R[X]) = 1 := by
    have := reverse_X_mul (1 : R[X])
    rw [mul_one] at this
    rw [this, ← C_1, reverse_C]
  simp [this, sub_eq_add_neg]

lemma reverse_multiset_prod {R : Type*} [CommRing R] [IsDomain R] (s : Multiset R[X]) :
    reverse s.prod = (s.map reverse).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using reverse_C (1 : R)
  | cons a s ih => simp [reverse_mul_of_domain, ih]

lemma reverse_map_of_monic {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] {p : R[X]}
    (hp : p.Monic) (f : R →+* S) : reverse (p.map f) = (reverse p).map f := by
  rw [reverse, reverse, hp.natDegree_map, reflect_map]

/-! ### The setting -/

section

variable {x : ℝ}

/-- The minimal polynomial of `x` over `ℤ`, in `ℂ[X]`. -/
noncomputable abbrev Pc (x : ℝ) : ℂ[X] := (minpoly ℤ x).map (algebraMap ℤ ℂ)

/-- The roots of `Pc x` other than `x`. -/
noncomputable abbrev Mx (x : ℝ) : Multiset ℂ := (Pc x).roots.erase (x : ℂ)

lemma Pc_monic (hint : IsIntegral ℤ x) : (Pc x).Monic := (minpoly.monic hint).map _

lemma Pc_ne (hint : IsIntegral ℤ x) : Pc x ≠ 0 := (Pc_monic hint).ne_zero

lemma Pc_prod (hint : IsIntegral ℤ x) : ((Pc x).roots.map fun a => X - C a).prod = Pc x :=
  prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Pc_monic hint)
    IsAlgClosed.card_roots_eq_natDegree

lemma Pc_eq_Q (hint : IsIntegral ℤ x) :
    Pc x = (minpoly ℚ x).map (algebraMap ℚ ℂ) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, map_map]
  congr 1

lemma roots_nodup (hint : IsIntegral ℤ x) : (Pc x).roots.Nodup := by
  rw [Pc_eq_Q hint]
  have hq : IsIntegral ℚ x := hint.tower_top
  exact nodup_roots ((minpoly.irreducible hq).separable.map)

lemma isRoot_iff (θ : ℂ) : (Pc x).IsRoot θ ↔ aeval θ (minpoly ℤ x) = 0 := by
  rw [IsRoot, eval_map_algebraMap]

lemma x_mem (hint : IsIntegral ℤ x) : (x : ℂ) ∈ (Pc x).roots := by
  rw [mem_roots (Pc_ne hint), isRoot_iff]
  have : aeval (algebraMap ℝ ℂ x) (minpoly ℤ x) = 0 := by
    rw [aeval_algebraMap_apply, minpoly.aeval, map_zero]
  simpa using this

lemma Mx_norm (hint : IsIntegral ℤ x)
    (hconj : ∀ θ : ℂ, aeval θ (minpoly ℤ x) = 0 → θ ≠ x → ‖θ‖ < 1) :
    ∀ α ∈ Mx x, ‖α‖ < 1 := by
  intro α hα
  rw [(roots_nodup hint).mem_erase_iff] at hα
  exact hconj α ((isRoot_iff α).1 (isRoot_of_mem_roots hα.2)) hα.1

lemma Mx_conj : (Mx x).map (starRingEnd ℂ) = Mx x := by
  have hP : (Pc x).map (starRingEnd ℂ) = Pc x := by
    rw [map_map]; congr 1
  have hR : (Pc x).roots.map (starRingEnd ℂ) = (Pc x).roots := by
    rw [roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective
      IsAlgClosed.card_roots_eq_natDegree, hP]
  rw [Mx, Multiset.map_erase _ (starRingEnd ℂ).injective, hR, conj_ofReal]

lemma Pc_split (hint : IsIntegral ℤ x) :
    Pc x = (X - C (x : ℂ)) * ((Mx x).map fun a => X - C a).prod := by
  conv_lhs => rw [← Pc_prod hint, ← Multiset.cons_erase (x_mem hint)]
  rw [Multiset.map_cons, Multiset.prod_cons]

lemma Qc_split (hint : IsIntegral ℤ x) :
    (reverse (minpoly ℤ x)).map (algebraMap ℤ ℂ) =
      (1 - C (x : ℂ) * X) * ((Mx x).map fun a => 1 - C a * X).prod := by
  rw [← reverse_map_of_monic (minpoly.monic hint), ← Pc, Pc_split hint, reverse_mul_of_domain,
    reverse_multiset_prod, reverse_X_sub_C', Multiset.map_map]
  congr 3
  funext a
  exact reverse_X_sub_C' a

end

/-! ### The power series identity -/

section

variable {x : ℝ}

local notation "PX" => (PowerSeries.X : PowerSeries ℂ)
local notation "PC" => (PowerSeries.C : ℂ →+* PowerSeries ℂ)

/-- `F = P/Q` with integer coefficients. -/
noncomputable def Fz (x : ℝ) : PowerSeries ℤ :=
  (minpoly ℤ x : PowerSeries ℤ) * PowerSeries.invOfUnit (reverse (minpoly ℤ x) : PowerSeries ℤ) 1

lemma Fz_mul (hint : IsIntegral ℤ x) :
    Fz x * (reverse (minpoly ℤ x) : PowerSeries ℤ) = (minpoly ℤ x : PowerSeries ℤ) := by
  rw [Fz, mul_assoc, mul_comm (PowerSeries.invOfUnit _ _), PowerSeries.mul_invOfUnit, mul_one]
  rw [Polynomial.constantCoeff_coe, coeff_zero_reverse, (minpoly.monic hint).leadingCoeff,
    Units.val_one]

lemma coe_map_alg (p : ℤ[X]) :
    ((p.map (algebraMap ℤ ℂ) : ℂ[X]) : PowerSeries ℂ) =
      PowerSeries.map (algebraMap ℤ ℂ) (p : PowerSeries ℤ) := by
  ext n
  simp [Polynomial.coeff_coe, PowerSeries.coeff_map]

lemma coe_prod_map (s : Multiset ℂ) (f : ℂ → ℂ[X]) :
    (((s.map f).prod : ℂ[X]) : PowerSeries ℂ) = (s.map fun a => (f a : PowerSeries ℂ)).prod := by
  rw [← coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
  rfl

/-- **The key identity** `F·(1 − xX) = (X − x)·h`, with `h` the Blaschke product. -/
theorem key_identity (hint : IsIntegral ℤ x) :
    PowerSeries.map (algebraMap ℤ ℂ) (Fz x) * (1 - PC (x : ℂ) * PX) =
      (PX - PC (x : ℂ)) * bp (Mx x) := by
  set B : PowerSeries ℂ := ((Mx x).map fun a => (1 - PC a * PX)).prod with hBdef
  have hB : B ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    rw [hBdef, map_multiset_prod, Multiset.map_map] at this
    simp at this
  have hBc : ((Mx x).map fun α => (1 - PC ((starRingEnd ℂ) α) * PX)).prod = B := by
    conv_rhs => rw [hBdef, ← Mx_conj]
    rw [Multiset.map_map]
    rfl
  have h1 := congrArg (PowerSeries.map (algebraMap ℤ ℂ)) (Fz_mul hint)
  rw [map_mul, ← coe_map_alg, ← coe_map_alg, Qc_split hint, ← Pc, Pc_split hint, coe_mul,
    coe_mul, coe_prod_map, coe_prod_map] at h1
  simp only [coe_sub, coe_one, coe_mul, coe_C, coe_X] at h1
  have h2 := bp_mul (Mx x)
  rw [hBc] at h2
  apply mul_right_cancel₀ hB
  calc PowerSeries.map (algebraMap ℤ ℂ) (Fz x) * (1 - PC (x : ℂ) * PX) * B
      = PowerSeries.map (algebraMap ℤ ℂ) (Fz x) * ((1 - PC (x : ℂ) * PX) * B) := by ring
    _ = (PX - PC (x : ℂ)) * ((Mx x).map fun α => (PX - PC α)).prod := h1
    _ = _ := by rw [← h2]; ring

/-- The integer sequence `uₙ`. -/
noncomputable def uz (x : ℝ) (n : ℕ) : ℤ := PowerSeries.coeff n (Fz x)

/-- The Blaschke coefficients `hₙ`. -/
noncomputable def hc (x : ℝ) (n : ℕ) : ℂ := PowerSeries.coeff n (bp (Mx x))

lemma rec0 (hint : IsIntegral ℤ x) : (uz x 0 : ℂ) = -x * hc x 0 := by
  have := congrArg (PowerSeries.coeff 0) (key_identity hint)
  simp only [mul_sub, mul_one, sub_mul, map_sub, PowerSeries.coeff_zero_mul_X, ← mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_map] at this
  simp only [uz, hc, eq_intCast] at this ⊢
  linear_combination this

lemma rec_succ (hint : IsIntegral ℤ x) (n : ℕ) :
    (uz x (n + 1) : ℂ) - x * uz x n = hc x n - x * hc x (n + 1) := by
  have := congrArg (PowerSeries.coeff (n + 1)) (key_identity hint)
  simp only [mul_sub, mul_one, sub_mul, map_sub, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map] at this
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_map] at this
  simp only [uz, hc, eq_intCast] at this ⊢
  linear_combination this

end

/-! ### The admissible sequence -/

section

variable {x : ℝ}

/-- The sequence normalized to start with `1`. -/
noncomputable def us (x : ℝ) (n : ℕ) : ℤ := uz x 0 * uz x n

lemma hc_energy (hint : IsIntegral ℤ x)
    (hconj : ∀ θ : ℂ, aeval θ (minpoly ℤ x) = 0 → θ ≠ x → ‖θ‖ < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, normSq (hc x n) ≤ 1 :=
  blaschke_energy _ (fun α hα => by
    have := Mx_norm hint hconj α hα
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg α]) N

lemma uz_zero : uz x 0 = (minpoly ℤ x).coeff 0 := by
  rw [uz, Fz, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    PowerSeries.constantCoeff_invOfUnit, Polynomial.constantCoeff_coe, inv_one, Units.val_one,
    mul_one]

lemma uz_zero_ne (hint : IsIntegral ℤ x) (hx : x ≠ 0) : uz x 0 ≠ 0 := by
  rw [uz_zero]
  intro h
  have := minpoly.coeff_zero_ne_zero (hint.tower_top (A := ℚ)) hx
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, coeff_map, h, map_zero] at this
  exact this rfl

lemma normSq_of_mul {s : ℤ} (hs : s ^ 2 = 1) {z : ℂ} {r : ℝ} (h : (s : ℂ) * z = r) :
    normSq z = r ^ 2 := by
  have h1 : normSq ((s : ℂ) * z) = normSq z := by
    rw [normSq_mul, normSq_intCast]
    have : ((s : ℝ)) * s = 1 := by exact_mod_cast (by nlinarith : s * s = 1)
    rw [this, one_mul]
  rw [← h1, h, normSq_ofReal, sq]

lemma rOf_us (hint : IsIntegral ℤ x) (hx : 0 < x) (hs : uz x 0 ^ 2 = 1) (n : ℕ) :
    (rOf x (pfx (us x) (n + 1))).1 = us x n ∧
      (uz x 0 : ℂ) * hc x n = ((-(rOf x (pfx (us x) (n + 1))).2.1 / x : ℝ) : ℂ) ∧
      (rOf x (pfx (us x) (n + 1))).2.2 = ∑ k ∈ Finset.range (n + 1), normSq (hc x k) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  induction n with
  | zero =>
    have e := rec0 hint
    have h2 : (uz x 0 : ℂ) * hc x 0 = ((-(us x 0 : ℝ) / x : ℝ) : ℂ) := by
      simp only [us]
      push_cast
      field_simp
      linear_combination (uz x 0 : ℂ) * e
    rw [show pfx (us x) 1 = [us x 0] from rfl]
    simp only [rOf, List.foldl_nil]
    refine ⟨trivial, h2, ?_⟩
    rw [Finset.sum_range_one, normSq_of_mul hs h2]
    ring
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e := rec_succ hint n
    rw [pfx_succ, rOf_append x (by simp [pfx])]
    set r := rOf x (pfx (us x) (n + 1))
    have h2 : (uz x 0 : ℂ) * hc x (n + 1) =
        ((-(r.2.1 / x + (us x (n + 1) : ℝ) - x * (r.1 : ℝ)) / x : ℝ) : ℂ) := by
      rw [i1]
      simp only [us] at i2 ⊢
      push_cast at i2 ⊢
      field_simp at i2 ⊢
      linear_combination ((uz x 0 : ℂ) * x) * e + i2
    refine ⟨rfl, h2, ?_⟩
    simp only [stepR]
    rw [Finset.sum_range_succ, ← i3, normSq_of_mul hs h2]
    ring

end

section

variable {x : ℝ}

lemma uz0_sq (hint : IsIntegral ℤ x)
    (hconj : ∀ θ : ℂ, aeval θ (minpoly ℤ x) = 0 → θ ≠ x → ‖θ‖ < 1) (h1 : 1 < x) (h2 : x < 2) :
    uz x 0 ^ 2 = 1 := by
  have hx : 0 < x := by linarith
  have hE := hc_energy hint hconj 1
  rw [Finset.sum_range_one] at hE
  have e : hc x 0 = ((-(uz x 0 : ℝ) / x : ℝ) : ℂ) := by
    have := rec0 hint
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    push_cast
    field_simp
    linear_combination this
  rw [e, normSq_ofReal, div_mul_div_comm, div_le_one (by positivity)] at hE
  have hne := uz_zero_ne hint hx.ne'
  have hlt : ((uz x 0 : ℝ)) ^ 2 < 4 := by nlinarith
  have : uz x 0 ^ 2 < 4 := by exact_mod_cast hlt
  have hpos : 0 < uz x 0 ^ 2 := by positivity
  nlinarith [sq_nonneg (uz x 0), Int.emod_two_eq_zero_or_one (uz x 0),
    show uz x 0 ≤ 1 by nlinarith, show -1 ≤ uz x 0 by nlinarith]

/-- The normalized sequence is admissible. -/
theorem us_good (hint : IsIntegral ℤ x)
    (hconj : ∀ θ : ℂ, aeval θ (minpoly ℤ x) = 0 → θ ≠ x → ‖θ‖ < 1) (h1 : 1 < x) (h2 : x < 2) :
    us x 0 = 1 ∧ Good (us x) x := by
  have hs := uz0_sq hint hconj h1 h2
  refine ⟨by rw [us, ← sq, hs], fun N => ?_⟩
  rw [(rOf_us hint (by linarith) hs N).2.2]
  exact hc_energy hint hconj (N + 1)

lemma coeff_Pc (n : ℕ) : (Pc x).coeff n = ((minpoly ℤ x).coeff n : ℂ) := by
  rw [coeff_map, eq_intCast]

/-- **The degenerate case.** In the band, `u` is not `1, 0, 0, …`. -/
theorem us_nonzero (hint : IsIntegral ℤ x)
    (hconj : ∀ θ : ℂ, aeval θ (minpoly ℤ x) = 0 → θ ≠ x → ‖θ‖ < 1) (h1 : 1.499 ≤ x)
    (h2 : x ≤ 1.501) : ∃ n ≥ 1, us x n ≠ 0 := by
  classical
  have hx : 0 < x := by linarith
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hu0 := uz_zero_ne hint hx.ne'
  by_contra hcon
  push Not at hcon
  have hz : ∀ n ≥ 1, uz x n = 0 := fun n hn => by
    have := hcon n hn
    rw [us, mul_eq_zero] at this
    exact this.resolve_left hu0
  -- `F` is the constant `u₀`, so `P = u₀ Q`
  have hF : Fz x = PowerSeries.C (uz x 0) := by
    ext n
    rcases n with _ | n
    · simp [uz]
    · rw [PowerSeries.coeff_C, ite_eq_right_iff.2 (by omega)]
      exact hz (n + 1) (by omega)
  have hPQ : C (uz x 0) * reverse (minpoly ℤ x) = minpoly ℤ x := by
    have := Fz_mul hint
    rw [hF, ← coe_C, ← coe_mul, coe_inj] at this
    exact this
  have hPQc : C (uz x 0 : ℂ) * (reverse (minpoly ℤ x)).map (algebraMap ℤ ℂ) = Pc x := by
    have := congrArg (map (algebraMap ℤ ℂ)) hPQ
    rwa [Polynomial.map_mul, map_C, eq_intCast] at this
  rw [Qc_split hint] at hPQc
  -- every other root is `1/x`
  have hM : ∀ α ∈ Mx x, α = (x : ℂ)⁻¹ := by
    intro α hα
    have hroot : (Pc x).eval α = 0 :=
      (mem_roots (Pc_ne hint)).1 (Multiset.mem_of_mem_erase hα)
    rw [← hPQc, eval_mul, eval_C, eval_mul, eval_multiset_prod, Multiset.map_map] at hroot
    have hαn := Mx_norm hint hconj α hα
    have hprod : ((Mx x).map ((fun p => eval α p) ∘ fun a => 1 - C a * X)).prod ≠ 0 := by
      rw [Ne, Multiset.prod_eq_zero_iff]
      intro h0
      obtain ⟨β, hβ, hβ0⟩ := Multiset.mem_map.1 h0
      simp only [Function.comp, eval_sub, eval_one, eval_mul, eval_C, eval_X] at hβ0
      have hβn := Mx_norm hint hconj β hβ
      have hba : β * α = 1 := by linear_combination -hβ0
      have : ‖β * α‖ = 1 := by rw [hba, norm_one]
      rw [norm_mul] at this
      nlinarith [norm_nonneg α, norm_nonneg β]
    have hu0c : (uz x 0 : ℂ) ≠ 0 := by exact_mod_cast hu0
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_eq_zero, hu0c, hprod,
      false_or, or_false] at hroot
    field_simp
    linear_combination -hroot
  have hnd : (Mx x).Nodup := (roots_nodup hint).erase _
  have hrep := Multiset.eq_replicate_of_mem hM
  have hcard : Multiset.card (Mx x) ≤ 1 := by
    rw [hrep] at hnd
    rw [← Multiset.coe_replicate, Multiset.coe_nodup, List.nodup_replicate] at hnd
    exact hnd
  have hsplit := Pc_split hint
  interval_cases hc : Multiset.card (Mx x)
  · rw [Multiset.replicate_zero] at hrep
    rw [hrep, Multiset.map_zero, Multiset.prod_zero, mul_one] at hsplit
    have := congrArg (fun p => (p.coeff 0).re) hsplit
    simp only [coeff_Pc, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_re, ofReal_re,
      intCast_re] at this
    have hk1 : ((minpoly ℤ x).coeff 0 : ℝ) < -1 := by linarith
    have hk2 : -2 < ((minpoly ℤ x).coeff 0 : ℝ) := by linarith
    have : (minpoly ℤ x).coeff 0 < -1 := by exact_mod_cast hk1
    have : -2 < (minpoly ℤ x).coeff 0 := by exact_mod_cast hk2
    omega
  · rw [Multiset.replicate_one] at hrep
    rw [hrep, Multiset.map_singleton, Multiset.prod_singleton] at hsplit
    have := congrArg (fun p => (p.coeff 1).re) hsplit
    rw [coeff_mul_X_sub_C] at this
    simp only [coeff_Pc, coeff_sub, coeff_X_zero, coeff_C_zero, zero_add, coeff_X_one,
      coeff_C_succ, zero_sub, sub_zero, sub_re, neg_re, ofReal_re, intCast_re, one_mul, inv_re,
      normSq_ofReal] at this
    have hxx : x / (x * x) = 1 / x := by field_simp
    rw [hxx] at this
    have hb1 : 1 / x ≤ 0.6672 := by rw [div_le_iff₀ hx]; nlinarith
    have hb2 : 0.666 ≤ 1 / x := by rw [le_div_iff₀ hx]; nlinarith
    have hk1 : ((minpoly ℤ x).coeff 1 : ℝ) < -2 := by linarith
    have hk2 : -3 < ((minpoly ℤ x).coeff 1 : ℝ) := by linarith
    have : (minpoly ℤ x).coeff 1 < -2 := by exact_mod_cast hk1
    have : -3 < (minpoly ℤ x).coeff 1 := by exact_mod_cast hk2
    omega

end

end Kol.HM
