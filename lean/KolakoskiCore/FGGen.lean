/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FGNu
import Mathlib.Dynamics.Ergodic.Extreme

/-!
# Rows and prefixes (`four-guess-dichotomy`, Lemma 1.6 and Corollary 1.7)

* `prefix_bound`: a bound `≤ c N r` for the late rows gives `≤ 2 c M + C` for the prefixes;
* `Generic μ`: the empirical laws of the prefixes of `K` converge weakly to `μ`;
* `generic_of_rows`, `rows_of_generic` (**Lemma 1.6**);
* `G_of_sym` (**Corollary 1.7**): if every row limit is symmetric, then `K` is generic for `ν` and
  `ν` is ergodic.
-/

namespace Kol
namespace FG

open TT TZ Set MeasureTheory Filter Topology SymbolicDynamics
open OM (cpl)
open scoped ENNReal Classical

/-! ### From rows to prefixes -/

lemma u_two_mul (r : ℕ) : u (r + 1) ≤ 2 * u r := by
  rw [u_succ, P, ← length_pre (u r)]
  simpa [length_pre] using valsum_le (pre (u r))

lemma u_strictMono : StrictMono u := strictMono_nat_of_lt_succ u_lt_succ

lemma prefix_bound {f : ℕ → ℝ} (h0 : ∀ s, 0 ≤ f s) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ r in atTop, ∑ s ∈ row r, f s ≤ c * N r) :
    ∃ C, ∀ M : ℕ, ∑ s ∈ Finset.range M, f s ≤ 2 * c * M + C := by
  obtain ⟨r0, hr⟩ := eventually_atTop.mp h
  set C := ∑ s ∈ Finset.range (u r0), f s with hC
  have hmono : ∀ {a b : ℕ}, a ≤ b → ∑ s ∈ Finset.range a, f s ≤ ∑ s ∈ Finset.range b, f s :=
    fun hab => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ => h0 _
  have key : ∀ j, ∑ s ∈ Finset.range (u (r0 + j)), f s ≤ c * u (r0 + j) + C := fun j => by
    induction j with
    | zero => have : 0 ≤ c * u r0 := by positivity
              simpa [← hC] using this
    | succ j ih =>
      have h1 := Finset.sum_range_add_sum_Ico f (u_lt_succ (r0 + j)).le
      have h2 := hr (r0 + j) (by omega)
      have h3 : (N (r0 + j) : ℝ) = u (r0 + j + 1) - u (r0 + j) := by
        rw [N, Nat.cast_sub (u_lt_succ _).le]
      rw [← add_assoc, ← h1]
      rw [h3] at h2; unfold row at h2; linarith
  refine ⟨C, fun M => ?_⟩
  by_cases hM : M ≤ u r0
  · have : 0 ≤ 2 * c * M := by positivity
    linarith [hmono hM]
  push Not at hM
  -- the row containing `M`
  have hex : ∃ j, M ≤ u (r0 + j) := ⟨M, by have := u_strictMono.id_le (r0 + M); simp only [id] at this; omega⟩
  set j := Nat.find hex with hj
  have h1 : M ≤ u (r0 + j) := Nat.find_spec hex
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by
    have : j ≠ 0 := fun h => by rw [h] at h1; simp at h1; omega
    omega⟩
  have h2 : u (r0 + i) < M := by
    have := Nat.find_min hex (m := i) (by omega); push Not at this; exact this
  have h3 := u_two_mul (r0 + i)
  have h4 : (u (r0 + j) : ℝ) ≤ 2 * M := by
    rw [hi, ← add_assoc]; exact_mod_cast (by omega : u (r0 + i + 1) ≤ 2 * M)
  have h5 := (hmono h1).trans (key j)
  nlinarith [mul_le_mul_of_nonneg_left h4 hc]

/-! ### Genericity -/

/-- `K` is generic for `μ`: the empirical laws of its prefixes converge weakly to `μ`. -/
def Generic (μ : Measure (ℤ → Bool)) : Prop :=
  ∃ ν : ProbabilityMeasure (ℤ → Bool), (ν : Measure (ℤ → Bool)) = μ ∧ Tendsto (BD.em Kz) atTop (𝓝 ν)

/-- The row laws converge weakly to `μ`. -/
def RowsTo (μ : Measure (ℤ → Bool)) : Prop :=
  ∃ ν : ProbabilityMeasure (ℤ → Bool), (ν : Measure (ℤ → Bool)) = μ ∧ Tendsto rhoP atTop (𝓝 ν)

lemma card_ind (F : Finset ℕ) (S : Set (ℤ → Bool)) :
    ((F.filter fun s : ℕ => zsh s Kz ∈ S).card : ℝ) =
      ∑ s ∈ F, S.indicator (1 : (ℤ → Bool) → ℝ) (zsh (s : ℤ) Kz) := by
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [indicator_apply]; simp

lemma ind_nonneg (S : Set (ℤ → Bool)) (x : ℤ → Bool) :
    0 ≤ S.indicator (1 : (ℤ → Bool) → ℝ) x := indicator_nonneg (fun _ _ => zero_le_one) _

/-- **Lemma 1.6, first half.** -/
theorem generic_of_rows {μ : Measure (ℤ → Bool)} (h : RowsTo μ) (he : Ergodic (zsh 1) μ) :
    Generic μ := by
  obtain ⟨ν, rfl, hν⟩ := h
  refine ⟨ν, rfl, ?_⟩
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨l, -, hl⟩ := isCompact_univ.ultrafilter_le_nhds (U.map (BD.em Kz)) (by simp)
  have hl : Tendsto (BD.em Kz) U (𝓝 l) := hl
  have hinv := BD.V_inv (BD.V_iff.mpr ⟨U, hU, hl⟩)
  -- `l ≤ 2 ν`
  have hle : (l : Measure (ℤ → Bool)) ≤ (2 : ℝ≥0∞) • (ν : Measure (ℤ → Bool)) := by
    have : IsFiniteMeasure ((2 : ℝ≥0∞) • (ν : Measure (ℤ → Bool))) :=
      Measure.smul_finite _ (by simp)
    refine TwoSided.le_of_forall_segCylinder_le fun a n w => ?_
    have hc := TwoSided.isClopen_segCylinder a w
    have hm := TwoSided.measurableSet_segCylinder a w
    set S := TwoSided.segCylinder a w
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
    have e2 : (((2 : ℝ≥0∞) • (ν : Measure (ℤ → Bool))) S).toReal =
        2 * (ν : Measure (ℤ → Bool)).real S := by
      rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul]; rfl
    rw [e2]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := BD.tendsto_real hν hc
    set c := (ν : Measure (ℤ → Bool)).real S + ε / 2 with hcdef
    have hc0 : 0 ≤ c := add_nonneg measureReal_nonneg (by positivity)
    obtain ⟨C, hC⟩ := prefix_bound (f := fun s => S.indicator (1 : (ℤ → Bool) → ℝ) (zsh (s : ℤ) Kz))
      (fun s => ind_nonneg _ _) hc0 (by
        filter_upwards [h1.eventually_lt_const (show _ < c by linarith)] with r hr
        rw [coe_rhoP, rho_real r hm, div_lt_iff₀ (N_real_pos r), card_ind] at hr
        exact hr.le)
    have h3 := BD.tendsto_real hl hc
    have h4 : Tendsto (fun M : ℕ => 2 * c + C / ((M + 1 : ℕ) : ℝ)) atTop (𝓝 (2 * c + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have h5 := le_of_tendsto_of_tendsto' h3 (h4.mono_left hU) fun M => by
      have hM : (0 : ℝ) < (M + 1 : ℕ) := by positivity
      rw [BD.em_real Kz M hm, card_ind, div_le_iff₀ hM, add_mul, div_mul_cancel₀ _ hM.ne']
      exact hC (M + 1)
    calc (l : Measure (ℤ → Bool)).real S ≤ 2 * c + 0 := h5
      _ = _ := by rw [hcdef]; ring
  have hac : (l : Measure (ℤ → Bool)) ≪ ν :=
    (Measure.absolutelyContinuous_of_le hle).trans (Measure.smul_absolutelyContinuous)
  have e := he.eq_of_absolutelyContinuous hinv hac
  rwa [← ProbabilityMeasure.toMeasure_injective e]

/-- The ratio of consecutive row starts is bounded away from one. -/
lemma u_growth : ∀ᶠ r in atTop, (u r : ℝ) ≤ 4 * N r := by
  have key : ∀ b a : ℕ, P a + 4 * b ≤ P (a + 3 * b) := fun b => by
    induction b with
    | zero => intro a; simp
    | succ b ih =>
      intro a
      have h := ih (a + 3)
      have h3 := no_three a
      have e1 := P_succ a
      have e2 := P_succ (a + 1)
      have e3 := P_succ (a + 2)
      have : P a + 4 ≤ P (a + 3) := by
        have : val (k a) + val (k (a + 1)) + val (k (a + 2)) ≥ 4 := by
          revert h3
          cases k a <;> cases k (a + 1) <;> cases k (a + 2) <;> simp
        rw [e3, e2, e1]; omega
      rw [show a + 3 * (b + 1) = a + 3 + 3 * b by ring]; omega
  filter_upwards [eventually_ge_atTop 32] with r hr
  have hu : 32 ≤ u r := hr.trans (u_strictMono.id_le r)
  have h2 := key (u r / 3) 0
  have h4 := P_mono (show 0 + 3 * (u r / 3) ≤ u r by omega)
  rw [← u_succ] at h4
  rw [P_zero] at h2
  have : N r = u (r + 1) - u r := rfl
  exact_mod_cast (by omega : u r ≤ 4 * N r)

/-- **Lemma 1.6, second half.** -/
theorem rows_of_generic {μ : Measure (ℤ → Bool)} (h : Generic μ) : RowsTo μ := by
  obtain ⟨ν, rfl, hν⟩ := h
  refine ⟨ν, rfl, TwoSided.tendsto_iff_forall_segCylinder.mpr fun a n w => ?_⟩
  have hc := TwoSided.isClopen_segCylinder a w
  have hm := TwoSided.measurableSet_segCylinder a w
  set S := TwoSided.segCylinder a w
  refine NNReal.tendsto_coe.mp ?_
  change Tendsto (fun r => (rho r).real S) atTop (𝓝 ((ν : Measure (ℤ → Bool)).real S))
  set q := (ν : Measure (ℤ → Bool)).real S
  set f : ℕ → ℝ := fun s => S.indicator (1 : (ℤ → Bool) → ℝ) (zsh (s : ℤ) Kz)
  have h1 := BD.tendsto_real hν hc
  rw [Metric.tendsto_atTop] at h1 ⊢
  intro ε hε
  obtain ⟨M0, hM0⟩ := h1 (ε / 16) (by positivity)
  have key : ∀ M, M0 + 1 ≤ M → |∑ s ∈ Finset.range M, f s - q * M| ≤ ε / 16 * M := fun M hM => by
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    have := (hM0 m (by omega)).le
    have hp : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    rw [BD.em_real Kz m hm, card_ind, Real.dist_eq, ← mul_le_mul_iff_left₀ hp, ← abs_of_pos hp,
      ← abs_mul, sub_mul, abs_of_pos hp, div_mul_cancel₀ _ hp.ne'] at this
    exact this
  obtain ⟨r1, hr1⟩ := eventually_atTop.mp u_growth
  refine ⟨max r1 (M0 + 1), fun r hr => ?_⟩
  have hr' := max_le_iff.mp hr
  have g := hr1 r hr'.1
  have hu := u_strictMono.id_le r
  have hu' := u_lt_succ r
  simp only [id] at hu
  have k1 := key (u r) (by omega)
  have k2 := key (u (r + 1)) (by omega)
  have h3 : (N r : ℝ) = u (r + 1) - u r := by rw [N, Nat.cast_sub hu'.le]
  have hN := N_real_pos r
  have h4 := Finset.sum_range_add_sum_Ico f hu'.le
  rw [Real.dist_eq, rho_real r hm, card_ind, row]
  rw [show (∑ s ∈ Finset.Ico (u r) (u (r + 1)), S.indicator (1 : (ℤ → Bool) → ℝ) (zsh (s : ℤ) Kz)) =
    ∑ s ∈ Finset.Ico (u r) (u (r + 1)), f s from rfl]
  rw [div_sub' hN.ne', abs_div, abs_of_pos hN, div_lt_iff₀ hN]
  rw [abs_le] at k1 k2
  rw [abs_lt]
  have h5 : (u (r + 1) : ℝ) = N r + u r := by rw [h3]; ring
  have p1 := mul_le_mul_of_nonneg_left g hε.le
  have p2 := mul_pos hε hN
  rw [h5] at k2
  constructor <;> nlinarith

/-! ### Corollary 1.7 -/

lemma rowsTo_nu (h : LL = {nu}) : RowsTo nu := by
  refine ⟨⟨nu, inferInstance⟩, rfl, ?_⟩
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨l, hl⟩ := exists_lim U
  have h1 : (l : Measure (ℤ → Bool)) ∈ LL := LL_iff.mpr ⟨U, hU, hl⟩
  rw [h] at h1
  have : l = ⟨nu, inferInstance⟩ := ProbabilityMeasure.toMeasure_injective h1
  rwa [← this]

/-- Alternative **G** of the dichotomy. -/
def GG : Prop := Generic nu ∧ Ergodic (zsh 1) nu

/-- **Corollary 1.7.** -/
theorem G_of_sym (h : ∀ μ ∈ LL, Sym μ) : GG := by
  obtain ⟨h1, h2⟩ := LL_eq_of_sym h
  exact ⟨generic_of_rows (rowsTo_nu h1) h2, h2⟩

/-- **Corollary 1.7**, contrapositive: if `G` fails, some row limit is not symmetric. -/
theorem exists_not_sym (h : ¬ GG) : ∃ μ ∈ LL, ¬ Sym μ := by
  by_contra hc; push Not at hc; exact h (G_of_sym hc)

/-- Under `G` the row laws converge to `ν`, so all tables do. -/
lemma GG.tables (h : GG) {S : Set (ℤ → Bool)} (hS : IsClopen S) :
    Tendsto (fun r => (rho r).real S) atTop (𝓝 (nu.real S)) := by
  obtain ⟨ν, e, hν⟩ := rows_of_generic h.1
  rw [← e]; exact BD.tendsto_real hν hS

end FG
end Kol
