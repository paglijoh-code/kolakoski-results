/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FGHalf
import Foundations.Dynamics.Ergodic.Decomposition

/-!
# The signed letter mean of the tiles and of the ergodic components

* `eK y = (#2 - #1) / L` for the tile with key `y`;
* `cmp μ ω`: the ergodic component of `μ` at `ω` (`condExpKernel` of the invariant σ-algebra);
* `bias ξ = ξ[2] - ξ[1]`;
* `exists_bias`: an invariant function `g`, odd under the letter complement, equal to
  `ω ↦ bias (cmp μ ω)` almost surely, with `E_μ |e_h - g| → 0`;
* `VV μ h = E_μ[e_h²]`, `VV_anti`: it decreases with `h`; `tendsto_VV`: it tends to `∫ bias² dπ_μ`.
-/

namespace Kol
namespace FG

open TT TZ Set MeasureTheory Filter Topology SymbolicDynamics ProbabilityTheory
open OM (cpl cpl_cpl)
open MeasurableSpace (invariants invariants_le)

variable {μ : Measure (ℤ → Bool)}

/-- Sign of the letter at the origin: `2 ↦ 1`, `1 ↦ -1`. -/
def sl (x : ℤ → Bool) : ℝ := if x 0 then 1 else -1

lemma measurable_sl : Measurable sl :=
  (measurable_of_countable fun c : Bool => if c then (1 : ℝ) else -1).comp (measurable_pi_apply 0)

lemma abs_sl (x : ℤ → Bool) : |sl x| ≤ 1 := by unfold sl; split_ifs <;> simp

lemma sl_cpl (x : ℤ → Bool) : sl (cpl x) = - sl x := by
  have e : cpl x 0 = !x 0 := rfl
  unfold sl; rw [e]; cases x 0 <;> simp

lemma sq_sub_sq_abs_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a ^ 2 - b ^ 2| ≤ 2 * |a - b| := by
  rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)

/-- The signed mean `(#2 - #1) / L` of the tile with key `y`. -/
noncomputable def eK (y : List Bool) : ℝ := (d (Wty y) : ℝ) / Lty y

lemma d_snoc (w : List Bool) (c : Bool) : (d (w ++ [c]) : ℝ) = d w + if c then 1 else -1 := by
  cases c <;> simp [d, List.count_append] <;> ring

lemma d_wd (x : ℤ → Bool) (a : ℤ) (n : ℕ) :
    (d (wd x a n) : ℝ) = ∑ i ∈ Finset.range n, sl (zsh (a + i) x) := by
  induction n with
  | zero => simp [d, wd]
  | succ n ih =>
    rw [wd_succ, d_snoc, Finset.sum_range_succ, ← ih]
    simp [sl, zsh, add_comm]

lemma sum_Ico_int (f : ℤ → ℝ) (a b : ℤ) (h : a ≤ b) :
    ∑ z ∈ Finset.Ico a b, f z = ∑ i ∈ Finset.range (b - a).toNat, f (a + i) := by
  symm
  refine Finset.sum_bij (fun i _ => a + (i : ℤ)) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Ico]; omega
  · intro i _ j _ h; simpa using h
  · intro z hz; simp only [Finset.mem_Ico] at hz
    exact ⟨(z - a).toNat, by simp only [Finset.mem_range]; omega, by omega⟩
  · intros; rfl

lemma eK_kz (n : ℕ) {x : ℤ → Bool} (hx : x ∈ Xs) : eK (kz n x) = tileAvg n sl x := by
  have h2 := tl_nonpos_th_pos n hx
  rw [eK, tileAvg, ln_eq n hx, ← wd_tile n hx, d_wd, sum_Ico_int _ _ _ (by omega)]

lemma abs_d_le (w : List Bool) : |(d w : ℝ)| ≤ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [d]
  | append_singleton w c ih =>
    rw [d_snoc, List.length_append]; push_cast
    refine (abs_add_le _ _).trans (add_le_add ih ?_)
    cases c <;> simp

lemma abs_eK (y : List Bool) : |eK y| ≤ 1 := by
  rw [eK, abs_div, Nat.abs_cast]
  exact div_le_one_of_le₀ (abs_d_le _) (Nat.cast_nonneg _)

lemma eK_sq_le (y : List Bool) : eK y ^ 2 ≤ 1 := by
  rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_eK y)

lemma measurable_eK (n : ℕ) : Measurable fun x => eK (kz n x) := by
  have : (fun x => eK (kz n x)) = fun x => ∑ y ∈ KS n, {x | kz n x = y}.indicator (fun _ => eK y) x := by
    funext x
    rw [Finset.sum_eq_single_of_mem (kz n x) (kz_mem_KS n x)]
    · rw [indicator_of_mem]; rfl
    · intro y _ hy; exact indicator_of_notMem (fun h : kz n x = y => hy h.symm) _
  rw [this]
  exact Finset.measurable_fun_sum _ fun y _ => measurable_const.indicator (measurableSet_kz_eq n y)

/-! ### Tile averages of a function with small Birkhoff averages -/

lemma measurable_birk {a : (ℤ → Bool) → ℝ} (ha : Measurable a) (K : ℕ) :
    Measurable (birkhoffAverage ℝ (zsh 1) a K) :=
  measurable_birkhoffAverage (measurable_zsh 1) ha K

lemma tavg_bound (hμ : μ ∈ MX) {a : (ℤ → Bool) → ℝ} (ham : Measurable a) (ha1 : ∀ x, |a x| ≤ 1)
    (m : ℕ) {K R : ℕ} (hK : 0 < K) (hR : 0 < R) :
    ∫ x, |tileAvg m a x| ∂μ ≤
      ∫ x, |birkhoffAverage ℝ (zsh 1) a K x| ∂μ + 2 * K / R + μ.real (Short m R) := by
  have := MX.prob hμ
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hψ : Measurable fun y => |birkhoffAverage ℝ (zsh 1) a K y| :=
    continuous_abs.measurable.comp (measurable_birk ham K)
  have hψ1 : ∀ y, |(|birkhoffAverage ℝ (zsh 1) a K y|)| ≤ 1 := fun y => by
    rw [abs_abs]; exact abs_birkhoffAverage_le ha1 K y
  have mt := integral_tileAvg_mul hμ m hψ (g := fun _ => 1) measurable_const hψ1
    (N := 1) (by simp) (fun _ _ _ _ _ => rfl)
  simp only [mul_one] at mt
  have i1 : Integrable (tileAvg m fun y => |birkhoffAverage ℝ (zsh 1) a K y|) μ :=
    Integrable.of_bound (measurable_tileAvg m hψ).aestronglyMeasurable 1
      (by filter_upwards [ae_Xs hμ] with x hx using tileAvg_abs_le m hψ1 hx)
  have i3 : Integrable ((Short m R).indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const _).indicator (measurableSet_Short m R)
  have i0 : Integrable (fun x => |tileAvg m a x|) μ :=
    Integrable.of_bound (continuous_abs.measurable.comp
      (measurable_tileAvg m ham)).aestronglyMeasurable 1
      (by
        filter_upwards [ae_Xs hμ] with x hx
        rw [Real.norm_eq_abs, abs_abs]; exact tileAvg_abs_le m ha1 hx)
  calc ∫ x, |tileAvg m a x| ∂μ
      ≤ ∫ x, (tileAvg m (fun y => |birkhoffAverage ℝ (zsh 1) a K y|) x + 2 * K / R +
        (Short m R).indicator (fun _ => (1 : ℝ)) x) ∂μ := by
        refine integral_mono_ae i0 ((i1.add (integrable_const _)).add i3) ?_
        filter_upwards [ae_Xs hμ] with x hx
        have h0 : 0 ≤ tileAvg m (fun y => |birkhoffAverage ℝ (zsh 1) a K y|) x :=
          div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (ln_pos m hx).le
        by_cases hs : x ∈ Short m R
        · rw [indicator_of_mem hs]
          have := tileAvg_abs_le m ha1 hx
          have : (0 : ℝ) ≤ 2 * K / R := by positivity
          linarith
        · rw [indicator_of_notMem hs, add_zero]
          refine (tileAvg_birkhoff m ha1 hx hK).trans (add_le_add_right ?_ _)
          refine div_le_div_of_nonneg_left (by positivity) hR' ?_
          simp only [Short, mem_ofPred_eq, not_or, not_lt] at hs
          unfold ln; exact_mod_cast (by omega : (R : ℤ) ≤ th m x - tl m x)
    _ = _ := by
        rw [integral_add (f := fun x => tileAvg m (fun y => |birkhoffAverage ℝ (zsh 1) a K y|) x +
            2 * K / R) (i1.add (integrable_const _)) i3, integral_add i1 (integrable_const _),
          mt, integral_indicator (measurableSet_Short m R)]
        simp

lemma tendsto_tavg_zero (hμ : μ ∈ MX) {a : (ℤ → Bool) → ℝ} (ham : Measurable a)
    (ha1 : ∀ x, |a x| ≤ 1)
    (h : ∀ ε > (0 : ℝ), ∃ K > 0, ∫ x, |birkhoffAverage ℝ (zsh 1) a K x| ∂μ < ε) :
    Tendsto (fun m => ∫ x, |tileAvg m a x| ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK0, hK⟩ := h (ε / 3) (by positivity)
  obtain ⟨R, hR⟩ := exists_nat_gt (2 * K / (ε / 3))
  have hR0 : (0 : ℝ) < R := lt_of_le_of_lt (by positivity) hR
  have hR1 : 2 * K / (R : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ (by positivity)] at hR; rw [div_lt_iff₀ hR0]; linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_short hμ R).eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity))
  refine ⟨M, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have := tavg_bound hμ ham ha1 m hK0 (R := R) (by exact_mod_cast hR0)
  have := hM m hm
  linarith

/-! ### Components -/

/-- The ergodic component of `μ` at `ω`. -/
noncomputable def cmp (μ : Measure (ℤ → Bool)) [IsFiniteMeasure μ] (ω : ℤ → Bool) :
    Measure (ℤ → Bool) := condExpKernel μ (invariants (zsh 1)) ω

/-- `b(ξ) = ξ[2] - ξ[1]`. -/
noncomputable def bias (ξ : Measure (ℤ → Bool)) : ℝ :=
  ξ.real {x | x 0 = true} - ξ.real {x | x 0 = false}

lemma integral_sl (ξ : Measure (ℤ → Bool)) [IsFiniteMeasure ξ] : ∫ x, sl x ∂ξ = bias ξ := by
  have e : sl = fun x => {x : ℤ → Bool | x 0 = true}.indicator (fun _ => (1 : ℝ)) x -
      {x : ℤ → Bool | x 0 = false}.indicator (fun _ => (1 : ℝ)) x := by
    funext x; simp only [sl, indicator_apply, mem_ofPred_eq]; by_cases h : x 0 = true <;> simp [h]
  rw [e, integral_sub ((integrable_const _).indicator (measurableSet_letter true))
    ((integrable_const _).indicator (measurableSet_letter false)),
    integral_indicator (measurableSet_letter true), integral_indicator (measurableSet_letter false)]
  simp [bias]

theorem exists_bias (hμ : μ ∈ MX) [IsFiniteMeasure μ] : ∃ g : (ℤ → Bool) → ℝ, Measurable g ∧
    (∀ x, g (zsh 1 x) = g x) ∧ (∀ x, g (cpl x) = - g x) ∧ (∀ x, |g x| ≤ 1) ∧
    (∀ᵐ ω ∂μ, bias (cmp μ ω) = g ω) ∧
    Tendsto (fun m => ∫ x, |eK (kz m x) - g x| ∂μ) atTop (𝓝 0) := by
  have hs := sym_mem hμ
  have := MX.prob hs
  have hm := invariants_le (zsh 1)
  obtain ⟨ns, h, hns, h2, h3, h4⟩ :=
    hs.2.1.exists_seq_tendsto_birkhoffAverage measurable_sl abs_sl
  have hh : Measurable h := h2.mono hm le_rfl
  have hinv : ∀ x, h (zsh 1 x) = h x := fun x =>
    congrFun (MeasurableSpace.comp_eq_of_measurable_invariants h2) x
  have hac : μ ≪ sym μ := fun S hS => by
    rw [sym, smul_apply, add_apply, smul_eq_mul, mul_eq_zero, add_eq_zero] at hS
    rcases hS with hS | hS
    · simp at hS
    · exact hS.1
  have hac' : μ.map cpl ≪ sym μ := fun S hS => by
    rw [sym, smul_apply, add_apply, smul_eq_mul, mul_eq_zero, add_eq_zero] at hS
    rcases hS with hS | hS
    · simp at hS
    · exact hS.2
  have a1 : ∀ᵐ x ∂μ, Tendsto (fun k => birkhoffAverage ℝ (zsh 1) sl (ns k) x) atTop (𝓝 (h x)) :=
    hac.ae_le h4
  have a2 : ∀ᵐ x ∂μ, Tendsto (fun k => birkhoffAverage ℝ (zsh 1) sl (ns k) (cpl x)) atTop
      (𝓝 (h (cpl x))) := ae_of_ae_map measurable_cpl'.aemeasurable (hac'.ae_le h4)
  have bc : ∀ N x, birkhoffAverage ℝ (zsh 1) sl N (cpl x) = - birkhoffAverage ℝ (zsh 1) sl N x := by
    intro N x
    have e : ∀ i : ℕ, sl (zsh i (cpl x)) = - sl (zsh i x) := fun i => by rw [← OM.cpl_zsh, sl_cpl]
    simp only [birkhoffAverage, birkhoffSum, zsh_one_iterate, smul_eq_mul, e,
      Finset.sum_neg_distrib, mul_neg]
  set g : (ℤ → Bool) → ℝ := fun x => (h x - h (cpl x)) / 2 with hg
  have hgm : Measurable g := (hh.sub (hh.comp measurable_cpl')).div_const _
  have hgi : ∀ x, g (zsh 1 x) = g x := fun x => by
    simp only [hg, OM.cpl_zsh, hinv]
  have hg1 : ∀ x, |g x| ≤ 1 := fun x => by
    have b1 := abs_le.mp (h3 x); have b2 := abs_le.mp (h3 (cpl x))
    rw [abs_le]; constructor <;> simp only [hg] <;> linarith
  have a3 : ∀ᵐ x ∂μ, Tendsto (fun k => birkhoffAverage ℝ (zsh 1) sl (ns k) x) atTop (𝓝 (g x)) := by
    filter_upwards [a1, a2] with x b1 b2
    simp only [bc] at b2
    have := tendsto_nhds_unique b2 b1.neg
    have : g x = h x := by simp only [hg]; rw [this]; ring
    rwa [this]
  have hg2 : Measurable[invariants (zsh 1)] g := by
    refine MeasurableSpace.measurable_invariants_dom.2 ⟨hgm, fun s _ => ?_⟩
    ext x; simp [hgi x]
  refine ⟨g, hgm, hgi, fun x => ?_, hg1, ?_, ?_⟩
  · simp only [hg, cpl_cpl]; ring
  · have h5 : ∀ᵐ ω ∂μ, ∀ᵐ x ∂condExpKernel μ (invariants (zsh 1)) ω,
        Tendsto (fun k => birkhoffAverage ℝ (zsh 1) sl (ns k) x) atTop (𝓝 (g x)) := by
      rw [← condExpKernel_comp_trim (μ := μ) hm] at a3
      exact ae_of_ae_trim hm (Measure.ae_ae_of_ae_comp a3)
    filter_upwards [ae_ae_eq_condExpKernel hm hg2 hg1, h5,
      hμ.2.1.ae_measurePreserving_condExpKernel] with ω b1 b2 b3
    set ν := condExpKernel μ (invariants (zsh 1)) ω with hν
    have t1 : Tendsto (fun k => ∫ x, birkhoffAverage ℝ (zsh 1) sl (ns k) x ∂ν) atTop
        (𝓝 (∫ _x, g ω ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun k => (measurable_birk measurable_sl _).aestronglyMeasurable) (integrable_const _)
        (fun k => .of_forall fun x => abs_birkhoffAverage_le abs_sl _ x) ?_
      filter_upwards [b1, b2] with x c1 c2; rwa [c1] at c2
    have t2 : ∀ᶠ k in atTop, ∫ x, birkhoffAverage ℝ (zsh 1) sl (ns k) x ∂ν = bias ν := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have := b3.setIntegral_birkhoffAverage measurable_sl abs_sl MeasurableSet.univ rfl
        (N := ns k) (by have := hns.le_apply (x := k); omega)
      rw [setIntegral_univ, setIntegral_univ] at this
      rw [this, integral_sl]
    have := tendsto_nhds_unique (t1.congr' t2) tendsto_const_nhds
    rw [cmp, ← hν, ← this]; simp
  · set a : (ℤ → Bool) → ℝ := fun x => (sl x - g x) / 2 with ha
    have ham : Measurable a := (measurable_sl.sub hgm).div_const _
    have ha1 : ∀ x, |a x| ≤ 1 := fun x => by
      have b1 := abs_le.mp (abs_sl x); have b2 := abs_le.mp (hg1 x)
      rw [abs_le]; constructor <;> simp only [ha] <;> linarith
    have hgz : ∀ (z : ℤ) x, g (zsh z x) = g x := fun z x => by
      have : Inv {y | g y = g x} := .mk' (hgm (measurableSet_singleton _)) fun y => by
        simp only [mem_ofPred_eq, hgi]
      exact (this.iff z x).mpr rfl
    have hb : ∀ k, 0 < ns k → ∀ x, birkhoffAverage ℝ (zsh 1) a (ns k) x =
        (birkhoffAverage ℝ (zsh 1) sl (ns k) x - g x) / 2 := fun k hk x => by
      have hk' : (ns k : ℝ) ≠ 0 := by positivity
      simp only [birkhoffAverage, birkhoffSum, zsh_one_iterate, smul_eq_mul, ha, hgz,
        ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    have t : Tendsto (fun k => ∫ x, |(birkhoffAverage ℝ (zsh 1) sl (ns k) x - g x) / 2| ∂μ) atTop
        (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun k => (continuous_abs.measurable.comp
          (((measurable_birk measurable_sl _).sub hgm).div_const _)).aestronglyMeasurable)
        (integrable_const _) (fun k => .of_forall fun x => ?_) ?_
      · have b1 := abs_le.mp (abs_birkhoffAverage_le (f := zsh 1) abs_sl (ns k) x)
        have b2 := abs_le.mp (hg1 x)
        rw [Real.norm_eq_abs, abs_abs, abs_le]; constructor <;> linarith
      · filter_upwards [a3] with x hx
        have := ((hx.sub_const (g x)).div_const 2).abs
        simpa using this
    rw [integral_zero] at t
    have key := tendsto_tavg_zero hμ ham ha1 fun ε hε => by
      obtain ⟨k, hk, hk1⟩ := ((t.eventually_lt_const hε).and (eventually_ge_atTop 1)).exists
      have h0 : 0 < ns k := by have := hns.le_apply (x := k); omega
      refine ⟨ns k, h0, ?_⟩
      simp only [hb k h0]; exact hk
    have := key.const_mul 2
    rw [mul_zero] at this
    refine this.congr fun m => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_Xs hμ] with x hx
    rw [eK_kz m hx]
    have hL := ln_pos m hx
    have : tileAvg m a x = (tileAvg m sl x - g x) / 2 := by
      simp only [tileAvg, ha, hgz, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, card_tile m hx]
      field_simp
    rw [this, abs_div, abs_two]; ring

/-! ### The weights `V` -/

/-- `V_{μ,h} = Σ_y μ(Y_h = y) e_h(y)²`. -/
noncomputable def VV (μ : Measure (ℤ → Bool)) (h : ℕ) : ℝ :=
  ∑ y ∈ KS h, μ.real {x | kz h x = y} * eK y ^ 2

lemma VV_eq [IsFiniteMeasure μ] (h : ℕ) : VV μ h = ∫ x, eK (kz h x) ^ 2 ∂μ :=
  (integral_kz h fun y => eK y ^ 2).symm

lemma VV_nonneg (h : ℕ) : 0 ≤ VV μ h :=
  Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg (sq_nonneg _)

lemma integral_eK_mul (hμ : μ ∈ MX) {n m : ℕ} (hnm : n ≤ m) :
    ∫ x, eK (kz n x) * eK (kz m x) ∂μ = ∫ x, sl x * eK (kz m x) ∂μ := by
  rw [← integral_tileAvg_mul hμ n measurable_sl (measurable_eK m) abs_sl (fun x => abs_eK _) ?_]
  · refine integral_congr_ae ?_
    filter_upwards [ae_Xs hμ] with x hx
    rw [eK_kz n hx]
  · intro x hx z h1 h2
    have : ∀ k, tl (n + k) x ≤ tl n x ∧ th n x ≤ th (n + k) x := fun k => by
      induction k with
      | zero => exact ⟨le_rfl, le_rfl⟩
      | succ k ih => exact ⟨(tile_mono _ hx).1.trans ih.1, ih.2.trans (tile_mono _ hx).2⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [kz_zsh _ hx ⟨(this k).1.trans h1, h2.trans_le (this k).2⟩]

/-- **`V` decreases with `h`**: `E[e_h | Y_{h+1}] = e_{h+1}`. -/
theorem VV_anti (hμ : μ ∈ MX) (h : ℕ) : VV μ (h + 1) ≤ VV μ h := by
  have := MX.prob hμ
  have e1 := integral_eK_mul hμ (Nat.le_succ h)
  have e2 := integral_eK_mul hμ (le_refl (h + 1))
  have i : ∀ n m, Integrable (fun x => eK (kz n x) * eK (kz m x)) μ := fun n m =>
    Integrable.of_bound ((measurable_eK n).mul (measurable_eK m)).aestronglyMeasurable 1
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [abs_eK (kz n x), abs_eK (kz m x), abs_nonneg (eK (kz n x)), abs_nonneg (eK (kz m x))])
  have h0 : 0 ≤ ∫ x, (eK (kz h x) * eK (kz h x) - 2 * (eK (kz h x) * eK (kz (h + 1) x)) +
      eK (kz (h + 1) x) * eK (kz (h + 1) x)) ∂μ :=
    integral_nonneg fun x => by
      change 0 ≤ _
      nlinarith [sq_nonneg (eK (kz h x) - eK (kz (h + 1) x))]
  rw [integral_add (f := fun x => eK (kz h x) * eK (kz h x) - 2 * (eK (kz h x) * eK (kz (h + 1) x)))
      ((i _ _).sub ((i _ _).const_mul 2)) (i _ _),
    integral_sub (i _ _) ((i _ _).const_mul 2), integral_const_mul] at h0
  rw [VV_eq, VV_eq]; simp only [sq]
  rw [Nat.succ_eq_add_one] at e1
  linarith

/-- **(5a), second half.** `V_{μ,h} → ∫ b(ξ)² dπ_μ(ξ)`. -/
theorem tendsto_VV (hμ : μ ∈ MX) [IsFiniteMeasure μ] :
    Tendsto (VV μ) atTop (𝓝 (∫ ω, bias (cmp μ ω) ^ 2 ∂μ)) := by
  obtain ⟨g, hgm, -, -, hg1, hb, ht⟩ := exists_bias hμ
  have e : ∫ ω, bias (cmp μ ω) ^ 2 ∂μ = ∫ ω, g ω ^ 2 ∂μ :=
    integral_congr_ae (by filter_upwards [hb] with ω h; rw [h])
  rw [e, tendsto_iff_norm_sub_tendsto_zero]
  have ht2 := ht.const_mul 2
  rw [mul_zero] at ht2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun h => ?_) ht2
  have ib : ∀ {f : (ℤ → Bool) → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) → Integrable (fun x => f x ^ 2) μ :=
    fun hf h1 => Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable 1 (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (h1 x))
  rw [VV_eq, ← integral_sub (ib (measurable_eK h) fun x => abs_eK _) (ib hgm hg1),
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (.of_forall fun _ => norm_nonneg _) ?_ (.of_forall fun x => ?_))
  · refine Integrable.of_bound ((continuous_abs.measurable.comp
      ((measurable_eK h).sub hgm)).const_mul 2).aestronglyMeasurable 4 (.of_forall fun x => ?_)
    have b1 := abs_le.mp (abs_eK (kz h x)); have b2 := abs_le.mp (hg1 x)
    rw [Real.norm_eq_abs, abs_mul, abs_two]
    have : |(|eK (kz h x) - g x|)| ≤ 2 := by rw [abs_abs, abs_le]; constructor <;> linarith
    linarith
  · exact sq_sub_sq_abs_le (abs_eK _) (hg1 x)

end FG
end Kol
