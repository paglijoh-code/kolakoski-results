import KolakoskiCore.DZLaws

/-!
# dekking-zero-one §10.8: Theorem 15

* `chain_law`: a two-sided Palm chain with summable weights gives a Palm-fixed law of mean `t`.
* `forward`: for `λ₊ > 0` an ergodic law with summable forward weights at every `0 < t < λ₊`.
* `theorem15`: `λ₋ = λ₊` iff there is neither a summable chain at some `t ≠ 3/2` nor a returning
  ergodic law with `t < 3/2`.
* `theorem15_high`: if `λ₊ > 3/2`, summable chains exist for every `t ∈ (3/2, λ₊)`.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

/-- A two-sided sequence of laws in `MX` with `Δ̂ξ_j = ξ_{j+1}`. -/
def PChain (ξ : ℤ → Measure (ℤ → Bool)) : Prop := ∀ j, ξ j ∈ MX ∧ Palm (ξ j) = ξ (j + 1)

/-- The weights `w₀ = 1`, `w_{j+1} = t w_j / b(ξ_{j+1})`. -/
def Wts (t : ℝ) (ξ : ℤ → Measure (ℤ → Bool)) (w : ℤ → ℝ) : Prop :=
  w 0 = 1 ∧ ∀ j, w (j + 1) = t * w j / mb (ξ (j + 1))

/-- **Witness (a)** at `t`. -/
def WitA (t : ℝ) : Prop := ∃ (ξ : ℤ → Measure (ℤ → Bool)) (w : ℤ → ℝ), PChain ξ ∧
  (∀ j, Ergodic (zsh 1) (ξ j)) ∧ Wts t ξ w ∧ Summable w

/-- **Witness (b)** at `t`: `Δ̂^{n_i} ξ → ξ` weakly and `∏_{j ≤ n_i} b(Δ̂^j ξ) / t^{n_i} → 1`. -/
def WitB (t : ℝ) : Prop := ∃ (ξ : ProbabilityMeasure (ℤ → Bool)) (m : ℕ → ProbabilityMeasure (ℤ → Bool))
  (n : ℕ → ℕ), (ξ : Measure (ℤ → Bool)) ∈ MX ∧ Ergodic (zsh 1) (ξ : Measure (ℤ → Bool)) ∧
  Tendsto n atTop atTop ∧ (∀ i, (m i : Measure (ℤ → Bool)) = Palm^[n i] ξ) ∧
  Tendsto m atTop (𝓝 ξ) ∧
  Tendsto (fun i => (∏ j ∈ Finset.range (n i), mb (Palm^[j + 1] (ξ : Measure (ℤ → Bool)))) / t ^ n i)
    atTop (𝓝 1)

variable {t : ℝ} {ξ : ℤ → Measure (ℤ → Bool)} {w : ℤ → ℝ}

lemma mb_pos' {μ : Measure (ℤ → Bool)} (h : μ ∈ MX) : 0 < mb μ := by
  have := (mb_bounds h).1; linarith

lemma Wts.pos (ht : 0 < t) (hξ : PChain ξ) (hw : Wts t ξ w) (j : ℤ) : 0 < w j := by
  induction j using Int.induction_on with
  | zero => rw [hw.1]; exact one_pos
  | succ n ih => rw [hw.2]; exact div_pos (mul_pos ht ih) (mb_pos' (hξ _).1)
  | pred n ih =>
    have h := hw.2 (-n - 1)
    rw [sub_add_cancel] at h
    rw [h] at ih
    have h1 := (div_pos_iff_of_pos_right (mb_pos' (hξ _).1)).1 ih
    exact (mul_pos_iff_of_pos_left ht).1 h1

/-- **Theorem 15, sufficiency of (a).** A summable chain gives a Palm-fixed law of mean `t`. -/
theorem chain_law (ht : 0 < t) (hξ : PChain ξ) (hw : Wts t ξ w) (hs : Summable w) :
    ∃ μ ∈ MX, Palm μ = μ ∧ mb μ = t ∧ ∃ Z : ℝ≥0∞, Z ≠ 0 ∧ Z ≠ ∞ ∧
      μ = Z • Measure.sum fun j => ENNReal.ofReal (w j) • ξ j := by
  have hp := hw.pos ht hξ
  have hpr : ∀ j, IsProbabilityMeasure (ξ j) := fun j => MX.prob (hξ j).1
  set N := Measure.sum fun j => ENNReal.ofReal (w j) • ξ j with hN
  have hNa : ∀ S, MeasurableSet S → N S = ∑' j, ENNReal.ofReal (w j) * ξ j S := fun S hS => by
    rw [hN, Measure.sum_apply _ hS]; rfl
  have hNu : N univ = ENNReal.ofReal (∑' j, w j) := by
    rw [hNa _ .univ, ENNReal.ofReal_tsum_of_nonneg (fun j => (hp j).le) hs]
    simp
  have hsp : 0 < ∑' j, w j := hs.tsum_pos (fun j => (hp j).le) 0 (hp 0)
  have h0 : N univ ≠ 0 := by rw [hNu]; exact (ENNReal.ofReal_pos.2 hsp).ne'
  have h1 : N univ ≠ ∞ := by rw [hNu]; exact ENNReal.ofReal_ne_top
  -- the relation `N(Bs ∩ Dz⁻¹ S) = N S / t`
  have key : ∀ S, MeasurableSet S → N (Bs ∩ Dz ⁻¹' S) = (ENNReal.ofReal t)⁻¹ * N S := fun S hS => by
    rw [hNa _ (measurableSet_Bs.inter (measurable_Dz hS)), hNa _ hS, ← ENNReal.tsum_mul_left,
      ← (Equiv.addRight (1 : ℤ)).tsum_eq fun j => (ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal (w j) * ξ j S)]
    refine tsum_congr fun j => ?_
    rw [Equiv.coe_addRight]
    have a1 := Palm_apply (ξ j) hS
    have a2 := MX.Bs_pos (hξ j).1
    have a3 : ξ j (Bs ∩ Dz ⁻¹' S) = ξ j Bs * ξ (j + 1) S := by
      rw [← (hξ j).2, a1, ← mul_assoc, ENNReal.mul_inv_cancel a2 (measure_ne_top _ _), one_mul]
    have a4 : ξ j Bs = ENNReal.ofReal ((mb (ξ (j + 1)))⁻¹) := by
      rw [← ofReal_measureReal, Bs_real (hξ j).1, (hξ j).2]
    have hb := mb_pos' (hξ (j + 1)).1
    rw [a3, a4, hw.2, ← ENNReal.ofReal_inv_of_pos ht, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (hp j).le, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp
  have hZ : (N univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 h1
  have hZ' : (N univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h0
  have hμa : ∀ S, ((N univ)⁻¹ • N) S = (N univ)⁻¹ * N S := fun S => by
    rw [smul_apply, smul_eq_mul]
  have hM : (N univ)⁻¹ • N ∈ MX := by
    refine ⟨⟨by rw [hμa, ENNReal.inv_mul_cancel h0 h1]⟩, ⟨measurable_zsh 1, Measure.ext fun S hS => ?_⟩,
      ?_⟩
    · rw [Measure.map_apply (measurable_zsh 1) hS, hμa, hμa, hNa _ (measurable_zsh 1 hS), hNa _ hS]
      congr 1
      exact tsum_congr fun j => by rw [(hξ j).1.2.1.measure_preimage hS.nullMeasurableSet]
    · rw [hμa, hNa _ measurableSet_Xs.compl]
      simp [fun j => (hξ j).1.2.2]
  have hB : N Bs = (ENNReal.ofReal t)⁻¹ * N univ := by simpa using key univ .univ
  have ht0 : (ENNReal.ofReal t)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  have ht1 : (ENNReal.ofReal t)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 ht).ne'
  have hP : Palm ((N univ)⁻¹ • N) = (N univ)⁻¹ • N := by
    refine Measure.ext fun S hS => ?_
    rw [Palm_apply _ hS, hμa, hμa, hμa, key S hS, hB, ENNReal.mul_inv (.inl hZ) (.inl hZ'),
      ENNReal.mul_inv (.inl ht0) (.inl ht1), inv_inv, inv_inv]
    calc N univ * (ENNReal.ofReal t * (N univ)⁻¹) * ((N univ)⁻¹ * ((ENNReal.ofReal t)⁻¹ * N S))
        = (N univ * (N univ)⁻¹) * (ENNReal.ofReal t * (ENNReal.ofReal t)⁻¹) * ((N univ)⁻¹ * N S) := by
          ring
      _ = _ := by
          rw [ENNReal.mul_inv_cancel h0 h1, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 ht).ne'
            ENNReal.ofReal_ne_top, one_mul, one_mul]
  refine ⟨_, hM, hP, ?_, _, hZ, hZ', rfl⟩
  have h2 := Bs_real hM
  rw [hP] at h2
  have h3 : ((N univ)⁻¹ • N).real Bs = t⁻¹ := by
    rw [measureReal_def, hμa, hB, mul_left_comm, ENNReal.inv_mul_cancel h0 h1, mul_one,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal ht.le]
  rw [h3] at h2
  exact (inv_injective h2).symm

/-- **Theorem 15, sufficiency of (b).** -/
theorem witB_le (ht : 0 < t) (h : WitB t) : lamM ≤ t := by
  obtain ⟨ξ, m, n, hξ, -, hn, -, -, hl⟩ := h
  by_contra hc
  push Not at hc
  obtain ⟨s, h1, h2⟩ := exists_between hc
  have e1 := hn.eventually (ev_lm (ht.trans h1).le h2)
  have e2 := hl.eventually_lt_const (show (1 : ℝ) < 2 by norm_num)
  have e3 := hn.eventually ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div ht).2 h1)).eventually_ge_atTop 6)
  obtain ⟨i, a1, a2, a3⟩ := (e1.and (e2.and e3)).exists
  have a4 := (eq102 hξ (n i)).1
  have hp : 0 < t ^ n i := by positivity
  rw [div_lt_iff₀ hp] at a2
  rw [div_pow, le_div_iff₀ hp] at a3
  linarith

/-- An ergodic law with summable forward weights at every `t < λ`. -/
theorem forward {μ : Measure (ℤ → Bool)} (hμ : μ ∈ MX) (hf : Palm μ = μ) :
    ∃ x ∈ MX, Ergodic (zsh 1) x ∧ ∀ t : ℝ, 0 ≤ t → t < mb μ →
      Summable fun n : ℕ => t ^ n * x.real (Aset n) := by
  have := MX.prob hμ
  have hb := mb_pos' hμ
  have hm : ∀ n, Measurable fun ω => cK μ ω (Aset n) := fun n =>
    (cK μ).measurable_coe (measurableSet_Aset n)
  have hi : ∀ n, ∫⁻ ω, cK μ ω (Aset n) ∂μ = ENNReal.ofReal ((mb μ)⁻¹ ^ n) := fun n => by
    rw [← Measure.bind_apply (measurableSet_Aset n) (cK μ).aemeasurable, bind_cK,
      ← ofReal_measureReal, Aset_prod hμ, Finset.prod_congr rfl fun j _ => by
        rw [Function.iterate_fixed hf], Finset.prod_const, Finset.card_range, inv_pow]
  have key : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) < mb μ →
      ∀ᵐ ω ∂μ, Summable fun n : ℕ => (q : ℝ) ^ n * (cK μ ω).real (Aset n) := fun q h0 h1 => by
    have h2 : ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal ((q : ℝ) ^ n) * cK μ ω (Aset n) ∂μ ≠ ∞ := by
      rw [lintegral_tsum fun n => ((hm n).const_mul _).aemeasurable]
      simp only [lintegral_const_mul _ (hm _), hi]
      have e : ∀ n : ℕ, ENNReal.ofReal ((q : ℝ) ^ n) * ENNReal.ofReal ((mb μ)⁻¹ ^ n) =
          ENNReal.ofReal ((q / mb μ) ^ n) := fun n => by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, div_eq_mul_inv]
      simp only [e]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        (summable_geometric_of_lt_one (by positivity) ((div_lt_one hb).2 h1))]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_lt_top (Measurable.tsum fun n => (hm n).const_mul _) h2] with ω hω
    refine (ENNReal.summable_toReal hω.ne).congr fun n => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; rfl
  have h3 : ∀ᵐ ω ∂μ, ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) < mb μ →
      Summable fun n : ℕ => (q : ℝ) ^ n * (cK μ ω).real (Aset n) := ae_all_iff.2 fun q => by
    by_cases h : 0 ≤ (q : ℝ) ∧ (q : ℝ) < mb μ
    · filter_upwards [key q h.1 h.2] with ω hω _ _ using hω
    · exact .of_forall fun ω a b => absurd ⟨a, b⟩ h
  obtain ⟨ω, a, b, c⟩ := (h3.and ((cK_mem hμ).and (cK_ergodic hμ))).exists
  refine ⟨_, b, c, fun t h0 h1 => ?_⟩
  obtain ⟨q, h2, h3⟩ := exists_rat_btwn h1
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (a q (h0.trans h2.le) h3)
  gcongr

/-- The two-sided sequence through `x` with past given by `L`. -/
noncomputable def twoS (L : Measure (ℤ → Bool) → Measure (ℤ → Bool)) (x : Measure (ℤ → Bool)) :
    ℤ → Measure (ℤ → Bool)
  | Int.ofNat n => Palm^[n] x
  | Int.negSucc n => L^[n + 1] x

/-- The chain through `x` with means at most `3/2` in the past has summable weights. -/
theorem twoS_chain {p : Measure (ℤ → Bool) → Prop} {L : Measure (ℤ → Bool) → Measure (ℤ → Bool)}
    (hL : ∀ ν, p ν → p (L ν) ∧ Palm (L ν) = ν ∧ mb (L ν) ≤ 3 / 2) (hpM : ∀ ν, p ν → ν ∈ MX)
    {x : Measure (ℤ → Bool)} (hx : p x) (ht : 3 / 2 < t)
    (hs : Summable fun n : ℕ => t ^ n * x.real (Aset n)) :
    PChain (twoS L x) ∧ ∃ w, Wts t (twoS L x) w ∧ Summable w := by
  classical
  have hLn : ∀ n, p (L^[n] x) := fun n => by
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hL _ ih).1
  have hc : PChain (twoS L x) := by
    rintro (n | n)
    · refine ⟨MX.iterate_palm (hpM _ hx) n, ?_⟩
      change Palm (Palm^[n] x) = Palm^[n + 1] x
      rw [Function.iterate_succ_apply']
    · refine ⟨hpM _ (hLn _), ?_⟩
      change Palm (L^[n + 1] x) = _
      rw [Function.iterate_succ_apply', (hL _ (hLn n)).2.1]
      cases n <;> rfl
  have ht0 : 0 < t := by linarith
  let ρ : Measure (ℤ → Bool) → ℝ := fun ν => if ν ∈ MX then t / mb (Palm ν) else 1
  have hρ : ∀ ν, 0 < ρ ν := fun ν => by
    simp only [ρ]; split_ifs with h
    · exact div_pos ht0 (mb_pos' (MX.palm_mem h))
    · exact one_pos
  set w := NaturalExtension.cw ρ (twoS L x) with hwd
  have hw : Wts t (twoS L x) w := by
    refine ⟨NaturalExtension.cw_zero _, fun j => ?_⟩
    rw [hwd, NaturalExtension.cw_succ hρ]
    simp only [ρ]
    rw [ite_eq_left (hc j).1, (hc j).2]; ring
  refine ⟨hc, w, hw, ?_⟩
  have hp := hw.pos ht0 hc
  refine Summable.of_nat_of_neg (hs.congr fun n => ?_) ?_
  · induction n with
    | zero =>
      have := MX.prob (hpM _ hx)
      rw [Nat.cast_zero, hw.1, Aset_prod (hpM _ hx)]; simp
    | succ n ih =>
      rw [Nat.cast_succ, hw.2, ← ih, Aset_prod (hpM _ hx), Aset_prod (hpM _ hx),
        Finset.prod_range_succ, mul_inv, pow_succ]
      change _ = _ / mb (Palm^[n + 1] x)
      ring
  · refine summable_of_ratio_norm_eventually_le (r := 3 / 2 / t) ((div_lt_one ht0).2 ht) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := hw.2 (-((n + 1 : ℕ) : ℤ) - 1)
    rw [sub_add_cancel] at h1
    have h2 : twoS L x (-((n + 1 : ℕ) : ℤ)) = L^[n + 1] x := by
      rw [show -((n + 1 : ℕ) : ℤ) = Int.negSucc n from rfl]; rfl
    have h3 : mb (L^[n + 1] x) ≤ 3 / 2 := by
      rw [Function.iterate_succ_apply']; exact (hL _ (hLn n)).2.2
    have h4 := mb_pos' (hpM _ (hLn (n + 1)))
    have h5 := hp (-((n + 1 : ℕ) : ℤ) - 1)
    rw [h2, eq_div_iff h4.ne'] at h1
    rw [show -((n + 1 + 1 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
      Real.norm_of_nonneg h5.le, Real.norm_of_nonneg (hp _).le, div_mul_eq_mul_div, le_div_iff₀ ht0,
      mul_comm _ t, ← h1, mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (hp _).le

lemma cpl_MX {μ : Measure (ℤ → Bool)} (h : μ ∈ MX) : μ.map cpl ∈ MX := by
  have := MX.prob h
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_cpl'.aemeasurable).2 inferInstance,
    mp_cpl h.2.1, ?_⟩
  rw [Measure.map_apply measurable_cpl' measurableSet_Xs.compl]
  exact measure_mono_null (fun x (hx : cpl x ∉ Xs) => fun h' => hx (cpl_mem_Xs h')) h.2.2

lemma cpl_mem_Bs {x : ℤ → Bool} : cpl x ∈ Bs ↔ x ∈ Bs := by
  simp [Bs, OM.cpl]

lemma palm_cpl {μ : Measure (ℤ → Bool)} (h : μ ∈ MX) : Palm (μ.map cpl) = Palm μ := by
  refine Measure.ext fun S hS => ?_
  have e : cpl ⁻¹' Bs = Bs := Set.ext fun x => cpl_mem_Bs
  rw [Palm_apply _ hS, Palm_apply _ hS, Measure.map_apply measurable_cpl' measurableSet_Bs, e,
    Measure.map_apply measurable_cpl' (measurableSet_Bs.inter (measurable_Dz hS)), preimage_inter, e]
  congr 1
  refine measure_congr ?_
  filter_upwards [ae_Xs h] with x hx
  refine and_congr_right fun hB => ?_
  change Dz (cpl x) ∈ S ↔ Dz x ∈ S
  rw [Dz_cpl]

/-- Every ergodic law has an ergodic lift of mean at most `3/2`. -/
theorem small_lift {ν : Measure (ℤ → Bool)} (hν : ν ∈ MX) (he : Ergodic (zsh 1) ν) :
    ∃ η, (η ∈ MX ∧ Ergodic (zsh 1) η) ∧ Palm η = ν ∧ mb η ≤ 3 / 2 := by
  obtain ⟨η, h1, h2, h3⟩ := exists_ergodic_lift hν he
  by_cases h : mb η ≤ 3 / 2
  · exact ⟨η, ⟨h1, h2⟩, h3, h⟩
  · have hpr := MX.prob h1
    refine ⟨η.map cpl, ⟨cpl_MX h1, TZ.cpl_ergodic h2⟩, by rw [palm_cpl h1, h3], ?_⟩
    have : freq (η.map cpl) = 1 - freq η := by
      rw [freq, freq, map_measureReal_apply measurable_cpl' (measurableSet_letter true),
        ← probReal_compl_eq_one_sub (measurableSet_letter true)]
      congr 1; ext x; simp [OM.cpl]
    rw [mb] at h ⊢; rw [this]; push Not at h; linarith

/-- **Theorem 15, the high end.** If `λ₊ > 3/2`, witness (a) exists for every `t ∈ (3/2, λ₊)`. -/
theorem theorem15_high (ht : 3 / 2 < t) (ht' : t < lamP) : WitA t := by
  classical
  obtain ⟨μ, hμ, hf, hm⟩ := theorem11a.2.1
  obtain ⟨x, h1, h2, h3⟩ := forward hμ hf
  choose! L hL using fun (ν : Measure (ℤ → Bool)) (h : ν ∈ MX ∧ Ergodic (zsh 1) ν) =>
    small_lift h.1 h.2
  obtain ⟨hc, w, hw, hs⟩ := twoS_chain (p := fun ν => ν ∈ MX ∧ Ergodic (zsh 1) ν) (L := L) hL
    (fun _ h => h.1) ⟨h1, h2⟩ ht (h3 t (by linarith) (by rwa [hm]))
  refine ⟨_, w, hc, ?_, hw, hs⟩
  rintro (n | n)
  · change Ergodic (zsh 1) (Palm^[n] x)
    induction n with
    | zero => exact h2
    | succ n ih => rw [Function.iterate_succ_apply']; exact TZ.palm_ergodic (MX.iterate_palm h1 n) ih
  · change Ergodic (zsh 1) (L^[n + 1] x)
    have : ∀ n, L^[n] x ∈ MX ∧ Ergodic (zsh 1) (L^[n] x) := fun n => by
      induction n with
      | zero => exact ⟨h1, h2⟩
      | succ n ih => rw [Function.iterate_succ_apply']; exact (hL _ ih).1
    exact (this _).2

/-- **Theorem 15, the low end.** -/
theorem theorem15_low {μ : Measure (ℤ → Bool)} (hμ : μ ∈ MX) (hf : Palm μ = μ) :
    WitA (mb μ) ∨ WitB (mb μ) := by
  have hb := mb_pos' hμ
  rcases low_end hμ hf with ⟨ξ, h1, h2, h3⟩ | ⟨x, h1, h2⟩
  · refine .inl ⟨fun j => (ξ j).m, _, fun j => ⟨(ξ j).mem, ?_⟩, h2, ⟨NaturalExtension.cw_zero _,
      fun j => ?_⟩, h3⟩
    · rw [← TL_m, h1]
    · rw [NaturalExtension.cw_succ (rL_pos hb), rL, h1, mL]; ring
  · obtain ⟨V, hV⟩ := (𝓝 x).exists_antitone_basis
    choose n a1 a2 a3 a4 using fun i : ℕ => h2 (V i) (hV.mem i) (1 + 1 / ((i : ℝ) + 1))
      (by have : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
          linarith) i
    have it : ∀ j, (TL^[j] x).m = Palm^[j] x.m := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', TL_m, ih]
    have hr : Tendsto (fun i : ℕ => 1 + 1 / ((i : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim := tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hr.inv₀ one_ne_zero) hr (fun i => (a3 i).le) fun i => (a4 i).le
    refine .inr ⟨x.1, fun i => (TL^[n i] x).1, n, x.mem, h1, tendsto_atTop_mono a1 tendsto_id,
      fun i => it _, (continuous_subtype_val.tendsto x).comp (hV.tendsto a2), ?_⟩
    have := hlim.inv₀ one_ne_zero
    rw [inv_one] at this
    refine this.congr fun i => ?_
    rw [← Finset.prod_inv_distrib]
    simp only [rL, inv_div, mL]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Function.iterate_succ_apply' TL, it]; rfl

/-- **Theorem 15 (two witnesses).** -/
theorem theorem15 : lamM = lamP ↔
    ¬ (∃ t : ℝ, 0 < t ∧ t ≠ 3 / 2 ∧ WitA t) ∧ ¬ ∃ t : ℝ, 0 < t ∧ t < 3 / 2 ∧ WitB t := by
  have hb := rate_bounds
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨t, h0, h1, ξ, w, hc, -, hw, hs⟩
      obtain ⟨μ, hμ, hf, hm, -⟩ := chain_law h0 hc hw hs
      have := fixed_mem hμ hf
      exact h1 (by linarith [hb.2.1, hb.2.2.1, this.1, this.2])
    · rintro ⟨t, h0, h1, h2⟩
      linarith [witB_le h0 h2, hb.2.2.1]
  · rintro ⟨h1, h2⟩
    have e1 : lamP = 3 / 2 := by
      by_contra hc
      have h : 3 / 2 < lamP := lt_of_le_of_ne hb.2.2.1 (Ne.symm hc)
      obtain ⟨t, a, b⟩ := exists_between h
      exact h1 ⟨t, by linarith, a.ne', theorem15_high a b⟩
    have e2 : lamM = 3 / 2 := by
      by_contra hc
      have h : lamM < 3 / 2 := lt_of_le_of_ne hb.2.1 hc
      obtain ⟨μ, hμ, hf, hm⟩ := theorem11a.1.1
      have h0 := mb_pos' hμ
      rcases theorem15_low hμ hf with h' | h'
      · exact h1 ⟨_, h0, by rw [hm]; exact h.ne, h'⟩
      · exact h2 ⟨_, h0, by rw [hm]; exact h, h'⟩
    rw [e1, e2]

end Ray
end DZ
end Kol
