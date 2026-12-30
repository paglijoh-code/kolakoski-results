import SrKac
import SrCopy

/-! short-returns, Theorem R(a), (b): the distance of the next copy of the type of site 0. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool} {η : Law}

/-- The frequency of the type of site 0 in the ergodic component. -/
noncomputable def gf (n : ℕ) (x : ℤ → Bool) : ℝ := fq (Kp x) n (kz n x)
lemma measurable_gf (n : ℕ) : Measurable (gf n) :=
  meas_key n (F := fun v x => fq (Kp x) n v) fun v => (meas_fq n v).comp measurable_Kp
lemma gf_nonneg (n : ℕ) (x : ℤ → Bool) : 0 ≤ gf n x := fq_nonneg _ _
lemma gf_le_one (n : ℕ) : ∀ᵐ x ∂nu, gf n x ≤ 1 := by
  filter_upwards [kp_good] with x g
  rw [gf,← fq_sum g.1 n]
  exact Finset.single_le_sum (f := fun v => fq (Kp x) n v) (fun v _ => fq_nonneg n v) (kz_mem_KS n x)
lemma gf_pos (n : ℕ) : ∀ᵐ x ∂nu, 0 < gf n x := by
  refine ae_comp (measurableSet_lt measurable_const (measurable_gf n)) ?_
  filter_upwards [kp_good,kp_self] with ω g s
  filter_upwards [s,fq_pos g.1 n] with x a b
  rwa [gf,a]
lemma ph_gf (n : ℕ) (x : ℤ → Bool) : ph n x = -Real.log (gf n x) := rfl
lemma gf_int (n : ℕ) : Integrable (gf n) nu := .of_bound (measurable_gf n).aestronglyMeasurable 1
  ((gf_le_one n).mono fun x h => by rwa [Real.norm_eq_abs,abs_of_nonneg (gf_nonneg n x)])

lemma few_int (σ : ℤ) (n j i : ℕ) : Integrable ((Few σ n j i).indicator (gf n)) nu :=
  (gf_int n).indicator (meas_few σ n j i)

/-- **(5.11)** under ν, up to the cell M. -/
lemma few_sum (σ : ℤ) (n j M : ℕ) :
    ∑ i ∈ Finset.range M, ∫ x, (Few σ n j i).indicator (gf n) x ∂nu ≤ j := by
  have e (i : ℕ) := int_comp (few_int σ n j i)
  have nn (i : ℕ) (x : ℤ → Bool) : 0 ≤ (Few σ n j i).indicator (gf n) x :=
    indicator_nonneg (fun _ _ => gf_nonneg n _) x
  rw [← integral_finsetSum _ fun i _ => few_int σ n j i,
    int_comp (integrable_finsetSum _ fun i _ => few_int σ n j i)]
  have b : ∀ᵐ ω ∂nu, ∫ x, ∑ i ∈ Finset.range M, (Few σ n j i).indicator (gf n) x ∂Kp ω ≤ j := by
    filter_upwards [kp_good,kp_self] with ω g s
    have := MX.prob g.1
    refine le_trans (le_of_eq ?_) (five_eleven g.1 σ n j M)
    have m (i : ℕ) : Integrable ((Few σ n j i).indicator (gf n)) (Kp ω) := by
      refine .of_bound ((measurable_gf n).indicator (meas_few σ n j i)).aestronglyMeasurable 1 ?_
      filter_upwards [s] with x a
      rw [Real.norm_eq_abs,abs_of_nonneg (nn i x)]
      refine (indicator_le_self' (fun _ _ => gf_nonneg n _) x).trans ?_
      rw [gf,a,← fq_sum g.1 n]
      exact Finset.single_le_sum (f := fun v => fq (Kp ω) n v) (fun v _ => fq_nonneg n v) (kz_mem_KS n x)
    rw [integral_finsetSum _ fun i _ => m i]
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [s] with x a
    simp only [indicator,gf,a]
  refine (integral_mono_of_nonneg (.of_forall fun ω => integral_nonneg fun x =>
    Finset.sum_nonneg fun i _ => nn i x) (integrable_const (j:ℝ)) b).trans (le_of_eq ?_)
  rw [integral_const,probReal_univ,one_smul]

/-- The number of cells before the j-th copy times the frequency, with the value ∞ without a j-th copy. -/
noncomputable def ZZ (σ : ℤ) (n j : ℕ) (x : ℤ → Bool) : ENNReal :=
  ∑' i, (Few σ n j i).indicator (fun x => ENNReal.ofReal (gf n x)) x
lemma meas_term (σ : ℤ) (n j i : ℕ) :
    Measurable ((Few σ n j i).indicator fun x => ENNReal.ofReal (gf n x)) :=
  (measurable_gf n).ennreal_ofReal.indicator (meas_few σ n j i)
lemma measurable_ZZ (σ : ℤ) (n j : ℕ) : Measurable (ZZ σ n j) := .tsum (meas_term σ n j)

theorem ZZ_le (σ : ℤ) (n j : ℕ) : ∫⁻ x, ZZ σ n j x ∂nu ≤ j := by
  unfold ZZ
  rw [lintegral_tsum fun i => (meas_term σ n j i).aemeasurable]
  refine ENNReal.tsum_le_of_sum_range_le fun M => ?_
  have e (i : ℕ) : ∫⁻ x, (Few σ n j i).indicator (fun x => ENNReal.ofReal (gf n x)) x ∂nu =
      ENNReal.ofReal (∫ x, (Few σ n j i).indicator (gf n) x ∂nu) := by
    rw [ofReal_integral_eq_lintegral_ofReal (few_int σ n j i)
      (.of_forall fun x => indicator_nonneg (fun _ _ => gf_nonneg n _) x)]
    refine lintegral_congr fun x => ?_
    by_cases h : x ∈ Few σ n j i
    · rw [indicator_of_mem h,indicator_of_mem h]
    · rw [indicator_of_notMem h,indicator_of_notMem h,ENNReal.ofReal_zero]
  simp only [e]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun x =>
    indicator_nonneg (fun _ _ => gf_nonneg n _) x,← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (few_sum σ n j M)

/-- Almost surely there are infinitely many copies, on both sides. -/
theorem copies_ae (σ : ℤ) (n j : ℕ) : ∀ᵐ x ∂nu, ∃ i, j ≤ cp σ n i x := by
  have f : ∀ᵐ x ∂nu, ZZ σ n j x < ⊤ := ae_lt_top (measurable_ZZ σ n j)
    ((ZZ_le σ n j).trans_lt (ENNReal.natCast_lt_top j)).ne
  filter_upwards [f,gf_pos n] with x a b
  by_contra c
  push Not at c
  have : ZZ σ n j x = ∑' _ : ℕ, ENNReal.ofReal (gf n x) := tsum_congr fun i => indicator_of_mem (c i) _
  rw [this,ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.2 b).ne'] at a
  exact lt_irrefl _ a

lemma tau_ge {σ : ℤ} {n j : ℕ} (h : ∃ i, j ≤ cp σ n i x) : j ≤ tau σ n j x :=
  (Nat.sInf_mem (s := {i | j ≤ cp σ n i x}) h).trans (cp_le σ n _ x)

lemma tau_ZZ (σ : ℤ) (n j : ℕ) (x : ℤ → Bool) : ENNReal.ofReal (tau σ n j x*gf n x) ≤ ZZ σ n j x := by
  refine le_trans (le_of_eq ?_) (sum_le_tsum (Finset.range (tau σ n j x)))
  have q : ∀ i ∈ Finset.range (tau σ n j x), (Few σ n j i).indicator (fun x => ENNReal.ofReal (gf n x)) x =
      ENNReal.ofReal (gf n x) := fun i hi => indicator_of_mem (s := Few σ n j i)
    (show cp σ n i x < j from
      not_le.1 fun h => Nat.notMem_of_lt_sInf (s := {i | j ≤ cp σ n i x}) (Finset.mem_range.1 hi) h) _
  rw [Finset.sum_congr rfl q,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

/-- **(5.11)**, the inequality: 𝔼[τ_{n,j}·f_n(T_n;Ξ)] ≤ j. -/
theorem tau_mean (σ : ℤ) (n j : ℕ) : Integrable (fun x => tau σ n j x*gf n x) nu ∧
    ∫ x, tau σ n j x*gf n x ∂nu ≤ j := by
  have nn : 0 ≤ᵐ[nu] fun x => (tau σ n j x:ℝ)*gf n x :=
    .of_forall fun x => mul_nonneg (Nat.cast_nonneg _) (gf_nonneg n x)
  have m : Measurable fun x => (tau σ n j x:ℝ)*gf n x :=
    (measurable_from_nat.comp (measurable_tau σ n j)).mul (measurable_gf n)
  have b := (lintegral_mono (tau_ZZ σ n j)).trans (ZZ_le σ n j)
  refine ⟨⟨m.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal nn).2
    (b.trans_lt (ENNReal.natCast_lt_top j))⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae nn m.aestronglyMeasurable,← ENNReal.toReal_natCast j]
  exact ENNReal.toReal_mono (ENNReal.natCast_ne_top j) b

/-- **Theorem R(a)**, 𝔼 log τ_{n,j} ≤ A_n + log j, in both directions. -/
theorem theorem_R_a (σ : ℤ) (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    Integrable (fun x => Real.log (tau σ n j x)) nu ∧
    ∫ x, Real.log (tau σ n j x) ∂nu ≤ An n+Real.log j := by
  have j0 : (0:ℝ) < j := Nat.cast_pos.2 hj
  obtain ⟨i,b⟩ := tau_mean σ n j
  have k : ∀ᵐ x ∂nu, Real.log (tau σ n j x) ≤ tau σ n j x*gf n x/j-1+(Real.log j+ph n x) := by
    filter_upwards [copies_ae σ n j,gf_pos n] with x a g
    have t : (0:ℝ) < tau σ n j x := Nat.cast_pos.2 (hj.trans (tau_ge a))
    have := Real.log_le_sub_one_of_pos (show 0 < tau σ n j x*gf n x/j by positivity)
    rw [Real.log_div (by positivity) j0.ne',Real.log_mul t.ne' g.ne'] at this
    rw [ph_gf]; linarith
  have I : Integrable (fun x => tau σ n j x*gf n x/j-1+(Real.log j+ph n x)) nu :=
    ((i.div_const _).sub (integrable_const _)).add ((integrable_const _).add (ph_int n))
  have L : Integrable (fun x => Real.log (tau σ n j x)) nu := I.mono'
    (measurable_from_nat.comp (measurable_tau σ n j)).log.aestronglyMeasurable
    (k.mono fun x h => by rwa [Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _)])
  refine ⟨L,(integral_mono_ae L I k).trans ?_⟩
  have i1 : Integrable (fun x => tau σ n j x*gf n x/j-1) nu := (i.div_const _).sub (integrable_const _)
  have i2 : Integrable (fun x => Real.log j+ph n x) nu := (integrable_const _).add (ph_int n)
  rw [integral_add i1 i2,integral_sub (i.div_const _) (integrable_const _),
    integral_add (integrable_const _) (ph_int n),integral_div]
  simp only [integral_const,probReal_univ,one_smul]
  have := (div_le_one j0).2 b
  change _ ≤ (∫ x, ph n x ∂nu)+Real.log j
  linarith

/-- **Theorem R(a)**: a lower bound of the mean along a sequence bounds 𝔟 from below. -/
theorem theorem_R_bound (σ : ℤ) {c : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, c*n ≤ ∫ x, Real.log (tau σ n 1 x) ∂nu) : c ≤ bal*Real.log 2 := by
  refine ge_of_tendsto_of_frequently proposition_six.2.2.2.2.2
    ((h.and_eventually (eventually_gt_atTop 0)).mono ?_)
  rintro n ⟨k,p⟩
  have := (theorem_R_a σ n le_rfl).2
  rw [Nat.cast_one,Real.log_one,add_zero] at this
  rw [le_div_iff₀ (Nat.cast_pos.2 p)]; linarith

/-- **Theorem R(a)**: 𝔟 ≥ limsup (1/n)𝔼 log τ_n. -/
theorem theorem_R_limsup (σ : ℤ) :
    limsup (fun n : ℕ => (∫ x, Real.log (tau σ n 1 x) ∂nu)/n) atTop ≤ bal*Real.log 2 := by
  by_contra c
  obtain ⟨d,a,b⟩ := exists_between (not_le.1 c)
  have f := limsup_freq (fun n => div_nonneg (integral_nonneg fun x => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg n)) b
  exact absurd (theorem_R_bound σ ((f.and_eventually (eventually_gt_atTop 0)).mono fun n h =>
    ((lt_div_iff₀ (Nat.cast_pos.2 h.2)).1 h.1).le)) (not_le.2 a)

/-- **Theorem R(a)** for 𝔟 = 0: (1/n)log τ_{n,j} → 0 in probability. -/
theorem theorem_R_zero (h : bal = 0) (σ : ℤ) {j : ℕ} (hj : 1 ≤ j) {ε : ℝ} (e : 0 < ε) :
    Tendsto (fun n : ℕ => nu.real {x | ε ≤ Real.log (tau σ n j x)/n}) atTop (𝓝 0) := by
  refine mean_prob (fun n => .of_forall fun x => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg n))
    (fun n => (theorem_R_a σ n hj).1.div_const _) ?_ e
  have t := proposition_six.2.2.2.2.2.add (tendsto_const_div_atTop_nhds_zero_nat (Real.log j))
  rw [h,zero_mul,zero_add] at t
  refine squeeze_zero (fun n => integral_nonneg fun x => div_nonneg (Real.log_natCast_nonneg _)
    (Nat.cast_nonneg n)) (fun n => ?_) t
  rw [integral_div,← add_div]
  exact div_le_div_of_nonneg_right (theorem_R_a σ n hj).2 (Nat.cast_nonneg n)

/-- **Theorem R(b)**: late returns, for infinitely many n with probability at least c₀. -/
theorem theorem_R_b (σ : ℤ) {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (h : ∃ᶠ n : ℕ in atTop, c ≤ nu.real {x | Real.exp (γ*n) < tau σ n 1 x}) :
    c*γ/Real.log 2 ≤ bal ∧ 0 < bal ∧ ∃ η, Gd η ∧ η.map cpl = η := by
  have l : 0 < Real.log 2 := Real.log_pos one_lt_two
  have b : c*γ ≤ bal*Real.log 2 := by
    refine theorem_R_bound σ (h.mono fun n k => ?_)
    have m := mul_meas_ge_le_integral_of_nonneg (μ := nu) (f := fun x => Real.log (tau σ n 1 x))
      (.of_forall fun x => Real.log_natCast_nonneg _) (theorem_R_a σ n le_rfl).1 (γ*n)
    have s : nu.real {x | Real.exp (γ*n) < tau σ n 1 x} ≤ nu.real {x | γ*n ≤ Real.log (tau σ n 1 x)} :=
      measureReal_mono fun x a => ((Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans a)).2 a).le
    have g : 0 ≤ γ*n := by positivity
    have := mul_le_mul_of_nonneg_left (k.trans s) g
    linarith
  have p : 0 < bal := pos_of_mul_pos_left ((mul_pos hc hγ).trans_le b) l.le
  exact ⟨(div_le_iff₀ l).2 b,p,bal_exists p⟩

end Kol.Sr
#print axioms Kol.Sr.theorem_R_limsup
#print axioms Kol.Sr.theorem_R_zero
#print axioms Kol.Sr.theorem_R_b
