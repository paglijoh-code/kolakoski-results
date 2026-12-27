import LlMain
import FLMass

/-! limit-laws, Section 5.2: the component law of the derivatives, (5.1) and (5.2). -/
namespace Kol.Ll
open Set MeasureTheory Filter Topology ProbabilityTheory Kol.TT Kol.TZ Kol.FG
open Kol.FL (Law Gd law_eq measurable_mb measurable_Palm)
open Kol.FS (law_MX Freq)
open scoped Classical ENNReal

variable {μ ξ : Law} {b φ : ℝ}

/-- The component law of μ, a probability on laws. -/
noncomputable def cl (μ : Law) : Measure Law :=
  if _h : IsFiniteMeasure μ then μ.map (cK μ) else 0

lemma cl_eq (μ : Law) [h : IsFiniteMeasure μ] : cl μ = μ.map (cK μ) := dite_eq_left h

lemma lint_cl (μ : Law) [IsFiniteMeasure μ] {Φ : Law → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ξ, Φ ξ ∂cl μ = ∫⁻ x, Φ (cK μ x) ∂μ := by
  rw [cl_eq,lintegral_map hΦ (cK μ).measurable]

lemma mb_pos (ξ : Law) : 0 < mb ξ := by
  have : 0 ≤ freq ξ := measureReal_nonneg
  unfold mb; linarith

lemma Gd.it (g : Gd ξ) (n : ℕ) : Gd (Palm^[n] ξ) := by
  induction n with
  | zero => exact g
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.palm

/-- **(5.1)** as a statement on component laws: the derivative weights the image of a component ξ
by b(D̂μ)/b(D̂ξ). -/
theorem cl_step (hμ : μ ∈ MX) {Φ : Law → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ξ, Φ ξ ∂cl (Palm μ) =
      ∫⁻ ξ, ENNReal.ofReal (mb (Palm μ)/mb (Palm ξ))*Φ (Palm ξ) ∂cl μ := by
  have := MX.prob hμ
  have := MX.prob (MX.palm_mem hμ)
  obtain ⟨-,κ',hm,h2,h3,h4⟩ := palm_decomp hμ bind_cK (cK_ergodic hμ)
  let w : (ℤ → Bool) → ℝ≥0∞ := fun a => cK μ a Bs/μ Bs
  have hw : Measurable w := ((cK μ).measurable_coe measurableSet_Bs).div_const _
  have e := law_eq (MX.palm_mem hμ).2.1 h4 ((withDensity_absolutelyContinuous _ _).ae_le h3)
  have m1 : Measurable fun ξ : Law => ENNReal.ofReal (mb (Palm μ)/mb (Palm ξ))*Φ (Palm ξ) :=
    (measurable_const.div (measurable_mb.comp measurable_Palm)).ennreal_ofReal.mul
      (hΦ.comp measurable_Palm)
  have q : ∫⁻ a, Φ (κ' a) ∂μ.withDensity w = ∫⁻ a, w a*Φ (κ' a) ∂μ :=
    lintegral_withDensity_eq_lintegral_mul _ hw (hΦ.comp κ'.measurable)
  rw [lint_cl μ m1,cl_eq,← e,lintegral_map hΦ κ'.measurable]
  refine q.trans ?_
  refine lintegral_congr_ae ?_
  filter_upwards [h2,cK_mem hμ] with a b c
  have r : w a = ENNReal.ofReal (mb (Palm μ)/mb (Palm (cK μ a))) := by
    have f : w a ≠ ∞ := (ENNReal.div_lt_top (measure_ne_top _ _) (MX.Bs_pos hμ)).ne
    rw [← ENNReal.ofReal_toReal f]
    congr 1
    change (cK μ a Bs/μ Bs).toReal = _
    rw [ENNReal.toReal_div]
    change (cK μ a).real Bs/μ.real Bs = _
    have g (s t : ℝ) : s⁻¹/t⁻¹ = t/s := by rw [div_inv_eq_mul,mul_comm,div_eq_mul_inv]
    rw [Bs_real c,Bs_real hμ]
    exact g _ _
  change w a*Φ (κ' a) = _
  rw [r,b]

/-- The weight of a component after n derivatives. -/
noncomputable def Wt' (b : ℝ) (n : ℕ) (ξ : Law) : ℝ := ∏ i ∈ Finset.range n, b/mb (Palm^[i+1] ξ)

lemma measurable_it (n : ℕ) : Measurable (Palm^[n] : Law → Law) := measurable_Palm.iterate n

lemma measurable_W (b : ℝ) (n : ℕ) : Measurable (Wt' b n) :=
  Finset.measurable_fun_prod _ fun i _ =>
    measurable_const.div (measurable_mb.comp (measurable_it (i+1)))

lemma W_pos (b0 : 0 < b) (n : ℕ) (ξ : Law) : 0 < Wt' b n ξ :=
  Finset.prod_pos fun _ _ => div_pos b0 (mb_pos _)

lemma W_add (m n : ℕ) (ξ : Law) : Wt' b (m+n) ξ = Wt' b m ξ*Wt' b n (Palm^[m] ξ) := by
  unfold Wt'
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Function.iterate_add_apply,show m+i+1 = i+1+m by omega]

lemma W_per {p : ℕ} (h : Palm^[p] ξ = ξ) (n : ℕ) : Wt' b (n*p) ξ = Wt' b p ξ^n := by
  induction n with
  | zero => simp [Wt']
  | succ n ih =>
    have e : Palm^[n*p] ξ = ξ := Function.IsPeriodicPt.const_mul (show
      Function.IsPeriodicPt Palm p ξ from h) n
    rw [show (n+1)*p = n*p+p by ring,W_add,ih,e,pow_succ]

lemma W_cycle {p : ℕ} (h : Palm^[p] ξ = ξ) :
    Wt' b p ξ = b^p/∏ i ∈ Finset.range p, mb (Palm^[i] ξ) := by
  have e : ∏ i ∈ Finset.range p, mb (Palm^[i+1] ξ) = ∏ i ∈ Finset.range p, mb (Palm^[i] ξ) := by
    have s := Finset.prod_range_succ (fun i => mb (Palm^[i] ξ)) p
    rw [Finset.prod_range_succ',h] at s
    exact mul_right_cancel₀ (mb_pos ξ).ne' s
  unfold Wt'
  rw [Finset.prod_div_distrib,e,Finset.prod_const,Finset.card_range]

/-- μ and all its derivatives have the mean letter b. -/
def Flat (b : ℝ) (μ : Law) : Prop := μ ∈ MX ∧ ∀ i, mb (Palm^[i] μ) = b

lemma Flat.palm (h : Flat b μ) : Flat b (Palm μ) :=
  ⟨MX.palm_mem h.1,fun i => h.2 (i+1)⟩

lemma Flat.pos (h : Flat b μ) : 0 < b := h.2 0 ▸ mb_pos _

lemma flat_P (hf : Freq [true] φ) (h : μ ∈ PL) : Flat (1+φ) μ := by
  have p (i : ℕ) : Palm^[i] μ ∈ PL := by
    induction i with
    | zero => exact h
    | succ i ih => rw [Function.iterate_succ_apply']; exact palm_PL ih
  exact ⟨law_MX OM.Yh_sub_Xs (PL_law h),fun i => PL_mb hf (p i)⟩

/-- For (R) the derivative of λ is λ, if the letter 2 has a frequency. -/
lemma palm_R (hf : Freq [true] φ) (h : μ ∈ RA) : Palm μ = μ ∧ mb μ = 1+φ := by
  have M := law_MX OM.Yh_sub_Xs (RA_law h)
  have := MX.prob M
  have := MX.prob (MX.palm_mem M)
  have f0 := freq_nonneg hf
  have a (G : Set (ℤ → Bool)) := RA_freq hf h G
  have u : μ.real Bs = 1/(1+φ) := by
    have := a univ
    rw [measureReal_def,A_cyl .univ,preimage_univ,inter_univ] at this
    rw [probReal_univ] at this
    exact this
  have e : Palm μ = μ := by
    refine Measure.ext fun S hS => (measureReal_eq_measureReal_iff).1 ?_
    have s := a S
    rw [measureReal_def,A_cyl hS] at s
    rw [Palm_real μ hS,u]
    change _*μ.real (Bs ∩ Dz ⁻¹' S) = _
    change μ.real (Bs ∩ Dz ⁻¹' S) = _ at s
    rw [s]; field_simp
  refine ⟨e,?_⟩
  have := Bs_real M
  rw [e,u,one_div] at this
  exact (inv_injective this).symm

lemma flat_R (hf : Freq [true] φ) (h : μ ∈ RA) : Flat (1+φ) μ := by
  obtain ⟨e,m⟩ := palm_R hf h
  refine ⟨law_MX OM.Yh_sub_Xs (RA_law h),fun i => ?_⟩
  have : Palm^[i] μ = μ := Function.iterate_fixed e i
  rw [this,m]

lemma prod_shift {α : Type*} (f : α → ℝ) (T : α → α) (b : ℝ) (n : ℕ) (x : α) :
    ∏ i ∈ Finset.range (n+1), b/f (T^[i+1] x) =
      b/f (T x)*∏ i ∈ Finset.range n, b/f (T^[i+1] (T x)) := by
  rw [Finset.prod_range_succ',mul_comm]
  rfl

lemma point_aux {α : Type*} (Φ : α → ℝ≥0∞) (T : α → α) (w : ℕ → α → ℝ) (c : ℝ) (c0 : 0 ≤ c)
    (n : ℕ) (x : α) (e : w (n+1) x = c*w n (T x)) :
    ENNReal.ofReal c*(ENNReal.ofReal (w n (T x))*Φ (T^[n] (T x))) =
      ENNReal.ofReal (w (n+1) x)*Φ (T^[n+1] x) := by
  rw [e,ENNReal.ofReal_mul c0,Function.iterate_succ_apply,mul_assoc]

lemma W_point (b0 : 0 < b) (n : ℕ) (Φ : Law → ℝ≥0∞) (ξ : Law) :
    ENNReal.ofReal (b/mb (Palm ξ))*(ENNReal.ofReal (Wt' b n (Palm ξ))*Φ (Palm^[n] (Palm ξ))) =
      ENNReal.ofReal (Wt' b (n+1) ξ)*Φ (Palm^[n+1] ξ) :=
  point_aux Φ Palm (Wt' b) _ (div_pos b0 (mb_pos (Palm ξ))).le n ξ (prod_shift mb Palm b n ξ)

lemma measurable_WP (b : ℝ) (n : ℕ) {Φ : Law → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun ξ => ENNReal.ofReal (Wt' b n ξ)*Φ (Palm^[n] ξ) :=
  (measurable_W b n).ennreal_ofReal.mul (hΦ.comp (measurable_it n))

lemma cl_next (h : Flat b μ) (n : ℕ) {Φ : Law → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ξ, ENNReal.ofReal (Wt' b n ξ)*Φ (Palm^[n] ξ) ∂cl (Palm μ) =
      ∫⁻ ξ, ENNReal.ofReal (Wt' b (n+1) ξ)*Φ (Palm^[n+1] ξ) ∂cl μ := by
  have m : mb (Palm μ) = b := h.2 1
  rw [cl_step h.1 (measurable_WP b n hΦ),m]
  exact lintegral_congr fun ξ => W_point h.pos n Φ ξ

/-- **(5.2)**: the component law of the n-th derivative. -/
theorem cl_iter (n : ℕ) : ∀ {μ : Law}, Flat b μ → ∀ {Φ : Law → ℝ≥0∞}, Measurable Φ →
    ∫⁻ ξ, Φ ξ ∂cl (Palm^[n] μ) = ∫⁻ ξ, ENNReal.ofReal (Wt' b n ξ)*Φ (Palm^[n] ξ) ∂cl μ := by
  induction n with
  | zero => intro μ _ Φ _; simp [Wt']
  | succ n ih =>
    intro μ h Φ hΦ
    rw [Function.iterate_succ_apply,ih h.palm hΦ,cl_next h n hΦ]

/-- The weights have the total mass 1. -/
lemma W_total [IsFiniteMeasure μ] (h : Flat b μ) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (Wt' b n (cK μ x)) ∂μ = 1 := by
  have a := cl_iter n h (Φ := fun _ => 1) measurable_const
  simp only [mul_one] at a
  rw [lint_cl μ (measurable_W b n).ennreal_ofReal] at a
  rw [← a,lintegral_one]
  have g : Palm^[n] μ ∈ MX := MX.iterate_palm h.1 n
  have := MX.prob g
  rw [cl_eq,Measure.map_apply (cK _).measurable .univ]; simp

end Kol.Ll
#print axioms Kol.Ll.cl_iter
#print axioms Kol.Ll.W_total
