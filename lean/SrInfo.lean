import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! short-returns, Section 5: conditional entropy of functions with finitely many values, as the
mean of −log of a conditional probability (natural logarithms). -/
namespace Kol.Sr
open MeasureTheory Set

variable {Ω ι κ τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Ω → ι} {d : Ω → κ} {e : Ω → τ}

/-- A function with finitely many values and measurable fibres. -/
structure Fm (c : Ω → ι) : Prop where
  fin : (range c).Finite
  meas : ∀ i, MeasurableSet {y | c y = i}

lemma Fm.set (h : Fm c) (s : Set ι) : MeasurableSet {y | c y ∈ s} := by
  have : {y | c y ∈ s} = ⋃ i ∈ range c ∩ s, {y | c y = i} := by
    ext y
    simp only [Set.mem_iUnion,exists_prop,Set.mem_ofPred_eq,Set.mem_inter_iff]
    exact ⟨fun a => ⟨c y,⟨⟨y,rfl⟩,a⟩,rfl⟩,fun ⟨i,a,b⟩ => b ▸ a.2⟩
  rw [this]
  exact .biUnion (h.fin.inter_of_left _).countable fun i _ => h.meas i

lemma Fm.comp (h : Fm c) (g : ι → κ) : Fm fun x => g (c x) where
  fin := (h.fin.image g).subset (by rintro _ ⟨x,rfl⟩; exact ⟨c x,⟨x,rfl⟩,rfl⟩)
  meas k := h.set {i | g i = k}

lemma Fm.pair (h : Fm c) (k : Fm d) : Fm fun x => (c x,d x) where
  fin := (h.fin.prod k.fin).subset (by rintro _ ⟨x,rfl⟩; exact ⟨⟨x,rfl⟩,⟨x,rfl⟩⟩)
  meas := by
    rintro ⟨i,j⟩
    have : {y | (c y,d y) = (i,j)} = {y | c y = i} ∩ {y | d y = j} := by
      ext y; exact Prod.mk_inj
    rw [this]; exact (h.meas i).inter (k.meas j)

lemma Fm.const (a : ι) : Fm fun _ : Ω => a where
  fin := (Set.finite_singleton a).subset (by rintro _ ⟨x,rfl⟩; rfl)
  meas _ := .const _

lemma Fm.measurable (h : Fm c) (f : ι → ℝ) : Measurable fun x => f (c x) :=
  fun s _ => h.set (f ⁻¹' s)

lemma Fm.integrable [IsFiniteMeasure μ] (h : Fm c) (f : ι → ℝ) : Integrable (fun x => f (c x)) μ := by
  obtain ⟨C,hC⟩ := (h.fin.image fun i => |f i|).bddAbove
  exact .of_bound (h.measurable f).aestronglyMeasurable C
    (.of_forall fun x => hC ⟨c x,⟨x,rfl⟩,rfl⟩)

lemma Fm.int_eq [IsFiniteMeasure μ] (h : Fm c) {S : Finset ι} (hS : ∀ x, c x ∈ S) (f : ι → ℝ) :
    ∫ x, f (c x) ∂μ = ∑ i ∈ S, μ.real {y | c y = i}*f i := by
  classical
  have a : (fun x => f (c x)) = fun x => ∑ i ∈ S, {y | c y = i}.indicator (fun _ => f i) x := by
    funext x
    rw [Finset.sum_eq_single_of_mem (c x) (hS x)]
    · rw [indicator_of_mem]; rfl
    · intro y _ hy; rw [indicator_of_notMem]; exact fun k => hy k.symm
  rw [a,integral_finsetSum _ fun i _ => (integrable_const _).indicator (h.meas i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator (h.meas i),setIntegral_const,smul_eq_mul]

/-- The masses of the fibres inside a set add up. -/
lemma Fm.sum_mass [IsFiniteMeasure μ] (h : Fm c) {S : Finset ι} (hS : ∀ x, c x ∈ S) (T : Set Ω) :
    ∑ i ∈ S, μ.real (T ∩ {y | c y = i}) = μ.real T := by
  have a := sum_measureReal_preimage_singleton (μ := μ.restrict T) S (f := c) fun i _ => h.meas i
  have b : c ⁻¹' (S : Set ι) = univ := by ext x; simp [hS]
  rw [b,measureReal_restrict_apply MeasurableSet.univ,univ_inter] at a
  rw [← a]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = (μ.restrict T).real {y | c y = i}
  rw [measureReal_restrict_apply (h.meas i),inter_comm]

/-- The mass of the fibre of a point. -/
noncomputable def ms (μ : Measure Ω) (c : Ω → ι) (x : Ω) : ℝ := μ.real {y | c y = c x}

lemma ms_nonneg (x : Ω) : 0 ≤ ms μ c x := measureReal_nonneg

lemma ms_pos [IsFiniteMeasure μ] (h : Fm c) : ∀ᵐ x ∂μ, 0 < ms μ c x := by
  have : ∀ᵐ x ∂μ, ∀ i ∈ range c, c x = i → 0 < μ.real {y | c y = i} := by
    refine (ae_ball_iff h.fin.countable).2 fun i _ => ?_
    by_cases z : μ {y | c y = i} = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 z] with x a b using absurd b a
    · exact .of_forall fun x _ => ENNReal.toReal_pos z (measure_ne_top _ _)
  filter_upwards [this] with x a using a _ ⟨x,rfl⟩ rfl

lemma ms_le [IsFiniteMeasure μ] {x : Ω} (h : ∀ y, c y = c x → d y = d x) : ms μ c x ≤ ms μ d x :=
  measureReal_mono h (measure_ne_top _ _)

lemma ms_congr {X : Set Ω} (hX : ∀ᵐ x ∂μ, x ∈ X) (h : ∀ x ∈ X, ∀ y ∈ X, c y = c x ↔ d y = d x) :
    ∀ᵐ x ∂μ, ms μ c x = ms μ d x := by
  filter_upwards [hX] with x a
  refine measureReal_congr ?_
  filter_upwards [hX] with y b
  exact h x a y b

/-- **Gibbs' inequality.** -/
theorem gibbs [IsProbabilityMeasure μ] (h : Fm c) {q : ι → ℝ} (q0 : ∀ i, 0 ≤ q i) {S : Finset ι}
    (hS : ∀ x, c x ∈ S) (q1 : ∑ i ∈ S, q i ≤ 1) (qp : ∀ᵐ x ∂μ, 0 < q (c x)) :
    ∫ x, -Real.log (ms μ c x) ∂μ ≤ ∫ x, -Real.log (q (c x)) ∂μ := by
  have a := h.int_eq (μ := μ) hS fun i => -Real.log (μ.real {y | c y = i})
  have b := h.int_eq (μ := μ) hS fun i => -Real.log (q i)
  have m := h.sum_mass (μ := μ) hS univ
  simp only [univ_inter,probReal_univ] at m
  change ∫ x, -Real.log (μ.real {y | c y = c x}) ∂μ ≤ _
  rw [a,b]
  have t : ∀ i ∈ S, μ.real {y | c y = i}*(-Real.log (μ.real {y | c y = i})) ≤
      μ.real {y | c y = i}*(-Real.log (q i))+(q i-μ.real {y | c y = i}) := fun i _ => by
    rcases (measureReal_nonneg (μ := μ) (s := {y | c y = i})).eq_or_lt with z | z
    · rw [← z]; simpa using q0 i
    · have : 0 < q i := by
        by_contra n
        have : μ {y | c y = i} = 0 := by
          refine measure_mono_null (fun y (k : c y = i) => ?_) qp
          change ¬ 0 < q (c y)
          rw [k]; exact n
        rw [measureReal_def,this] at z
        exact absurd z (by simp)
      have l := Real.log_le_sub_one_of_pos (div_pos this z)
      rw [Real.log_div this.ne' z.ne'] at l
      have := mul_le_mul_of_nonneg_left l z.le
      have r : μ.real {y | c y = i}*(q i/μ.real {y | c y = i}-1) = q i-μ.real {y | c y = i} := by
        field_simp
      rw [r] at this
      linarith
  have := Finset.sum_le_sum t
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,m] at this
  linarith

/-- The conditional entropy H(c | d). -/
noncomputable def Hc (μ : Measure Ω) (c : Ω → ι) (d : Ω → κ) : ℝ :=
  ∫ x, -Real.log (ms μ (fun y => (c y,d y)) x/ms μ d x) ∂μ

lemma ms_integrable [IsFiniteMeasure μ] (h : Fm c) : Integrable (fun x => Real.log (ms μ c x)) μ :=
  h.integrable fun i => Real.log (μ.real {y | c y = i})

lemma Hc_eq [IsFiniteMeasure μ] (h : Fm c) (k : Fm d) :
    Hc μ c d = ∫ x, -Real.log (ms μ (fun y => (c y,d y)) x) ∂μ-∫ x, -Real.log (ms μ d x) ∂μ := by
  have i1 : Integrable (fun x => -Real.log (ms μ (fun y => (c y,d y)) x)) μ := (ms_integrable (h.pair k)).neg
  have i2 : Integrable (fun x => -Real.log (ms μ d x)) μ := (ms_integrable k).neg
  rw [← integral_sub i1 i2]
  refine integral_congr_ae ?_
  filter_upwards [ms_pos (μ := μ) (h.pair k),ms_pos (μ := μ) k] with x a b
  rw [Real.log_div a.ne' b.ne']; ring

lemma Hc_nonneg [IsFiniteMeasure μ] : 0 ≤ Hc μ c d :=
  integral_nonneg fun _ => neg_nonneg.2 (Real.log_nonpos (div_nonneg (ms_nonneg _) (ms_nonneg _))
    (div_le_one_of_le₀ (ms_le fun _ a => (Prod.mk_inj.1 a).2) (ms_nonneg _)))

/-- Gibbs' inequality for a conditional law. -/
theorem cond_gibbs [IsProbabilityMeasure μ] (h : Fm c) (k : Fm d) {s : ι → κ → ℝ}
    (s0 : ∀ i j, 0 ≤ s i j) {S : Finset ι} (hS : ∀ x, c x ∈ S) (s1 : ∀ j, ∑ i ∈ S, s i j ≤ 1)
    (sp : ∀ᵐ x ∂μ, 0 < s (c x) (d x)) : Hc μ c d ≤ ∫ x, -Real.log (s (c x) (d x)) ∂μ := by
  classical
  let K := k.fin.toFinset
  have hK : ∀ x, d x ∈ K := fun x => k.fin.mem_toFinset.2 ⟨x,rfl⟩
  have g := gibbs (μ := μ) (h.pair k) (q := fun p => μ.real {y | d y = p.2}*s p.1 p.2)
    (fun p => mul_nonneg measureReal_nonneg (s0 _ _)) (S := S ×ˢ K)
    (fun x => Finset.mk_mem_product (hS x) (hK x)) (by
      rw [Finset.sum_product_right]
      have m := k.sum_mass (μ := μ) hK univ
      simp only [univ_inter,probReal_univ] at m
      rw [← m]
      refine Finset.sum_le_sum fun j _ => ?_
      change ∑ i ∈ S, μ.real {y | d y = j}*s i j ≤ _
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right measureReal_nonneg (s1 j))
    (by filter_upwards [sp,ms_pos (μ := μ) k] with x a b using mul_pos b a)
  have i1 : Integrable (fun x => -Real.log (ms μ d x)) μ := (ms_integrable k).neg
  have i2 : Integrable (fun x => -Real.log (s (c x) (d x))) μ :=
    (h.pair k).integrable fun p => -Real.log (s p.1 p.2)
  have t : ∫ x, -Real.log (μ.real {y | d y = d x}*s (c x) (d x)) ∂μ =
      ∫ x, -Real.log (ms μ d x) ∂μ+∫ x, -Real.log (s (c x) (d x)) ∂μ := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae ?_
    filter_upwards [sp,ms_pos (μ := μ) k] with x a b
    change -Real.log (ms μ d x*_) = _
    rw [Real.log_mul b.ne' a.ne']; ring
  rw [Hc_eq h k]
  change _ ≤ ∫ x, -Real.log (μ.real {y | d y = d x}*s (c x) (d x)) ∂μ at g
  linarith

/-- Conditional entropy is at most the logarithm of the number of values. -/
theorem Hc_le_log [IsProbabilityMeasure μ] (h : Fm c) (k : Fm d) {S : Finset ι} (hS : ∀ x, c x ∈ S) :
    Hc μ c d ≤ Real.log S.card := by
  have ne : Nonempty Ω := by
    by_contra n
    rw [not_nonempty_iff] at n
    have := measure_univ (μ := μ)
    rw [univ_eq_empty_iff.2 n,measure_empty] at this
    exact zero_ne_one this
  have p : (0:ℝ) < S.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_,hS ne.some⟩)
  have := cond_gibbs (μ := μ) h k (s := fun _ _ => (S.card:ℝ)⁻¹) (fun _ _ => (inv_pos.2 p).le) hS
    (fun _ => by rw [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ p.ne'])
    (.of_forall fun _ => inv_pos.2 p)
  simpa using this

/-- More knowledge gives less entropy. -/
theorem Hc_mono [IsProbabilityMeasure μ] (h : Fm c) (k : Fm d) (l : Fm e) :
    Hc μ c (fun x => (d x,e x)) ≤ Hc μ c d := by
  classical
  let S := h.fin.toFinset
  have hS : ∀ x, c x ∈ S := fun x => h.fin.mem_toFinset.2 ⟨x,rfl⟩
  refine cond_gibbs (μ := μ) h (k.pair l)
    (s := fun i p => μ.real {y | (c y,d y) = (i,p.1)}/μ.real {y | d y = p.1})
    (fun _ _ => div_nonneg measureReal_nonneg measureReal_nonneg) hS (fun p => ?_) ?_
  · rw [← Finset.sum_div]
    have m := h.sum_mass (μ := μ) hS {y | d y = p.1}
    have : ∑ i ∈ S, μ.real {y | (c y,d y) = (i,p.1)} = μ.real {y | d y = p.1} := by
      rw [← m]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; ext y
      exact Prod.mk_inj.trans and_comm
    rw [this]; exact div_self_le_one _
  · filter_upwards [ms_pos (μ := μ) (h.pair k),ms_pos (μ := μ) k] with x a b using div_pos a b

/-- The chain rule. -/
theorem Hc_chain [IsFiniteMeasure μ] (h : Fm c) (k : Fm d) (l : Fm e) :
    Hc μ (fun x => (c x,d x)) e = Hc μ d e+Hc μ c (fun x => (d x,e x)) := by
  rw [Hc_eq (h.pair k) l,Hc_eq k l,Hc_eq h (k.pair l)]
  have : ∀ x, ms μ (fun y => ((c y,d y),e y)) x = ms μ (fun y => (c y,d y,e y)) x := fun x => by
    unfold ms; congr 1; ext y; simp only [Set.mem_ofPred_eq,Prod.mk_inj,and_assoc]
  simp only [this]; ring

/-- Entropies depend only on the fibres, up to null sets. -/
lemma Hc_congr {ι' κ' : Type*} {c' : Ω → ι'} {d' : Ω → κ'} {X : Set Ω} (hX : ∀ᵐ x ∂μ, x ∈ X)
    (h1 : ∀ x ∈ X, ∀ y ∈ X, (c y,d y) = (c x,d x) ↔ (c' y,d' y) = (c' x,d' x))
    (h2 : ∀ x ∈ X, ∀ y ∈ X, d y = d x ↔ d' y = d' x) : Hc μ c d = Hc μ c' d' := by
  refine integral_congr_ae ?_
  filter_upwards [ms_congr (μ := μ) (c := fun y => (c y,d y)) (d := fun y => (c' y,d' y)) hX h1,
    ms_congr (μ := μ) hX h2] with x a b
  rw [a,b]

end Kol.Sr
#print axioms Kol.Sr.Hc_chain
#print axioms Kol.Sr.Hc_mono
