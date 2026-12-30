import MtHaar
import DkTree

/-!
# structure/matched-counts, §3: one step, formulas (6) and (7)

Functions of the signs on the levels below j are orthogonal to the signs on level j. For a sum
Σ c_v s_v over vertices of level j, with coefficients that depend on lower levels only, the second
moment is at most 2^b times the sum of the squares of the coefficients.
-/

namespace Kol.Mt
open List hiding cons
open Set MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s : Ω → List Bool → Bool} {b : ℕ}

/-- f depends on the signs on the levels below j only. -/
def Dp (s : Ω → List Bool → Bool) (j : ℕ) {α : Type*} (f : Ω → α) : Prop :=
  ∀ ω ω', (∀ w : List Bool, w.length < j → s ω w = s ω' w) → f ω = f ω'

omit [MeasurableSpace Ω] in
lemma Dp.mono {j k : ℕ} (h : j ≤ k) {α : Type*} {f : Ω → α} (hf : Dp s j f) : Dp s k f :=
  fun ω ω' q => hf ω ω' fun w hw => q w (by omega)
omit [MeasurableSpace Ω] in
lemma Dp.comp {j : ℕ} {α β : Type*} {f : Ω → α} (hf : Dp s j f) (F : α → β) :
    Dp s j fun ω => F (f ω) := fun ω ω' q => congrArg F (hf ω ω' q)
omit [MeasurableSpace Ω] in
lemma Dp.comp₂ {j : ℕ} {α β γ : Type*} {f : Ω → α} {g : Ω → β} (hf : Dp s j f) (hg : Dp s j g)
    (F : α → β → γ) : Dp s j fun ω => F (f ω) (g ω) :=
  fun ω ω' q => congrArg₂ F (hf ω ω' q) (hg ω ω' q)
omit [MeasurableSpace Ω] in
lemma Dp.sum {j : ℕ} {ι : Type*} (I : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ I, Dp s j (f i)) :
    Dp s j fun ω => ∑ i ∈ I, f i ω :=
  fun ω ω' q => Finset.sum_congr rfl fun i hi => hf i hi ω ω' q
omit [MeasurableSpace Ω] in
lemma Dp.const {j : ℕ} {α : Type*} (c : α) : Dp s j fun _ => c := fun _ _ _ => rfl

instance (j : ℕ) : Finite {w : List Bool // w.length < j} :=
  (List.finite_length_lt Bool j).to_subtype

omit [IsProbabilityMeasure μ] in
/-- Such a function takes finitely many values and is measurable. -/
lemma Dp.fin (h : Sgn b μ s) {j : ℕ} {f : Ω → ℝ} (hf : Dp s j f) :
    Measurable f ∧ ∃ C, ∀ ω, |f ω| ≤ C := by
  let k : Ω → ({w : List Bool // w.length < j} → Bool) := fun ω w => s ω w
  have hk : Measurable k := Measurable.of_eval fun w => h.meas w
  have ff : Function.FactorsThrough f k := fun ω ω' q => hf ω ω' fun w hw => congrFun q ⟨w,hw⟩
  have e : f = Function.extend k f 0 ∘ k := (funext fun ω => (ff.extend_apply 0 ω).symm)
  refine ⟨?_,?_⟩
  · rw [e]; exact (measurable_of_finite _).comp hk
  · obtain ⟨C,hC⟩ := (Set.finite_range fun x => |Function.extend k f 0 x|).bddAbove
    exact ⟨C,fun ω => by rw [e]; exact hC ⟨k ω,rfl⟩⟩

lemma Dp.int (h : Sgn b μ s) {j : ℕ} {f : Ω → ℝ} (hf : Dp s j f) : Integrable f μ := by
  obtain ⟨m,C,hC⟩ := hf.fin h
  exact Integrable.of_bound m.aestronglyMeasurable C (ae_of_all _ hC)

/-- The sign of a bit: 1 for false, -1 for true. -/
def ei (x : Bool) : ℝ := if x then -1 else 1
lemma ei_not (x : Bool) : ei (!x) = -ei x := by cases x <;> simp [ei]
lemma ei_sq (x : Bool) : ei x*ei x = 1 := by cases x <;> simp [ei]
lemma abs_ei (x : Bool) : |ei x| = 1 := by cases x <;> simp [ei]

omit [MeasurableSpace Ω] in
lemma Dp_ei (v : List Bool) : Dp s (v.length+1) fun ω => ei (s ω v) :=
  fun _ _ q => congrArg ei (q v (by omega))

omit [IsProbabilityMeasure μ] in
/-- A change of variables that changes the sign of a function: the integral is 0. -/
lemma int_zero {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Measurable f)
    (h : ∀ ω, f (T ω) = -f ω) : ∫ ω, f ω ∂μ = 0 := by
  have a : ∫ ω, f ω ∂μ = ∫ ω, f (T ω) ∂μ := by
    conv_lhs => rw [← hT.map_eq]
    exact integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable
  have : ∫ ω, f (T ω) ∂μ = -∫ ω, f ω ∂μ := by simp_rw [h]; exact integral_neg _
  linarith

omit [IsProbabilityMeasure μ] in
/-- The signs on level j are centred, given the lower levels. -/
lemma mean_zero (h : Sgn b μ s) (v : List Bool) {f : Ω → ℝ} (hf : Dp s v.length f) :
    ∫ ω, f ω*ei (s ω v) ∂μ = 0 := by
  obtain ⟨T,hT,h1,h2⟩ := h.one v
  refine int_zero hT (((hf.mono (Nat.le_succ _)).comp₂ (Dp_ei v) (· * ·)).fin h).1 fun ω => ?_
  rw [hf (T ω) ω (h1 ω),h2,ei_not,mul_neg]

omit [IsProbabilityMeasure μ] in
/-- Signs of different classes are uncorrelated, given the lower levels. -/
lemma cov_zero (h : Sgn b μ s) {v w : List Bool} (l : v.length = w.length)
    (q : v.take (v.length-b) ≠ w.take (v.length-b)) {f : Ω → ℝ} (hf : Dp s v.length f) :
    ∫ ω, f ω*(ei (s ω v)*ei (s ω w)) ∂μ = 0 := by
  obtain ⟨T,hT,h1,h2,h3⟩ := h.two v w l q
  have dw : Dp s (v.length+1) fun ω => ei (s ω w) := by rw [l]; exact Dp_ei w
  refine int_zero hT (((hf.mono (Nat.le_succ _)).comp₂ ((Dp_ei v).comp₂ dw (· * ·))
    (· * ·)).fin h).1 fun ω => ?_
  rw [hf (T ω) ω (h1 ω),h2,h3,ei_not]; ring

/-- A class has at most 2^b elements. -/
lemma class_card {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → List Bool}
    (hV : Function.Injective V) {j : ℕ} (hl : ∀ i, (V i).length = j) (i : ι) :
    (Finset.univ.filter fun k => (V k).take (j-b) = (V i).take (j-b)).card ≤ 2^b := by
  have : (Finset.univ.filter fun k => (V k).take (j-b) = (V i).take (j-b)).card ≤
      (Finset.univ : Finset (Fin b → Bool)).card := by
    refine Finset.card_le_card_of_injOn (fun k x => ((V k).drop (j-b)).getD x false)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun k hk m hm q => hV ?_
    have hk := (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2
    have hm := (Finset.mem_filter.1 (Finset.mem_coe.1 hm)).2
    rw [← List.take_append_drop (j-b) (V k),← List.take_append_drop (j-b) (V m),hk,hm]
    congr 1
    refine List.ext_getElem (by simp [hl]) fun x h1 h2 => ?_
    have h1' := h1
    rw [List.length_drop,hl] at h1'
    have := congrFun q ⟨x,by omega⟩
    beta_reduce at this
    rwa [List.getD_eq_getElem _ _ h1,List.getD_eq_getElem _ _ h2] at this
  simpa using this

/-- **(7)**: the second moment of Σ c_i s_{V i}. -/
theorem quad (h : Sgn b μ s) {ι : Type*} [Fintype ι] {V : ι → List Bool}
    (hV : Function.Injective V) {j : ℕ} (hl : ∀ i, (V i).length = j) {c : ι → Ω → ℝ}
    (hc : ∀ i, Dp s j (c i)) {F : Ω → ℝ} (hF : Dp s j F) (F0 : ∀ ω, 0 ≤ F ω) :
    ∫ ω, F ω*(∑ i, c i ω*ei (s ω (V i)))^2 ∂μ ≤ 2^b*∫ ω, F ω*∑ i, c i ω^2 ∂μ := by
  classical
  have dV : ∀ i, Dp s (j+1) fun ω => ei (s ω (V i)) := fun i => by rw [← hl i]; exact Dp_ei _
  have dc : ∀ i k, Dp s j fun ω => F ω*(c i ω*c k ω) := fun i k =>
    hF.comp₂ ((hc i).comp₂ (hc k) (· * ·)) (· * ·)
  have dq : ∀ i k, Dp s j fun ω => F ω*((c i ω^2+c k ω^2)/2) := fun i k =>
    hF.comp₂ ((hc i).comp₂ (hc k) fun x y => (x^2+y^2)/2) (· * ·)
  let D : ι → ι → Prop := fun i k => (V k).take (j-b) = (V i).take (j-b)
  have e1 : ∀ ω, F ω*(∑ i, c i ω*ei (s ω (V i)))^2 =
      ∑ i, ∑ k, F ω*(c i ω*c k ω)*(ei (s ω (V i))*ei (s ω (V k))) := fun ω => by
    rw [sq,Finset.sum_mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have I : ∀ i k, Integrable (fun ω => F ω*(c i ω*c k ω)*(ei (s ω (V i))*ei (s ω (V k)))) μ :=
    fun i k => (((dc i k).mono (Nat.le_succ j)).comp₂ ((dV i).comp₂ (dV k) (· * ·)) (· * ·)).int h
  have e2 : ∫ ω, F ω*(∑ i, c i ω*ei (s ω (V i)))^2 ∂μ =
      ∑ i, ∑ k, ∫ ω, F ω*(c i ω*c k ω)*(ei (s ω (V i))*ei (s ω (V k))) ∂μ := by
    simp_rw [e1]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => I i k]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun k _ => I i k
  have term : ∀ i k, ∫ ω, F ω*(c i ω*c k ω)*(ei (s ω (V i))*ei (s ω (V k))) ∂μ ≤
      if D i k then ∫ ω, F ω*((c i ω^2+c k ω^2)/2) ∂μ else 0 := fun i k => by
    by_cases q : D i k
    · rw [ite_eq_left q]
      refine integral_mono (I i k) ((dq i k).int h) fun ω => ?_
      have a : ei (s ω (V i))*ei (s ω (V k)) = 1 ∨ ei (s ω (V i))*ei (s ω (V k)) = -1 := by
        cases s ω (V i) <;> cases s ω (V k) <;> simp [ei]
      have := F0 ω
      beta_reduce
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ this
      rcases a with a | a <;> rw [a]
      · nlinarith [sq_nonneg (c i ω-c k ω)]
      · nlinarith [sq_nonneg (c i ω+c k ω)]
    · rw [ite_eq_right q]
      refine (cov_zero h ((hl i).trans (hl k).symm) ?_ ?_).le
      · rw [hl i]; exact fun z => q z.symm
      · rw [hl i]; exact dc i k
  let A : ι → ℝ := fun i => ∫ ω, F ω*c i ω^2 ∂μ
  have IA : ∀ i, Integrable (fun ω => F ω*c i ω^2) μ := fun i =>
    (hF.comp₂ (hc i) fun x y => x*y^2).int h
  have A0 : ∀ i, 0 ≤ A i := fun i => integral_nonneg fun ω => mul_nonneg (F0 ω) (sq_nonneg _)
  have half : ∀ i k, ∫ ω, F ω*((c i ω^2+c k ω^2)/2) ∂μ = A i/2+A k/2 := fun i k => by
    have : ∀ ω, F ω*((c i ω^2+c k ω^2)/2) = F ω*c i ω^2/2+F ω*c k ω^2/2 := fun ω => by ring
    simp_rw [this]
    rw [integral_add ((IA i).div_const 2) ((IA k).div_const 2),integral_div,integral_div]
  have cnt : ∀ i, ∑ k, (if D i k then A i/2 else 0) ≤ 2^b*(A i/2) := fun i => by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith [A0 i])
    exact_mod_cast class_card (b := b) hV hl i
  have cnt' : ∀ k, ∑ i, (if D i k then A k/2 else 0) ≤ 2^b*(A k/2) := fun k => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (cnt k)
    have : D i k ↔ D k i := eq_comm
    by_cases q : D i k
    · rw [ite_eq_left q,ite_eq_left (this.1 q)]
    · rw [ite_eq_right q,ite_eq_right fun z => q (this.2 z)]
  calc _ ≤ ∑ i, ∑ k, (if D i k then A i/2+A k/2 else 0) := by
        rw [e2]
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
          have := term i k; rwa [half] at this
    _ = ∑ i, ∑ k, (if D i k then A i/2 else 0)+∑ k, ∑ i, (if D i k then A k/2 else 0) := by
        rw [Finset.sum_comm (f := fun k i => if D i k then A k/2 else 0),← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases q : D i k
        · simp only [ite_eq_left q]
        · simp only [ite_eq_right q,add_zero]
    _ ≤ ∑ i, 2^b*(A i/2)+∑ k, 2^b*(A k/2) :=
        add_le_add (Finset.sum_le_sum fun i _ => cnt i) (Finset.sum_le_sum fun k _ => cnt' k)
    _ = 2^b*∑ i, A i := by
        rw [← Finset.mul_sum,← Finset.sum_div]; ring
    _ = _ := by
        congr 1
        rw [← integral_finsetSum _ fun i _ => IA i]
        simp_rw [Finset.mul_sum]

/-- The linear term vanishes. -/
theorem lin_zero (h : Sgn b μ s) {ι : Type*} [Fintype ι] {V : ι → List Bool}
    {j : ℕ} (hl : ∀ i, (V i).length = j) {c : ι → Ω → ℝ}
    (hc : ∀ i, Dp s j (c i)) {F : Ω → ℝ} (hF : Dp s j F) :
    ∫ ω, F ω*∑ i, c i ω*ei (s ω (V i)) ∂μ = 0 := by
  have dV : ∀ i, Dp s (j+1) fun ω => ei (s ω (V i)) := fun i => by rw [← hl i]; exact Dp_ei _
  have e : ∀ ω, F ω*∑ i, c i ω*ei (s ω (V i)) = ∑ i, F ω*c i ω*ei (s ω (V i)) := fun ω => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  have dc : ∀ i, Dp s j fun ω => F ω*c i ω := fun i => hF.comp₂ (hc i) (· * ·)
  rw [integral_finsetSum _ fun i _ => (((dc i).mono (Nat.le_succ j)).comp₂ (dV i) (· * ·)).int h]
  exact Finset.sum_eq_zero fun i _ => mean_zero h _ (by rw [hl i]; exact dc i)

#print axioms quad
#print axioms lin_zero
end Kol.Mt
