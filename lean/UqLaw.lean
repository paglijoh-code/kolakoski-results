import UqBase
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# structure/unique-or-repeated, §1: the law Q

A point of `Om` is a row x with the digits e 0, e 1, … of the marked sites of the rows below it, from the
nearest row on. The letter of the marked site of x is the letter above the digit e 0. `Q` makes the digits of x and
the digits e independent and uniform.

* `T`: one row up. `T_mp`: it preserves `Q`. `T_ergodic`: it is ergodic.
-/

namespace Kol.Uq
open MeasureTheory Set TT Dk FG
open TZ hiding lt
open scoped ENNReal

/-- The uniform law on the three digits. -/
noncomputable def un : Measure (Fin 3) := (3 : ℝ≥0∞)⁻¹ • Measure.count
instance : IsProbabilityMeasure un := ⟨by
  rw [un,smul_apply,Measure.count_univ,ENat.card_eq_coe_fintype_card,Fintype.card_fin,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

lemma un_one (d : Fin 3) : un {d} = 3⁻¹ := by
  rw [un,smul_apply,Measure.count_singleton,smul_eq_mul,mul_one]

/-- Digits going down. -/
abbrev De := ℕ → Fin 3
/-- The law of independent uniform digits. -/
noncomputable def du : Measure De := Measure.infinitePi fun _ => un
instance : IsProbabilityMeasure du := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

/-- Put a digit in front. -/
def cn (d : Fin 3) (e : De) : De
  | 0 => d
  | i+1 => e i
/-- Forget the first digit. -/
def sh (e : De) : De := fun i => e (i+1)

lemma cn_sh (e : De) : cn (e 0) (sh e) = e := by funext i; cases i <;> rfl
lemma sh_cn (d : Fin 3) (e : De) : sh (cn d e) = e := rfl
lemma measurable_cn2 : Measurable fun z : Fin 3 × De => cn z.1 z.2 := by
  refine Measurable.of_eval fun i => ?_
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd
lemma measurable_cn (d : Fin 3) : Measurable (cn d) :=
  measurable_cn2.comp (measurable_const.prodMk measurable_id)
lemma measurable_sh : Measurable sh := Measurable.of_eval fun i => measurable_pi_apply (i+1)

lemma du_cn : (un.prod du).map (fun z => cn z.1 z.2) = du := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  classical
  let t' (i : ℕ) : Set (Fin 3) := if i ∈ s then t i else univ
  have mt (i : ℕ) : MeasurableSet (t' i) := .of_discrete
  let n := s.sup id
  have hs : s ⊆ Finset.range (n+1) := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have e : (s : Set ℕ).pi t = (Finset.range (n+1) : Set ℕ).pi t' := by
    ext x
    simp only [mem_pi,Finset.mem_coe]
    constructor
    · intro h i _
      by_cases g : i ∈ s
      · simpa [t',g] using h i g
      · simp [t',g]
    · intro h i g
      simpa [t',g] using h i (hs g)
  have e2 : ∏ i ∈ s, un (t i) = ∏ i ∈ Finset.range (n+1), un (t' i) := by
    rw [← Finset.prod_subset hs (f := fun i => un (t' i)) (fun i _ g => by simp [t',g])]
    exact Finset.prod_congr rfl fun i g => by simp [t',g]
  have e3 : (fun z : Fin 3 × De => cn z.1 z.2) ⁻¹' (Finset.range (n+1) : Set ℕ).pi t' =
      t' 0 ×ˢ (Finset.range n : Set ℕ).pi fun i => t' (i+1) := by
    ext ⟨d,w⟩
    simp only [mem_preimage,mem_pi,Finset.mem_coe,Finset.mem_range,mem_prod]
    constructor
    · exact fun h => ⟨h 0 (by omega),fun i hi => h (i+1) (by omega)⟩
    · rintro ⟨h1,h2⟩ (_ | i) hi
      · exact h1
      · exact h2 i (by omega)
  rw [e,e2,Measure.map_apply measurable_cn2 (.pi (Finset.countable_toSet _) fun i _ => mt i),e3,
    Measure.prod_prod,du,Measure.infinitePi_pi _ fun i _ => mt _,Finset.prod_range_succ',mul_comm]

/-- The mass of a set of digit sequences, by the first digit. -/
lemma du_split {t : Set De} (ht : MeasurableSet t) :
    du.real t = ∑ d : Fin 3, 1/3*du.real (cn d ⁻¹' t) := by
  have : du t = ∑ d : Fin 3, 3⁻¹*du (cn d ⁻¹' t) := by
    conv_lhs => rw [← du_cn]
    rw [Measure.map_apply measurable_cn2 ht,Measure.prod_apply (measurable_cn2 ht),lintegral_fintype]
    exact Finset.sum_congr rfl fun d _ => by rw [un_one,mul_comm]; rfl
  rw [Measure.real,this,ENNReal.toReal_sum fun d _ => ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,one_div]; rfl

/-- A row with the digits below its marked site. -/
abbrev Om := (ℤ → Bool) × De

/-- The letter of the marked site is the letter above the digit below. -/
def Gd : Set Om := {w | lt (w.2 0) = w.1 0}
lemma meas_Gd : MeasurableSet Gd :=
  measurableSet_eq_fun ((Measurable.of_discrete (f := lt)).comp ((measurable_pi_apply 0).comp measurable_snd))
    ((measurable_pi_apply 0).comp measurable_fst)

/-- The law Q of a row seen from a typical site far below. -/
noncomputable def Q : Measure Om := (2 : ℝ≥0∞) • (nu.prod du).restrict Gd

/-- Digit sequences whose first digit lies below the letter a. -/
def bl (a : Bool) : Set De := {e | lt (e 0) = a}
lemma meas_bl (a : Bool) : MeasurableSet (bl a) :=
  ((Measurable.of_discrete (f := lt)).comp (measurable_pi_apply 0)) (measurableSet_singleton a)

instance : IsFiniteMeasure Q := ⟨by
  rw [Q,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩

lemma Q_apply {E : Set Om} (hE : MeasurableSet E) : Q.real E = 2*(nu.prod du).real (E ∩ Gd) := by
  rw [Measure.real,Q,smul_apply,Measure.restrict_apply hE,smul_eq_mul,ENNReal.toReal_mul]; rfl

lemma Q_ae : ∀ᵐ w ∂Q, w ∈ Gd :=
  Measure.ae_smul_measure (ae_restrict_mem meas_Gd) _

/-- The mass of a product set. -/
lemma Q_rect {E : Set (ℤ → Bool)} {t : Set De} (hE : MeasurableSet E) (ht : MeasurableSet t) :
    Q.real (E ×ˢ t) = 2*∑ a : Bool, nu.real (E ∩ at0 a)*du.real (t ∩ bl a) := by
  rw [Q_apply (hE.prod ht)]
  congr 1
  have e : (E ×ˢ t) ∩ Gd = ⋃ a ∈ (Finset.univ : Finset Bool), (E ∩ at0 a) ×ˢ (t ∩ bl a) := by
    ext ⟨x,e⟩
    simp only [mem_inter_iff,mem_prod,mem_iUnion,Finset.mem_univ,exists_prop,true_and]
    constructor
    · exact fun h => ⟨x 0,⟨h.1.1,rfl⟩,h.1.2,h.2⟩
    · rintro ⟨a,⟨h1,h2⟩,h3,h4⟩
      exact ⟨⟨h1,h3⟩,Eq.trans h4 (Eq.symm h2)⟩
  rw [e,measureReal_biUnion_finset]
  · exact Finset.sum_congr rfl fun a _ => measureReal_prod_prod _ _
  · intro a _ b _ h
    refine Set.disjoint_left.2 fun w h1 h2 => h ?_
    exact (Eq.symm h1.1.2).trans h2.1.2
  · exact fun a _ => (hE.inter (meas_at0 a)).prod (ht.inter (meas_bl a))

/-- One row up. -/
def T (w : Om) : Om := (DD w.1,cn (dig w.1) w.2)
lemma measurable_T : Measurable T :=
  (measurable_DD.comp measurable_fst).prodMk
    (measurable_cn2.comp ((measurable_dig.comp measurable_fst).prodMk measurable_snd))

lemma T_rect {E : Set (ℤ → Bool)} {t : Set De} (hE : MeasurableSet E) (ht : MeasurableSet t) :
    Q.real (T ⁻¹' (E ×ˢ t)) = Q.real (E ×ˢ t) := by
  have e : T ⁻¹' (E ×ˢ t) = ⋃ d ∈ (Finset.univ : Finset (Fin 3)),
      ({x | dig x = d} ∩ DD ⁻¹' E) ×ˢ (cn d ⁻¹' t) := by
    ext ⟨x,e⟩
    simp only [mem_iUnion,Finset.mem_univ,exists_prop,true_and,mem_prod]
    constructor
    · exact fun h => ⟨dig x,⟨rfl,h.1⟩,h.2⟩
    · rintro ⟨d,⟨h1,h2⟩,h3⟩
      have h1 : dig x = d := h1
      subst h1; exact ⟨h2,h3⟩
  have md (d : Fin 3) : MeasurableSet {x | dig x = d} := measurable_dig (measurableSet_singleton d)
  rw [e,measureReal_biUnion_finset]
  rotate_left
  · intro a _ b _ h
    refine Set.disjoint_left.2 fun w h1 h2 => h ?_
    exact (Eq.symm h1.1.1).trans h2.1.1
  · exact fun d _ => ((md d).inter (measurable_DD hE)).prod (measurable_cn d ht)
  have l (d : Fin 3) : Q.real (({x | dig x = d} ∩ DD ⁻¹' E) ×ˢ (cn d ⁻¹' t)) =
      2*(1/3*nu.real (E ∩ at0 (lt d))*du.real (cn d ⁻¹' t)) := by
    rw [Q_rect ((md d).inter (measurable_DD hE)) (measurable_cn d ht)]
    have (a : Bool) : nu.real ({x | dig x = d} ∩ DD ⁻¹' E ∩ at0 a) = 1/3*nu.real (E ∩ at0 (lt d)) := by
      rw [← digit_law hE a d]; congr 1; ext x; simp only [mem_inter_iff]; tauto
    simp only [this]
    rw [← Finset.mul_sum]
    congr 2
    have s := measureReal_inter_add_sdiff (μ := du) (s := cn d ⁻¹' t) (meas_bl true)
    have : cn d ⁻¹' t ∩ bl false = cn d ⁻¹' t \ bl true := by
      ext e; simp only [mem_inter_iff,mem_sdiff]
      refine and_congr_right fun _ => ?_
      show lt (e 0) = false ↔ ¬ lt (e 0) = true
      exact (Bool.not_eq_true _).symm.to_iff
    rw [Fintype.sum_bool,this,s]
  rw [Finset.sum_congr rfl fun d _ => l d,Q_rect hE ht,← Finset.mul_sum]
  congr 1
  have r (a : Bool) : du.real (t ∩ bl a) = ∑ d : Fin 3, if lt d = a then 1/3*du.real (cn d ⁻¹' t) else 0 := by
    rw [du_split (ht.inter (meas_bl a))]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with h
    · congr 2; ext e; exact and_iff_left h
    · have : cn d ⁻¹' (t ∩ bl a) = ∅ := eq_empty_of_forall_notMem fun e he => h he.2
      rw [this,measureReal_empty,mul_zero]
  simp only [r,Fintype.sum_bool,Fin.sum_univ_three]
  simp [lt]
  ring

theorem T_mp : MeasurePreserving T Q Q := by
  refine ⟨measurable_T,?_⟩
  have : IsFiniteMeasure (Q.map T) := Measure.isFiniteMeasure_map _ _
  refine Measure.ext_prod fun {E t} hE ht => ?_
  rw [Measure.map_apply measurable_T (hE.prod ht)]
  exact (measureReal_eq_measureReal_iff).1 (T_rect hE ht)

/-- The rows under `Q` have the law of Δx. -/
theorem Q_fst : Q.map Prod.fst = np := by
  have : IsFiniteMeasure (Q.map (Prod.fst : Om → _)) := Measure.isFiniteMeasure_map _ _
  refine Measure.ext fun E hE => (measureReal_eq_measureReal_iff).1 ?_
  rw [map_measureReal_apply measurable_fst hE,np_apply hE]
  have : (Prod.fst ⁻¹' E : Set Om) = E ×ˢ univ := by ext; simp
  rw [this,Q_rect hE .univ]
  have b (a : Bool) : du.real (univ ∩ bl a) = if a then 2/3 else 1/3 := by
    rw [univ_inter,du_split (meas_bl a),Fin.sum_univ_three]
    have h (d : Fin 3) : du.real (cn d ⁻¹' bl a) = if lt d = a then 1 else 0 := by
      split_ifs with g
      · rw [show cn d ⁻¹' bl a = univ from eq_univ_of_forall fun e => g]; exact probReal_univ
      · rw [show cn d ⁻¹' bl a = ∅ from eq_empty_of_forall_notMem fun e he => g he]; exact measureReal_empty
    simp only [h]
    cases a <;> simp [lt]; norm_num
  rw [Fintype.sum_bool,b,b,split_letter E]
  simp only [ite_true,Bool.false_eq_true,ite_false]
  ring

instance : IsProbabilityMeasure Q :=
  (Measure.isProbabilityMeasure_map_iff (f := Prod.fst) measurable_fst.aemeasurable).1
    (by rw [Q_fst]; infer_instance)

end Kol.Uq
