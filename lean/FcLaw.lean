import FcBas
import Mathlib.Probability.ProductMeasure
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! results/structure/finite-covers, Lemma 1: the law on X_{p,q} under which the letter at the
origin and all pairs of the address are uniform and independent. It is invariant under the shift,
has full support and gives rational mass to every clopen set. -/
namespace Kol.Fc
open Kol.Oa (vl vl_pos) 
open MeasureTheory Set
open scoped ENNReal

variable {p q : ℕ}

instance : DiscreteMeasurableSpace (D p q) where
  forall_measurableSet s := by
    change MeasurableSet[⨅ a, _] s
    rw [MeasurableSpace.measurableSet_iInf]
    exact fun a => MeasurableSet.of_discrete (α := Fin (vl p q a))

/-- The uniform law on the pairs. -/
noncomputable def U (p q : ℕ) : Measure (D p q) := ((p+q : ℕ) : ℝ≥0∞)⁻¹ • Measure.count

/-- The law of independent uniform pairs. -/
noncomputable def L (p q : ℕ) : Measure (ℕ → D p q) := Measure.infinitePi fun _ => U p q

/-- Put a pair in front. -/
def cns (d : D p q) (w : ℕ → D p q) : ℕ → D p q
  | 0 => d
  | i+1 => w i

lemma card_D : Fintype.card (D p q) = p+q := by
  rw [Fintype.card_sigma,Fintype.sum_bool,Fintype.card_fin,Fintype.card_fin]
  exact add_comm _ _

section
variable (hp : 1 ≤ p)
include hp

lemma U_prob : IsProbabilityMeasure (U p q) := by
  constructor
  rw [U,smul_apply,Measure.count_univ,ENat.card_eq_coe_fintype_card,card_D,smul_eq_mul]
  simp only [ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (show p+q ≠ 0 by omega)) (ENNReal.natCast_ne_top _)

lemma L_prob : IsProbabilityMeasure (L p q) := by
  have := U_prob (q := q) hp
  unfold L; infer_instance

omit hp in
lemma cns_meas : Measurable fun z : D p q × (ℕ → D p q) => cns z.1 z.2 := by
  refine Measurable.of_eval fun i => ?_
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

lemma L_cns : ((U p q).prod (L p q)).map (fun z => cns z.1 z.2) = L p q := by
  have := U_prob (q := q) hp
  have := L_prob (q := q) hp
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  classical
  let t' (i : ℕ) : Set (D p q) := if i ∈ s then t i else univ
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
  have e2 : ∏ i ∈ s, U p q (t i) = ∏ i ∈ Finset.range (n+1), U p q (t' i) := by
    rw [← Finset.prod_subset hs (f := fun i => U p q (t' i)) (fun i _ g => by simp [t',g])]
    exact Finset.prod_congr rfl fun i g => by simp [t',g]
  have e3 : (fun z : D p q × (ℕ → D p q) => cns z.1 z.2)⁻¹' (Finset.range (n+1) : Set ℕ).pi t' =
      t' 0 ×ˢ (Finset.range n : Set ℕ).pi fun i => t' (i+1) := by
    ext ⟨d,w⟩
    simp only [mem_preimage,mem_pi,Finset.mem_coe,Finset.mem_range,mem_prod]
    constructor
    · exact fun h => ⟨h 0 (by omega),fun i hi => h (i+1) (by omega)⟩
    · rintro ⟨h1,h2⟩ (_ | i) hi
      · exact h1
      · exact h2 i (by omega)
  rw [e,e2,Measure.map_apply cns_meas (.pi (Finset.countable_toSet _) fun i _ => mt i),e3,
    Measure.prod_prod,L,Measure.infinitePi_pi _ fun i _ => mt _,Finset.prod_range_succ',mul_comm]

/-- The first pair is uniform and independent of the rest. -/
theorem L_split {E : Set (ℕ → D p q)} (hE : MeasurableSet E) :
    (L p q).real E = ((p+q : ℕ) : ℝ)⁻¹*∑ d, (L p q).real {w | cns d w ∈ E} := by
  have := U_prob (q := q) hp
  have := L_prob (q := q) hp
  have h : L p q E = ((p+q : ℕ) : ℝ≥0∞)⁻¹*∑ d, L p q {w | cns d w ∈ E} := by
    conv_lhs => rw [← L_cns hp]
    rw [Measure.map_apply cns_meas hE,Measure.prod_apply (cns_meas hE),U,
      lintegral_smul_measure,lintegral_count,tsum_fintype]
    rfl
  rw [Measure.real,h,ENNReal.toReal_mul,ENNReal.toReal_sum fun d _ => measure_ne_top _ _,
    ENNReal.toReal_inv]
  rfl

/-- Sets that depend on the first N pairs have the masses k/(p+q)^N, positive if they are not
empty. -/
theorem L_fin (N : ℕ) : ∀ E : Set (ℕ → D p q), (∀ w w', (∀ i < N, w i = w' i) → w ∈ E → w' ∈ E) →
    ∃ k : ℕ, (L p q).real E = k/((p+q : ℕ) : ℝ)^N ∧ (E.Nonempty → 0 < k) := by
  have := L_prob (q := q) hp
  induction N with
  | zero =>
    intro E h
    rcases E.eq_empty_or_nonempty with rfl | ⟨w,hw⟩
    · exact ⟨0,by simp,fun h => absurd h (by simp)⟩
    · have : E = univ := eq_univ_of_forall fun w' => h w w' (by omega) hw
      exact ⟨1,by rw [this]; simp,fun _ => one_pos⟩
  | succ N ih =>
    intro E h
    have o : IsOpen E := isOpen_iff_mem_nhds.2 fun w hw =>
      Filter.mem_of_superset (((seqBas (D p q)).op (N+1) w).mem_nhds ((seqBas _).refl _ _))
        fun w' hw' => h w w' hw' hw
    choose k h1 h2 using fun d : D p q => ih {w | cns d w ∈ E} fun w w' a b => h _ _
      (fun i hi => by
        cases i with
        | zero => rfl
        | succ i => exact a i (by omega)) b
    refine ⟨∑ d, k d,?_,?_⟩
    · rw [L_split hp o.measurableSet,Finset.sum_congr rfl fun d _ => h1 d,← Finset.sum_div,pow_succ']
      push_cast
      field_simp
    · rintro ⟨w,hw⟩
      refine lt_of_lt_of_le (h2 (w 0) ⟨fun i => w (i+1),?_⟩)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
      have : cns (w 0) (fun i => w (i+1)) = w := by funext i; cases i <;> rfl
      change cns _ _ ∈ E
      rwa [this]
end

/-! ### Invariance -/

section
variable (hp : 1 ≤ p) (hq : p < q)

/-- The law, on two-sided sequences, given the letter b at the origin. -/
noncomputable def gg (p q : ℕ) (b : Bool) (A : Set Row) : ℝ := (L p q).real {w | dec b w ∈ A}

include hp hq
lemma dec_cns (c : Bool) (d : D p q) (w : ℕ → D p q) :
    dec c (cns d w) = lf p q c d.2 (dec d.1 w) := dec_succ hp hq c _

omit hp hq in
lemma dec_meas (b : Bool) : Measurable (dec b : (ℕ → D p q) → Row) :=
  (dec_cont.comp (Continuous.prodMk_right b)).measurable

lemma gg_split (c : Bool) {A : Set Row} (hA : MeasurableSet A) :
    gg p q c A = ((p+q : ℕ) : ℝ)⁻¹*∑ b : Bool, ∑ j ∈ Finset.range (vl p q b),
      gg p q b {y | lf p q c j y ∈ A} := by
  have h := L_split (q := q) hp (dec_meas c hA)
  rw [Fintype.sum_sigma] at h
  refine h.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gg]
  congr 1
  ext w
  change dec c (cns ⟨b,j⟩ w) ∈ A ↔ lf p q c j (dec b w) ∈ A
  rw [dec_cns hp hq]

omit hp hq in
lemma sh_lf (c : Bool) (j : ℕ) (y : Row) : sh 1 (lf p q c j y) = lf p q c (j+1) y := by
  funext t
  simp only [sh,lf]
  congr 3
  push_cast; ring

lemma sh_lf_last (c : Bool) {j : ℕ} {y : Row} (h : j+1 = vl p q (y 0)) :
    sh 1 (lf p q c j y) = lf p q (!c) 0 (sh 1 y) := by
  have a := ((dat_lf hp hq c j y).shift 1).move 1
  have b := dat_lf hp hq (!c) 0 (sh 1 y)
  have e : (c ^^ (1:ℤ).bodd) = !c := by simp
  rw [e] at a
  refine a.ext hp hq b ?_
  rw [st_succ,st_zero,st_zero]
  omega

lemma lf_window (c : Bool) (m : ℕ) (t : ℤ) (ht : t.natAbs = m) (x y : Row)
    (e : ∀ i : ℤ, -((m+1 : ℕ) : ℤ) ≤ i → i < ((m+1 : ℕ) : ℤ) → x i = y i) :
    lf p q c 0 x t = lf p q c 0 y t := by
  have a : 0 < vl p q (x 0) := vl_pos hp hq _
  have b (i : ℤ) (i1 : -(m : ℤ) ≤ i) (i2 : i ≤ m) : x i = y i := e i (by omega) (by omega)
  exact lf_agree hp hq (h := m) a b (by omega) (by omega)

lemma lf_cont (c : Bool) : Continuous (lf p q c 0) := by
  refine continuous_pi fun t => continuous_iff_continuousAt.2 fun x => ?_
  refine (continuousAt_const (y := lf p q c 0 x t)).congr ?_
  have o := open_coord (Finset.Ico (-((t.natAbs+1 : ℕ) : ℤ)) ((t.natAbs+1 : ℕ) : ℤ)) x
  filter_upwards [o.mem_nhds fun _ _ => rfl] with y hy
  exact lf_window hp hq c _ t rfl x y fun i a b => hy i (Finset.mem_Ico.2 ⟨a,b⟩)

/-- The defect of invariance is contracted from level to level. -/
lemma defect (n : ℕ) : ∀ A : Set Row, MeasurableSet A →
    |∑ b : Bool, (gg p q b {y | sh 1 y ∈ A}-gg p q b A)| ≤ 2*(2/((p+q : ℕ) : ℝ))^n := by
  have := L_prob (q := q) hp
  have pos : (0:ℝ) < ((p+q : ℕ) : ℝ) := by exact_mod_cast (show 0 < p+q by omega)
  induction n with
  | zero =>
    intro A _
    have a (b : Bool) (B : Set Row) : 0 ≤ gg p q b B ∧ gg p q b B ≤ 1 :=
      ⟨measureReal_nonneg,measureReal_le_one⟩
    simp only [Fintype.sum_bool,pow_zero]
    have := a true A; have := a false A
    have := a true {y | sh 1 y ∈ A}; have := a false {y | sh 1 y ∈ A}
    rw [abs_le]
    constructor <;> linarith
  | succ n ih =>
    intro A hA
    have sm : Measurable (sh 1) := (continuous_pi fun i => continuous_apply (i+1)).measurable
    have T (c b : Bool) : ∑ j ∈ Finset.range (vl p q b), gg p q b {y | sh 1 (lf p q c j y) ∈ A}-
        ∑ j ∈ Finset.range (vl p q b), gg p q b {y | lf p q c j y ∈ A} =
        gg p q b {y | lf p q (!c) 0 (sh 1 y) ∈ A}-gg p q b {y | lf p q c 0 y ∈ A} := by
      obtain ⟨v,hv⟩ : ∃ v, vl p q b = v+1 := ⟨vl p q b-1,by have := vl_pos hp hq b; omega⟩
      rw [hv,Finset.sum_range_succ,Finset.sum_range_succ' (fun j => gg p q b {y | lf p q c j y ∈ A})]
      have e1 : ∑ j ∈ Finset.range v, gg p q b {y | sh 1 (lf p q c j y) ∈ A} =
          ∑ j ∈ Finset.range v, gg p q b {y | lf p q c (j+1) y ∈ A} :=
        Finset.sum_congr rfl fun j _ => by simp only [sh_lf]
      have e2 : gg p q b {y | sh 1 (lf p q c v y) ∈ A} =
          gg p q b {y | lf p q (!c) 0 (sh 1 y) ∈ A} := by
        unfold gg
        congr 1
        ext w
        change sh 1 (lf p q c v (dec b w)) ∈ A ↔ lf p q (!c) 0 (sh 1 (dec b w)) ∈ A
        rw [sh_lf_last hp hq c (by rw [dec_zero hp hq,hv])]
      rw [e1,e2]; ring
    have key : ∑ b : Bool, (gg p q b {y | sh 1 y ∈ A}-gg p q b A) = ((p+q : ℕ) : ℝ)⁻¹*
        ∑ c : Bool, ∑ b : Bool, (gg p q b {y | sh 1 y ∈ {y | lf p q c 0 y ∈ A}}-
          gg p q b {y | lf p q c 0 y ∈ A}) := by
      have s (c : Bool) := gg_split hp hq c (sm hA)
      have s' (c : Bool) := gg_split hp hq c hA
      have t1 := T true true; have t2 := T true false
      have t3 := T false true; have t4 := T false false
      change ∀ c, gg p q c {y | sh 1 y ∈ A} = ((p+q : ℕ) : ℝ)⁻¹*∑ b : Bool,
        ∑ j ∈ Finset.range (vl p q b), gg p q b {y | sh 1 (lf p q c j y) ∈ A} at s
      simp only [s,s',Fintype.sum_bool]
      simp only [Bool.not_true,Bool.not_false] at t1 t2 t3 t4
      change _ = ((p+q : ℕ) : ℝ)⁻¹*(gg p q true {y | lf p q true 0 (sh 1 y) ∈ A}-_+
        (gg p q false {y | lf p q true 0 (sh 1 y) ∈ A}-_)+
        (gg p q true {y | lf p q false 0 (sh 1 y) ∈ A}-_+
        (gg p q false {y | lf p q false 0 (sh 1 y) ∈ A}-_)))
      rw [← mul_sub,← mul_sub,← mul_add]
      congr 1
      linarith
    rw [key,Fintype.sum_bool,abs_mul,abs_of_pos (inv_pos.2 pos)]
    have a := ih _ ((lf_cont hp hq true).measurable hA)
    have b := ih _ ((lf_cont hp hq false).measurable hA)
    calc _ ≤ ((p+q : ℕ) : ℝ)⁻¹*(2*(2/((p+q : ℕ) : ℝ))^n+2*(2/((p+q : ℕ) : ℝ))^n) := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add a b)
      _ = _ := by rw [pow_succ]; field_simp; ring

lemma gg_shift {A : Set Row} (hA : MeasurableSet A) :
    ∑ b : Bool, gg p q b {y | sh 1 y ∈ A} = ∑ b : Bool, gg p q b A := by
  have pos : (0:ℝ) < ((p+q : ℕ) : ℝ) := by exact_mod_cast (show 0 < p+q by omega)
  have l : Filter.Tendsto (fun n => 2*(2/((p+q : ℕ) : ℝ))^n) Filter.atTop (nhds (2*0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by
      rw [div_lt_one pos]; exact_mod_cast (show 2 < p+q by omega))).const_mul 2
  rw [mul_zero] at l
  have := le_antisymm (ge_of_tendsto' l fun n => defect hp hq n A hA) (abs_nonneg _)
  rw [abs_eq_zero,Finset.sum_sub_distrib,sub_eq_zero] at this
  exact this

/-- **Lemma 1**: the law on X. -/
noncomputable def law : Measure (X p q) :=
  (((2:ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)).prod (L p q)).map (adr hp hq)

omit hp hq in
lemma coin_prob : IsProbabilityMeasure ((2:ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) := by
  constructor
  rw [smul_apply,Measure.count_univ,ENat.card_eq_coe_fintype_card,Fintype.card_bool,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma law_prob : IsProbabilityMeasure (law hp hq) := by
  have := L_prob (q := q) hp
  have := coin_prob
  exact (Measure.isProbabilityMeasure_map_iff
    (adr hp hq).continuous.measurable.aemeasurable).2 inferInstance

lemma law_real {A : Set (X p q)} (hA : MeasurableSet A) :
    (law hp hq).real A = 2⁻¹*∑ b : Bool, (L p q).real {w | adr hp hq (b,w) ∈ A} := by
  have := L_prob (q := q) hp
  have m := (adr hp hq).continuous.measurable
  have h : law hp hq A = 2⁻¹*∑ b : Bool, L p q {w | adr hp hq (b,w) ∈ A} := by
    rw [law,Measure.map_apply m hA,Measure.prod_apply (m hA),lintegral_smul_measure,
      lintegral_count,tsum_fintype]
    rfl
  rw [Measure.real,h,ENNReal.toReal_mul,ENNReal.toReal_sum fun d _ => measure_ne_top _ _,
    ENNReal.toReal_inv]
  rfl

/-- **Lemma 1**: the law is invariant under the shift. -/
theorem law_inv : MeasurePreserving (Sx p q) (law hp hq) (law hp hq) := by
  have := law_prob hp hq
  have m := (Sx p q).continuous.measurable
  refine ⟨m,Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply m hA]
  obtain ⟨B,hB,rfl⟩ := hA
  have h := gg_shift hp hq hB
  have a := law_real hp hq (measurable_subtype_coe hB)
  have b := law_real hp hq (m (measurable_subtype_coe hB))
  have : (law hp hq).real (Sx p q⁻¹' (Subtype.val⁻¹' B)) = (law hp hq).real (Subtype.val⁻¹' B) := by
    rw [a,b]
    exact congrArg _ h
  exact (measureReal_eq_measureReal_iff).1 this

/-- **Lemma 1**: every clopen set has a rational mass, and it is positive if the set is not
empty. -/
theorem law_clopen {A : Set (X p q)} (hA : IsClopen A) :
    (∃ r : ℚ, (law hp hq).real A = r) ∧ (A.Nonempty → 0 < (law hp hq).real A) := by
  classical
  have pos : (0:ℝ) < ((p+q : ℕ) : ℝ) := by exact_mod_cast (show 0 < p+q by omega)
  have c : Continuous fun w : Ad p q => decide (adr hp hq w ∈ A) := by
    have : Continuous fun x : X p q => decide (x ∈ A) := by
      refine (IsLocallyConstant.iff_continuous _).1 (IsLocallyConstant.iff_isOpen_fiber.2 fun b => ?_)
      cases b
      · have := hA.compl.isOpen
        have e : (fun x : X p q => decide (x ∈ A))⁻¹' {false} = Aᶜ := by ext; simp
        rwa [e]
      · have := hA.isOpen
        have e : (fun x : X p q => decide (x ∈ A))⁻¹' {true} = A := by ext; simp
        rwa [e]
    exact this.comp (adr hp hq).continuous
  choose N hN using fun b : Bool =>
    (seqBas (D p q)).unif (f := fun w => decide (adr hp hq (b,w) ∈ A))
      (c.comp (Continuous.prodMk_right b))
  choose k h1 h2 using fun b => L_fin (q := q) hp (N b) {w | adr hp hq (b,w) ∈ A} fun w w' a g => by
    have := hN b w w' a
    rw [decide_eq_decide] at this
    exact this.1 g
  rw [law_real hp hq hA.isOpen.measurableSet]
  simp only [h1]
  refine ⟨⟨2⁻¹*∑ b : Bool, (k b : ℚ)/((p+q : ℕ) : ℚ)^N b,by push_cast; rfl⟩,?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨⟨b,w⟩,rfl⟩ := (adr hp hq).surjective x
  have := h2 b ⟨w,hx⟩
  refine mul_pos (by norm_num) (lt_of_lt_of_le (?_ : (0:ℝ) < (k b : ℝ)/((p+q : ℕ) : ℝ)^N b)
    (Finset.single_le_sum (f := fun b => (k b : ℝ)/((p+q : ℕ) : ℝ)^N b)
      (fun _ _ => by positivity) (Finset.mem_univ b)))
  have : (0:ℝ) < k b := by exact_mod_cast this
  positivity
end

end Kol.Fc
#print axioms Kol.Fc.law_inv
#print axioms Kol.Fc.law_clopen
