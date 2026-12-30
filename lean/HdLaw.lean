import HdErg
import UqAny

/-!
# measures/history-density: the two properties of a law used for Theorem 1

* `Pr = ν × (fair column)` is kept by every walk `mv j`.
* `Ty n a v`: the points of n-type (a,v). `Lev n F`: F reads only n labels of the column.
* `Lw μ`: moving to a copy does not raise the mass of a set, and integrals of functions of n labels compare as
  they do under `Pr`, type by type.
* `lw_Q`, `lw_Pr`: this holds for row ν with the column of `Q`, and for `Pr`.
-/

namespace Kol.Hd
open MeasureTheory Set TT Dk FG Filter Topology Kol.Uq
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open Kol.Fx (St ex rs rs_ex rs_agr)
open scoped ENNReal

noncomputable def Pr : Measure Z := nu.prod fm
instance : IsProbabilityMeasure Pr := by unfold Pr; infer_instance

lemma mv_mp (j : ℤ) : MeasurePreserving (mv j) Pr Pr :=
  MeasurePreserving.skew_product (g := fun x s => cr x j s) (mp_zsh nu_mem j)
    (measurable_snd.comp (measurable_mv j)) (.of_forall fun x => (Fx.Au_mp (cr_Au x j)).map_eq)

def Ty (n : ℕ) (a : Bool) (v : R) : Set Z := at0 a ×ˢ Cy n v
lemma meas_Ty (n : ℕ) (a : Bool) (v : R) : MeasurableSet (Ty n a v) :=
  (meas_at0 a).prod (DZ.Ray.measurableSet_Cy n v)

def Lev {α : Type*} (n : ℕ) (F : Z → α) : Prop := ∀ x s t, Agr n s t → F (x,s) = F (x,t)

structure Lw (μ : Measure Z) : Prop where
  move : ∀ (j : ℤ) {B : Set Z}, MeasurableSet B → μ {z | j ∈ Sw ⊤ z ∧ mv j z ∈ B} ≤ μ B
  comp : ∀ (n : ℕ) {F G : Z → ℝ≥0∞}, Measurable F → Measurable G → Lev n F → Lev n G →
    (∀ a v, ∫⁻ z in Ty n a v, F z ∂Pr ≤ ∫⁻ z in Ty n a v, G z ∂Pr) → ∫⁻ z, F z ∂μ ≤ ∫⁻ z, G z ∂μ

/-! ### Integrals over the types -/

lemma strip {μ : Measure Z} {n : ℕ} {v : R} {c : Bool → ℝ≥0∞}
    (h : ∀ E, MeasurableSet E → μ (E ×ˢ Cy n v) = ∑ a, c a*nu (E ∩ at0 a)) {F : Z → ℝ≥0∞} (mF : Measurable F)
    (lF : Lev n F) : ∫⁻ z in univ ×ˢ Cy n v, F z ∂μ = ∑ a, c a*∫⁻ x in at0 a, F (x,v) ∂nu := by
  have mS : MeasurableSet ((univ : Set (ℤ → Bool)) ×ˢ Cy n v) := MeasurableSet.univ.prod (DZ.Ray.measurableSet_Cy n v)
  have mG : Measurable fun x : ℤ → Bool => F (x,v) := mF.comp (measurable_id.prodMk measurable_const)
  have e : (μ.restrict (univ ×ˢ Cy n v)).map Prod.fst = ∑ a, c a • nu.restrict (at0 a) := by
    refine Measure.ext fun E hE => ?_
    rw [Measure.map_apply measurable_fst hE,Measure.restrict_apply (measurable_fst hE),sum_apply]
    have : Prod.fst ⁻¹' E ∩ (univ : Set (ℤ → Bool)) ×ˢ Cy n v = E ×ˢ Cy n v := by
      ext z; simp
    rw [this,h E hE]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_apply,Measure.restrict_apply hE,smul_eq_mul]
  calc _ = ∫⁻ z in univ ×ˢ Cy n v, F (z.1,v) ∂μ :=
        setLIntegral_congr_fun mS fun z hz => lF z.1 z.2 v hz.2
    _ = ∫⁻ x, F (x,v) ∂(μ.restrict (univ ×ˢ Cy n v)).map Prod.fst := (lintegral_map mG measurable_fst).symm
    _ = _ := by
        rw [e,lintegral_finsetSum_measure]
        exact Finset.sum_congr rfl fun a _ => by rw [lintegral_smul_measure,smul_eq_mul]

lemma strips (μ : Measure Z) (n : ℕ) {F : Z → ℝ≥0∞} :
    ∫⁻ z, F z ∂μ = ∑ u : St n, ∫⁻ z in univ ×ˢ Cy n (ex u), F z ∂μ := by
  have U : (⋃ u : St n, (univ : Set (ℤ → Bool)) ×ˢ Cy n (ex u)) = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.2 ⟨rs n z.2,mem_univ _,?_⟩
    exact rs_agr.1 (rs_ex _).symm
  rw [← setLIntegral_univ,← U,lintegral_iUnion (fun u => MeasurableSet.univ.prod (DZ.Ray.measurableSet_Cy n _)),
    tsum_fintype (L := .unconditional _)]
  intro u w ne
  refine Set.disjoint_left.2 fun z hz hw => ne ?_
  have a := rs_agr.2 hz.2
  have b := rs_agr.2 hw.2
  rw [rs_ex] at a b
  exact a.symm.trans b

lemma Pr_rect (n : ℕ) (v : R) (E : Set (ℤ → Bool)) :
    Pr (E ×ˢ Cy n v) = ∑ a, fm (Cy n v)*nu (E ∩ at0 a) := by
  rw [Pr,Measure.prod_prod,← Finset.mul_sum,mul_comm]
  congr 1
  rw [Fintype.sum_bool,← measure_inter_add_sdiff E (meas_at0 true)]
  congr 2
  ext x; show (x ∈ E ∧ ¬ x 0 = true) ↔ (x ∈ E ∧ x 0 = false)
  rw [Bool.not_eq_true]

lemma Pr_Ty (n : ℕ) (a : Bool) (v : R) {F : Z → ℝ≥0∞} (mF : Measurable F) (lF : Lev n F) :
    ∫⁻ z in Ty n a v, F z ∂Pr = fm (Cy n v)*∫⁻ x in at0 a, F (x,v) ∂nu := by
  have mA : MeasurableSet {z : Z | z.1 0 = a} := measurable_fst (meas_at0 a)
  have l : Lev n ({z : Z | z.1 0 = a}.indicator F) := fun x s t h => by
    by_cases q : x 0 = a
    · rw [indicator_of_mem (show (x,s) ∈ {z : Z | z.1 0 = a} from q),
        indicator_of_mem (show (x,t) ∈ {z : Z | z.1 0 = a} from q),lF x s t h]
    · rw [indicator_of_notMem (show (x,s) ∉ {z : Z | z.1 0 = a} from q),
        indicator_of_notMem (show (x,t) ∉ {z : Z | z.1 0 = a} from q)]
  have := strip (fun E _ => Pr_rect n v E) (mF.indicator mA) l
  rw [setLIntegral_indicator mA] at this
  have e : {z : Z | z.1 0 = a} ∩ univ ×ˢ Cy n v = Ty n a v := by
    ext z; exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_univ _,h.2⟩⟩
  rw [e] at this
  rw [this,Finset.sum_eq_single a]
  · congr 1
    exact setLIntegral_congr_fun (meas_at0 a) fun x hx => indicator_of_mem (show (x,v) ∈ {z : Z | z.1 0 = a} from hx) _
  · intro b _ ne
    rw [setLIntegral_congr_fun (g := fun _ => 0) (meas_at0 b) fun x hx =>
      indicator_of_notMem (show (x,v) ∉ {z : Z | z.1 0 = a} from fun q => ne ((show x 0 = b from hx).symm.trans q)) _]
    simp
  · intro h; exact absurd (Finset.mem_univ a) h

lemma comp_of {μ : Measure Z} {n : ℕ} {c : R → Bool → ℝ≥0∞}
    (h : ∀ v E, MeasurableSet E → μ (E ×ˢ Cy n v) = ∑ a, c v a*nu (E ∩ at0 a))
    {F G : Z → ℝ≥0∞} (mF : Measurable F) (mG : Measurable G) (lF : Lev n F) (lG : Lev n G)
    (le : ∀ a v, ∫⁻ z in Ty n a v, F z ∂Pr ≤ ∫⁻ z in Ty n a v, G z ∂Pr) : ∫⁻ z, F z ∂μ ≤ ∫⁻ z, G z ∂μ := by
  rw [strips μ n,strips μ n]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [strip (h _) mF lF,strip (h _) mG lG]
  refine Finset.sum_le_sum fun a _ => mul_le_mul_right ?_ _
  have := le a (ex u)
  rw [Pr_Ty n a _ mF lF,Pr_Ty n a _ mG lG] at this
  refine (ENNReal.mul_le_mul_iff_right ?_ (measure_ne_top _ _)).1 this
  rw [DZ.Ray.fm_Cy]; simp

theorem lw_Pr : Lw Pr where
  move j B hB := by
    have s : {z | j ∈ Sw ⊤ z ∧ mv j z ∈ B} ⊆ mv j ⁻¹' B := fun _ h => h.2
    exact (measure_mono s).trans_eq ((mv_mp j).measure_preimage hB.nullMeasurableSet)
  comp n _ _ mF mG lF lG le := comp_of (fun v E _ => Pr_rect n v E) mF mG lF lG le

theorem lw_Q : Lw (Q.map pt) where
  move j B hB := by
    have m : MeasurableSet {z | j ∈ Sw ⊤ z ∧ mv j z ∈ B} := (meas_Sw ⊤ j).inter (measurable_mv j hB)
    rw [Measure.map_apply Uq.measurable_pt m,Measure.map_apply Uq.measurable_pt hB]
    refine le_trans (measure_mono ?_) (move_le ⊤ j hB)
    rintro w ⟨a,b⟩
    refine ⟨a,?_⟩
    show pt (mj j w) ∈ B
    rw [pt_mj ((Sw_top w j).1 a)]; exact b
  comp n _ _ mF mG lF lG le := by
    refine comp_of (c := fun v a => ENNReal.ofReal (2*(Fx.Le [a] v (n+1)/3^(n+1)))) (fun v E hE => ?_) mF mG lF lG le
    rw [Measure.map_apply Uq.measurable_pt (hE.prod (DZ.Ray.measurableSet_Cy n v)),← ofReal_measureReal,Q_dens hE,
      ENNReal.ofReal_sum_of_nonneg fun a _ => by positivity]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← ofReal_measureReal (μ := nu),← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring

end Kol.Hd
