import HdUni
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# measures/history-density, Theorem 4 (b): the share φ and the first limit

* `ua a`: the law μ_a of the column of a typical site far above, given that its letter is a. `Q_col`: under Q the
  row has the law of Δx, and given the row the column has the law μ_a, where a is the letter of site 0.
* `ph a V`: the share under μ_a of the columns that the word V fixes, so φ(x, j) = `ph (x 0) (wd x 0 j)`.
* `theorem_four_b`: if d > 0 almost surely, then sup_k E_Q[1 − φ(x, j_k)] → 0 as n → ∞.
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology Kol.Uq
open Dk hiding pt
open FG hiding Q
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open Kol.Fx (gw Le)
open scoped ENNReal
variable {x y : ℤ → Bool}

lemma half_at0 (b : Bool) : nu.real (at0 b) = 1/2 := by
  have := Dk.cell_mass 0 b Fin.elim0
  rw [show Dk.cell 0 b Fin.elim0 = at0 b by
    ext x; simp only [Dk.cell,Set.mem_inter_iff,Set.mem_ofPred_eq,Subsingleton.elim (addr 0 x) Fin.elim0,and_true]] at this
  rw [this]; norm_num

lemma du_bl_pos (a : Bool) : 0 < du.real (bl a) := by
  have h := Q_rect (E := at0 a) (t := univ) (meas_at0 a) .univ
  have e : (at0 a ×ˢ univ : Set Om) = Prod.fst ⁻¹' at0 a := by ext; simp
  rw [e,← map_measureReal_apply measurable_fst (meas_at0 a),Q_fst] at h
  have p : 0 < np.real (at0 a) := by
    refine lt_of_le_of_ne measureReal_nonneg fun z => ?_
    have z := (np_null (meas_at0 a)).1 ((measureReal_eq_zero_iff).1 z.symm)
    have z : nu.real (at0 a) = 0 := (measureReal_eq_zero_iff).2 z
    rw [half_at0 a] at z; norm_num at z
  refine lt_of_le_of_ne measureReal_nonneg fun z => p.ne' ?_
  rw [h,Finset.sum_eq_single a,univ_inter,← z,mul_zero,mul_zero]
  · intro b _ hb
    have : at0 a ∩ at0 b = ∅ := eq_empty_of_forall_notMem fun x h => hb (h.2.symm.trans h.1)
    rw [this,measureReal_empty,zero_mul]
  · simp

/-- The law μ_a of the column, given the letter a. -/
noncomputable def ua (a : Bool) : Measure R := (du[|bl a]).map co

instance (a : Bool) : IsProbabilityMeasure (ua a) := by
  have : du (bl a) ≠ 0 := fun h => (du_bl_pos a).ne' (by rw [Measure.real,h]; rfl)
  have := cond_isProbabilityMeasure this
  exact (Measure.isProbabilityMeasure_map_iff measurable_co.aemeasurable).2 inferInstance

lemma ua_apply (a : Bool) {S : Set R} (hS : MeasurableSet S) :
    (ua a).real S = (du.real (bl a))⁻¹*du.real (co ⁻¹' S ∩ bl a) := by
  rw [ua,map_measureReal_apply measurable_co hS,Measure.real,cond_apply (meas_bl a),ENNReal.toReal_mul,
    ENNReal.toReal_inv,inter_comm]
  rfl

/-- The column as a kernel of the row: it depends on the letter only. -/
noncomputable def kc : Kernel (ℤ → Bool) R := (Kernel.ofFunOfCountable ua).comap (fun x => x 0) (measurable_pi_apply 0)

lemma kc_apply (x : ℤ → Bool) : kc x = ua (x 0) := rfl
instance : IsMarkovKernel kc := ⟨fun x => by rw [kc_apply]; infer_instance⟩

/-- **Row and column under Q.** -/
theorem Q_col : Q.map pt = np ⊗ₘ kc := by
  refine Measure.ext_prod fun {E S} hE hS => (measureReal_eq_measureReal_iff).1 ?_
  rw [map_measureReal_apply Uq.measurable_pt (hE.prod hS)]
  have e : (pt ⁻¹' (E ×ˢ S) : Set Om) = E ×ˢ (co ⁻¹' S) := rfl
  rw [e,Q_rect hE (measurable_co hS),Measure.real,Measure.compProd_apply_prod hE hS]
  have sp : E = (E ∩ at0 true) ∪ (E ∩ at0 false) := by
    ext x; simp only [mem_union,mem_inter_iff,at0,Set.mem_ofPred_eq]; cases x 0 <;> simp
  have dj : Disjoint (E ∩ at0 true) (E ∩ at0 false) := disjoint_left.2 fun x h g => by
    have := h.2.symm.trans g.2; exact absurd this (by decide)
  have one (a : Bool) : ∫⁻ x in E ∩ at0 a, kc x S ∂np = np (E ∩ at0 a)*ua a S := by
    rw [setLIntegral_congr_fun (hE.inter (meas_at0 a)) (g := fun _ => ua a S) fun x h => by
      show ua (x 0) S = _; rw [show x 0 = a from h.2],lintegral_const,Measure.restrict_apply_univ,mul_comm]
  conv_rhs => rw [sp,lintegral_union (hE.inter (meas_at0 false)) dj,one,one]
  have m (a : Bool) : np.real (E ∩ at0 a) = 2*(nu.real (E ∩ at0 a)*du.real (bl a)) := by
    have h := Q_rect (E := E ∩ at0 a) (t := univ) (hE.inter (meas_at0 a)) .univ
    have e : ((E ∩ at0 a) ×ˢ univ : Set Om) = Prod.fst ⁻¹' (E ∩ at0 a) := by ext; simp
    rw [e,← map_measureReal_apply measurable_fst (hE.inter (meas_at0 a)),Q_fst] at h
    rw [h,Finset.sum_eq_single a,univ_inter,inter_assoc,inter_self]
    · intro b _ hb
      have : (E ∩ at0 a) ∩ at0 b = ∅ := eq_empty_of_forall_notMem fun x h => hb (h.2.symm.trans h.1.2)
      rw [this,measureReal_empty,zero_mul]
    · simp
  have u (a : Bool) : np.real (E ∩ at0 a)*(ua a).real S = 2*(nu.real (E ∩ at0 a)*du.real (co ⁻¹' S ∩ bl a)) := by
    rw [m,ua_apply a hS]
    have := (du_bl_pos a).ne'
    field_simp
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),ENNReal.toReal_mul,ENNReal.toReal_mul]
  have a := u true
  have b := u false
  simp only [Measure.real] at a b ⊢
  rw [a,b,Fintype.sum_bool]
  ring

/-- The share under μ_a of the columns that V fixes. -/
noncomputable def ph (a : Bool) (V : List Bool) : ℝ := (ua a).real {s | gw V s = s}

lemma meas_fix (V : List Bool) : MeasurableSet {s : R | gw V s = s} :=
  measurableSet_eq_fun (Fx.Au_meas (Fx.gw_Au V)) measurable_id

lemma ph_nonneg (a : Bool) (V : List Bool) : 0 ≤ ph a V := measureReal_nonneg
lemma ph_le (a : Bool) (V : List Bool) : ph a V ≤ 1 := measureReal_le_one

/-- A row property that holds for almost every x under ν holds under Q. -/
lemma Q_row {p : (ℤ → Bool) → Prop} (h : ∀ᵐ x ∂nu, p x) : ∀ᵐ w ∂Q, p w.1 := by
  have h : ∀ᵐ x ∂np, p x := by
    obtain ⟨V,hV,mV,nV⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
    exact ae_iff.2 (measure_mono_null hV ((np_null mV).2 nV))
  rw [← Q_fst] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- The letter at a copy of a nonempty word. -/
lemma tm_letter {n : ℕ} (hn : 1 ≤ n) (rc : Cp.Rc (Cp.pw n) x) (k : ℕ) : x (Cp.tm (Cp.pw n) k x) = x 0 := by
  have := Cp.long_pw (n := n) (N := 1) hn x (zsh (Cp.tm (Cp.pw n) k x) x) (mem_univ _) (Cp.tm_mem rc k) 0 one_pos
  change x (0+Cp.tm (Cp.pw n) k x) = x 0 at this
  rwa [zero_add] at this

lemma mem_top (s : R) (j : ℕ) : (j:ℤ) ∈ Sw ⊤ (x,s) ↔ x j = x 0 ∧ gw (wd x 0 j) s = s :=
  and_congr Iff.rfl ⟨fun h => funext fun i => h i (ENat.natCast_lt_top i),fun h i _ => congrFun h i⟩

lemma meas_tmSw (n k : ℕ) : MeasurableSet {z : Z | (Cp.tm (Cp.pw n) k z.1:ℤ) ∈ Sw ⊤ z} := by
  have : {z : Z | (Cp.tm (Cp.pw n) k z.1:ℤ) ∈ Sw ⊤ z} =
      ⋃ j : ℕ, {z : Z | Cp.tm (Cp.pw n) k z.1 = j} ∩ {z : Z | (j:ℤ) ∈ Sw ⊤ z} := by
    ext z; simp
  rw [this]
  exact .iUnion fun j => (((Cp.measurable_tm (Cp.cl_pw n) k).comp measurable_fst) (measurableSet_singleton j)).inter
    (meas_Sw ⊤ j)

/-- The integral of the share φ over the rows is the probability that the column is fixed. -/
lemma int_ph {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∫ w, (1-ph (w.1 0) (wd w.1 0 (Cp.tm (Cp.pw n) k w.1))) ∂Q =
      Q.real {w | (Cp.tm (Cp.pw n) k w.1:ℤ) ∉ Sw ⊤ (pt w)} := by
  let B : Set Z := {z : Z | (Cp.tm (Cp.pw n) k z.1:ℤ) ∈ Sw ⊤ z}
  have mB : MeasurableSet B := meas_tmSw n k
  have mg : Measurable fun x : ℤ → Bool => (kc x).real (Prod.mk x ⁻¹' B) :=
    (Kernel.measurable_kernel_prodMk_left mB).ennreal_toReal
  have e : (fun w : Om => 1-ph (w.1 0) (wd w.1 0 (Cp.tm (Cp.pw n) k w.1))) =ᵐ[Q]
      fun w => 1-(kc w.1).real (Prod.mk w.1 ⁻¹' B) := by
    filter_upwards [Q_row (Cp.ae_rc (Cp.cl_pw n) nu_mem)] with w rc
    show 1-(ua (w.1 0)).real _ = 1-(ua (w.1 0)).real _
    congr 2
    ext s
    exact ((mem_top s _).trans (and_iff_right (tm_letter hn rc k))).symm
  rw [integral_congr_ae e]
  have i1 : Integrable (fun w : Om => (kc w.1).real (Prod.mk w.1 ⁻¹' B)) Q :=
    .of_bound (mg.comp measurable_fst).aestronglyMeasurable 1 (.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [integral_sub (integrable_const _) i1,integral_const,probReal_univ,one_smul]
  have c : ∫ w : Om, (kc w.1).real (Prod.mk w.1 ⁻¹' B) ∂Q = Q.real (pt ⁻¹' B) := by
    have h1 : ∫ w : Om, (kc w.1).real (Prod.mk w.1 ⁻¹' B) ∂Q = ∫ x, (kc x).real (Prod.mk x ⁻¹' B) ∂np := by
      rw [← Q_fst]
      exact (integral_map measurable_fst.aemeasurable mg.aestronglyMeasurable).symm
    rw [h1,← map_measureReal_apply Uq.measurable_pt mB,Q_col,Measure.real,Measure.compProd_apply mB]
    exact integral_toReal (Kernel.measurable_kernel_prodMk_left mB).aemeasurable (.of_forall fun x => measure_lt_top _ _)
  rw [c]
  exact (probReal_compl_eq_one_sub (Uq.measurable_pt mB)).symm

/-- **Theorem 4 (b), first part**: sup_k E_Q[1 − φ(x, j_k)] → 0. -/
theorem theorem_four_b (hd : ∀ᵐ w ∂Q, 0 < d 1 (pt w)) :
    Tendsto (fun n : ℕ => ⨆ k : ℕ, ∫ w, (1-ph (w.1 0) (wd w.1 0 (Cp.tm (Cp.pw n) (k+1) w.1))) ∂Q) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε h0
  obtain ⟨N,hN⟩ := return_fix hd (half_pos h0)
  refine ⟨N+1,fun n hn => ?_⟩
  have b (k : ℕ) := (int_ph (n := n) (by omega) (k+1)).trans_le (hN n (by omega) (k+1))
  have p : 0 ≤ ⨆ k : ℕ, ∫ w, (1-ph (w.1 0) (wd w.1 0 (Cp.tm (Cp.pw n) (k+1) w.1))) ∂Q :=
    Real.iSup_nonneg fun k => integral_nonneg fun w => sub_nonneg.2 (ph_le _ _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg p]
  exact (ciSup_le b).trans_lt (half_lt_self h0)
end Kol.Hd
