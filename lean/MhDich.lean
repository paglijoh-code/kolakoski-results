import MhLaw

/-! `results/measures/matched-share`, the dichotomy: both positive alternatives are equivalent to
unique ergodicity, and otherwise one ergodic law has a reversed share that tends to zero. -/
namespace Kol.Mh
open Kol.TT Kol.TZ Kol.FG Set MeasureTheory Filter Topology
open Kol.FL (Gd)
open Kol.Kc (UE rf_MX rf_gd rf_iter map_cr mean_MX types_singular measurable_rf Palm_rf nu_rf ue_of_gd)
open Kol.DZ.Ray (rf palm_cpl)
open Kol.OM (cpl)
open scoped ENNReal
variable {x y : ℤ → Bool} {μ ν ξ η : Measure (ℤ → Bool)} {n r : ℕ} {A : Set (ℤ → Bool)}

/-- μ* = (μ+Rμ)/2. -/
noncomputable def star (μ : Measure (ℤ → Bool)) : Measure (ℤ → Bool) := (2⁻¹ : ℝ≥0∞) • (μ+μ.map rf)

/-- F_n(μ), the overlap of the types under μ and under Cμ. -/
noncomputable def F (n : ℕ) (μ : Measure (ℤ → Bool)) : ℝ := ov n μ (μ.map cpl)

/-- O(μ) = 1 − TV(μ,Cμ). -/
noncomputable def O (μ : Measure (ℤ → Bool)) : ℝ := 1-tv μ (μ.map cpl)

/-- The alternative of the first version. -/
def AltC : Prop := ∀ ξ, Gd ξ → ξ.map cpl = ξ

/-- The alternative of the version with reversal. -/
def AltD : Prop := ∀ ξ, Gd ξ → ξ.map cpl = ξ ∨ ξ.map cpl = ξ.map rf

lemma star_MX (h : μ ∈ MX) : star μ ∈ MX := mean_MX h (rf_MX h)

lemma half_real (hξ : ξ ∈ MX) (hη : η ∈ MX) (A : Set (ℤ → Bool)) :
    ((2⁻¹ : ℝ≥0∞) • (ξ+η)).real A = (ξ.real A+η.real A)/2 := by
  have := MX.prob hξ
  have := MX.prob hη
  rw [measureReal_ennreal_smul_apply,measureReal_add_apply,ENNReal.toReal_inv,ENNReal.toReal_ofNat]
  ring

lemma star_real (h : μ ∈ MX) (A : Set (ℤ → Bool)) :
    (star μ).real A = (μ.real A+(μ.map rf).real A)/2 := half_real h (rf_MX h) A

lemma cpl_MX (h : μ ∈ MX) : μ.map cpl ∈ MX := Kol.DZ.Ray.cpl_MX h

lemma star_cpl : (star μ).map cpl = star (μ.map cpl) := by
  rw [star,star,Measure.map_smul,Measure.map_add _ _ measurable_cpl,map_cr]
  exact measurable_cpl.aemeasurable

lemma F_anti (h : μ ∈ MX) : Antitone fun n => F n μ := ov_anti h (cpl_MX h)
lemma O_le_F (h : μ ∈ MX) (n : ℕ) : O μ ≤ F n μ := tv_le_ov h (cpl_MX h) n
lemma F_nonneg (n : ℕ) (μ : Measure (ℤ → Bool)) : 0 ≤ F n μ := ov_nonneg _ _ _
lemma F_le_one (h : μ ∈ MX) (n : ℕ) : F n μ ≤ 1 := ov_le_one h _ _
lemma O_nonneg (h : μ ∈ MX) : 0 ≤ O μ := by
  have := tv_le_one h (cpl_MX h)
  unfold O; linarith

/-- **F_n(μ) decreases to O(μ).** -/
theorem F_tendsto (h : μ ∈ MX) : Tendsto (fun n => F n μ) atTop (𝓝 (O μ)) := ov_tendsto h (cpl_MX h)

/-- **The displayed bounds of F_n(μ).** The note has 4r(3/4)^t. -/
theorem F_bounds (h : μ ∈ MX) (n r : ℕ) :
    O μ ≤ F n μ ∧ F n μ ≤ 1-tvr r μ (μ.map cpl)+2*r*(3/4)^n :=
  ⟨O_le_F h n,ov_le_window h (cpl_MX h) n r⟩

/-- Two different ergodic laws have an overlap that tends to zero. -/
lemma ov_zero (hξ : Gd ξ) (hη : Gd η) (h : ξ ≠ η) : Tendsto (fun n => ov n ξ η) atTop (𝓝 0) := by
  have t := (types_singular hξ hη h).const_sub 1
  rw [sub_self] at t
  refine t.congr fun n => ?_
  have a := sum_types hξ.1 n
  have b := sum_types hη.1 n
  have e : ov n ξ η = ∑ v ∈ KS n, ((ξ.real {x | kz n x = v}+η.real {x | kz n x = v})/2-
      |ξ.real {x | kz n x = v}-η.real {x | kz n x = v}|/2) :=
    Finset.sum_congr rfl fun v _ => by
      rcases le_total (ξ.real {x | kz n x = v}) (η.real {x | kz n x = v}) with q | q
      · rw [min_eq_left q,abs_of_nonpos (sub_nonpos.2 q)]; ring
      · rw [min_eq_right q,abs_of_nonneg (sub_nonneg.2 q)]; ring
  rw [e,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.sum_div,Finset.sum_add_distrib,a,b]
  norm_num

lemma min_split {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    min ((a+b)/2) ((c+d)/2) ≤ min a c+min a d+min b c+min b d := by
  rcases min_cases a c with ⟨p,_⟩ | ⟨p,_⟩ <;> rcases min_cases a d with ⟨q,_⟩ | ⟨q,_⟩ <;>
  rcases min_cases b c with ⟨s,_⟩ | ⟨s,_⟩ <;> rcases min_cases b d with ⟨t,_⟩ | ⟨t,_⟩ <;>
  rcases min_cases ((a+b)/2) ((c+d)/2) with ⟨u,_⟩ | ⟨u,_⟩ <;> rw [p,q,s,t,u] <;> linarith

/-- An ergodic law different from its complement has a share tending to zero. -/
theorem F_zero (hξ : Gd ξ) (h : ξ.map cpl ≠ ξ) : Tendsto (fun n => F n ξ) atTop (𝓝 0) :=
  ov_zero hξ hξ.cpl h.symm

lemma cpl_two (μ : Measure (ℤ → Bool)) : (μ.map cpl).map cpl = μ := by
  rw [Measure.map_map measurable_cpl measurable_cpl,show cpl ∘ cpl = id from funext OM.cpl_cpl,
    Measure.map_id]

lemma rf_two (μ : Measure (ℤ → Bool)) : (μ.map rf).map rf = μ := by
  rw [Measure.map_map measurable_rf measurable_rf,show rf ∘ rf = id from funext fun x => funext fun z => by
    simp [rf],Measure.map_id]

/-- An ergodic law whose complement is neither itself nor its mirror image has a reversed share
tending to zero. -/
theorem Fstar_zero (hξ : Gd ξ) (h : ξ.map cpl ≠ ξ) (h' : ξ.map cpl ≠ ξ.map rf) :
    Tendsto (fun n => F n (star ξ)) atTop (𝓝 0) := by
  have r := rf_gd hξ
  have c := hξ.cpl
  have rc := rf_gd c
  have a1 := ov_zero hξ c h.symm
  have a2 := ov_zero hξ rc fun e => h' (by rw [e,rf_two,← e])
  have a3 := ov_zero r c h'.symm
  have a4 := ov_zero r rc fun e => h (by
    have := congrArg (Measure.map rf) e
    rw [rf_two,rf_two] at this; exact this.symm)
  have s := ((a1.add a2).add a3).add a4
  simp only [add_zero] at s
  refine squeeze_zero (fun n => F_nonneg _ _) (fun n => ?_) s
  unfold F ov
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [star_cpl,star_real hξ.1,star_real c.1]
  exact min_split measureReal_nonneg measureReal_nonneg measureReal_nonneg measureReal_nonneg

lemma Palm_sym (h : ξ ∈ MX) : Palm (FG.sym ξ) = Palm ξ := by
  have := MX.prob h
  have := MX.prob (sym_mem h)
  have := MX.prob (MX.palm_mem h)
  have := MX.prob (MX.palm_mem (sym_mem h))
  have e (S : Set (ℤ → Bool)) (hS : MeasurableSet S) :
      (FG.sym ξ).real (Bs ∩ Dz ⁻¹' S) = ξ.real (Bs ∩ Dz ⁻¹' S) := by
    have m : MeasurableSet (Bs ∩ Dz ⁻¹' S) := measurableSet_Bs.inter (measurable_Dz hS)
    have q : cpl ⁻¹' (Bs ∩ Dz ⁻¹' S) = Bs ∩ Dz ⁻¹' S := by
      ext x
      simp only [mem_preimage,mem_inter_iff,OM.Dz_cpl]
      refine and_congr_left fun _ => ?_
      simp [Bs,cpl]
    change (2⁻¹ • (ξ+ξ.map cpl) : Measure (ℤ → Bool)).real _ = _
    rw [half_real h (cpl_MX h),map_measureReal_apply measurable_cpl m,q]; ring
  have b : (FG.sym ξ).real Bs = ξ.real Bs := by
    have := e univ MeasurableSet.univ
    rwa [preimage_univ,inter_univ] at this
  refine Measure.ext fun S hS => (measureReal_eq_measureReal_iff).1 ?_
  rw [Palm_real _ hS,Palm_real _ hS,e S hS,b]

lemma sym_cpl : (FG.sym ξ).map cpl = FG.sym ξ := by
  rw [FG.sym,Measure.map_smul,Measure.map_add _ _ measurable_cpl,cpl_two,add_comm]
  exact measurable_cpl.aemeasurable

/-- The first alternative gives unique ergodicity. -/
theorem ue_of_altC (h : AltC) : UE :=
  ue_of_gd fun _ g => (lemma1_5 g.1 g.2 fun j => h _ (g.iter j)).1

/-- **The alternative with reversal gives unique ergodicity.** -/
theorem ue_of_altD (h : AltD) : UE := by
  refine ue_of_altC fun ξ g => ?_
  by_contra c
  have r := (h ξ g).resolve_left c
  have p : (Palm ξ).map rf = Palm ξ := by
    rw [← Palm_rf g.1,← r]; exact palm_cpl g.1
  have q (j : ℕ) : (Palm^[j] (Palm ξ)).map rf = Palm^[j] (Palm ξ) := by
    rw [← rf_iter g.palm.1,p]
  have s (j : ℕ) : (Palm^[j] (Palm ξ)).map cpl = Palm^[j] (Palm ξ) := by
    rcases h _ (g.palm.iter j) with e | e
    · exact e
    · rw [e,q]
  obtain ⟨e,he⟩ := lemma1_5 g.palm.1 g.palm.2 s
  have t : FG.sym ξ = nu := eq_nu (sym_mem g.1) fun j => by
    cases j with
    | zero => exact sym_cpl
    | succ j =>
      rw [Function.iterate_succ_apply,Palm_sym g.1]; exact s j
  have := MX.prob g.1
  have : IsProbabilityMeasure nu := nu_mem.1
  have a : ξ ≪ nu := by
    rw [← t]
    intro S hS
    rw [FG.sym,smul_apply,add_apply,smul_eq_mul,mul_eq_zero,add_eq_zero] at hS
    exact (hS.resolve_left (by simp)).1
  have := he.eq_of_absolutelyContinuous g.1.2.1 a
  rw [this] at c
  exact c nu_cpl

/-- **Both positive alternatives are equivalent to unique ergodicity.** -/
theorem alternatives : List.TFAE [UE, AltC, AltD] := by
  tfae_have 1 → 2 := fun h ξ g => by rw [h ξ g.1]; exact nu_cpl
  tfae_have 2 → 3 := fun h ξ g => Or.inl (h ξ g)
  tfae_have 3 → 1 := ue_of_altD
  tfae_finish

/-- **A single ergodic law with a vanishing reversed share**, if uniqueness fails. -/
theorem single_law (h : ¬ UE) : ∃ ξ, Gd ξ ∧ Tendsto (fun n => F n (star ξ)) atTop (𝓝 0) := by
  have : ¬ AltD := fun a => h (ue_of_altD a)
  unfold AltD at this
  push Not at this
  obtain ⟨ξ,g,a,b⟩ := this
  exact ⟨ξ,g,Fstar_zero g a b⟩

lemma star_nu : star nu = nu := by
  rw [star,nu_rf,← two_smul ℝ≥0∞ nu,smul_smul,ENNReal.inv_mul_cancel (by simp) (by simp),one_smul]

lemma F_nu (n : ℕ) : F n nu = 1 := by rw [F,nu_cpl,ov_self nu_mem]

/-- **The dichotomy for the first version, for each law**: O is 0 or 1 at an ergodic law. -/
theorem O_cases (hξ : Gd ξ) : (ξ.map cpl = ξ ∧ O ξ = 1) ∨ (ξ.map cpl ≠ ξ ∧ O ξ = 0) := by
  by_cases h : ξ.map cpl = ξ
  · refine Or.inl ⟨h,tendsto_nhds_unique (F_tendsto hξ.1) ?_⟩
    simp only [F,h,ov_self hξ.1]; exact tendsto_const_nhds
  · exact Or.inr ⟨h,tendsto_nhds_unique (F_tendsto hξ.1) (F_zero hξ h)⟩

/-- **The dichotomy with reversal, for each law**: O(ξ*) is 0 or 1 at an ergodic law. -/
theorem Ostar_cases (hξ : Gd ξ) : ((ξ.map cpl = ξ ∨ ξ.map cpl = ξ.map rf) ∧ O (star ξ) = 1) ∨
    (¬ (ξ.map cpl = ξ ∨ ξ.map cpl = ξ.map rf) ∧ O (star ξ) = 0) := by
  have t := F_tendsto (star_MX hξ.1)
  by_cases h : ξ.map cpl = ξ ∨ ξ.map cpl = ξ.map rf
  · refine Or.inl ⟨h,tendsto_nhds_unique t ?_⟩
    have e : (star ξ).map cpl = star ξ := by
      rw [star_cpl]
      rcases h with h | h
      · rw [h]
      · rw [h,star,star,rf_two,add_comm]
    simp only [F,e,ov_self (star_MX hξ.1)]; exact tendsto_const_nhds
  · refine Or.inr ⟨h,tendsto_nhds_unique t ?_⟩
    push Not at h
    exact Fstar_zero hξ h.1 h.2

end Kol.Mh
