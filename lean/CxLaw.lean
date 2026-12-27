import CxCentre
import CxSmooth
import FinCycle
import KolakoskiCore.FGNu

/-! complexity-exponent, Remark 1 of §4.5: Dekking's law charges exactly the smooth words, so
L₊(K) = L(K) if K contains every smooth word; and L₊(K) = L(K) makes K recurrent. -/
namespace Kol.CX
open List Set TT TZ OM DZ Function Filter Topology MeasureTheory
variable {n : ℕ} {u v w : List Bool} {μ : Measure (ℤ → Bool)}

/-- A factor of a charged word is charged. -/
lemma cyl_infix (h : MeasurePreserving (zsh 1) μ μ) (i : u <:+: v) (p : 0 < μ (cyl v)) :
    0 < μ (cyl u) := by
  obtain ⟨A,B,rfl⟩ := i
  rw [← shift_all h A.length (meas_cyl u)]
  refine p.trans_le (measure_mono fun x hx => ?_)
  rw [shift_cyl]
  change wd x 0 (A++u++B).length = _ at hx
  rw [length_append,length_append,wd_add,wd_add] at hx
  have h1 := append_inj_left hx (by simp)
  have h2 := append_inj_right h1 (by simp)
  rwa [zero_add] at h2

/-- If the derivative of a law charges v, the law charges an expansion of v. -/
lemma lift_law (hμ : μ ∈ MX) (h : 0 < Palm μ (cyl v)) : ∃ t, 0 < μ (cyl (E t v)) := by
  rw [Palm_apply _ (meas_cyl v)] at h
  have h2 : μ (Bs ∩ Dz ⁻¹' cyl v) ≠ 0 := fun q => by rw [q,mul_zero] at h; exact lt_irrefl _ h
  by_contra! c
  refine h2 (measure_mono_null (t := Xsᶜ ∪ (cyl (E true v) ∪ cyl (E false v))) ?_ ?_)
  · rintro x ⟨h3,h4⟩
    by_cases hx : x ∈ Xs
    · right
      have h5 := (wd_Dz_iff (noTri_of_mem_Xs hx) (mem_Bs_iff.1 h3) v).1 h4
      have h6 : x ∈ cyl (E (x 0) v) := by
        change wd x 0 (E (x 0) v++[_]).length = E (x 0) v++[_] at h5
        rw [length_append,wd_add] at h5
        exact append_inj_left h5 (by simp)
      cases q : x 0 <;> rw [q] at h6
      · exact Or.inr h6
      · exact Or.inl h6
    · exact Or.inl hx
  · exact measure_union_null hμ.2.2 (measure_union_null (nonpos_iff_eq_zero.1 (c _))
      (nonpos_iff_eq_zero.1 (c _)))

lemma nu_flip (w : List Bool) : FG.nu (cyl (w.map (!·))) = FG.nu (cyl w) := by
  have h : (FG.nu).map cpl = FG.nu := FG.nu_allSym 0
  conv_rhs => rw [← h,Measure.map_apply OM.continuous_cpl.measurable (meas_cyl w)]
  congr 1
  ext x
  change wd x 0 (w.map (!·)).length = w.map (!·) ↔ wd (cpl x) 0 w.length = w
  rw [wd_cpl,length_map]
  constructor <;> intro q
  · rw [q]; simp [Function.comp_def]
  · rw [← q]; simp [Function.comp_def]

/-- Dekking's law charges every tile word. -/
lemma nu_tile (c : Bool) (ts : List Bool) : 0 < FG.nu (cyl (W c ts)) := by
  induction ts using List.reverseRecOn with
  | nil =>
    refine pos_of_ne_zero fun q => ?_
    change FG.nu (cyl [c]) = 0 at q
    have q' : FG.nu (cyl [!c]) = 0 := (nu_flip [c]).trans q
    have := measure_union_null q q'
    have e : cyl [c] ∪ cyl [!c] = univ := by
      ext x
      simp only [mem_union,mem_univ,iff_true]
      change wd x 0 1 = [c] ∨ wd x 0 1 = [!c]
      rw [wd_one]
      cases x 0 <;> cases c <;> simp
    rw [e,measure_univ] at this
    exact one_ne_zero this
  | append_singleton ts t ih =>
    rw [W,Wf_snoc]
    change 0 < FG.nu (cyl (E t (W c ts)))
    have := lift_law FG.nu_mem (v := W c ts) (by rw [FG.Palm_nu]; exact ih)
    obtain ⟨s,hs⟩ := this
    rcases Bool.eq_or_eq_not s t with rfl | rfl
    · exact hs
    · rwa [show E (!t) (W c ts) = (E t (W c ts)).map (!·) from E_not _ _,nu_flip] at hs

/-- (In4): exactly the smooth words are charged by Dekking's law. -/
theorem dekking_law : FG.nu ∈ Law Xs ∧ ∀ w, 0 < FG.nu (cyl w) ↔ DB.Smooth w := by
  refine ⟨FG.nu_mem,fun w => ⟨fun h => ?_,fun h => ?_⟩⟩
  · by_contra q
    refine h.ne' (measure_mono_null (t := Xsᶜ) (fun x hx hX => q ?_) FG.nu_mem.2.2)
    exact mem_Lg_Xs.1 ⟨x,hX,0,hx⟩
  · obtain ⟨c,ts,A,B,e,-⟩ := OM.tile_embedding w h 0
    exact cyl_infix FG.nu_mem.2.1 ⟨A,B,e.symm⟩ (nu_tile c ts)

/-- Remark 1 of §4.5. -/
theorem remark_one : (LK ⊆ LP → ∀ w ∈ LK, ∀ m, ∃ a ≥ m, Occ w a) ∧ (LS ⊆ LK → LP = LK ∧ LK = LS) := by
  refine ⟨fun h w hw => LP_LI (h hw),fun h => ?_⟩
  have e : LK ⊆ LS := by
    rintro w ⟨a,ha⟩
    change DB.Smooth w
    rw [← ha]; exact DB.smooth_seg _ _
  refine ⟨LP_sub.antisymm fun w hw => ?_,e.antisymm h⟩
  refine LP_iff.2 ⟨FG.nu,⟨inferInstance,FG.nu_mem.2.1,?_⟩,(dekking_law.2 w).2 (e hw)⟩
  refine measure_mono_null (compl_subset_compl.2 fun x hx => ?_) FG.nu_mem.2.2
  exact mem_Yh_iff.2 fun a n => h (mem_Lg_Xs.1 ⟨x,hx,a,by rw [length_wd]⟩)
end Kol.CX
#print axioms Kol.CX.dekking_law
#print axioms Kol.CX.remark_one
