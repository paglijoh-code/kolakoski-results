import KcTen
import KcCor

/-! `results/measures/matched-share`, the observable at a bottom site: the overlap of two stationary
laws read through the tile types of height n, its decrease in n and its limit, one minus the total
variation distance. -/
namespace Kol.Mh
open Kol.TT Kol.TZ Kol.FG Set MeasureTheory Filter Topology
variable {x y : ℤ → Bool} {μ ν : Measure (ℤ → Bool)} {n r : ℕ} {A : Set (ℤ → Bool)}

/-- Total variation distance with maximum 1. -/
noncomputable def tv (μ ν : Measure (ℤ → Bool)) : ℝ :=
  ⨆ A : {A : Set (ℤ → Bool) // MeasurableSet A}, |μ.real A-ν.real A|

/-- The event depends only on the letters at the sites -r, …, r. -/
def Wn (r : ℕ) (A : Set (ℤ → Bool)) : Prop :=
  MeasurableSet A ∧ ∀ x y : ℤ → Bool, (∀ z : ℤ, -(r:ℤ) ≤ z → z ≤ r → x z = y z) → (x ∈ A ↔ y ∈ A)

/-- Total variation distance of the laws of the word on [-r,r]. -/
noncomputable def tvr (r : ℕ) (μ ν : Measure (ℤ → Bool)) : ℝ :=
  ⨆ A : {A : Set (ℤ → Bool) // Wn r A}, |μ.real A-ν.real A|

/-- The overlap of two laws read through the tile type of height n. -/
noncomputable def ov (n : ℕ) (μ ν : Measure (ℤ → Bool)) : ℝ :=
  ∑ y ∈ KS n, min (μ.real {x | kz n x = y}) (ν.real {x | kz n x = y})

/-- The event depends only on the type and the offset at height n. -/
def Det (n : ℕ) (A : Set (ℤ → Bool)) : Prop :=
  MeasurableSet A ∧ ∀ x ∈ Xs, ∀ y ∈ Xs, kz n x = kz n y → tl n x = tl n y → x ∈ A → y ∈ A

lemma inv_univ : FG.Inv (univ : Set (ℤ → Bool)) := ⟨MeasurableSet.univ,rfl⟩

lemma type_mass (hμ : μ ∈ MX) (n : ℕ) (y : List Bool) :
    μ.real {x | kz n x = y} = Lty y*μ.real (Of n y 0) := by
  have := mass_key hμ inv_univ n y
  rwa [univ_inter,univ_inter] at this

lemma offset_mass (hμ : μ ∈ MX) (n : ℕ) {y : List Bool} {j : ℕ} (hj : j < Lty y) :
    μ.real (Of n y j) = μ.real (Of n y 0) := by
  have := offset_uniform hμ inv_univ n hj
  rwa [univ_inter,univ_inter] at this

lemma sum_types (hμ : μ ∈ MX) (n : ℕ) : ∑ y ∈ KS n, μ.real {x | kz n x = y} = 1 := by
  have := MX.prob hμ
  have h := sum_kz (μ := μ) n univ
  simpa only [univ_inter,probReal_univ] using h

lemma one_sub_ov (hμ : μ ∈ MX) (n : ℕ) (ν : Measure (ℤ → Bool)) :
    1-ov n μ ν = ∑ y ∈ KS n, (μ.real {x | kz n x = y}-
      min (μ.real {x | kz n x = y}) (ν.real {x | kz n x = y})) := by
  rw [Finset.sum_sub_distrib,sum_types hμ,ov]

lemma ov_comm (n : ℕ) (μ ν : Measure (ℤ → Bool)) : ov n μ ν = ov n ν μ :=
  Finset.sum_congr rfl fun _ _ => min_comm _ _

lemma ov_nonneg (n : ℕ) (μ ν : Measure (ℤ → Bool)) : 0 ≤ ov n μ ν :=
  Finset.sum_nonneg fun _ _ => le_min measureReal_nonneg measureReal_nonneg

lemma ov_le_one (hμ : μ ∈ MX) (n : ℕ) (ν : Measure (ℤ → Bool)) : ov n μ ν ≤ 1 := by
  rw [← sum_types hμ n]
  exact Finset.sum_le_sum fun _ _ => min_le_left _ _

lemma ov_self (hμ : μ ∈ MX) (n : ℕ) : ov n μ μ = 1 := by
  rw [← sum_types hμ n]
  exact Finset.sum_congr rfl fun _ _ => min_self _

/-- An event that depends on type and offset has masses that differ by at most the deficit. -/
theorem det_le (hμ : μ ∈ MX) (hν : ν ∈ MX) (h : Det n A) : μ.real A-ν.real A ≤ 1-ov n μ ν := by
  have := MX.prob hμ
  have := MX.prob hν
  rw [one_sub_ov hμ,← sum_kz (μ := μ) n A,← sum_kz (μ := ν) n A,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [sum_Of hμ,sum_Of hν,type_mass hμ,type_mass hν,← mul_min_of_nonneg _ _ (Nat.cast_nonneg _),
    ← mul_sub,← Finset.sum_sub_distrib]
  refine (Finset.sum_le_card_nsmul _ _ (μ.real (Of n y 0)-min (μ.real (Of n y 0)) (ν.real (Of n y 0)))
    fun j hj => ?_).trans (by rw [Finset.card_range,nsmul_eq_mul])
  have hj := Finset.mem_range.1 hj
  by_cases q : ∃ x ∈ Xs, x ∈ A ∧ x ∈ Of n y j
  · obtain ⟨x,hx,xA,xO⟩ := q
    have e (ξ : Measure (ℤ → Bool)) (hξ : ξ ∈ MX) : ξ.real (A ∩ Of n y j) = ξ.real (Of n y 0) := by
      rw [← offset_mass hξ n hj]
      refine measureReal_congr ?_
      filter_upwards [ae_Xs hξ] with z hz
      exact ⟨fun a => a.2,fun a => ⟨h.2 x hx z hz (xO.1.trans a.1.symm) (xO.2.trans a.2.symm) xA,a⟩⟩
    rw [e μ hμ,e ν hν]
    linarith [min_le_right (μ.real (Of n y 0)) (ν.real (Of n y 0))]
  · have e (ξ : Measure (ℤ → Bool)) (hξ : ξ ∈ MX) : ξ.real (A ∩ Of n y j) = 0 := by
      have := MX.prob hξ
      refine (measureReal_eq_zero_iff (measure_ne_top _ _)).2 (measure_eq_zero_iff_ae_notMem.2 ?_)
      filter_upwards [ae_Xs hξ] with z hz a using q ⟨z,hz,a.1,a.2⟩
    rw [e μ hμ,e ν hν]
    linarith [min_le_left (μ.real (Of n y 0)) (ν.real (Of n y 0))]

lemma det_abs (hμ : μ ∈ MX) (hν : ν ∈ MX) (h : Det n A) : |μ.real A-ν.real A| ≤ 1-ov n μ ν := by
  rw [abs_le]
  have a := det_le hμ hν h
  have b := det_le hν hμ h
  rw [ov_comm] at b
  constructor <;> linarith

/-- The deficit is attained by an event. -/
theorem det_max (hμ : μ ∈ MX) (hν : ν ∈ MX) (n : ℕ) :
    ∃ A, Det n A ∧ μ.real A-ν.real A = 1-ov n μ ν := by
  classical
  have := MX.prob hμ
  have := MX.prob hν
  let S : Set (List Bool) := {y | ν.real {x | kz n x = y} ≤ μ.real {x | kz n x = y}}
  refine ⟨{x | kz n x ∈ S},⟨measurableSet_kz n S,fun x _ y _ e _ a => ?_⟩,?_⟩
  · change kz n y ∈ S
    rw [← e]; exact a
  have e (ξ : Measure (ℤ → Bool)) (hξ : ξ ∈ MX) : ξ.real {x | kz n x ∈ S} =
      ∑ y ∈ KS n, if y ∈ S then ξ.real {x | kz n x = y} else 0 := by
    have := MX.prob hξ
    rw [← sum_kz (μ := ξ) n]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with q
    · congr 1; ext x
      exact ⟨fun a => a.2,fun a => ⟨by change kz n x ∈ S; rw [show kz n x = y from a]; exact q,a⟩⟩
    · rw [show {x | kz n x ∈ S} ∩ {x | kz n x = y} = ∅ from ?_,measureReal_empty]
      ext x
      simp only [mem_inter_iff,Set.mem_ofPred_eq,mem_empty_iff_false,iff_false,not_and]
      rintro a rfl; exact q a
  rw [e μ hμ,e ν hν,one_sub_ov hμ,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with q
  · rw [min_eq_right q]
  · rw [min_eq_left (not_le.1 q).le]; ring

/-- **The overlap decreases in the height.** -/
theorem ov_anti (hμ : μ ∈ MX) (hν : ν ∈ MX) : Antitone fun n => ov n μ ν := by
  intro n m h
  obtain ⟨A,d,e⟩ := det_max hμ hν n
  have : Det m A := ⟨d.1,fun x hx y hy k t a => by
    obtain ⟨p,q⟩ := Sr.key_down h hx hy k t
    exact d.2 x hx y hy p q a⟩
  have := det_le hμ hν this
  change ov m μ ν ≤ ov n μ ν
  linarith

lemma diff_le (hμ : μ ∈ MX) (hν : ν ∈ MX) (A : Set (ℤ → Bool)) : |μ.real A-ν.real A| ≤ 1 := by
  have := MX.prob hμ
  have := MX.prob hν
  have a := measureReal_nonneg (μ := μ) (s := A)
  have b := measureReal_nonneg (μ := ν) (s := A)
  have c := measureReal_le_one (μ := μ) (s := A)
  have d := measureReal_le_one (μ := ν) (s := A)
  rw [abs_le]; constructor <;> linarith

lemma le_tv (hμ : μ ∈ MX) (hν : ν ∈ MX) (hA : MeasurableSet A) : |μ.real A-ν.real A| ≤ tv μ ν :=
  le_ciSup (f := fun A : {A : Set (ℤ → Bool) // MeasurableSet A} => |μ.real A-ν.real A|)
    ⟨1,by rintro _ ⟨B,rfl⟩; exact diff_le hμ hν _⟩ ⟨A,hA⟩

/-- **The overlap is at least one minus the distance.** -/
theorem tv_le_ov (hμ : μ ∈ MX) (hν : ν ∈ MX) (n : ℕ) : 1-tv μ ν ≤ ov n μ ν := by
  obtain ⟨A,d,e⟩ := det_max hμ hν n
  have := (le_abs_self _).trans (le_tv hμ hν d.1)
  linarith

/-- A tile end lies near the origin. -/
def Bad (n r : ℕ) : Set (ℤ → Bool) := {x | -(r:ℤ) < tl n x ∨ th n x ≤ r}

lemma measurableSet_Bad (n r : ℕ) : MeasurableSet (Bad n r) :=
  (measurableSet_lt measurable_const (measurable_tl n)).union
    (measurableSet_le (measurable_th n) measurable_const)

/-- **The sites within r of a tile end have mass at most 2r(3/4)^n.** -/
theorem bad_le (hμ : μ ∈ MX) (n r : ℕ) : μ.real (Bad n r) ≤ 2*r*(3/4)^n := by
  have := MX.prob hμ
  have h : μ.real (Bad n r) ≤ μ.real (⋃ z ∈ Finset.Ioc (-(r:ℤ)) r, zsh z ⁻¹' Aset n) := by
    rw [measureReal_def,measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_Xs hμ] with x hx h
    have h1 := tl_nonpos n hx
    have h2 := th_pos n hx
    refine mem_iUnion₂.2 ?_
    rcases h with h | h
    · exact ⟨tl n x,Finset.mem_Ioc.2 (by omega),(ends_mem_Aset n hx).1⟩
    · exact ⟨th n x,Finset.mem_Ioc.2 (by omega),(ends_mem_Aset n hx).2⟩
  refine h.trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have h1 (z : ℤ) : μ.real (zsh z ⁻¹' Aset n) = μ.real (Aset n) :=
    (mp_zsh hμ z).measureReal_preimage (measurableSet_Aset n).nullMeasurableSet
  simp only [h1,Finset.sum_const,Int.card_Ioc,nsmul_eq_mul]
  rw [show (((r:ℤ)-(-(r:ℤ))).toNat : ℝ) = 2*r by
    rw [show ((r:ℤ)-(-(r:ℤ))).toNat = 2*r by omega]; push_cast; ring]
  exact mul_le_mul_of_nonneg_left (Aset_le hμ n) (by positivity)

lemma window_one (hμ : μ ∈ MX) (hν : ν ∈ MX) (h : Wn r A) (n : ℕ) :
    μ.real A-ν.real A ≤ 1-ov n μ ν+2*r*(3/4)^n := by
  have := MX.prob hμ
  have := MX.prob hν
  have d : Det n (A \ Bad n r) := ⟨h.1.diff (measurableSet_Bad n r),fun x hx y hy k t a => by
    have ex := ln_int n hx
    have ey := ln_int n hy
    rw [k] at ex
    have b : -(r:ℤ) ≥ tl n x ∧ (r:ℤ) < th n x := by
      have := a.2
      simp only [Bad,Set.mem_ofPred_eq,not_or,not_lt,not_le] at this; exact this
    refine ⟨(h.2 x y fun z h1 h2 => same_tile n hx hy k t (by omega) (by omega)).1 a.1,?_⟩
    simp only [Bad,Set.mem_ofPred_eq,not_or,not_lt,not_le]
    omega⟩
  have a := det_le hμ hν d
  have b := bad_le hμ n r
  have c := measureReal_union_le (μ := μ) (A \ Bad n r) (Bad n r)
  have e : μ.real A ≤ μ.real ((A \ Bad n r) ∪ Bad n r) :=
    measureReal_mono (by rw [Set.sdiff_union_self]; exact subset_union_left)
  have f : ν.real (A \ Bad n r) ≤ ν.real A := measureReal_mono Set.sdiff_subset
  linarith

lemma window_abs (hμ : μ ∈ MX) (hν : ν ∈ MX) (h : Wn r A) (n : ℕ) :
    |μ.real A-ν.real A| ≤ 1-ov n μ ν+2*r*(3/4)^n := by
  rw [abs_le]
  have a := window_one hμ hν h n
  have b := window_one hν hμ h n
  rw [ov_comm] at b
  constructor <;> linarith

/-- **The upper bound by the words on [-r,r].** The note has 4r in place of 2r. -/
theorem ov_le_window (hμ : μ ∈ MX) (hν : ν ∈ MX) (n r : ℕ) :
    ov n μ ν ≤ 1-tvr r μ ν+2*r*(3/4)^n := by
  have : Nonempty {A : Set (ℤ → Bool) // Wn r A} := ⟨⟨univ,MeasurableSet.univ,fun _ _ _ => Iff.rfl⟩⟩
  have : tvr r μ ν ≤ 1-ov n μ ν+2*r*(3/4)^n := ciSup_le fun A => window_abs hμ hν A.2 n
  linarith

lemma tv_nonneg (hμ : μ ∈ MX) (hν : ν ∈ MX) : 0 ≤ tv μ ν :=
  (abs_nonneg _).trans (le_tv hμ hν MeasurableSet.univ)

lemma tv_le_one (hμ : μ ∈ MX) (hν : ν ∈ MX) : tv μ ν ≤ 1 := by
  have : Nonempty {A : Set (ℤ → Bool) // MeasurableSet A} := ⟨⟨univ,MeasurableSet.univ⟩⟩
  exact ciSup_le fun A => diff_le hμ hν _

open scoped symmDiff in
/-- **The overlap tends to one minus the total variation distance.** -/
theorem ov_tendsto (hμ : μ ∈ MX) (hν : ν ∈ MX) :
    Tendsto (fun n => ov n μ ν) atTop (𝓝 (1-tv μ ν)) := by
  have := MX.prob hμ
  have := MX.prob hν
  have b : BddBelow (range fun n => ov n μ ν) := ⟨0,by rintro _ ⟨n,rfl⟩; exact ov_nonneg n μ ν⟩
  have t := tendsto_atTop_ciInf (ov_anti hμ hν) b
  set I := ⨅ n, ov n μ ν with hI
  have lo : 1-tv μ ν ≤ I := le_ciInf fun n => tv_le_ov hμ hν n
  have hi : tv μ ν ≤ 1-I := by
    have : Nonempty {A : Set (ℤ → Bool) // MeasurableSet A} := ⟨⟨univ,MeasurableSet.univ⟩⟩
    refine ciSup_le fun ⟨A,hA⟩ => le_of_forall_pos_le_add fun ε he => ?_
    obtain ⟨G,R,hG,g,w⟩ := exists_window (μ := μ+ν) hA (half_pos he)
    rw [measureReal_add_apply] at g
    have s (ξ : Measure (ℤ → Bool)) [IsProbabilityMeasure ξ] : |ξ.real A-ξ.real G| ≤ ξ.real (A ∆ G) :=
      abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet hG.nullMeasurableSet
    have wn : Wn R G := ⟨hG,fun x y h => w x y fun z hz => by
      have := abs_lt.1 hz; exact h z this.1.le this.2.le⟩
    have p : |μ.real G-ν.real G| ≤ 1-I := by
      have l := t.const_sub 1 |>.add (((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).const_mul (2*(R:ℝ))))
      rw [mul_zero,add_zero] at l
      exact ge_of_tendsto' l fun n => window_abs hμ hν wn n
    have a1 := abs_le.1 (s μ)
    have a2 := abs_le.1 (s ν)
    have a3 := abs_le.1 p
    change |μ.real A-ν.real A| ≤ _
    rw [abs_le]; constructor <;> linarith
  rwa [show 1-tv μ ν = I by linarith]

end Kol.Mh
