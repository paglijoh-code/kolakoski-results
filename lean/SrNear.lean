import SrCross
import SrCount
import DkWinLp

/-! short-returns, Section 6: a second copy of the type of the n-cell of site 0, a copy to the
right, and the passage to fair letters (6.4). -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory
variable {x y : ℤ → Bool}

/-- The site z is the copy of site 0 in an n-cell of the same type in the h-cell of site 0. -/
def Cp (n h : ℕ) (z : ℤ) (x : ℤ → Bool) : Prop :=
  tl h x ≤ z ∧ z < th h x ∧ kz n (zsh z x) = kz n x ∧ tl n (zsh z x) = tl n x

lemma meas_Cp (n h : ℕ) (z : ℤ) : MeasurableSet {x | Cp n h z x} := by
  have e : {x | Cp n h z x} = ({x | tl h x ≤ z} ∩ {x | z < th h x}) ∩
      ((⋃ v, ({x | kz n (zsh z x) = v} ∩ {x | kz n x = v})) ∩ {x | tl n (zsh z x) = tl n x}) := by
    ext x
    have : (∃ v, kz n (zsh z x) = v ∧ kz n x = v) ↔ kz n (zsh z x) = kz n x :=
      ⟨fun ⟨v,a,b⟩ => a.trans b.symm,fun a => ⟨_,a,rfl⟩⟩
    simp only [Cp,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq,this]
    tauto
  rw [e]
  exact ((measurableSet_le (measurable_tl h) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_th h))).inter
    ((MeasurableSet.iUnion fun v => (measurable_zsh z (measurableSet_kz_eq n v)).inter
      (measurableSet_kz_eq n v)).inter
      (measurableSet_eq_fun ((measurable_tl n).comp (measurable_zsh z)) (measurable_tl n)))

lemma Cp.symm {n h : ℕ} {z : ℤ} (hx : x ∈ Xs) (c : Cp n h z x) : Cp n h (-z) (zsh z x) := by
  obtain ⟨a,b,k,t⟩ := c
  have := tile_zsh h hx ⟨a,b⟩
  have p := tl_nonpos_th_pos h hx
  have e : zsh (-z) (zsh z x) = x := by rw [zsh_zsh,neg_add_cancel,zsh_zero]
  exact ⟨by omega,by omega,by rw [e,k],by rw [e,t]⟩

lemma Cp.trans {n h : ℕ} {z w : ℤ} (hx : x ∈ Xs) (c : Cp n h z x) (d : Cp n h w (zsh z x)) :
    Cp n h (w+z) x := by
  obtain ⟨a,b,k,t⟩ := c
  obtain ⟨a',b',k',t'⟩ := d
  have := tile_zsh h hx ⟨a,b⟩
  rw [zsh_zsh] at k' t'
  exact ⟨by omega,by omega,k'.trans k,t'.trans t⟩

/-- If the type occurs twice in the h-cell, site 0 has a copy. -/
lemma copy_ex {n h : ℕ} (k : n ≤ h) (hx : x ∈ Xs) (o : ¬Once n h x) : ∃ z, z ≠ 0 ∧ Cp n h z x := by
  unfold Once at o
  push Not at o
  obtain ⟨z,a,b,c,d⟩ := o
  have hz := zsh_mem_Xs hx z
  have p := tl_nonpos_th_pos n hx
  have p' := tl_nonpos_th_pos n hz
  have l := ln_int n hx
  have l' := ln_int n hz
  rw [c] at l'
  have r := tile_zsh h hx ⟨a,b⟩
  have r' := tile_le k hz
  have i : tl n (zsh z x) ≤ tl n (zsh z x)-tl n x ∧ tl n (zsh z x)-tl n x < th n (zsh z x) := by omega
  have q := tile_zsh n hz i
  have q' := kz_zsh n hz i
  rw [zsh_zsh] at q q'
  refine ⟨tl n (zsh z x)-tl n x+z,fun e => ?_,by omega,by omega,q'.trans c,by omega⟩
  have := d (by omega)
  omega

/-- A site with a copy to the left is carried to a site with a copy to the right. So at least half
of the sites with a copy have a copy to the right. -/
theorem right_half (n h : ℕ) : nu.real {x | ∃ z, z ≠ 0 ∧ Cp n h z x} ≤
    2*nu.real {x | ∃ z, 0 < z ∧ Cp n h z x} := by
  let A (z : ℕ) : Set (ℤ → Bool) := {x | Cp n h (-(z+1:ℤ)) x} ∩ ⋂ w : ℕ, ⋂ _ : w < z, {x | Cp n h (-(w+1:ℤ)) x}ᶜ
  let D (z : ℕ) : Set (ℤ → Bool) := {x | Cp n h (z+1:ℤ) x} ∩ ⋂ w : ℕ, ⋂ _ : w < z, {x | Cp n h (w+1:ℤ) x}ᶜ
  have mD (z : ℕ) : MeasurableSet (D z) :=
    (meas_Cp n h _).inter (.iInter fun w => .iInter fun _ => (meas_Cp n h _).compl)
  have dj : Pairwise (Function.onFun Disjoint D) := by
    have key (i j : ℕ) (ij : i < j) : Disjoint (D i) (D j) := Set.disjoint_left.2 fun x a b =>
      (Set.mem_iInter₂.1 b.2 i ij) a.1
    intro i j ij
    rcases lt_or_gt_of_ne ij with g | g
    · exact key i j g
    · exact (key j i g).symm
  have R : ∑' z, nu (D z) ≤ nu {x | ∃ z, 0 < z ∧ Cp n h z x} := by
    rw [← measure_iUnion dj mD]
    exact measure_mono (Set.iUnion_subset fun z x a => ⟨z+1,by omega,a.1⟩)
  have AD (z : ℕ) : nu (A z) ≤ nu (D z) := by
    rw [← (mp_zsh nu_mem (-(z+1:ℤ))).measure_preimage (mD z).nullMeasurableSet]
    refine measure_mono_ae ?_
    filter_upwards [ae_Xs nu_mem] with x hx a
    have s := Cp.symm hx a.1
    rw [neg_neg] at s
    refine ⟨s,Set.mem_iInter₂.2 fun w hw c => ?_⟩
    have t := Cp.trans hx a.1 c
    refine Set.mem_iInter₂.1 a.2 (z-w-1) (by omega) ?_
    change Cp n h _ x
    convert t using 1
    omega
  have L : nu {x | ∃ z, z < 0 ∧ Cp n h z x} ≤ nu {x | ∃ z, 0 < z ∧ Cp n h z x} := by
    classical
    refine le_trans (measure_mono ?_) ((measure_iUnion_le A).trans ((tsum_le_tsum (f := fun z => nu (A z)) AD).trans R))
    rintro x ⟨z,z0,c⟩
    have e : ∃ w : ℕ, Cp n h (-(w+1:ℤ)) x := ⟨(-z-1).toNat,by convert c using 1; omega⟩
    exact Set.mem_iUnion.2 ⟨Nat.find e,Nat.find_spec e,Set.mem_iInter₂.2 fun w hw => Nat.find_min e hw⟩
  have L' : nu.real {x | ∃ z, z < 0 ∧ Cp n h z x} ≤ nu.real {x | ∃ z, 0 < z ∧ Cp n h z x} :=
    ENNReal.toReal_mono (measure_ne_top _ _) L
  have u := measureReal_union_le (μ := nu) {x | ∃ z, z < 0 ∧ Cp n h z x} {x | ∃ z, 0 < z ∧ Cp n h z x}
  have s : nu.real {x | ∃ z, z ≠ 0 ∧ Cp n h z x} ≤
      nu.real ({x | ∃ z, z < 0 ∧ Cp n h z x} ∪ {x | ∃ z, 0 < z ∧ Cp n h z x}) := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro x ⟨z,a,c⟩
    rcases lt_or_gt_of_ne a with g | g
    · exact Or.inl ⟨z,g,c⟩
    · exact Or.inr ⟨z,g,c⟩
  linarith

/-- Among the next G n-cells to the right, inside the 2n-cell, one has the type of the n-cell of
site 0. The row n is DD^[n] x, and by the crossing rule its columns agree. -/
def Near (n G : ℕ) (x : ℤ → Bool) : Prop := ∃ l ∈ Finset.Icc 1 G, (l:ℤ) < th n (DD^[n] x) ∧
  DD^[n] x l = DD^[n] x 0 ∧ Od.g val (wd (DD^[n] x) 0 l) (ps n x) = ps n x

/-- **Claim 2** in the form used: a cell to the right has the same type if and only if its letter
is the same and the word between does not move the column. -/
theorem claim_two (n : ℕ) (hx : x ∈ Xs) {z : ℤ} {l : ℕ} (h : Dk.En n x l ≤ z ∧ z < Dk.En n x (l+1)) :
    kz n (zsh z x) = kz n x ↔
      DD^[n] x l = DD^[n] x 0 ∧ Od.g val (wd (DD^[n] x) 0 l) (ps n x) = ps n x := by
  obtain ⟨a,b⟩ := cross n hx h
  rw [kz,kz,a,b,List.cons.injEq,zsh_apply,zero_add]

/-- A copy to the right in the (n+r)-cell is one of the next 2^r cells. -/
lemma near_of {n r G : ℕ} (hr : r ≤ n) (hG : 2^r ≤ G) (hx : x ∈ Xs) {z : ℤ} (z0 : 0 < z)
    (c : Cp n (n+r) z x) : Near n G x := by
  obtain ⟨-,b,k,t⟩ := c
  have m := En_mono n hx
  obtain ⟨l,h⟩ := cell_of n hx z
  have hy := it_Xs n hx
  have l1 : 1 ≤ l := by
    by_contra q
    have := m.monotone (show l+1 ≤ 1 by omega)
    rw [En_one] at this
    have := tile_zsh n hx (z := z) ⟨by have := tl_nonpos_th_pos n hx; omega,by omega⟩
    omega
  have lt : l < th r (DD^[n] x) := by
    rw [← En_one (n+r),En_comp,En_one] at b
    exact m.lt_iff_lt.1 (h.1.trans_lt b)
  have tb := (tile_bounds r hy).2
  have tl := (tile_le hr hy).2
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ l by omega)
  have q := (claim_two n hx h).1 k
  refine ⟨j,Finset.mem_Icc.2 ⟨by omega,?_⟩,by omega,q⟩
  have : (j:ℤ) < (2^r:ℕ) := by push_cast; omega
  omega

/-- The sum over the return words of the row y from its site 0. -/
noncomputable def fs (n G : ℕ) (y : ℤ → Bool) : ℝ := ∑ l ∈ Finset.Icc 1 G,
  if (l:ℤ) < th n y ∧ y l = y 0 then fixn val n (wd y 0 l) else 0

/-- The sites whose row returns to its letter after l places by a word that keeps the column s. -/
def St (n l : ℕ) (v : List Bool) : Set (ℤ → Bool) :=
  {y | ((l:ℤ) < th n y ∧ y l = y 0) ∧ Od.g val (wd y 0 l) (v.drop 1) = v.drop 1 ∧ [y 0] = v.take 1}

lemma meas_ret (n l : ℕ) : MeasurableSet {y : ℤ → Bool | (l:ℤ) < th n y ∧ y l = y 0} :=
  (measurableSet_lt measurable_const (measurable_th n)).inter
    (measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _))
lemma meas_St (n l : ℕ) (v : List Bool) : MeasurableSet (St n l v) := by
  show MeasurableSet ({y : ℤ → Bool | (l:ℤ) < th n y ∧ y l = y 0} ∩
    ({y | Od.g val (wd y 0 l) (v.drop 1) = v.drop 1} ∩ {y | [y 0] = v.take 1}))
  refine (meas_ret n l).inter (MeasurableSet.inter ?_ ?_)
  · exact measurable_wd 0 l (t := {w | Od.g val w (v.drop 1) = v.drop 1}) trivial
  · have m : Measurable fun y : ℤ → Bool => y 0 := measurable_pi_apply 0
    exact m (t := {b : Bool | [b] = v.take 1}) .of_discrete
lemma measurable_fs (n G : ℕ) : Measurable (fs n G) := by
  refine Finset.measurable_sum _ fun l _ => .ite (meas_ret n l) ?_ measurable_const
  exact @Measurable.comp _ _ _ _ ⊤ _ (fixn val n) _ measurable_from_top (measurable_wd 0 l)

lemma fixn_bounds (n : ℕ) (V : List Bool) : 0 ≤ fixn val n V ∧ fixn val n V ≤ 1 :=
  ⟨pr_nonneg _ _,pr_le_one _ _⟩
lemma fs_bounds (n G : ℕ) (y : ℤ → Bool) : 0 ≤ fs n G y ∧ fs n G y ≤ G := by
  constructor
  · exact Finset.sum_nonneg fun l _ => by split_ifs; exacts [(fixn_bounds _ _).1,le_rfl]
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun l _ => ?_).trans (by simp)
    split_ifs; exacts [(fixn_bounds _ _).2,zero_le_one]
lemma fs_int (n G : ℕ) : Integrable (fs n G) nu :=
  .of_bound (measurable_fs n G).aestronglyMeasurable G (ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (fs_bounds n G y).1]; exact (fs_bounds n G y).2)

lemma ri (n l : ℕ) : Integrable (fun y : ℤ → Bool =>
    if (l:ℤ) < th n y ∧ y l = y 0 then 2^n*fixn val n (wd y 0 l) else 0) nu := by
  refine .of_bound (Measurable.aestronglyMeasurable (.ite (meas_ret n l) ?_ measurable_const)) (2^n)
    (ae_of_all _ fun y => ?_)
  · exact @Measurable.comp _ _ _ _ ⊤ _ (fun w => 2^n*fixn val n w) _ measurable_from_top (measurable_wd 0 l)
  · have b := fixn_bounds n (wd y 0 l)
    split_ifs
    · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) b.1)]
      exact mul_le_of_le_one_right (by positivity) b.2
    · simp

/-- Fair letters: the columns kept by the return word. -/
lemma sum_St (n l : ℕ) (y : ℤ → Bool) : ∑ v ∈ KS n, (St n l v).indicator (fun _ => (1:ℝ)) y ≤
    if (l:ℤ) < th n y ∧ y l = y 0 then 2^n*fixn val n (wd y 0 l) else 0 := by
  classical
  split_ifs with c
  · have e : ∑ v ∈ KS n, (St n l v).indicator (fun _ => (1:ℝ)) y =
        (((KS n).filter fun v => y ∈ St n l v).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun v _ => Set.indicator_apply _ _ _
    have f : 2^n*fixn val n (wd y 0 l) = ((Finset.univ.filter fun s : Fin n → Bool =>
        Od.g val (wd y 0 l) (List.ofFn s) = List.ofFn s).card : ℝ) := by
      unfold fixn pr
      rw [mul_div_cancel₀ _ (by positivity)]
      congr!
    rw [e,f]
    norm_cast
    refine le_trans (Finset.card_le_card fun v hv => ?_)
      (Finset.card_image_le (f := fun s : Fin n → Bool => y 0::List.ofFn s))
    obtain ⟨h1,-,h2,h3⟩ := Finset.mem_filter.1 hv
    have len := mem_KS.1 h1
    cases v with
    | nil => simp at len
    | cons a s =>
      have hs : s.length = n := by simpa using len
      subst hs
      refine Finset.mem_image.2 ⟨s.get,Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩,?_⟩
      · rw [List.ofFn_get]; exact h2
      · rw [List.ofFn_get]; simpa using h3
  · refine le_of_eq (Finset.sum_eq_zero fun v _ => Set.indicator_of_notMem (s := St n l v) (fun h => c h.1) _)

/-- **(6.4)**: the change from the length-weighted law of the column to fair letters. -/
theorem six_four (n G : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    nu.real {x | Near n G x ∧ (Lty (kz n x):ℝ) ≤ Λ} ≤ Λ*(2/3)^n*∫ y, fs n G y ∂nu := by
  have one (v : List Bool) (hv : v ∈ KS n) :
      nu.real ({x | Near n G x ∧ (Lty (kz n x):ℝ) ≤ Λ} ∩ {x | kz n x = v}) ≤
      Λ/3^n*∑ l ∈ Finset.Icc 1 G, nu.real (St n l v) := by
    by_cases q : (Lty v:ℝ) ≤ Λ
    · have mU : MeasurableSet (⋃ l ∈ Finset.Icc 1 G, St n l v) :=
        Finset.measurableSet_biUnion _ fun l _ => meas_St n l v
      have s : {x | Near n G x ∧ (Lty (kz n x):ℝ) ≤ Λ} ∩ {x | kz n x = v} ⊆
          {x | kz n x = v} ∩ DD^[n] ⁻¹' ⋃ l ∈ Finset.Icc 1 G, St n l v := by
        rintro x ⟨⟨⟨l,hl,a,b,c⟩,-⟩,k⟩
        refine ⟨k,Set.mem_iUnion₂.2 ⟨l,hl,⟨a,b⟩,?_,?_⟩⟩
        · have : v.drop 1 = ps n x := by rw [← (k : kz n x = v)]; rfl
          rw [this]; exact c
        · rw [← (k : kz n x = v)]; rfl
      refine (measureReal_mono s (measure_ne_top _ _)).trans ?_
      rw [type_row n hv mU]
      refine mul_le_mul (by gcongr) ?_ measureReal_nonneg (by positivity)
      exact (measureReal_mono inter_subset_left (measure_ne_top _ _)).trans
        (measureReal_biUnion_finset_le _ _)
    · have : {x | Near n G x ∧ (Lty (kz n x):ℝ) ≤ Λ} ∩ {x | kz n x = v} = ∅ := by
        refine Set.eq_empty_of_forall_notMem ?_
        rintro x ⟨⟨-,a⟩,k⟩
        rw [(k : kz n x = v)] at a; exact q a
      rw [this,measureReal_empty]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => measureReal_nonneg)
  rw [← sum_kz n]
  refine (Finset.sum_le_sum one).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  have ii (l : ℕ) (v : List Bool) : Integrable ((St n l v).indicator fun _ => (1:ℝ)) nu :=
    (integrable_const _).indicator (meas_St n l v)
  have row (l : ℕ) : ∑ v ∈ KS n, nu.real (St n l v) ≤ ∫ y,
      (if (l:ℤ) < th n y ∧ y l = y 0 then 2^n*fixn val n (wd y 0 l) else 0) ∂nu := by
    have e : ∑ v ∈ KS n, nu.real (St n l v) =
        ∫ y, ∑ v ∈ KS n, (St n l v).indicator (fun _ => (1:ℝ)) y ∂nu := by
      rw [integral_finsetSum _ fun v _ => ii l v]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [integral_indicator_const _ (meas_St n l v)]; simp
    rw [e]
    exact integral_mono (integrable_finsetSum _ fun v _ => ii l v) (ri n l) (sum_St n l)
  have tot : ∑ l ∈ Finset.Icc 1 G, ∫ y,
      (if (l:ℤ) < th n y ∧ y l = y 0 then 2^n*fixn val n (wd y 0 l) else 0) ∂nu =
      2^n*∫ y, fs n G y ∂nu := by
    rw [← integral_finsetSum _ fun l _ => ri n l,← integral_const_mul]
    congr 1; funext y
    rw [fs,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
  calc _ ≤ Λ/3^n*(2^n*∫ y, fs n G y ∂nu) := by
        rw [← tot]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => row l) (by positivity)
    _ = _ := by rw [div_pow]; ring

end Kol.Sr
#print axioms Kol.Sr.right_half
#print axioms Kol.Sr.near_of
#print axioms Kol.Sr.six_four
