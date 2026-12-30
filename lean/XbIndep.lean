import XbPair
import OdFar

/-! exact-birth, Step 3: the type of the m-cell is independent of every quantity m rows up that does
not change under complementation; and the mean of the entropy bound of one tile of height 12. -/
namespace Kol.Xb
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Kol.Sr Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool}

lemma kz_ne (n : ℕ) (x : ℤ → Bool) : kz n x ≠ [] := by rw [kz_ps]; simp

lemma indep_one {m : ℕ} {v : List Bool} (hv : v ∈ KS m) {E : Set (ℤ → Bool)}
    (hE : MeasurableSet E) (i : cpl ⁻¹' E = E) :
    nu.real ({x | kz m x = v} ∩ DD^[m] ⁻¹' E) = nu.real {x | kz m x = v}*nu.real E := by
  have := MX.prob nu_mem
  have go {E : Set (ℤ → Bool)} (hE : MeasurableSet E) (i : cpl ⁻¹' E = E) :
      nu.real ({x | kz m x = v} ∩ DD^[m] ⁻¹' E) = Lty v/3^m*(nu.real E/2) := by
    rw [type_row m hv hE]
    rcases v with _ | ⟨c,s⟩
    · have := mem_KS.1 hv; simp at this
    have : {y : ℤ → Bool | [y 0] = (c::s).take 1} = {y | FG.ph 0 y = c} := by
      ext y; simp [FG.ph,tl]
    rw [this,Es.half_inv hE i]
  have u := go MeasurableSet.univ rfl
  rw [preimage_univ,inter_univ,probReal_univ] at u
  rw [go hE i,u]; ring

lemma indep (m : ℕ) (T : Set (List Bool)) {E : Set (ℤ → Bool)}
    (hE : MeasurableSet E) (i : cpl ⁻¹' E = E) :
    nu.real ({x | kz m x ∈ T} ∩ DD^[m] ⁻¹' E) = nu.real {x | kz m x ∈ T}*nu.real E := by
  classical
  have := MX.prob nu_mem
  have a (F : Set (ℤ → Bool)) : nu.real ({x | kz m x ∈ T} ∩ F) =
      ∑ v ∈ KS m, if v ∈ T then nu.real ({x | kz m x = v} ∩ F) else 0 := by
    rw [← (fm_kz m).sum_mass (fun x => kz_mem_KS m x) ({x | kz m x ∈ T} ∩ F)]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · congr 1; ext x
      constructor
      · rintro ⟨a,b⟩; exact ⟨b,a.2⟩
      · rintro ⟨a,b⟩; exact ⟨⟨show kz m x ∈ T from (show kz m x = v from a) ▸ h,b⟩,a⟩
    · rw [show {x | kz m x ∈ T} ∩ F ∩ {y | kz m y = v} = ∅ from ?_,measureReal_empty]
      ext x
      simp only [mem_inter_iff,mem_ofPred_eq,mem_empty_iff_false,iff_false]
      rintro ⟨⟨a,_⟩,b⟩; exact h (b ▸ a)
  have b := a univ
  simp only [inter_univ] at b
  rw [a,b,Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  split_ifs
  · exact indep_one hv hE i
  · rw [zero_mul]

lemma iter_inv (m : ℕ) {E : Set (ℤ → Bool)} (hE : MeasurableSet E) (i : cpl ⁻¹' E = E) :
    nu.real (DD^[m] ⁻¹' E) = nu.real E := by
  have := MX.prob nu_mem
  have a := indep m univ hE i
  simpa using a

lemma iter_mean (n : ℕ) : ∀ {F : (ℤ → Bool) → ℝ}, Measurable F → (∃ C, ∀ x, |F x| ≤ C) →
    (∀ x, F (cpl x) = F x) → ∫ x, F (DD^[n] x) ∂nu = ∫ x, F x ∂nu := by
  have := MX.prob nu_mem
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro F m ⟨C,b⟩ c
    have := ih (F := fun x => F (DD x)) (m.comp measurable_DD) ⟨C,fun x => b _⟩
      (fun x => by rw [DD_cpl])
    simp only [Function.iterate_succ_apply']
    exact this.trans (Es.mean_inv m (.of_bound m.aestronglyMeasurable C (.of_forall b)) c)

/-- The integral form. -/
theorem int_indep (m : ℕ) (T : Set (List Bool)) {F : (ℤ → Bool) → ℝ} (hF : Measurable F)
    (b : ∃ C, ∀ x, |F x| ≤ C) (c : ∀ x, F (cpl x) = F x) :
    ∫ x in {x | kz m x ∈ T}, F (DD^[m] x) ∂nu = nu.real {x | kz m x ∈ T}*∫ x, F x ∂nu := by
  classical
  have := MX.prob nu_mem
  have mT : MeasurableSet {x | kz m x ∈ T} := (fm_kz m).set T
  let f : (ℤ → Bool) → ℝ := fun x => if kz m x ∈ T then 1 else 0
  have mf : Measurable f := (fm_kz m).measurable fun v => if v ∈ T then (1:ℝ) else 0
  have mg : Measurable fun x => F (DD^[m] x) := hF.comp (measurable_DD.iterate m)
  have ind : IndepFun f (fun x => F (DD^[m] x)) nu := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B _ hB
    have i : cpl ⁻¹' (F ⁻¹' B) = F ⁻¹' B := by
      ext x; change F (cpl x) ∈ B ↔ _; rw [c]; rfl
    have p := indep m {v | (if v ∈ T then (1:ℝ) else 0) ∈ A} (hF hB) i
    rw [← iter_inv m (hF hB) i] at p
    rw [measureReal_def,measureReal_def,measureReal_def,← ENNReal.toReal_mul,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))] at p
    exact p
  have e := ind.integral_fun_mul_eq_mul_integral mf.aestronglyMeasurable mg.aestronglyMeasurable
  have h1 : ∫ x, f x*F (DD^[m] x) ∂nu = ∫ x in {x | kz m x ∈ T}, F (DD^[m] x) ∂nu := by
    rw [← integral_indicator mT]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases h : kz m x ∈ T
    · rw [indicator_of_mem (s := {x | kz m x ∈ T}) h]; simp [f,h]
    · rw [indicator_of_notMem (s := {x | kz m x ∈ T}) h]; simp [f,h]
  have h2 : ∫ x, f x ∂nu = nu.real {x | kz m x ∈ T} := by
    rw [← integral_indicator_one mT]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases h : kz m x ∈ T
    · rw [indicator_of_mem (s := {x | kz m x ∈ T}) h]; simp [f,h]
    · rw [indicator_of_notMem (s := {x | kz m x ∈ T}) h]; simp [f,h]
  rw [h1,h2,iter_mean m hF b c] at e
  exact e

/-! ### The place in the tile -/

/-- The place of site 0 in its tile of height n (cut off, so that it is bounded everywhere). -/
def tc (n : ℕ) (x : ℤ → Bool) : ℕ := min (-tl n x).toNat (2^(n+1)-1)

lemma tc_lt (n : ℕ) (x : ℤ → Bool) : tc n x < 2^(n+1) := by
  have := Nat.pos_of_ne_zero (NeZero.ne (2^(n+1)))
  unfold tc; omega

lemma tc_eq (n : ℕ) (hx : x ∈ Xs) : (tc n x:ℤ) = -tl n x ∧ tc n x < Lty (kz n x) := by
  have a := tl_nonpos_th_pos n hx
  have b := ln_int n hx
  have c := Sr.Lty_two (kz n x)
  rw [length_kz] at c
  unfold tc; omega

lemma fm_tc (n : ℕ) : Fm (tc n) where
  fin := (Finset.range (2^(n+1))).finite_toSet.subset
    (by rintro _ ⟨x,rfl⟩; exact Finset.mem_coe.2 (Finset.mem_range.2 (tc_lt n x)))
  meas i := (measurable_of_countable fun z : ℤ => min (-z).toNat (2^(n+1)-1)).comp (measurable_tl n)
    (measurableSet_singleton i)

lemma tc_cpl (n : ℕ) (x : ℤ → Bool) : tc n (cpl x) = tc n x := by rw [tc,tl_cpl]; rfl

lemma mass_place {n : ℕ} {v : List Bool} (hv : v ∈ KS n) {j : ℕ} :
    nu.real {x | (kz n x,tc n x) = (v,j)} = if j < Lty v then 1/(2*3^n) else 0 := by
  split_ifs with h
  · rw [← offset_mass n hv h]
    refine measureReal_congr ?_
    filter_upwards [ae_Xs nu_mem] with x hx
    have t := (tc_eq n hx).1
    refine ⟨?_,?_⟩
    · intro a
      have a := Prod.mk_inj.1 (show (kz n x,tc n x) = (v,j) from a)
      exact ⟨a.1,by change tl n x = -(j:ℤ); omega⟩
    · intro a
      have b : tl n x = -(j:ℤ) := a.2
      exact Prod.ext a.1 (by change tc n x = j; omega)
  · rw [measureReal_eq_zero_iff (measure_ne_top _ _),measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_Xs nu_mem] with x hx a
    have a := Prod.mk_inj.1 (show (kz n x,tc n x) = (v,j) from a)
    have := (tc_eq n hx).2
    rw [a.1,a.2] at this; exact h this

lemma int_place (n : ℕ) (f : List Bool → ℕ → ℝ) : ∫ x, f (kz n x) (tc n x) ∂nu =
    1/(2*3^n)*∑ v ∈ KS n, ∑ j ∈ Finset.range (Lty v), f v j := by
  have := MX.prob nu_mem
  have a := ((fm_kz n).pair (fm_tc n)).int_eq (μ := nu) (S := KS n ×ˢ Finset.range (2^(n+1)))
    (fun x => Finset.mem_product.2 ⟨kz_mem_KS n x,Finset.mem_range.2 (tc_lt n x)⟩) (fun p => f p.1 p.2)
  refine a.trans ?_
  rw [Finset.sum_product,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.mul_sum]
  have l := Sr.Lty_two v
  rw [mem_KS.1 hv] at l
  refine (Finset.sum_congr rfl fun j _ => ?_ : _ = ∑ j ∈ Finset.range (2^(n+1)),
    if j < Lty v then 1/(2*3^n)*f v j else 0).trans ?_
  · rw [mass_place hv]
    split_ifs <;> simp
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]; omega

/-! ### The entropy bound of one tile -/

/-- The number of places below n that are congruent to i modulo M. -/
def nr (n M i : ℕ) : ℕ := ((Finset.range n).filter fun j => j%M = i%M).card

lemma nr_pos {n M i : ℕ} (h : i < n) : 1 ≤ nr n M i :=
  Finset.card_pos.2 ⟨i,Finset.mem_filter.2 ⟨Finset.mem_range.2 h,rfl⟩⟩

lemma nr_le (n M i : ℕ) : nr n M i ≤ n := (Finset.card_filter_le _ _).trans (by simp)

lemma nr_sum {n M : ℕ} (hM : 0 < M) (i : ℕ) : ∑ j ∈ Finset.Ico i (i+M), nr n M j = n := by
  have a := Finset.card_eq_sum_card_fiberwise (f := fun j => j%M) (s := Finset.range n)
    (t := Finset.range M) fun j _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt j hM))
  rw [Finset.card_range,← Nat.image_Ico_mod i M,Finset.sum_image (Nat.mod_injOn_Ico i M)] at a
  exact a.symm

lemma klogk (k : ℕ) (h : 1 ≤ k) : 2*Real.log 2*((k:ℝ)-1) ≤ k*Real.log k := by
  have l2 := Real.log_two_lt_d9
  have l2' := Real.log_two_gt_d9
  have l3 := Real.log_three_gt_d9
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | h
  · simp
  · push_cast; linarith
  · push_cast; linarith
  · have a : (4:ℝ) ≤ k := by exact_mod_cast h
    have b := Real.log_le_log (by norm_num) a
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at b
    push_cast at b
    nlinarith

lemma nr_log {n M : ℕ} (hM : 0 < M) (h : M ≤ n) :
    ∑ j ∈ Finset.range n, Real.log (n/nr n M j) ≤ n*Real.log n-2*Real.log 2*((n:ℝ)-M) := by
  have e : ∑ j ∈ Finset.range n, Real.log (n/nr n M j) =
      n*Real.log n-∑ j ∈ Finset.range n, Real.log (nr n M j) := by
    rw [Finset.sum_congr rfl fun j hj => Real.log_div (x := (n:ℝ)) (y := (nr n M j:ℝ)) (by
      have := Finset.mem_range.1 hj; exact_mod_cast (by omega : n ≠ 0)) (by
      have := nr_pos (M := M) (Finset.mem_range.1 hj); exact_mod_cast (by omega : nr n M j ≠ 0)),
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have a : ∑ j ∈ Finset.range n, Real.log (nr n M j) =
      ∑ r ∈ Finset.range M, (nr n M r:ℝ)*Real.log (nr n M r) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => j%M) (t := Finset.range M)
      fun j _ => Finset.mem_range.2 (Nat.mod_lt j hM)]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr := Nat.mod_eq_of_lt (Finset.mem_range.1 hr)
    rw [Finset.sum_congr rfl fun j hj => show Real.log (nr n M j) = Real.log (nr n M r) by
      rw [nr,nr,(Finset.mem_filter.1 hj).2,hr],Finset.sum_const,nsmul_eq_mul]
    congr 2; rw [nr,hr]
  have s : ∑ r ∈ Finset.range M, (nr n M r:ℝ) = n := by
    have := nr_sum (n := n) hM 0
    rw [zero_add,← Finset.range_eq_Ico] at this
    exact_mod_cast this
  have b : 2*Real.log 2*((n:ℝ)-M) ≤ ∑ r ∈ Finset.range M, (nr n M r:ℝ)*Real.log (nr n M r) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun r hr => klogk _
      (nr_pos (M := M) ((Finset.mem_range.1 hr).trans_le h)))
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,s]; simp
  rw [e,a]; linarith

/-- The cost of the place of site 0 in its tile of height 12, with the guess of Step 3. -/
noncomputable def Rc (w : ℤ → Bool) : ℝ :=
  Real.log (Lty (kz 12 w)/nr (Lty (kz 12 w)) (MM (kz 12 w)) (tc 12 w))

lemma Rc_meas : Measurable Rc :=
  ((fm_kz 12).pair (fm_tc 12)).measurable fun p => Real.log (Lty p.1/nr (Lty p.1) (MM p.1) p.2)

lemma Rc_bdd : ∃ C, ∀ x, |Rc x| ≤ C := by
  obtain ⟨C,hC⟩ := (((fm_kz 12).pair (fm_tc 12)).fin.image
    fun p => |Real.log (Lty p.1/nr (Lty p.1) (MM p.1) p.2)|).bddAbove
  exact ⟨C,fun x => hC ⟨_,⟨x,rfl⟩,rfl⟩⟩

theorem Rc_mean : ∫ x, Rc x ∂nu ≤ 12*Real.log (3/2)-Real.log 2/50 := by
  have a := int_place 12 fun v j => Real.log (Lty v/nr (Lty v) (MM v) j)
  have b : ∑ v ∈ KS 12, ∑ j ∈ Finset.range (Lty v), Real.log (Lty v/nr (Lty v) (MM v) j) ≤
      ∑ v ∈ KS 12, Fw v := by
    refine Finset.sum_le_sum fun v hv => ?_
    have vn : v ≠ [] := by
      rintro rfl; have := mem_KS.1 hv; simp at this
    have := Lty_pos v vn
    exact nr_log (by unfold MM; omega) (MM_le v)
  have c := b.trans width
  refine (le_of_eq a).trans ?_
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  exact c

/-! ### Complementation -/

lemma Wty_J {n : ℕ} {v : List Bool} (hv : v ∈ KS n) : Wty (Od.J v) = (Wty v).map (!·) := by
  obtain ⟨x,hx,e,_⟩ := pick hv (j := 0) (Lty_pos v (by rintro rfl; have := mem_KS.1 hv; simp at this))
  have hc : cpl x ∈ Xs := cpl_mem_Xs hx
  rw [← e,← Od.kz_J,← wd_tile n hc,← wd_tile n hx,tl_cpl,Es.th_cpl,OM.wd_cpl]

lemma Oc_not {n : ℕ} {w : List Bool} (h : Oc n w) : Oc n (w.map (!·)) := by
  obtain ⟨v,hv,i⟩ := h
  refine ⟨Od.J v,?_,by rw [Wty_J hv]; exact i.map _⟩
  obtain ⟨x,_,e,_⟩ := pick hv (j := 0) (Lty_pos v (by rintro rfl; have := mem_KS.1 hv; simp at this))
  rw [← e,← Od.kz_J]; exact kz_mem_KS n _

lemma MM_cpl (n : ℕ) (x : ℤ → Bool) :
    Lty (kz n (cpl x)) = Lty (kz n x) ∧ MM (kz n (cpl x)) = MM (kz n x) := by
  have w := Wty_J (kz_mem_KS n x)
  have l : Lty (kz n (cpl x)) = Lty (kz n x) := by
    rw [Od.kz_J,Lty,w,List.length_map]; rfl
  have nn (u : List Bool) : (u.map (!·)).map (!·) = u := by simp [Function.comp_def]
  have c : Common (kz n (cpl x)) = Common (kz n x) := by
    funext i
    refine propext ⟨?_,?_⟩
    · rintro ⟨u,a,b,c⟩
      refine ⟨u.map (!·),?_,Oc_not b,by simpa using c⟩
      have := a.map (!·)
      rwa [Od.kz_J,w,nn] at this
    · rintro ⟨u,a,b,c⟩
      exact ⟨u.map (!·),by rw [Od.kz_J,w]; exact a.map _,Oc_not b,by simpa using c⟩
  refine ⟨l,?_⟩
  have q (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (h : P = Q) (n : ℕ) :
      Nat.findGreatest P n = Nat.findGreatest Q n := by subst h; congr
  have k : kk (kz n (cpl x)) = kk (kz n x) := by
    classical
    unfold kk; rw [l]; exact q _ _ c _
  unfold MM; rw [l,k]

lemma Rc_cpl (x : ℤ → Bool) : Rc (cpl x) = Rc x := by
  unfold Rc; rw [(MM_cpl 12 x).1,(MM_cpl 12 x).2,tc_cpl]

end Kol.Xb
#print axioms Kol.Xb.Rc_mean
#print axioms Kol.Xb.int_indep
