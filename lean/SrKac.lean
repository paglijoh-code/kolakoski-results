import SrGrow
import DkReturn

/-! short-returns, Theorem R(a): the cell with the next copy of the type of site 0, Kac's lemma for the
sequence of n-cells. The factor σ gives the direction: σ = 1 is the right, σ = -1 the left. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
variable {x y : ℤ → Bool} {η : Law}

/-- The type of the l-th n-cell to the right of the n-cell of site 0 (to the left for l < 0). -/
noncomputable def ty (n : ℕ) (x : ℤ → Bool) (l : ℤ) : List Bool := kz n (zsh (Dk.En n x l) x)

/-- The number of copies of the type of the cell 0 among the first i cells in direction σ. -/
noncomputable def cp (σ : ℤ) (n i : ℕ) (x : ℤ → Bool) : ℕ :=
  ((Finset.Icc 1 i).filter fun l : ℕ => ty n x (σ*l) = kz n x).card

/-- τ_{n,j}: the number of the j-th cell in direction σ that has the type of the cell 0
(0 if there is none). -/
noncomputable def tau (σ : ℤ) (n j : ℕ) (x : ℤ → Bool) : ℕ := sInf {i | j ≤ cp σ n i x}

/-! ### Moving the origin -/
lemma ty_start (n : ℕ) (hx : x ∈ Xs) (i k : ℤ) : ty n (zsh (Dk.En n x i) x) k = ty n x (i+k) := by
  have e := En_zsh n hx (z := Dk.En n x i) (i := i) ⟨le_rfl,En_mono n hx (lt_add_one i)⟩ k
  rw [ty,ty,zsh_zsh,e,sub_add_cancel]
lemma ty_zero (n : ℕ) (hx : x ∈ Xs) : ty n x 0 = kz n x := by
  have := tl_nonpos_th_pos n hx
  rw [ty,En_zero]; exact kz_zsh n hx ⟨le_rfl,by omega⟩
lemma ty_site (n : ℕ) (hx : x ∈ Xs) {z : ℤ} (hz : tl n x ≤ z ∧ z < th n x) (k : ℤ) :
    ty n (zsh z x) k = ty n x k := by
  have e := En_zsh n hx (z := z) (i := 0) (by rwa [zero_add,En_zero,En_one]) k
  rw [ty,ty,zsh_zsh,e,zero_add,sub_add_cancel]
lemma cp_site (σ : ℤ) (n i : ℕ) (hx : x ∈ Xs) {z : ℤ} (hz : tl n x ≤ z ∧ z < th n x) :
    cp σ n i (zsh z x) = cp σ n i x := by
  simp only [cp,ty_site n hx hz,kz_zsh n hx hz]
lemma cp_mono (σ : ℤ) (n : ℕ) (x : ℤ → Bool) : Monotone fun i => cp σ n i x := fun _ _ h =>
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl h))
lemma cp_le (σ : ℤ) (n i : ℕ) (x : ℤ → Bool) : cp σ n i x ≤ i :=
  (Finset.card_filter_le _ _).trans (by simp)

/-! ### Measurability -/
lemma meas_ty (n : ℕ) (l : ℤ) (v : List Bool) : MeasurableSet {x | ty n x l = v} := by
  have : Measurable fun x => zsh (Dk.En n x l) x :=
    measurable_at (F := fun p x => zsh p x) (fun p => measurable_zsh p) (measurable_En n l)
  exact this (measurableSet_kz_eq n v)
lemma meas_same (n : ℕ) (l : ℤ) : MeasurableSet {x | ty n x l = kz n x} := by
  have : {x | ty n x l = kz n x} = ⋃ v ∈ KS n, {x | ty n x l = v} ∩ {x | kz n x = v} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,exists_prop]
    exact ⟨fun h => ⟨_,kz_mem_KS n x,h,rfl⟩,by rintro ⟨v,-,a,b⟩; rw [a,b]⟩
  rw [this]
  exact Finset.measurableSet_biUnion _ fun v _ => (meas_ty n l v).inter (measurableSet_kz_eq n v)
lemma measurable_cp (σ : ℤ) (n i : ℕ) : Measurable (cp σ n i) := by
  have : cp σ n i = fun x => ∑ l ∈ Finset.Icc 1 i, if ty n x (σ*(l:ℕ)) = kz n x then 1 else 0 := by
    funext x; rw [cp,Finset.card_filter]
  rw [this]
  exact Finset.measurable_sum _ fun l _ => Measurable.ite (meas_same n _) measurable_const measurable_const
/-- The event that fewer than j of the first i cells are copies. -/
def Few (σ : ℤ) (n j i : ℕ) : Set (ℤ → Bool) := {x | cp σ n i x < j}
lemma meas_few (σ : ℤ) (n j i : ℕ) : MeasurableSet (Few σ n j i) :=
  measurableSet_lt (measurable_cp σ n i) measurable_const

lemma tau_le {σ : ℤ} {n j i : ℕ} (h : j ≤ cp σ n i x) : tau σ n j x ≤ i := Nat.sInf_le h
lemma tau_iff (σ : ℤ) (n j i : ℕ) (x : ℤ → Bool) :
    tau σ n j x ≤ i ↔ j ≤ cp σ n i x ∨ ∀ m, cp σ n m x < j := by
  constructor
  · intro h
    by_cases e : ∃ m, j ≤ cp σ n m x
    · exact .inl ((Nat.sInf_mem (s := {i | j ≤ cp σ n i x}) e).trans (cp_mono σ n x h))
    · push Not at e; exact .inr e
  · rintro (h | h)
    · exact tau_le h
    · have : {i | j ≤ cp σ n i x} = ∅ := Set.eq_empty_of_forall_notMem fun m a => absurd (h m) (not_lt.2 a)
      rw [tau,this,Nat.sInf_empty]; exact Nat.zero_le _
lemma measurable_tau (σ : ℤ) (n j : ℕ) : Measurable (tau σ n j) := by
  refine measurable_of_Iic fun i => ?_
  have : tau σ n j ⁻¹' Iic i = (Few σ n j i)ᶜ ∪ ⋂ m, Few σ n j m := by
    ext x
    simp only [Set.mem_preimage,Set.mem_Iic,tau_iff,Few,Set.mem_union,Set.mem_compl_iff,
      Set.mem_ofPred_eq,not_lt,Set.mem_iInter]
  rw [this]
  exact (meas_few σ n j i).compl.union (.iInter fun m => meas_few σ n j m)

/-! ### The step to another cell preserves the law on the starts -/
lemma start_inv (hη : η ∈ MX) (n : ℕ) (i : ℤ) {F : Set (ℤ → Bool)} (hF : MeasurableSet F) :
    η ({x | tl n x = 0} ∩ {x | zsh (Dk.En n x i) x ∈ F}) = η ({x | tl n x = 0} ∩ F) := by
  have mz : Measurable fun x => zsh (Dk.En n x i) x :=
    measurable_at (F := fun p x => zsh p x) (fun p => measurable_zsh p) (measurable_En n i)
  have split (E : Set (ℤ → Bool)) (hE : MeasurableSet E) (g : (ℤ → Bool) → ℤ) (hg : Measurable g) :
      η E = ∑' s : ℤ, η (E ∩ {x | g x = s}) := by
    have : E = ⋃ s : ℤ, E ∩ {x | g x = s} := by
      ext x; simp
    conv_lhs => rw [this]
    refine measure_iUnion (fun a b ab => ?_) fun s => hE.inter (hg (measurableSet_singleton s))
    exact Set.disjoint_left.2 fun x p q => ab (p.2.symm.trans q.2)
  rw [split _ ((meas_tl n).inter (show MeasurableSet {x | zsh (Dk.En n x i) x ∈ F} from mz hF)) _ (measurable_En n i),
    split _ ((meas_tl n).inter hF) (fun x => -Dk.En n x (-i)) (measurable_En n (-i)).neg]
  refine tsum_congr fun s => ?_
  have m : MeasurableSet (({x | tl n x = 0} ∩ F) ∩ {x | -Dk.En n x (-i) = s}) :=
    ((meas_tl n).inter hF).inter ((measurable_En n (-i)).neg (measurableSet_singleton s))
  rw [← (mp_zsh hη s).measure_preimage m.nullMeasurableSet]
  refine measure_congr ?_
  filter_upwards [ae_Xs hη] with x hx
  change ((tl n x = 0 ∧ zsh (Dk.En n x i) x ∈ F) ∧ Dk.En n x i = s) ↔
    ((tl n (zsh s x) = 0 ∧ zsh s x ∈ F) ∧ -Dk.En n (zsh s x) (-i) = s)
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    have e := En_zsh n hx (z := s) (i := i) ⟨c.le,c ▸ En_mono n hx (lt_add_one i)⟩
    have e0 := e 0
    have e1 := e (-i)
    rw [En_zero,add_zero,c] at e0
    rw [add_neg_cancel,En_zero,a] at e1
    rw [c] at b
    exact ⟨⟨by omega,b⟩,by omega⟩
  · rintro ⟨⟨a,b⟩,c⟩
    have hy := zsh_mem_Xs hx s
    have e := En_zsh n hy (z := -s) (i := -i)
      ⟨by omega,by have := En_mono n hy (lt_add_one (-i)); omega⟩
    rw [zsh_zsh,neg_add_cancel,zsh_zero] at e
    have e0 := e 0
    have e1 := e i
    rw [En_zero,add_zero] at e0
    rw [neg_add_cancel,En_zero,a] at e1
    have c' : Dk.En n x i = s := by omega
    exact ⟨⟨by omega,by rw [c']; exact b⟩,c'⟩

open Classical in
/-- The picture of the event after the step to the i-th cell. -/
def Rr (σ : ℤ) (n j : ℕ) (v : List Bool) (i : ℕ) : Set (ℤ → Bool) := {y | ty n y (-(σ*i)) = v ∧
  ((Finset.Icc 1 i).filter fun l : ℕ => ty n y (-(σ*i)+σ*l) = v).card < j}
lemma meas_Rr (σ : ℤ) (n j : ℕ) (v : List Bool) (i : ℕ) : MeasurableSet (Rr σ n j v i) := by
  classical
  have : Measurable fun y => ((Finset.Icc 1 i).filter fun l : ℕ => ty n y (-(σ*i)+σ*l) = v).card := by
    simp only [Finset.card_filter]
    exact Finset.measurable_sum _ fun l _ => Measurable.ite (meas_ty n _ v) measurable_const measurable_const
  have a : MeasurableSet {y | ty n y (-(σ*i)) = v} := meas_ty n _ v
  have b := measurableSet_lt this (measurable_const (a := j))
  have c : Rr σ n j v i = {y | ty n y (-(σ*i)) = v} ∩
      {y | ((Finset.Icc 1 i).filter fun l : ℕ => ty n y (-(σ*i)+σ*l) = v).card < j} := by
    ext y; simp only [Rr,Set.mem_ofPred_eq,Set.mem_inter_iff]
  rw [c]; exact a.inter b

lemma few_Rr (hη : η ∈ MX) (σ : ℤ) (n j i : ℕ) (v : List Bool) :
    η.real (Few σ n j i ∩ Of n v 0) = η.real ({x | tl n x = 0} ∩ Rr σ n j v i) := by
  rw [measureReal_def,measureReal_def,← start_inv hη n (σ*i) (meas_Rr σ n j v i)]
  congr 1
  refine measure_congr ?_
  filter_upwards [ae_Xs hη] with x hx
  have e : zsh (Dk.En n x (σ*i)) x ∈ Rr σ n j v i ↔ kz n x = v ∧
      ((Finset.Icc 1 i).filter fun l : ℕ => ty n x (σ*l) = v).card < j := by
    simp only [Rr,Set.mem_ofPred_eq,ty_start n hx,add_neg_cancel,ty_zero n hx,add_neg_cancel_left]
  change (cp σ n i x < j ∧ kz n x = v ∧ tl n x = -((0:ℕ):ℤ)) ↔
    (tl n x = 0 ∧ zsh (Dk.En n x (σ*i)) x ∈ Rr σ n j v i)
  rw [e,cp,Nat.cast_zero,neg_zero]
  constructor
  · rintro ⟨a,b,c⟩; rw [b] at a; exact ⟨c,b,a⟩
  · rintro ⟨c,b,a⟩; rw [b]; exact ⟨a,rfl,c⟩

lemma count_Rr (σ : ℤ) (n j M : ℕ) (v : List Bool) (y : ℤ → Bool) [DecidablePred fun i => y ∈ Rr σ n j v i] :
    ((Finset.range M).filter fun i => y ∈ Rr σ n j v i).card ≤ j := by
  classical
  let w : ℕ → Prop := fun m => ty n y (-(σ*m)) = v
  have c {i : ℕ} (h : y ∈ Rr σ n j v i) : w i ∧ Nat.count w i < j := by
    refine ⟨h.1,lt_of_le_of_lt (le_of_eq ?_) h.2⟩
    rw [Nat.count_eq_card_filter_range]
    refine Finset.card_bij (fun m _ => i-m) (fun m hm => ?_) (fun a ha b hb ab => ?_) fun l hl => ?_
    · simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc] at hm ⊢
      refine ⟨by omega,?_⟩
      have : -(σ*(i:ℤ))+σ*((i-m:ℕ):ℤ) = -(σ*m) := by rw [Nat.cast_sub hm.1.le]; ring
      rw [this]; exact hm.2
    · simp only [Finset.mem_filter,Finset.mem_range] at ha hb; omega
    · simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc] at hl ⊢
      refine ⟨i-l,⟨by omega,?_⟩,by omega⟩
      have : -(σ*((i-l:ℕ):ℤ)) = -(σ*i)+σ*(l:ℤ) := by rw [Nat.cast_sub hl.1.2]; ring
      change ty n y (-(σ*((i-l:ℕ):ℤ))) = v
      rw [this]; exact hl.2
  refine (Finset.card_le_card_of_injOn (t := Finset.range j) (fun i => Nat.count w i) (fun i hi => ?_)
    fun a ha b hb ab => ?_).trans (Finset.card_range j).le
  · exact Finset.mem_coe.2 (Finset.mem_range.2 (c (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2).2)
  · exact Nat.count_injective (c (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2).1
      (c (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2).1 ab

/-- Counting: if no point lies in more than j of the sets, their masses in Y add up to at most j·μ(Y). -/
lemma sum_count {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Set Ω}
    {R : ℕ → Set Ω} (mR : ∀ i, MeasurableSet (R i)) (j M : ℕ)
    (h : ∀ x, ∑ i ∈ Finset.range M, (R i).indicator (fun _ => (1:ℝ)) x ≤ j) :
    ∑ i ∈ Finset.range M, μ.real (Y ∩ R i) ≤ j*μ.real Y := by
  have q (i : ℕ) : μ.real (Y ∩ R i) = ∫ x in Y, (R i).indicator (fun _ => (1:ℝ)) x ∂μ := by
    rw [integral_indicator_const _ (mR i),smul_eq_mul,mul_one,measureReal_restrict_apply (mR i),inter_comm]
  simp only [q]
  rw [← integral_finsetSum _ fun i _ => (integrable_const _).indicator (mR i)]
  refine (integral_mono (integrable_finsetSum _ fun i _ => (integrable_const _).indicator (mR i))
    (integrable_const (j:ℝ)) h).trans (le_of_eq ?_)
  rw [integral_const,measureReal_restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul,mul_comm]

/-- **Kac's lemma** for the cells of one type (the inequality). -/
theorem kac_cells (hη : η ∈ MX) (σ : ℤ) (n j M : ℕ) (v : List Bool) :
    ∑ i ∈ Finset.range M, η.real (Few σ n j i ∩ Of n v 0) ≤ j*aa η n := by
  classical
  have := MX.prob hη
  simp only [few_Rr hη]
  refine sum_count (meas_Rr σ n j v) j M fun x => ?_
  have := count_Rr σ n j M v x
  rw [Finset.card_filter] at this
  refine le_trans (le_of_eq ?_) (Nat.cast_le.2 this)
  push_cast
  exact Finset.sum_congr rfl fun i _ => by simp only [indicator]

/-- From the starts of the cells to all their sites. -/
lemma few_sites (hη : η ∈ MX) (σ : ℤ) (n j i : ℕ) (v : List Bool) :
    η.real (Few σ n j i ∩ {x | kz n x = v}) = Lty v*η.real (Few σ n j i ∩ Of n v 0) := by
  have := MX.prob hη
  rw [sum_Of hη,← Finset.card_range (Lty v),← nsmul_eq_mul,Finset.card_range,← Finset.card_range (Lty v),
    ← Finset.sum_const,Finset.card_range]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  rw [measureReal_def,measureReal_def,← (mp_zsh hη (-(k:ℤ))).measure_preimage
    ((meas_few σ n j i).inter (measurableSet_Of n v 0)).nullMeasurableSet]
  congr 1
  refine measure_congr ?_
  filter_upwards [ae_Xs hη] with x hx
  change (cp σ n i x < j ∧ kz n x = v ∧ tl n x = -(k:ℤ)) ↔ (cp σ n i (zsh (-(k:ℤ)) x) < j ∧
    kz n (zsh (-(k:ℤ)) x) = v ∧ tl n (zsh (-(k:ℤ)) x) = -((0:ℕ):ℤ))
  have t := tl_nonpos_th_pos n hx
  constructor
  · rintro ⟨a,b,c⟩
    have hz : tl n x ≤ -(k:ℤ) ∧ -(k:ℤ) < th n x := by omega
    rw [cp_site σ n i hx hz,kz_zsh n hx hz,(tile_zsh n hx hz).1]
    exact ⟨a,b,by omega⟩
  · rintro ⟨a,b,c⟩
    have hy := zsh_mem_Xs hx (-(k:ℤ))
    have l := ln_int n hy
    rw [b] at l
    have hz : tl n (zsh (-(k:ℤ)) x) ≤ k ∧ (k:ℤ) < th n (zsh (-(k:ℤ)) x) := by omega
    have p := cp_site σ n i hy hz
    have q := kz_zsh n hy hz
    have r := (tile_zsh n hy hz).1
    rw [zsh_zsh,add_neg_cancel,zsh_zero] at p q r
    exact ⟨by rwa [p],q.trans b,by omega⟩

/-- **(5.11)**, the inequality, up to the cell M. -/
theorem five_eleven (hη : η ∈ MX) (σ : ℤ) (n j M : ℕ) :
    ∑ i ∈ Finset.range M, ∫ x, (Few σ n j i).indicator (fun x => fq η n (kz n x)) x ∂η ≤ j := by
  have := MX.prob hη
  have e (i : ℕ) : ∫ x, (Few σ n j i).indicator (fun x => fq η n (kz n x)) x ∂η =
      ∑ v ∈ KS n, fq η n v*(Lty v*η.real (Few σ n j i ∩ Of n v 0)) := by
    have p : (Few σ n j i).indicator (fun x => fq η n (kz n x)) = fun x => ∑ v ∈ KS n,
        (Few σ n j i ∩ {x | kz n x = v}).indicator (fun _ : ℤ → Bool => fq η n v) x := by
      funext x
      rw [Finset.sum_eq_single_of_mem _ (kz_mem_KS n x)]
      · by_cases h : x ∈ Few σ n j i
        · rw [indicator_of_mem h]
          exact (indicator_of_mem (s := Few σ n j i ∩ {y | kz n y = kz n x}) ⟨h,rfl⟩ fun _ => fq η n (kz n x)).symm
        · rw [indicator_of_notMem h]
          exact (indicator_of_notMem (s := Few σ n j i ∩ {y | kz n y = kz n x}) (fun k => h k.1) fun _ => fq η n (kz n x)).symm
      · intro v _ hv
        exact indicator_of_notMem (s := Few σ n j i ∩ {y | kz n y = v}) (fun k => hv k.2.symm) _
    have m (v : List Bool) := (meas_few σ n j i).inter (measurableSet_kz_eq n v)
    rw [p,integral_finsetSum _ fun v _ => (integrable_const _).indicator (m v)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [integral_indicator_const _ (m v),smul_eq_mul,few_sites hη,mul_comm]
  simp only [e]
  rw [Finset.sum_comm]
  have b : ∀ v ∈ KS n, ∑ i ∈ Finset.range M, fq η n v*(Lty v*η.real (Few σ n j i ∩ Of n v 0)) ≤
      j*η.real {x | kz n x = v} := fun v _ => by
    rw [← Finset.mul_sum,← Finset.mul_sum,five_one' hη]
    have := mul_le_mul_of_nonneg_left (kac_cells hη σ n j M v)
      (mul_nonneg (fq_nonneg (η := η) n v) (Nat.cast_nonneg (Lty v)))
    linarith
  refine (Finset.sum_le_sum b).trans (le_of_eq ?_)
  have m := (fm_kz n).sum_mass (μ := η) (kz_mem_KS n) univ
  simp only [univ_inter,probReal_univ] at m
  rw [← Finset.mul_sum,m,mul_one]

end Kol.Sr
#print axioms Kol.Sr.five_eleven
