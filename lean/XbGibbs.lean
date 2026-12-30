import XbIndep
import XbEnt

/-! exact-birth, Steps 3 and 4: the last twelve levels of the count of copies, bounded by Gibbs'
inequality. -/
namespace Kol.Xb
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Kol.Sr Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool}

lemma up_add (i j : ℕ) (x : ℤ → Bool) (z : ℤ) : up (i+j) x z = up j (DD^[i] x) (up i x z) := by
  induction i generalizing x z with
  | zero => rw [zero_add]; rfl
  | succ i ih => rw [show i+1+j = (i+j)+1 by ring,up,ih,up,Function.iterate_succ_apply]

/-- The place moves with the site. -/
lemma tl_move (n j : ℕ) (hx : x ∈ Xs) {z : ℤ} (hz : tl (j+n) x ≤ z ∧ z < th (j+n) x) :
    tl j (DD^[n] (zsh z x)) = tl j (DD^[n] x)-up n x z := by
  rw [up_zsh n hx,(tile_zsh j (Es.it_Xs' n hx) (up_mem n j hx hz)).1]

lemma tc_congr {n : ℕ} (h : tl n x = tl n y) : tc n x = tc n y := by rw [tc,tc,h]

lemma addr_up (n j : ℕ) (hx : x ∈ Xs) (hy : y ∈ Xs)
    (h : x 0 = y 0 ∧ addr (n+j) x = addr (n+j) y) :
    DD^[n] x 0 = DD^[n] y 0 ∧ addr j (DD^[n] x) = addr j (DD^[n] y) := by
  induction n generalizing x y with
  | zero => rw [zero_add] at h; exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    have e : n+1+j = (n+j)+1 := by ring
    rw [e,addr_succ,addr_succ] at h
    have q := Fin.cons_inj.1 h.2
    exact ih (DD_mem_Xs hx) (DD_mem_Xs hy) ⟨by rw [(dig_spec hx).2,(dig_spec hy).2,q.1],q.2⟩

lemma it_letter (n j : ℕ) (hx : x ∈ Xs) (hy : y ∈ Xs) (k : kz (n+j) x = kz (n+j) y)
    (t : tl (n+j) x = tl (n+j) y) :
    kz j (DD^[n] x) = kz j (DD^[n] y) ∧ tl j (DD^[n] x) = tl j (DD^[n] y) :=
  (addr_iff_key j (Es.it_Xs' n hx) (Es.it_Xs' n hy)).1
    (addr_up n j hx hy ((addr_iff_key (n+j) hx hy).2 ⟨k,t⟩))

/-- The place of the (H-j)-cell of site 0 in its H-cell, n = H-j. -/
def Ix (n j : ℕ) (x : ℤ → Bool) : ℕ := tc j (DD^[n] x)
lemma fm_Ix (n j : ℕ) : Fm (Ix n j) where
  fin := (fm_tc j).fin.subset (by rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩)
  meas i := measurable_DD.iterate n ((fm_tc j).meas i)

lemma Ix_eq (n j : ℕ) (hx : x ∈ Xs) : (Ix n j x:ℤ) = -tl j (DD^[n] x) := (tc_eq j (Es.it_Xs' n hx)).1

/-- Site z has the place I(x)+up(z). -/
lemma Ix_move (n j : ℕ) (hx : x ∈ Xs) {z : ℤ} (hz : tl (n+j) x ≤ z ∧ z < th (n+j) x) :
    (Ix n j (zsh z x):ℤ) = Ix n j x+up n x z := by
  rw [Ix_eq n j hx,Ix_eq n j (zsh_mem_Xs hx z),tl_move n j hx (by rwa [add_comm j])]; ring

/-- The m-type with the place, and the type of the H-cell. -/
def KK (m H : ℕ) (x : ℤ → Bool) : (List Bool × ℕ) × List Bool := ((kz m x,tc m x),kz H x)
lemma fm_KK (m H : ℕ) : Fm (KK m H) := ((fm_kz m).pair (fm_tc m)).pair (fm_kz H)

/-- The conditional probability of the place i of the (H-j)-cell. -/
noncomputable def pr (m n j : ℕ) (i : ℕ) (K : (List Bool × ℕ) × List Bool) : ℝ :=
  nu.real {y | (Ix n j y,KK m (n+j) y) = (i,K)}/nu.real {y | KK m (n+j) y = K}

lemma pr_nonneg' (m n j i K) : 0 ≤ pr m n j i K := div_nonneg measureReal_nonneg measureReal_nonneg

open Classical in
lemma KK_mass {m H : ℕ} (h : m ≤ H) (hx : x ∈ Xs) :
    nu.real {y | KK m H y = KK m H x} = NN m H x*W0 nu H (kz H x) := by
  have a := cnt' nu_mem H (fun y => (kz m y,tc m y) = (kz m x,tc m x)) (fun u hu v hv k t => by
    have := key_down h hv hu k t
    rw [this.1,tc_congr this.2]) hx
  have e : {y | KK m H y = KK m H x} =
      {y | (kz m y,tc m y) = (kz m x,tc m x) ∧ kz H y = kz H x} := by
    ext y; exact Prod.mk_inj
  rw [e,a,NN_at h hx]
  congr 3
  ext z
  rw [Finset.mem_filter,Finset.mem_filter,Prod.mk_inj]
  refine and_congr_right fun _ => ?_
  have a := (tc_eq m hx).1
  have b := (tc_eq m (zsh_mem_Xs hx z)).1
  constructor <;> rintro ⟨u,v⟩ <;> constructor <;> first | assumption | omega

open Classical in
lemma pr_eq {m n : ℕ} (j i : ℕ) (h : m ≤ n) (hx : x ∈ Xs) (p : 0 < W0 nu (n+j) (kz (n+j) x)) :
    pr m n j i (KK m (n+j) x) = ((Finset.Ico (tl (n+j) x) (th (n+j) x)).filter fun z =>
      Cpy m x z ∧ Ix n j (zsh z x) = i).card/NN m (n+j) x := by
  have h' : m ≤ n+j := by omega
  have a := cnt' nu_mem (n+j) (fun y => (kz m y,tc m y) = (kz m x,tc m x) ∧ Ix n j y = i)
    (fun u hu v hv k t => by
      have := key_down h' hv hu k t
      rw [this.1,tc_congr this.2,Ix,Ix,tc_congr (it_letter n j hv hu k t).2]) hx
  have e : {y | (Ix n j y,KK m (n+j) y) = (i,KK m (n+j) x)} =
      {y | ((kz m y,tc m y) = (kz m x,tc m x) ∧ Ix n j y = i) ∧ kz (n+j) y = kz (n+j) x} := by
    ext y
    simp only [mem_ofPred_eq,KK,Prod.mk_inj]
    tauto
  rw [pr,e,a,KK_mass h' hx,mul_div_mul_right _ _ p.ne']
  congr 3
  ext z
  rw [Finset.mem_filter,Finset.mem_filter,Prod.mk_inj]
  refine and_congr_right fun _ => ?_
  have a := (tc_eq m hx).1
  have b := (tc_eq m (zsh_mem_Xs hx z)).1
  unfold Cpy
  constructor
  · rintro ⟨⟨u,v⟩,w⟩; exact ⟨⟨by omega,u⟩,w⟩
  · rintro ⟨⟨u,v⟩,w⟩; exact ⟨⟨v,by omega⟩,w⟩

lemma pr_self {m n : ℕ} (j : ℕ) (h : m ≤ n) (hx : x ∈ Xs) (p : 0 < W0 nu (n+j) (kz (n+j) x)) :
    pr m n j (Ix n j x) (KK m (n+j) x) = NN m n x/NN m (n+j) x := by
  classical
  rw [pr_eq j _ h hx p,NN_at h hx]
  congr 3
  ext z
  have t := Sr.tile_le (Nat.le_add_right n j) hx
  rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_Ico,Finset.mem_Ico]
  constructor
  · rintro ⟨a,c,b⟩
    have := Ix_move n j hx a
    exact ⟨(up_zero_iff n hx).1 (by omega),c⟩
  · rintro ⟨a,c⟩
    have q : tl (n+j) x ≤ z ∧ z < th (n+j) x := by omega
    have := Ix_move n j hx q
    have := (up_zero_iff n hx).2 a
    exact ⟨q,c,by omega⟩

/-- The count of the last levels is an entropy. -/
theorem BB_last {m n : ℕ} (j : ℕ) (h : m ≤ n) :
    BB m (n+j)-BB m n = Hc nu (Ix n j) (KK m (n+j)) := by
  have h' : m ≤ n+j := by omega
  rw [BB,BB,← integral_sub (logN_int h') (logN_int h),Hc]
  refine integral_congr_ae ?_
  filter_upwards [ae_Xs nu_mem,W0_pos nu_mem (n+j)] with x hx p
  have a := pr_self j h hx p
  have p1 : (0:ℝ) < NN m n x := by exact_mod_cast NN_pos h hx
  have p2 : (0:ℝ) < NN m (n+j) x := by exact_mod_cast NN_pos h' hx
  change _ = -Real.log (pr m n j (Ix n j x) (KK m (n+j) x))
  rw [a,Real.log_div p1.ne' p2.ne']; ring

/-! ### Places of small probability -/

lemma small_places (m n j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    nu.real {x | pr m n j (Ix n j x) (KK m (n+j) x) < a} ≤ 2^(j+1)*a := by
  classical
  have := MX.prob nu_mem
  have f := fm_KK m (n+j)
  let R := f.fin.toFinset
  have hR : ∀ x, KK m (n+j) x ∈ R := fun x => f.fin.mem_toFinset.2 ⟨x,rfl⟩
  let B := (Finset.range (2^(j+1)) ×ˢ R).filter fun q => pr m n j q.1 q.2 < a
  have s : {x | pr m n j (Ix n j x) (KK m (n+j) x) < a} ⊆
      ⋃ q ∈ B, {x | (Ix n j x,KK m (n+j) x) = q} := fun x h =>
    Set.mem_biUnion (x := (Ix n j x,KK m (n+j) x)) (Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (tc_lt j _),hR x⟩,h⟩)) rfl
  refine (measureReal_mono s (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have c : ∀ q ∈ B, nu.real {x | (Ix n j x,KK m (n+j) x) = q} ≤ a*nu.real {y | KK m (n+j) y = q.2} := by
    rintro ⟨i,K⟩ hq
    have hq := (Finset.mem_filter.1 hq).2
    unfold pr at hq
    rcases (measureReal_nonneg (μ := nu) (s := {y | KK m (n+j) y = K})).eq_or_lt with z | z
    · have : nu.real {x | (Ix n j x,KK m (n+j) x) = (i,K)} ≤ nu.real {y | KK m (n+j) y = K} :=
        measureReal_mono (fun x h => (Prod.mk_inj.1 h).2) (measure_ne_top _ _)
      exact this.trans (by rw [← z,mul_zero])
    · exact ((div_lt_iff₀ z).1 hq).le
  refine (Finset.sum_le_sum c).trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun q _ _ => mul_nonneg ha measureReal_nonneg).trans (le_of_eq ?_))
  have t := f.sum_mass (μ := nu) hR univ
  simp only [univ_inter,probReal_univ] at t
  rw [Finset.sum_product,Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm]
  simp only [t]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; push_cast; ring

/-! ### The guess -/

/-- The conditional probability of the place, given only the type of the tile. -/
noncomputable def qr (e j : ℕ) (i : ℕ) (u : List Bool) : ℝ :=
  nu.real ({y | kz (e+j) y = u} ∩ {y | Ix e j y = i})/nu.real {y | kz (e+j) y = u}

lemma qr_sum (e j : ℕ) (u : List Bool) : ∑ i ∈ Finset.range (2^(j+1)), qr e j i u ≤ 1 := by
  have := MX.prob nu_mem
  unfold qr
  rw [← Finset.sum_div,(fm_Ix e j).sum_mass fun x => Finset.mem_range.2 (tc_lt j _)]
  exact div_self_le_one _

lemma qr_self (e j : ℕ) (hx : x ∈ Xs) :
    qr e j (Ix e j x) (kz (e+j) x) = ln e x/ln (e+j) x := by
  classical
  have p : 0 < W0 nu (e+j) (kz (e+j) x) := by
    rw [W0,nu_Of _ _ (kz_mem_KS _ _)]; positivity
  have a := cnt' nu_mem (e+j) (fun y => Ix e j y = Ix e j x) (fun u hu v hv k t => by
      rw [show Ix e j v = Ix e j u from tc_congr (it_letter e j hv hu k t).2]) hx
  have b := cnt' nu_mem (e+j) (fun _ => True) (fun u hu v hv k t => Iff.rfl) hx
  rw [Finset.filter_true] at b
  have e1 : {y | True ∧ kz (e+j) y = kz (e+j) x} = {y | kz (e+j) y = kz (e+j) x} := by
    ext y; simp
  have e2 : {y | kz (e+j) y = kz (e+j) x} ∩ {y | Ix e j y = Ix e j x} =
      {y | Ix e j y = Ix e j x ∧ kz (e+j) y = kz (e+j) x} := by ext y; exact and_comm
  have e3 : ((Finset.Ico (tl (e+j) x) (th (e+j) x)).filter fun z => Ix e j (zsh z x) = Ix e j x) =
      Finset.Ico (tl e x) (th e x) := by
    ext z
    have t := Sr.tile_le (Nat.le_add_right e j) hx
    rw [Finset.mem_filter,Finset.mem_Ico,Finset.mem_Ico]
    constructor
    · rintro ⟨a,b⟩
      have := Ix_move e j hx a
      exact (up_zero_iff e hx).1 (by omega)
    · intro a
      have q : tl (e+j) x ≤ z ∧ z < th (e+j) x := by omega
      have := Ix_move e j hx q
      have := (up_zero_iff e hx).2 a
      exact ⟨q,by omega⟩
  rw [e1] at b
  have c (n : ℕ) : ((Finset.Ico (tl n x) (th n x)).card:ℝ) = ln n x := by
    have t := tl_nonpos_th_pos n hx
    have : ((Finset.Ico (tl n x) (th n x)).card:ℤ) = th n x-tl n x := by
      rw [Int.card_Ico,Int.toNat_of_nonneg (by omega)]
    rw [ln]; exact_mod_cast congrArg (Int.cast : ℤ → ℝ) this
  rw [qr,e2,a,b,e3,c,c,mul_div_mul_right _ _ p.ne']

/-- The first place of probability at least a. -/
noncomputable def i0 (m n j : ℕ) (a : ℝ) (K : (List Bool × ℕ) × List Bool) : ℕ :=
  sInf {i | a ≤ pr m n j i K}

/-- The guess on the columns with few words: the window of M places after the first likely place,
weighted by the residues modulo M. -/
noncomputable def g1 (M n₀ s : ℕ) (η : ℝ) (i : ℕ) : ℝ :=
  (1-η)*((if s ≤ i ∧ i < s+M then (nr n₀ M i:ℝ) else 0)/n₀)+η/n₀

lemma g1_sum {M n₀ s : ℕ} {η : ℝ} (h1 : η ≤ 1) (hM : 0 < M) :
    ∑ i ∈ Finset.range n₀, g1 M n₀ s η i ≤ 1 := by
  rcases Nat.eq_zero_or_pos n₀ with rfl | p
  · simp
  have p : (0:ℝ) < n₀ := by exact_mod_cast p
  have a : ∑ i ∈ Finset.range n₀, (if s ≤ i ∧ i < s+M then (nr n₀ M i:ℝ) else 0) ≤ n₀ := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Ico s (s+M)) (fun i hi => ?_)
      fun _ _ _ => Nat.cast_nonneg _).trans (le_of_eq (by exact_mod_cast nr_sum (n := n₀) hM s))
    exact Finset.mem_Ico.2 (Finset.mem_filter.1 hi).2
  unfold g1
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_div_cancel₀ _ p.ne']
  have := mul_le_mul_of_nonneg_left ((div_le_one p).2 a) (show 0 ≤ 1-η by linarith)
  linarith

open Classical in
/-- The conditional guess of Step 4. -/
noncomputable def gs (m e : ℕ) (T : Set (List Bool)) (a η : ℝ) (i : ℕ)
    (K : (List Bool × ℕ) × List Bool) : ℝ :=
  if K.1.1 ∈ T then
    if i < Lty (K.2.take 13) then
      g1 (MM (K.2.take 13)) (Lty (K.2.take 13)) (i0 m (m+e) 12 a K) η i else 0
  else qr e 12 i (K.2.take (e+12+1))

lemma g1_nonneg {M n₀ s : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (i : ℕ) : 0 ≤ g1 M n₀ s η i := by
  have : 0 ≤ 1-η := by linarith
  unfold g1; split_ifs <;> positivity

lemma gs_nonneg {m e : ℕ} {T : Set (List Bool)} {a η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (i K) :
    0 ≤ gs m e T a η i K := by
  unfold gs
  split_ifs
  · exact g1_nonneg h0 h1 i
  · exact le_rfl
  · exact div_nonneg measureReal_nonneg measureReal_nonneg

lemma gs_sum {m e : ℕ} {T : Set (List Bool)} {a η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (K) :
    ∑ i ∈ Finset.range (2^(12+1)), gs m e T a η i K ≤ 1 := by
  unfold gs
  by_cases h : K.1.1 ∈ T
  · simp only [h,ite_true]
    rw [← Finset.sum_filter]
    by_cases hM : 0 < MM (K.2.take 13)
    · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
        fun i _ _ => g1_nonneg h0 h1 i) (g1_sum h1 hM)
      exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
    · have : Lty (K.2.take 13) = 0 := by unfold MM at hM; omega
      rw [this]; simp
  · simp only [h,ite_false]; exact qr_sum e 12 _

/-- The place lies in the window. -/
def Win (m e : ℕ) (a : ℝ) (x : ℤ → Bool) : Prop :=
  i0 m (m+e) 12 a (KK m (m+e+12) x) ≤ Ix (m+e) 12 x ∧
    Ix (m+e) 12 x < i0 m (m+e) 12 a (KK m (m+e+12) x)+MM (kz 12 (DD^[m+e] x))

open Classical in
/-- **A place outside the window** is unlikely, or there are many far copies. -/
lemma not_Win {m e : ℕ} {a : ℝ} (hx : x ∈ Xs)
    (p : 0 < W0 nu (m+e+12) (kz (m+e+12) x)) (h : ¬Win m e a x) :
    pr m (m+e) 12 (Ix (m+e) 12 x) (KK m (m+e+12) x) < a ∨
    a*NN m (m+(12+e)) x ≤ ((Finset.Ico (tl (m+(12+e)) x) (th (m+(12+e)) x)).filter fun z => Cpy m x z ∧
      (MM (kz 12 (DD^[e] (DD^[m] x))):ℤ) < |up e (DD^[m] x) (up m x z)|+1).card := by
  by_contra c
  push Not at c
  obtain ⟨c1,c2⟩ := c
  have mem : Ix (m+e) 12 x ∈ {i | a ≤ pr m (m+e) 12 i (KK m (m+e+12) x)} := c1
  have le : i0 m (m+e) 12 a (KK m (m+e+12) x) ≤ Ix (m+e) 12 x := Nat.sInf_le mem
  have at0 : a ≤ pr m (m+e) 12 (i0 m (m+e) 12 a (KK m (m+e+12) x)) (KK m (m+e+12) x) :=
    Nat.sInf_mem ⟨_,mem⟩
  have far : i0 m (m+e) 12 a (KK m (m+e+12) x)+MM (kz 12 (DD^[m+e] x)) ≤ Ix (m+e) 12 x := by
    by_contra q
    exact h ⟨le,by omega⟩
  rw [pr_eq 12 _ (Nat.le_add_right m e) hx p] at at0
  have pN : (0:ℝ) < NN m (m+e+12) x := by
    exact_mod_cast NN_pos (show m ≤ m+e+12 by omega) hx
  rw [le_div_iff₀ pN] at at0
  have eH : m+(12+e) = m+e+12 := by ring
  rw [eH] at c2
  refine absurd (at0.trans ?_) (not_le.2 c2)
  refine Nat.cast_le.2 (Finset.card_le_card fun z hz => ?_)
  obtain ⟨hz,cp,i⟩ := Finset.mem_filter.1 hz
  refine Finset.mem_filter.2 ⟨hz,cp,?_⟩
  have mv := Ix_move (m+e) 12 hx (Finset.mem_Ico.1 hz)
  rw [i,up_add] at mv
  rw [← Function.iterate_add_apply,add_comm e m]
  set w := up e (DD^[m] x) (up m x z)
  have := neg_abs_le w
  omega

end Kol.Xb
#print axioms Kol.Xb.not_Win
#print axioms Kol.Xb.BB_last
#print axioms Kol.Xb.small_places
