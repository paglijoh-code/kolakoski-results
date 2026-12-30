import TrHis
import TrVis
import TrConf
import TrWin

/-! first-conflict, section 7: Theorem 9 and Corollary 10. -/
namespace Kol.Tr
open List Function Filter Topology Kol.Hist Kol.Fr PowerSeries
open Kol.BFL (IT sh gr kidsI)
variable {a b m n q x : ℕ} {s t u e : IT}

/-! ### First visits -/

open Classical in
/-- The letters j levels below the list l without an earlier e on their path. -/
noncomputable def av (e : IT) (l : List IT) : ℕ → List IT
  | 0 => l
  | j+1 => ((av e l j).filter fun t => t ≠ e).flatMap kidsI

open Classical in
/-- First visits of e at depth j below the list l. -/
noncomputable def fv (e : IT) (l : List IT) (j : ℕ) : ℕ := (av e l j).count e

/-- f_q: first returns to e after q steps. -/
noncomputable def fq (e : IT) : ℕ → ℕ
  | 0 => 0
  | q+1 => fv e (kidsI e) q

/-- The same numbers as in biased-fixed-laws. -/
theorem fq_fr (e : IT) (j : ℕ) : fq e (j+1) = BFL.fr e j := by
  classical
  have : ∀ j, (BFL.lev e j).flatMap kidsI = av e (kidsI e) j := fun j => by
    induction j with
    | zero => simp [BFL.lev,av]
    | succ j ih => rw [BFL.lev,av,← ih]
  unfold BFL.fr; rw [this]; rfl

open Classical in
/-- Sum over the first visits. -/
lemma visit_sum (H : IT → ℕ → ℕ) (hH : ∀ t m, H t (m+1) = ((kidsI t).map (H · m)).sum) (e : IT) (l : List IT)
    (n : ℕ) : (l.map (H · n)).sum = ∑ i ∈ Finset.range (n+1), fv e l i*H e (n-i)+
      (((av e l n).filter fun t => t ≠ e).map (H · 0)).sum := by
  have sp : ∀ (l : List IT) (m : ℕ), (l.map (H · m)).sum =
      l.count e*H e m+((l.filter fun t => t ≠ e).map (H · m)).sum := fun l m => by
    induction l with
    | nil => simp
    | cons c l ih =>
      rw [map_cons,sum_cons,ih,List.count_cons,List.filter_cons]
      by_cases h : c = e
      · subst h; simp; ring
      · simp [h]; ring
  have fl : ∀ (l : List IT) (m : ℕ), (l.map (H · (m+1))).sum = ((l.flatMap kidsI).map (H · m)).sum := fun l m => by
    induction l with
    | nil => simp
    | cons c l ih => rw [map_cons,sum_cons,ih,flatMap_cons,map_append,sum_append,hH]
  have key : ∀ j ≤ n, (l.map (H · n)).sum = ∑ i ∈ Finset.range (j+1), fv e l i*H e (n-i)+
      (((av e l j).filter fun t => t ≠ e).map (H · (n-j))).sum := fun j => by
    induction j with
    | zero => intro _; rw [sp]; simp [fv,av]
    | succ j ih =>
      intro hj
      rw [ih (by omega),Finset.sum_range_succ _ (j+1),show n-j = n-(j+1)+1 by omega,fl,sp,add_assoc]
      rfl
  have := key n le_rfl
  rwa [Nat.sub_self] at this

/-- The number of letters m levels below t. -/
def ln (m : ℕ) (t : IT) : ℕ := (BFL.desc m t).length
lemma desc_flat (m : ℕ) (l : List IT) : (fun l => l.flatMap kidsI)^[m] l = l.flatMap (BFL.desc m) := by
  induction m generalizing l with
  | zero => change l = l.flatMap fun t => [t]; simp
  | succ m ih =>
    rw [iterate_succ_apply,ih,flatMap_assoc]
    refine flatMap_congr fun t _ => ?_
    rw [← ih]; unfold BFL.desc; rw [iterate_succ_apply,flatMap_singleton]
lemma desc_kids (m : ℕ) (t : IT) : BFL.desc (m+1) t = (kidsI t).flatMap (BFL.desc m) := by
  unfold BFL.desc; rw [iterate_succ_apply]
  rw [flatMap_singleton,desc_flat]; rfl
lemma desc_plus (m n : ℕ) (t : IT) : BFL.desc (m+n) t = (BFL.desc m t).flatMap (BFL.desc n) := by
  rw [← desc_flat,Nat.add_comm]; exact iterate_add_apply _ _ _ _

lemma ln_kids (t : IT) (m : ℕ) : ln (m+1) t = ((kidsI t).map (ln m ·)).sum := by
  unfold ln; rw [desc_kids,length_flatMap]
open Classical in
lemma cnt_kids (e t : IT) (m : ℕ) : (BFL.desc (m+1) t).count e = ((kidsI t).map fun c => (BFL.desc m c).count e).sum := by
  rw [desc_kids,count_flatMap]; rfl

open Classical in
/-- The first visit cuts the way. -/
lemma first_visit (e : IT) (l : List IT) (n : ℕ) :
    (l.map fun c => (BFL.desc n c).count e).sum = ∑ i ∈ Finset.range (n+1), fv e l i*rq e (n-i) := by
  rw [visit_sum (fun t m => (BFL.desc m t).count e) (fun t m => cnt_kids e t m) e l n]
  have : (((av e l n).filter fun t => t ≠ e).map fun t => (BFL.desc 0 t).count e).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨c,hc,rfl⟩ := mem_map.1 hx
    have : c ≠ e := by simpa using (mem_filter.1 hc).2
    change [c].count e = 0
    exact List.count_eq_zero_of_not_mem (by simpa using this.symm)
  rw [this,Nat.add_zero]; rfl

lemma first_len (e : IT) (l : List IT) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), fv e l i*ln (n-i) e ≤ (l.map (ln n ·)).sum := by
  classical
  rw [visit_sum (fun t m => ln m t) ln_kids e l n]; exact Nat.le_add_right _ _

open Classical in
lemma rq_zero (e : IT) : rq e 0 = 1 := by unfold rq; change [e].count e = 1; simp
lemma rq_succ (e : IT) (n : ℕ) : rq e (n+1) = ∑ i ∈ Finset.range (n+1), fq e (i+1)*rq e (n-i) := by
  classical
  unfold rq; rw [cnt_kids]; exact first_visit e _ n
lemma len_succ_ge (e : IT) (n : ℕ) : ∑ i ∈ Finset.range (n+1), fq e (i+1)*ln (n-i) e ≤ ln (n+1) e := by
  rw [ln_kids]; exact first_len e _ n

/-! ### The tree of K -/

/-- The letters of row j. -/
lemma row_letters (j : ℕ) : BFL.desc j (lt 1) = lts 1 (N j-1) := by
  rw [desc_lt,it_one]; rfl
lemma N_one (j : ℕ) : 1 ≤ N j := by have := (it_lt j (x := 1) (y := 2)).2 (by omega); unfold N; omega
open Classical in
lemma lts_count (a n : ℕ) (t : IT) : (lts a n).count t = ((Finset.Ico a (a+n)).filter fun x => lt x = t).card := by
  induction n with
  | zero => simp [lts]
  | succ n ih =>
    rw [lts_add,count_append,ih,← Nat.add_assoc,← Finset.insert_Ico_right_eq_Ico_add_one (by omega),
      Finset.filter_insert]
    have e : lts (a+n) 1 = [lt (a+n)] := by simp [lts]
    rw [e,List.count_singleton]
    by_cases h : lt (a+n) = t
    · rw [ite_eq_left (by simpa using h),ite_eq_left h,Finset.card_insert_of_notMem (by simp)]
    · rw [ite_eq_right (by simpa using h),ite_eq_right h,Nat.add_zero]
lemma ln_root (j : ℕ) : (ln j (lt 1):ℝ) = A j := by
  unfold ln; rw [row_letters,A_eq]
  have := N_one j
  simp only [lts,length_map,length_range]; push_cast [this]; rfl
lemma ln_lt (h x : ℕ) : (ln h (lt x):ℝ) = P^[h] (x+1)-P^[h] x := by
  unfold ln; rw [desc_lt]
  simp only [lts,length_map,length_range]
  rw [Nat.cast_sub ((it_le h).2 (Nat.le_succ x))]

/-- t is a letter type of K. -/
def InK (t : IT) : Prop := ∃ x, 1 ≤ x ∧ lt x = t
lemma in_row (h : t ∈ BFL.desc m (lt 1)) : InK t := by
  rw [row_letters] at h
  obtain ⟨i,-,rfl⟩ := mem_map.1 h
  exact ⟨1+i,by omega,rfl⟩

open Classical in
lemma pow_count (p q s : ℕ) (h : t ∈ BFL.desc p (lt 1)) : (rq t q)^s ≤ (BFL.desc (p+s*q) (lt 1)).count t := by
  induction s with
  | zero => rw [pow_zero,Nat.zero_mul,Nat.add_zero]; exact List.one_le_count_iff.2 h
  | succ s ih =>
    rw [show p+(s+1)*q = p+s*q+q by ring,desc_plus,pow_succ,count_flatMap]
    refine (Nat.mul_le_mul_right _ ih).trans ?_
    generalize BFL.desc (p+s*q) (lt 1) = l
    induction l with
    | nil => simp
    | cons c l ih =>
      rw [map_cons,sum_cons,List.count_cons,Nat.add_mul,Nat.add_comm]
      refine Nat.add_le_add ?_ ih
      by_cases g : c = t
      · subst g; simp [rq]
      · simp [g]

/-- Row growth. -/
lemma row_low {m0 lam c : ℝ} (hm : Tendsto M atTop (𝓝 m0)) (hl : lam = (3+m0)/2) (c0 : 0 < c) (cl : c < lam) :
    ∃ k > 0, ∀ n, k*c^n ≤ A n := by
  obtain ⟨H,hH⟩ := eventually_atTop.1 (hm.eventually_const_lt (show 2*c-3 < m0 by linarith))
  have g : ∀ i, c^i*A H ≤ A (H+i) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have e : A (H+i+1) = A (H+i)*(3+M (H+i))/2 := L_growth root_pc (H+i)
      have := hH (H+i) (by omega)
      have := A_pos (H+i)
      rw [← Nat.add_assoc,e,pow_succ]
      nlinarith
  have A1 : ∀ n, 1 ≤ A n := fun n => L_pos root_pc n
  have hk : 0 < min (1/c^H) (1/(1+c)^H) := by positivity
  refine ⟨min (1/c^H) (1/(1+c)^H),hk,fun n => ?_⟩
  rcases le_total H n with l | l
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
    refine le_trans ?_ (g i)
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans ?_
    rw [pow_add,← mul_assoc,one_div,inv_mul_cancel₀ (pow_pos c0 H).ne',one_mul]
    exact le_mul_of_one_le_right (pow_nonneg c0.le i) (A1 H)
  · refine le_trans ?_ (A1 n)
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
    rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
    exact (pow_le_pow_left₀ c0.le (by linarith) n).trans (pow_le_pow_right₀ (by linarith) l)

lemma row_up {m0 lam c : ℝ} (hm : Tendsto M atTop (𝓝 m0)) (hl : lam = (3+m0)/2) (c1 : 1 ≤ c) (cl : lam < c) :
    ∃ C, ∀ n, A n ≤ C*c^n := by
  obtain ⟨H,hH⟩ := eventually_atTop.1 (hm.eventually_lt_const (show m0 < 2*c-3 by linarith))
  have c0 : 0 < c := by linarith
  have g : ∀ i, A (H+i) ≤ c^i*A H := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have e : A (H+i+1) = A (H+i)*(3+M (H+i))/2 := L_growth root_pc (H+i)
      have := hH (H+i) (by omega)
      have := A_pos (H+i)
      rw [← Nat.add_assoc,e,pow_succ]
      nlinarith
  refine ⟨A H,fun n => ?_⟩
  have : 0 < A H := lt_of_lt_of_le one_pos (A_pos H)
  rcases le_total H n with l | l
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
    refine (g i).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ c1 (by omega)) this.le
  · exact (A_mono l).trans (le_mul_of_one_le_right this.le (one_le_pow₀ c1))

/-- r_q(t) ≤ Λ^q for the letter types of K. -/
lemma rq_le {m0 lam : ℝ} (hm : Tendsto M atTop (𝓝 m0)) (hl : lam = (3+m0)/2) (l1 : 1 < lam) {p : ℕ}
    (h : t ∈ BFL.desc p (lt 1)) (q : ℕ) : (rq t q:ℝ) ≤ lam^q := by
  classical
  have le : ∀ c, lam < c → (rq t q:ℝ) ≤ c^q := fun c hc => by
    have c1 : 1 ≤ c := by linarith
    obtain ⟨C,hC⟩ := row_up hm hl c1 hc
    by_contra g
    have g := not_le.1 g
    have cp : 0 < c^q := by positivity
    have r1 : 1 < rq t q/c^q := (one_lt_div cp).2 g
    obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (C*c^p) r1
    have a : ((rq t q:ℝ))^s ≤ A (p+s*q) := by
      rw [← ln_root]; exact_mod_cast (pow_count p q s h).trans List.count_le_length
    have b := a.trans (hC _)
    rw [div_pow,lt_div_iff₀ (pow_pos cp s)] at hs
    rw [pow_add,Nat.mul_comm,pow_mul] at b
    nlinarith
  have c : Tendsto (fun c : ℝ => c^q) (𝓝[>] lam) (𝓝 (lam^q)) :=
    ((continuous_id.pow q).tendsto lam).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto c (by filter_upwards [self_mem_nhdsWithin] with c hc; exact le c hc)

/-! ### The series -/

noncomputable def sF (t : IT) : PowerSeries ℝ := PowerSeries.mk fun q => (fq t q:ℝ)
noncomputable def sR (t : IT) : PowerSeries ℝ := PowerSeries.mk fun q => (rq t q:ℝ)
noncomputable def sL (t : IT) : PowerSeries ℝ := PowerSeries.mk fun q => (ln q t:ℝ)
/-- First visits from K₂. -/
noncomputable def sV (t : IT) : PowerSeries ℝ := PowerSeries.mk fun q => (fv t [lt 1] q:ℝ)
noncomputable def sA : PowerSeries ℝ := PowerSeries.mk A

lemma co_mul (f g : ℕ → ℝ) (n : ℕ) : coeff n (PowerSeries.mk f*PowerSeries.mk g) =
    ∑ i ∈ Finset.range (n+1), f i*g (n-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp only [coeff_mk]

lemma nn (f : ℕ → ℕ) : Vis.Nn (PowerSeries.mk fun q => (f q:ℝ)) := fun n => by rw [coeff_mk]; exact Nat.cast_nonneg _

theorem vs {m0 lam : ℝ} (hm : Tendsto M atTop (𝓝 m0)) (hl : lam = (3+m0)/2) (l1 : 1 < lam) {p : ℕ}
    (h : t ∈ BFL.desc p (lt 1)) : Vis.Vs (sF t) (sR t) (sV t*sL t) sA lam where
  f := nn _
  r := nn _
  b := (nn _).mul (nn _)
  f0 := by unfold sF; rw [coeff_mk]; simp [fq]
  ren := by
    ext n
    unfold sF sR
    rw [map_add,co_mul,coeff_mk,coeff_one]
    cases n with
    | zero => simp [fq,rq_zero]
    | succ n =>
      rw [Finset.sum_range_succ',rq_succ,ite_eq_right (Nat.succ_ne_zero n)]
      simp only [fq,Nat.cast_zero,zero_mul,add_zero,zero_add,Nat.add_sub_add_right]
      push_cast; rfl
  fb := fun n => by
    rw [show sF t*(sV t*sL t) = sV t*(sF t*sL t) by ring]
    refine Vis.mul_mono (nn _) (fun n => ?_) n
    unfold sF sL
    rw [co_mul,coeff_mk]
    cases n with
    | zero => simp [fq]
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [fq,Nat.cast_zero,zero_mul,add_zero,Nat.add_sub_add_right]
      exact_mod_cast len_succ_ge t n
  ba := fun n => by
    unfold sV sL sA
    rw [co_mul,coeff_mk,← ln_root]
    have := first_len t [lt 1] n
    simp only [map_cons,map_nil,sum_cons,sum_nil,Nat.add_zero] at this
    exact_mod_cast this
  ap := fun n => by unfold sA; rw [coeff_mk]; exact lt_of_lt_of_le one_pos (A_pos n)
  l1 := l1
  rl := fun n => by unfold sR; rw [coeff_mk]; exact rq_le hm hl l1 h n
  low := fun a a0 al => by unfold sA; simp only [coeff_mk]; exact row_low hm hl a0 al
  up := fun b hb => by unfold sA; simp only [coeff_mk]; exact row_up hm hl (by linarith) hb

open Classical in
/-- The visits of the paths to the sites of row n. -/
lemma visits_eq (t : IT) (n : ℕ) : coeff n (sR t*(sV t*sL t)) =
    ∑ j ∈ Finset.range (n+1), ((BFL.desc j (lt 1)).count t:ℝ)*ln (n-j) t := by
  have : sV t*sR t = PowerSeries.mk fun j => ((BFL.desc j (lt 1)).count t:ℝ) := by
    ext j
    unfold sV sR
    rw [co_mul,coeff_mk]
    have := first_visit t [lt 1] j
    simp only [map_cons,map_nil,sum_cons,sum_nil,Nat.add_zero] at this
    rw [this]; push_cast; rfl
  rw [show sR t*(sV t*sL t) = sV t*sR t*sL t by ring,this]
  unfold sL; rw [co_mul]

open Classical in
/-- Three quarters of the visits are to finitely many letter types. -/
lemma many_visits {T : Set Ty} (hT : ∀ j h, 1-1/4 ≤ Pr j h {v | ty v ∈ T}) {J : Finset IT}
    (hJ : ∀ x, Col x ∈ cols T → lt x ∈ J) (j h : ℕ) :
    3/4*A (j+h) ≤ ∑ t ∈ J, ((BFL.desc j (lt 1)).count t:ℝ)*ln h t := by
  have e : ∑ t ∈ J, ((BFL.desc j (lt 1)).count t:ℝ)*ln h t =
      ∑ x ∈ Finset.Ico 1 (N j) with lt x ∈ J, (ln h (lt x):ℝ) := by
    have c : ∀ t, ((BFL.desc j (lt 1)).count t) = ((Finset.Ico 1 (N j)).filter fun x => lt x = t).card := fun t => by
      rw [row_letters,lts_count,Nat.add_sub_cancel' (N_one j)]
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.Ico 1 (N j)).filter fun x => lt x ∈ J) (t := J) (g := lt)
      fun x hx => (Finset.mem_filter.1 hx).2]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [c,Finset.filter_filter,Finset.sum_congr rfl (g := fun _ => (ln h t:ℝ)) fun x hx => by
      rw [(Finset.mem_filter.1 hx).2.2],Finset.sum_const,nsmul_eq_mul]
    refine congrArg (fun S : Finset ℕ => (S.card:ℝ)*(ln h t:ℝ)) (Finset.filter_congr fun x _ => ?_)
    exact ⟨fun g => ⟨g ▸ ht,g⟩,fun g => g.2⟩
  rw [e]
  have p := hT j h
  have f : ∀ v ∈ row j, L h v = ∑ x ∈ Finset.Ico v.1 v.2, (ln h (lt x):ℝ) := fun v hv => by
    simp_rw [ln_lt]
    have := Finset.sum_Ico_sub (fun x => (P^[h] x:ℝ)) (row_pc hv).lt.le
    rw [this]; rfl
  have q1 : 3/4*A (j+h) ≤ ∑ v ∈ row j with ty v ∈ T, L h v := by
    unfold Pr at p
    have ap : 0 < A (j+h) := lt_of_lt_of_le one_pos (A_pos (j+h))
    have : ∑ v ∈ row j with v ∈ {v | ty v ∈ T}, q j h v = (∑ v ∈ row j with ty v ∈ T, L h v)/A (j+h) := by
      rw [Finset.sum_div]; rfl
    rw [this,le_div_iff₀ ap] at p
    linarith
  refine q1.trans ?_
  rw [Finset.sum_congr rfl fun v hv => f v (Finset.mem_filter.1 hv).1,← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => Nat.cast_nonneg _
    obtain ⟨v,hv,hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨hv,tv⟩ := Finset.mem_filter.1 hv
    have b := desc_pc root_pc hv
    have hx := Finset.mem_Ico.1 hx
    rw [show root.1 = 1 from rfl,it_one] at b
    refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨b.2.1.trans hx.1,hx.2.trans_le b.2.2⟩,hJ x ⟨v,b.1,tv,x,hx.1,hx.2,rfl⟩⟩
  · intro u hu w hw ne
    refine Finset.disjoint_left.2 fun x a b => ne ?_
    have a := Finset.mem_Ico.1 a
    have b := Finset.mem_Ico.1 b
    exact desc_one root_pc (Finset.mem_filter.1 hu).1 (Finset.mem_filter.1 hw).1 a.1 a.2 b.1 b.2

/-- first-conflict, Theorem 9: m = 2d−1 is the mean of the letters ±1, and Λ = 1+d. -/
theorem conflict_nine (hs : Summable Dl) {m0 : ℝ} (hm : Mean m0) (ne : m0 ≠ 0) {lam : ℝ} (hl : lam = 1+(1+m0)/2) :
    ∃ t, InK t ∧ HasSum (fun q => (fq t q:ℝ)/lam^q) 1 ∧ (Summable fun q : ℕ => q*((fq t q:ℝ)/lam^q)) ∧
      let δ := Nat.setGcd {q | 0 < fq t q}
      1 ≤ δ ∧ ∃ c > 0, Tendsto (fun k => (rq t (δ*k):ℝ)/lam^(δ*k)) atTop (𝓝 c) := by
  classical
  obtain ⟨m1,m1b,hM,hm1⟩ := six_density hs
  have em : m1 = m0 := tendsto_nhds_unique hm1 hm
  subst em
  have hl' : lam = (3+m1)/2 := by rw [hl]; ring
  have l43 : 4/3 ≤ lam := by
    have : ∀ h, -(1/3) ≤ M h := fun h => by
      have a := A_four h
      have e : A (h+1) = A h*(3+M h)/2 := L_growth root_pc h
      have := A_pos h
      by_contra c; push Not at c; nlinarith
    have := ge_of_tendsto' hM this
    linarith
  have l1 : 1 < lam := by linarith
  obtain ⟨T,fT,hT⟩ := six_types hs hM ne (1/4) (by norm_num)
  have fJ : {t : IT | t.2 ∈ cols T}.Finite := by
    refine (Set.finite_univ (α := Bool) |>.prod (cols_finite fT)).subset fun t ht => ⟨Set.mem_univ _,ht⟩
  let J := fJ.toFinset
  have hJ : ∀ x, Col x ∈ cols T → lt x ∈ J := fun x hx => fJ.mem_toFinset.2 hx
  by_cases g : ∃ t, (∃ p, t ∈ BFL.desc p (lt 1)) ∧ Vis.Good (sF t) lam
  · obtain ⟨t,⟨p,hp⟩,g⟩ := g
    have w := (vs hM hl' l1 hp).limit g
    have e : Vis.gq (sF t) lam = fun q => (fq t q:ℝ)/lam^q := by
      funext q; unfold Vis.gq sF; rw [coeff_mk]
    unfold Vis.Good at g; rw [e] at g
    refine ⟨t,in_row hp,g.1,g.2,?_⟩
    simpa only [sF,sR,coeff_mk,Nat.cast_pos] using w
  · exfalso
    push Not at g
    let m := 2*(J.card+1)
    have fw : ∀ t, ∀ᶠ n : ℕ in atTop, coeff n (sR t*(sV t*sL t)) ≤ ((n:ℝ)/m+2)*A n := fun t => by
      by_cases h : ∃ p, t ∈ BFL.desc p (lt 1)
      · have := (vs hM hl' l1 h.choose_spec).few (g t h) (show 1 ≤ m by omega)
        simpa only [sA,coeff_mk] using this
      · refine Eventually.of_forall fun n => ?_
        rw [visits_eq,Finset.sum_eq_zero fun j _ => by
          rw [List.count_eq_zero_of_not_mem fun z => h ⟨j,z⟩,Nat.cast_zero,zero_mul]]
        have := A_pos n
        positivity
    obtain ⟨n,hn,big⟩ := (((Finset.eventually_all J).2 fun t _ => fw t).and
      (eventually_ge_atTop (8*(J.card+1)))).exists
    have a := Finset.sum_le_sum hn
    rw [Finset.sum_const,nsmul_eq_mul] at a
    simp_rw [visits_eq] at a
    rw [Finset.sum_comm] at a
    have b : ∑ j ∈ Finset.range (n+1), 3/4*A n ≤ ∑ j ∈ Finset.range (n+1), ∑ t ∈ J, ((BFL.desc j (lt 1)).count t:ℝ)*ln (n-j) t := Finset.sum_le_sum fun j hj => by
      have := many_visits hT hJ j (n-j)
      rwa [Nat.add_sub_cancel' (by have := Finset.mem_range.1 hj; omega)] at this
    have c := b.trans a
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at c
    have ap : 0 < A n := lt_of_lt_of_le one_pos (A_pos n)
    have c' : ((n+1:ℕ):ℝ)*(3/4) ≤ J.card*((n:ℝ)/m+2) := by
      refine le_of_mul_le_mul_right ?_ ap
      linarith
    have k0 : (0:ℝ) ≤ J.card := Nat.cast_nonneg _
    have x : (J.card:ℝ)*((n:ℝ)/m) ≤ n/2 := by
      change (J.card:ℝ)*((n:ℝ)/((2*(J.card+1):ℕ):ℝ)) ≤ n/2
      push_cast
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [n.cast_nonneg (α := ℝ)]
    have y : (8*(J.card+1):ℝ) ≤ n := by exact_mod_cast big
    push_cast at c'
    nlinarith

/-- The letters t at one depth below t appear at rate Λ. -/
theorem many_returns (hs : Summable Dl) (nd : ¬Mean 0) :
    ∃ t, InK t ∧ ∃ lam : ℝ, 4/3 ≤ lam ∧ ∃ c > 0, ∃ᶠ q in atTop, c*lam^q ≤ rq t q := by
  obtain ⟨m,-,hM,hm⟩ := six_density hs
  have ne : m ≠ 0 := fun e => nd (e ▸ hm)
  obtain ⟨t,ht,-,-,d1,c,c0,l⟩ := conflict_nine hs hm ne rfl
  have l43 : 4/3 ≤ 1+(1+m)/2 := by
    have : ∀ h, -(1/3) ≤ M h := fun h => by
      have a := A_four h
      have e : A (h+1) = A h*(3+M h)/2 := L_growth root_pc h
      have := A_pos h
      by_contra c; push Not at c; nlinarith
    have := ge_of_tendsto' hM this
    linarith
  refine ⟨t,ht,_,l43,c/2,by linarith,?_⟩
  refine frequently_atTop.2 fun n0 => ?_
  obtain ⟨k,hk,k0⟩ := ((l.eventually_const_lt (show c/2 < c by linarith)).and (eventually_ge_atTop n0)).exists
  refine ⟨_,k0.trans (Nat.le_mul_of_pos_left k d1),?_⟩
  rw [lt_div_iff₀ (by positivity)] at hk
  exact hk.le

/-- (a) no letter type of K occurs twice at one depth below itself. -/
def Ra : Prop := ∀ t, InK t → ∀ q ≥ 1, rq t q ≤ 1
/-- (b) one ρ < 4/3 bounds the returns of all types. -/
def Rb : Prop := ∃ ρ : ℝ, ρ < 4/3 ∧ ∀ t, ∀ᶠ q in atTop, (rq t q:ℝ) ≤ ρ^q
/-- (c) different histories of one length have different fixed types. -/
def Rc : Prop := ∀ q ≥ 1, Set.InjOn fx {w | w.length = q}

theorem c_one (h : Rc) (t : IT) (hq : 1 ≤ q) : rq t q ≤ 1 := by
  classical
  rw [seven_one hq]
  refine Finset.card_le_one.2 fun v hv w hw => ?_
  obtain ⟨v1,v2⟩ := Finset.mem_filter.1 hv
  obtain ⟨w1,w2⟩ := Finset.mem_filter.1 hw
  exact h q hq (mem_Hq.1 v1) (mem_Hq.1 w1) (v2.trans w2.symm)
theorem c_a (h : Rc) : Ra := fun t _ _ hq => c_one h t hq
theorem c_b (h : Rc) : Rb := ⟨1,by norm_num,fun t => by
  filter_upwards [eventually_ge_atTop 1] with q hq
  rw [one_pow]; exact_mod_cast c_one h t hq⟩

/-- The remark after Corollary 10: r_q(t) = o(Λ^q) for the letter types of K is enough; here with 4/3 for Λ. -/
theorem ten_little (hs : Summable Dl)
    (h : ∀ t, InK t → ∀ lam : ℝ, 4/3 ≤ lam → Tendsto (fun q => (rq t q:ℝ)/lam^q) atTop (𝓝 0)) : Mean 0 := by
  by_contra nd
  obtain ⟨t,ht,lam,l,c,c0,f⟩ := many_returns hs nd
  obtain ⟨q,a,b⟩ := (f.and_eventually ((h t ht lam l).eventually_lt_const c0)).exists
  rw [div_lt_iff₀ (by positivity)] at b
  linarith

lemma pow_little {ρ lam : ℝ} (r0 : 0 ≤ ρ) (h : ρ < lam) : Tendsto (fun q : ℕ => ρ^q/lam^q) atTop (𝓝 0) := by
  simp_rw [← div_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg r0 (by linarith)) ((div_lt_one (by linarith)).2 h)

/-- first-conflict, Corollary 10. -/
theorem conflict_ten (hs : Summable Dl ∨ Summable Wn) (h : Ra ∨ Rb ∨ Rc) : Mean 0 := by
  have hs : Summable Dl := hs.elim id eight_sum.2
  have h : Ra ∨ Rb := by rcases h with h | h | h
                         · exact Or.inl h
                         · exact Or.inr h
                         · exact Or.inr (c_b h)
  refine ten_little hs fun t ht lam l => ?_
  have lp : 0 < lam := by linarith
  rcases h with h | ⟨ρ,r,h⟩
  · refine squeeze_zero' (Eventually.of_forall fun q => by positivity) ?_ (pow_little zero_le_one (by linarith))
    filter_upwards [eventually_ge_atTop 1] with q hq
    rw [one_pow]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h t ht q hq) (by positivity)
  · have r0 : 0 ≤ ρ := by
      by_contra c
      obtain ⟨n0,hn⟩ := eventually_atTop.1 (h t)
      have := hn (2*n0+1) (by omega)
      have := (Odd.pow_neg_iff (n := 2*n0+1) ⟨n0,rfl⟩).2 (not_le.1 c)
      linarith [(rq t (2*n0+1)).cast_nonneg (α := ℝ)]
    refine squeeze_zero' (Eventually.of_forall fun q => by positivity) ?_ (pow_little r0 (r.trans_le l))
    filter_upwards [h t] with q hq
    exact div_le_div_of_nonneg_right hq (by positivity)

/-- If three quarters of the visits go to a finite set, some letter type of K returns at no rate below 4/3. -/
theorem many_two {T : Set Ty} (fT : T.Finite) (hT : ∀ j h, 1-1/4 ≤ Pr j h {v | ty v ∈ T}) {ρ : ℝ} (r0 : 0 ≤ ρ)
    (r : ρ < 4/3) : ¬∀ t, InK t → ∀ᶠ q in atTop, (rq t q:ℝ) ≤ ρ^q := by
  classical
  intro h
  have fJ : {t : IT | t.2 ∈ cols T}.Finite := by
    refine (Set.finite_univ (α := Bool) |>.prod (cols_finite fT)).subset fun t ht => ⟨Set.mem_univ _,ht⟩
  let J := fJ.toFinset
  have hJ : ∀ x, Col x ∈ cols T → lt x ∈ J := fun x hx => fJ.mem_toFinset.2 hx
  let w : ℝ := 3*ρ/4
  have w0 : 0 ≤ w := by positivity
  have w1 : w < 1 := by change 3*ρ/4 < 1; linarith
  -- a bound for the visits of each type
  have bd : ∀ t, ∃ C : ℝ, ∀ n, coeff n (sR t*(sV t*sL t)) ≤ C*A n := fun t => by
    by_cases o : ∃ p, t ∈ BFL.desc p (lt 1)
    · obtain ⟨p,hp⟩ := o
      have sm : Summable fun q => (rq t q:ℝ)*(3/4)^q := by
        obtain ⟨H,hH⟩ := eventually_atTop.1 (h t (in_row hp))
        refine (summable_nat_add_iff H).1 (Summable.of_nonneg_of_le (fun q => by positivity) (fun q => ?_)
          ((summable_nat_add_iff H).2 (summable_geometric_of_lt_one w0 w1)))
        change _ ≤ (3*ρ/4)^(q+H)
        rw [show 3*ρ/4 = ρ*(3/4) by ring,mul_pow]
        exact mul_le_mul_of_nonneg_right (hH _ (by omega)) (by positivity)
      refine ⟨∑' q, (rq t q:ℝ)*(3/4)^q,fun n => ?_⟩
      have ba : ∀ n, coeff n (sV t*sL t) ≤ A n := fun n => by
        unfold sV sL
        rw [co_mul,← ln_root]
        have := first_len t [lt 1] n
        simp only [map_cons,map_nil,sum_cons,sum_nil,Nat.add_zero] at this
        exact_mod_cast this
      rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have an := A_pos n
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (sm.sum_le_tsum (Finset.range (n+1)) fun q _ => by positivity)
        (by linarith))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk := Finset.mem_range.1 hk
      have e : coeff k (sR t) = (rq t k:ℝ) := by unfold sR; rw [coeff_mk]
      dsimp only
      rw [e,mul_assoc]
      refine mul_le_mul_of_nonneg_left ((ba _).trans ?_) (Nat.cast_nonneg _)
      have g := A_pow k (n-k)
      rw [Nat.sub_add_cancel (by omega)] at g
      calc A (n-k) = (3/4)^k*((4/3)^k*A (n-k)) := by rw [← mul_assoc,← mul_pow]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left g (by positivity)
    · refine ⟨0,fun n => ?_⟩
      rw [visits_eq,Finset.sum_eq_zero fun j _ => by
        rw [List.count_eq_zero_of_not_mem fun z => o ⟨j,z⟩,Nat.cast_zero,zero_mul],zero_mul]
  choose C hC using bd
  obtain ⟨n,hn⟩ := exists_nat_gt (4/3*∑ t ∈ J, C t)
  have a := Finset.sum_le_sum fun t (_ : t ∈ J) => hC t n
  simp_rw [visits_eq] at a
  rw [Finset.sum_comm,← Finset.sum_mul] at a
  have b : ∑ j ∈ Finset.range (n+1), 3/4*A n ≤
      ∑ j ∈ Finset.range (n+1), ∑ t ∈ J, ((BFL.desc j (lt 1)).count t:ℝ)*ln (n-j) t :=
    Finset.sum_le_sum fun j hj => by
      have := many_visits hT hJ j (n-j)
      rwa [Nat.add_sub_cancel' (by have := Finset.mem_range.1 hj; omega)] at this
  have c := b.trans a
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at c
  have ap : 0 < A n := lt_of_lt_of_le one_pos (A_pos n)
  have : ((n+1:ℕ):ℝ)*(3/4) ≤ ∑ t ∈ J, C t := le_of_mul_le_mul_right (by linarith) ap
  push_cast at this
  linarith

lemma a_b (h : Ra) : ∀ t, InK t → ∀ᶠ q in atTop, (rq t q:ℝ) ≤ 1^q := fun t ht => by
  filter_upwards [eventually_ge_atTop 1] with q hq
  rw [one_pow]; exact_mod_cast h t ht q hq

lemma b_pos {ρ : ℝ} {f : ℕ → ℕ} (h : ∀ᶠ q in atTop, (f q:ℝ) ≤ ρ^q) : 0 ≤ ρ := by
  by_contra c
  obtain ⟨n0,hn⟩ := eventually_atTop.1 h
  have := hn (2*n0+1) (by omega)
  have := (Odd.pow_neg_iff (n := 2*n0+1) ⟨n0,rfl⟩).2 (not_le.1 c)
  linarith [(f (2*n0+1)).cast_nonneg (α := ℝ)]

/-- first-conflict, the remark after Corollary 10: each of (a), (b), (c) contains "K is not morphic". -/
theorem ten_not_morphic (h : Ra ∨ Rb ∨ Rc) : ¬PL.Morphic k := by
  classical
  intro hm
  have fc : (Set.range Col).Finite := Mor.columns_iff.1 hm
  let T : Set Ty := {τ | ∃ v, Pc v ∧ ty v = τ}
  have fT : T.Finite := by
    refine ((List.finite_length_le Bool 2).prod fc).subset ?_
    rintro τ ⟨v,hv,rfl⟩
    refine ⟨?_,v.1,rfl⟩
    change (seg v.1 v.2).length ≤ 2
    rw [length_seg]; have := hv.le; omega
  have hT : ∀ j h, 1-1/4 ≤ Pr j h {v | ty v ∈ T} := fun j h => by
    have e : Pr j h {v | ty v ∈ T} = 1 := by
      rw [← q_sum j h]; unfold Pr
      rw [Finset.filter_true_of_mem fun v hv => ⟨v,row_pc hv,rfl⟩]
    rw [e]; norm_num
  rcases h with h | h | h
  · exact many_two fT hT zero_le_one (by norm_num) (a_b h)
  · obtain ⟨ρ,r,h⟩ := h
    exact many_two fT hT (b_pos (h (lt 1))) r fun t _ => h t
  · exact many_two fT hT zero_le_one (by norm_num) (a_b (c_a h))

end Kol.Tr
