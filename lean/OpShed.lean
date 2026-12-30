import OpOne
import KolakoskiCore.DekkingOmission

/-! structure/one-path, section 7: releases, sheds, Lemmas 11 and 12, and (7.1). -/
namespace Kol.Op
open List Function Filter Kol.Tr
open Kol.Hist (Col)
open Finset (range)
variable {a b p q r s t i j n A C : ℕ} {u v w : ℕ × ℕ}

/-! ### Two neighbours and their union -/

lemma up (t a b : ℕ) : F (t+1) (a,b) = F t (P a,P b) := rfl

lemma len_pos (h : p < q) (t : ℕ) : 0 < L t (p,q) := by
  have : (P^[t] p:ℝ) < P^[t] q := Nat.cast_lt.2 ((it_lt t).2 h)
  unfold L; dsimp only; linarith

lemma mix_l (h1 : p < q) (h2 : q < r) (t : ℕ) :
    |F t (p,q)-F t (p,r)| ≤ |F t (p,q)-F t (q,r)| := by
  have x := len_pos h1 t
  have y := len_pos h2 t
  have l : L t (p,r) = L t (p,q)+L t (q,r) := by unfold L; ring
  have m : D t (p,r) = D t (p,q)+D t (q,r) := by unfold D; ring
  have e : F t (p,q)-F t (p,r) = L t (q,r)/L t (p,r)*(F t (p,q)-F t (q,r)) := by
    unfold F; rw [l,m]; field_simp; ring
  rw [e,abs_mul,abs_of_pos (div_pos y (by linarith))]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by linarith)).2 (by linarith))

lemma mix_r (h1 : p < q) (h2 : q < r) (t : ℕ) :
    |F t (p,r)-F t (q,r)| = L t (p,q)/L t (p,r)*|F t (p,q)-F t (q,r)| := by
  have x := len_pos h1 t
  have y := len_pos h2 t
  have l : L t (p,r) = L t (p,q)+L t (q,r) := by unfold L; ring
  have m : D t (p,r) = D t (p,q)+D t (q,r) := by unfold D; ring
  have e : F t (p,r)-F t (q,r) = L t (p,q)/L t (p,r)*(F t (p,q)-F t (q,r)) := by
    unfold F; rw [l,m]; field_simp; ring
  rw [e,abs_mul,abs_of_pos (div_pos x (by linarith))]

lemma mix_r' (h1 : p < q) (h2 : q < r) (t : ℕ) :
    |F t (p,r)-F t (q,r)| ≤ |F t (p,q)-F t (q,r)| := by
  have x := len_pos h1 t
  have y := len_pos h2 t
  have l : L t (p,r) = L t (p,q)+L t (q,r) := by unfold L; ring
  rw [mix_r h1 h2]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by linarith)).2 (by linarith))

lemma mix_l' (h1 : p < q) (h2 : q < r) (t : ℕ) :
    |F t (p,r)-F t (p,q)| = L t (q,r)/L t (p,r)*|F t (p,q)-F t (q,r)| := by
  have x := len_pos h1 t
  have y := len_pos h2 t
  have l : L t (p,r) = L t (p,q)+L t (q,r) := by unfold L; ring
  have m : D t (p,r) = D t (p,q)+D t (q,r) := by unfold D; ring
  have e : F t (p,r)-F t (p,q) = L t (q,r)/L t (p,r)*-(F t (p,q)-F t (q,r)) := by
    unfold F; rw [l,m]; field_simp; ring
  rw [e,abs_mul,abs_of_pos (div_pos y (by linarith)),abs_neg]

/-! ### The two kinds of cuts -/

/-- b_t: the supremum of the gap after t expansions over all words 22 of K. -/
noncomputable def bb (t : ℕ) : ℝ :=
  ⨆ a : {a // k a = true ∧ k (a+1) = true}, |F t (a.1,a.1+1)-F t (a.1+1,a.1+2)|

/-- A release: a split 2|11 or 11|2. -/
def Rel (v : ℕ × ℕ) : Prop := Sp v ∧
  (((lc v).2 = (lc v).1+1 ∧ (rc v).2 = (rc v).1+2 ∧ k (rc v).1 = false ∧ k ((rc v).1+1) = false) ∨
   ((lc v).2 = (lc v).1+2 ∧ k (lc v).1 = false ∧ k ((lc v).1+1) = false ∧ (rc v).2 = (rc v).1+1))

/-- c*_t: the supremum of the gap after t expansions over the releases of the tree. -/
noncomputable def cc (t : ℕ) : ℝ := ⨆ v : {v : ℕ × ℕ // (∃ j, v ∈ Tr.row j) ∧ Rel v}, gp v.1 t

/-- y_t = max(b_t, c*_t). -/
noncomputable def yy (t : ℕ) : ℝ := max (bb t) (cc t)

lemma bb_ge (h : k a = true) (h' : k (a+1) = true) (t : ℕ) :
    |F t (a,a+1)-F t (a+1,a+2)| ≤ bb t :=
  le_ciSup (f := fun a : {a // k a = true ∧ k (a+1) = true} => |F t (a.1,a.1+1)-F t (a.1+1,a.1+2)|)
    ⟨2,by
      rintro _ ⟨⟨x,h,h'⟩,rfl⟩
      have := abs_sub (F t (x,x+1)) (F t (x+1,x+2))
      have := F_abs (v := (x,x+1)) (Or.inl ⟨rfl,h⟩) t
      have := F_abs (v := (x+1,x+2)) (Or.inl ⟨rfl,h'⟩) t
      dsimp only; linarith⟩ ⟨a,h,h'⟩

lemma bb_nonneg (t : ℕ) : 0 ≤ bb t := Real.iSup_nonneg fun _ => abs_nonneg _
lemma cc_nonneg (t : ℕ) : 0 ≤ cc t := Real.iSup_nonneg fun _ => gp_nonneg _ _
lemma yy_nonneg (t : ℕ) : 0 ≤ yy t := (bb_nonneg t).trans (le_max_left _ _)

lemma cc_ge (hv : v ∈ Tr.row j) (h : Rel v) (t : ℕ) : gp v t ≤ cc t :=
  le_ciSup (f := fun v : {v : ℕ × ℕ // (∃ j, v ∈ Tr.row j) ∧ Rel v} => gp v.1 t)
    ⟨2,by rintro _ ⟨⟨u,⟨l,hu⟩,-⟩,rfl⟩; exact gp_le (row_pc hu) t⟩ ⟨v,⟨j,hv⟩,h⟩

lemma cc_le_xs (t : ℕ) : cc t ≤ xs t :=
  Real.iSup_le (fun v => by obtain ⟨j,h⟩ := v.2.1; exact gp_xs h t) (xs_nonneg t)

/-! ### Images of the pieces 12 and 21 -/

lemma P12 (h : k A = false) (h' : k (A+1) = true) : P (A+1) = P A+1 ∧ P (A+2) = P A+3 := by
  have a := Restart.P_one h
  have b : P (A+2) = P (A+1)+2 := Restart.P_two h'
  exact ⟨a,by omega⟩
lemma P21 (h : k A = true) (h' : k (A+1) = false) : P (A+1) = P A+2 ∧ P (A+2) = P A+3 := by
  have a := Restart.P_two h
  have b : P (A+2) = P (A+1)+1 := Restart.P_one h'
  exact ⟨a,by omega⟩

lemma kP1 (h : k A = false) (h' : k (A+1) = true) :
    k (P A) = A.bodd ∧ k (P A+1) = !A.bodd ∧ k (P A+2) = !A.bodd := by
  have e := (P12 h h').1
  have a := k_P (A+1)
  have b := second_eq h'
  rw [a,e] at b
  rw [e] at a
  rw [Nat.bodd_succ] at a b
  exact ⟨k_P A,a,b⟩
lemma kP2 (h : k A = true) (h' : k (A+1) = false) :
    k (P A) = A.bodd ∧ k (P A+1) = A.bodd ∧ k (P A+2) = !A.bodd := by
  have a := k_P (A+1)
  rw [(P21 h h').1,Nat.bodd_succ] at a
  exact ⟨k_P A,(second_eq h).trans (k_P A),a⟩

/-- 12 at an even cut: 1|22 is cut as 12|2. -/
lemma sp12_even (h : k A = false) (h' : k (A+1) = true) (e : A.bodd = false) :
    Sp (A,A+2) ∧ lc (A,A+2) = (P A,P A+2) ∧ rc (A,A+2) = (P A+2,P A+3) := by
  obtain ⟨-,p2⟩ := P12 h h'
  have m : mid (P A) (P (A+2)) = P A+2 := by
    unfold mid; rw [ite_eq_left ((k_P A).trans e)]
  refine ⟨?_,?_,?_⟩
  · unfold Sp; dsimp only; rw [m,p2]; omega
  · unfold lc; dsimp only; rw [m]
  · unfold rc; dsimp only; rw [m,p2]

/-- 12 at an odd cut: 2|11, a release. -/
lemma sp12_odd (h : k A = false) (h' : k (A+1) = true) (e : A.bodd = true) :
    Sp (A,A+2) ∧ lc (A,A+2) = (P A,P A+1) ∧ rc (A,A+2) = (P A+1,P A+3) := by
  obtain ⟨-,p2⟩ := P12 h h'
  have m : mid (P A) (P (A+2)) = P A+1 := by
    unfold mid
    rw [ite_eq_right (by rw [k_P,e]; decide),ite_eq_right (by rw [p2]; omega)]
  refine ⟨?_,?_,?_⟩
  · unfold Sp; dsimp only; rw [m,p2]; omega
  · unfold lc; dsimp only; rw [m]
  · unfold rc; dsimp only; rw [m,p2]

/-- 21 at an odd cut: 22|1 is cut as 2|21. -/
lemma sp21_odd (h : k A = true) (h' : k (A+1) = false) (e : A.bodd = true) :
    Sp (A,A+2) ∧ lc (A,A+2) = (P A,P A+1) ∧ rc (A,A+2) = (P A+1,P A+3) := by
  obtain ⟨-,p2⟩ := P21 h h'
  have m : mid (P A) (P (A+2)) = P A+1 := by
    unfold mid
    rw [ite_eq_right (by rw [k_P,e]; decide),ite_eq_right (by rw [p2]; omega)]
  refine ⟨?_,?_,?_⟩
  · unfold Sp; dsimp only; rw [m,p2]; omega
  · unfold lc; dsimp only; rw [m]
  · unfold rc; dsimp only; rw [m,p2]

/-- 21 at an even cut: 11|2, a release. -/
lemma sp21_even (h : k A = true) (h' : k (A+1) = false) (e : A.bodd = false) :
    Sp (A,A+2) ∧ lc (A,A+2) = (P A,P A+2) ∧ rc (A,A+2) = (P A+2,P A+3) := by
  obtain ⟨-,p2⟩ := P21 h h'
  have m : mid (P A) (P (A+2)) = P A+2 := by
    unfold mid; rw [ite_eq_left ((k_P A).trans e)]
  refine ⟨?_,?_,?_⟩
  · unfold Sp; dsimp only; rw [m,p2]; omega
  · unfold lc; dsimp only; rw [m]
  · unfold rc; dsimp only; rw [m,p2]

lemma rel12 (h : k A = false) (h' : k (A+1) = true) (e : A.bodd = true) : Rel (A,A+2) := by
  obtain ⟨x,y,z⟩ := sp12_odd h h' e
  obtain ⟨-,k1,k2⟩ := kP1 h h'
  rw [e] at k1 k2
  exact ⟨x,Or.inl (by rw [y,z]; exact ⟨rfl,rfl,k1,k2⟩)⟩
lemma rel21 (h : k A = true) (h' : k (A+1) = false) (e : A.bodd = false) : Rel (A,A+2) := by
  obtain ⟨x,y,z⟩ := sp21_even h h' e
  obtain ⟨k1,k2,-⟩ := kP2 h h'
  rw [e] at k1 k2
  exact ⟨x,Or.inr (by rw [y,z]; exact ⟨rfl,k1,k2,rfl⟩)⟩

lemma lc_kid (s : Sp v) : lc v ∈ kids v := mem_kids.2 (Or.inl ⟨s,Or.inl rfl⟩)
lemma rc_kid (s : Sp v) : rc v ∈ kids v := mem_kids.2 (Or.inl ⟨s,Or.inr rfl⟩)

/-! ### Waits: Lemma 11 -/

/-- The letter 1 after the cut C waits n steps: its images after 1, …, n steps are the letter 1 and its
image after n+1 steps is the letter 2. -/
def Wt (C n : ℕ) : Prop := (∀ i < n, Col C i = false) ∧ Col C n = true

/-- The definition of `Wt` in terms of the images: for a letter 1 of K they are letters. -/
theorem wait_image (h : k C = false) (w : ∀ i < n, Col C i = false) :
    ∀ i ≤ n, P^[i] (C+1) = P^[i] C+1 ∧ k (P^[i] C) = false := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨rfl,h⟩
  | succ i ih =>
    intro hi
    obtain ⟨a,b⟩ := ih (by omega)
    rw [iterate_succ_apply',iterate_succ_apply',a]
    exact ⟨Restart.P_one b,(k_P _).trans (w i (by omega))⟩

/-- **Lemma 11 (bounded waits).** -/
theorem lemma_eleven (hD : ¬ Tgt.Dekking) : ∃ E0, 1 ≤ E0 ∧ ∀ C n, k C = false → Wt C n → n < E0 := by
  obtain ⟨h,om⟩ := Dek.omitted_of_not_dekking hD
  refine ⟨h+1,by omega,fun C n c w => ?_⟩
  by_contra g
  have im := wait_image c w.1
  refine Dek.col_avoid om (C+1) (n-(h+1)) ⟨fun t ht => ?_,?_⟩
  · have := w.1 (n-(h+1)+t) (by omega)
    rw [(im _ (by omega)).1,Nat.bodd_succ]
    unfold Col at this; rw [this]; rfl
  · rw [show n-(h+1)+h+1 = n by omega,(im n le_rfl).1,Nat.bodd_succ]
    have := w.2
    unfold Col at this; rw [this]; rfl

lemma Wt.succ (w : Wt C (n+1)) : Wt (P C) n := ⟨fun i hi => w.1 (i+1) (by omega),w.2⟩

/-! ### Lemma 12 -/

/-- The sum of b_{t-1}, …, b_{t-n}. -/
noncomputable def sb (t n : ℕ) : ℝ := ∑ i ∈ range n, bb (t-1-i)
lemma sb_succ (t n : ℕ) : sb (t+1) (n+1) = bb t+sb t n := by
  unfold sb
  rw [Finset.sum_range_succ',add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by congr 1; omega

/-- The 1 and the 2 of a piece 12, when the 1 is freed after n+1 steps. -/
lemma free12 (s : ℕ) : ∀ n A j, (A,A+2) ∈ Tr.row j → k A = false → k (A+1) = true → Wt A n →
    |F (n+1+s) (A,A+1)-F (n+1+s) (A+1,A+2)| ≤ sb (n+1+s) n+cc s := by
  intro n
  induction n with
  | zero =>
    intro A j hr h h' w
    obtain ⟨x,y,z⟩ := sp12_odd h h' w.2
    have := cc_ge hr (rel12 h h' w.2) s
    rw [gp,ite_eq_left x,y,z] at this
    rw [show 0+1+s = s+1 by omega,up,up,(P12 h h').1,(P12 h h').2]
    simpa [sb] using this
  | succ n ih =>
    intro A j hr h h' w
    have e : A.bodd = false := w.1 0 (by omega)
    obtain ⟨x,y,-⟩ := sp12_even h h' e
    obtain ⟨k0,k1,k2⟩ := kP1 h h'
    rw [e] at k0 k1 k2
    have hr' := row_kid hr (lc_kid x)
    rw [y] at hr'
    have g := ih _ _ hr' k0 k1 w.succ
    have b := bb_ge k1 k2 (n+1+s)
    have c := mix_l (Nat.lt_succ_self (P A+1)) (Nat.lt_succ_self (P A+2)) (n+1+s)
    rw [show n+1+1+s = n+1+s+1 by omega,up,up,(P12 h h').1,(P12 h h').2,sb_succ]
    have t := abs_sub_le (F (n+1+s) (P A,P A+1)) (F (n+1+s) (P A+1,P A+2)) (F (n+1+s) (P A+1,P A+3))
    change |F (n+1+s) (P A+1,P A+2)-F (n+1+s) (P A+1,P A+3)| ≤ _ at c
    linarith [c.trans b]

/-- The same for 21. -/
lemma free21 (s : ℕ) : ∀ n A j, (A,A+2) ∈ Tr.row j → k A = true → k (A+1) = false → Wt (A+1) n →
    |F (n+1+s) (A,A+1)-F (n+1+s) (A+1,A+2)| ≤ sb (n+1+s) n+cc s := by
  intro n
  induction n with
  | zero =>
    intro A j hr h h' w
    have e : A.bodd = false := by simpa [Col] using w.2
    obtain ⟨x,y,z⟩ := sp21_even h h' e
    have := cc_ge hr (rel21 h h' e) s
    rw [gp,ite_eq_left x,y,z] at this
    rw [show 0+1+s = s+1 by omega,up,up,(P21 h h').1,(P21 h h').2]
    simpa [sb] using this
  | succ n ih =>
    intro A j hr h h' w
    have e : A.bodd = true := by simpa [Col] using w.1 0 (by omega)
    obtain ⟨x,-,y⟩ := sp21_odd h h' e
    obtain ⟨k0,k1,k2⟩ := kP2 h h'
    rw [e] at k0 k1 k2
    have hr' := row_kid hr (rc_kid x)
    rw [y] at hr'
    have w' := w.succ
    rw [(P21 h h').1] at w'
    have g := ih _ _ hr' k1 k2 w'
    have b := bb_ge k0 k1 (n+1+s)
    have c := mix_r' (Nat.lt_succ_self (P A)) (Nat.lt_succ_self (P A+1)) (n+1+s)
    rw [show n+1+1+s = n+1+s+1 by omega,up,up,(P21 h h').1,(P21 h h').2,sb_succ]
    have t := abs_sub_le (F (n+1+s) (P A,P A+2)) (F (n+1+s) (P A+1,P A+2)) (F (n+1+s) (P A+2,P A+3))
    change |F (n+1+s) (P A,P A+2)-F (n+1+s) (P A+1,P A+2)| ≤ _ at c
    change |F (n+1+s) (P A+1,P A+2)-F (n+1+s) (P A+2,P A+3)| ≤ _ at g
    linarith [c.trans b]

/-- An image of three letters grows. -/
lemma three_grow (t x : ℕ) : 2+(4/3:ℝ)^t ≤ L t (x,x+3) := by
  have := iter_growth t (show x ≤ x+3 by omega)
  have e : (4:ℝ)^t*(((x+3:ℕ):ℝ)-x-2) ≤ 3^t*((P^[t] (x+3):ℝ)-P^[t] x-2) := by exact_mod_cast this
  have : (4/3:ℝ)^t ≤ (P^[t] (x+3):ℝ)-P^[t] x-2 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    push_cast at e; linarith
  unfold L; dsimp only; linarith

lemma small_share (t : ℕ) (x : ℕ) : 2/L t (x,x+3) ≤ 5*(3/4:ℝ)^(t+1) := by
  have a := three_grow t x
  have p : (0:ℝ) < (4/3)^t := by positivity
  rw [div_le_iff₀ (by linarith)]
  have e : (3/4:ℝ)^t*(4/3)^t = 1 := by rw [← mul_pow]; norm_num
  have := mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 5*(3/4)^(t+1) by positivity)
  have : 0 ≤ (3/4:ℝ)^t := by positivity
  rw [pow_succ] at *
  nlinarith

lemma gap_two (h1 : Pc v) (h2 : Pc w) (t : ℕ) : |F t v-F t w| ≤ 2 := by
  have := abs_sub (F t v) (F t w)
  linarith [F_abs h1 t,F_abs h2 t]

lemma one_len (h : k C = false) (w : ∀ i < t, Col C i = false) :
    L (t+1) (C,C+1) = 1 := by
  obtain ⟨a,b⟩ := wait_image h w t le_rfl
  unfold L; dsimp only
  rw [iterate_succ_apply',iterate_succ_apply',a,Restart.P_one b]; push_cast; ring

lemma pc1 (h : k C = false) : Pc (C,C+2) := Or.inr ⟨rfl,fun g => by rw [h] at g; simp at g⟩

/-- **Lemma 12 (a shed)**, 12|2 at the cuts A, A+2, A+3; first case (n ≤ t-2). -/
theorem twelve_a (hr : (A,A+2) ∈ Tr.row j) (h0 : k A = false) (h1 : k (A+1) = true) (h2 : k (A+2) = true)
    (w : Wt A n) (hn : n+1 ≤ t) :
    |F t (A,A+2)-F t (A+2,A+3)| ≤ bb t+(sb t n+cc (t-n-1)) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  have a := free12 s n A j hr h0 h1 w
  have b := bb_ge h1 h2 (n+1+s)
  have c := mix_r' (Nat.lt_succ_self A) (Nat.lt_succ_self (A+1)) (n+1+s)
  have d := abs_sub_le (F (n+1+s) (A,A+2)) (F (n+1+s) (A+1,A+2)) (F (n+1+s) (A+2,A+3))
  change |F (n+1+s) (A,A+2)-F (n+1+s) (A+1,A+2)| ≤ _ at c
  rw [show n+1+s-n-1 = s by omega]
  change |F (n+1+s) (A+1,A+2)-F (n+1+s) (A+2,A+3)| ≤ _ at b
  linarith [c.trans a]

/-- 2|21 at the cuts A, A+1, A+3; first case. -/
theorem twelve_a' (hr : (A+1,A+3) ∈ Tr.row j) (h0 : k A = true) (h1 : k (A+1) = true)
    (h2 : k (A+2) = false) (w : Wt (A+2) n) (hn : n+1 ≤ t) :
    |F t (A,A+1)-F t (A+1,A+3)| ≤ bb t+(sb t n+cc (t-n-1)) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  have a := free21 s n (A+1) j hr h1 h2 w
  have b := bb_ge h0 h1 (n+1+s)
  have c := mix_l (Nat.lt_succ_self (A+1)) (Nat.lt_succ_self (A+2)) (n+1+s)
  have d := abs_sub_le (F (n+1+s) (A,A+1)) (F (n+1+s) (A+1,A+2)) (F (n+1+s) (A+1,A+3))
  change |F (n+1+s) (A+1,A+2)-F (n+1+s) (A+1,A+3)| ≤ _ at c
  rw [show n+1+s-n-1 = s by omega]
  linarith [c.trans a]

/-- Lemma 12, second case (the 1 waits at least t-1 steps), for 12|2. -/
theorem twelve_b (h0 : k A = false) (h1 : k (A+1) = true) (h2 : k (A+2) = true)
    (ht : 2 ≤ t) (w : ∀ i < t-1, Col A i = false) :
    |F t (A,A+2)-F t (A+2,A+3)| ≤ bb t+5*(3/4)^t := by
  obtain ⟨t,rfl⟩ : ∃ r, t = r+2 := ⟨t-2,by omega⟩
  have b := bb_ge h1 h2 (t+2)
  change |F (t+2) (A+1,A+2)-F (t+2) (A+2,A+3)| ≤ _ at b
  have c := mix_r (Nat.lt_succ_self A) (Nat.lt_succ_self (A+1)) (t+2)
  change |F (t+2) (A,A+2)-F (t+2) (A+1,A+2)| = L (t+2) (A,A+1)/L (t+2) (A,A+2)*
    |F (t+2) (A,A+1)-F (t+2) (A+1,A+2)| at c
  have l1 : L (t+2) (A,A+1) = 1 := one_len h0 w
  have l2 : L (t+2) (A,A+2) = L (t+1) (P A,P A+3) := by
    rw [← (P12 h0 h1).2]; rfl
  have g : |F (t+2) (A,A+1)-F (t+2) (A+1,A+2)| ≤ 2 := by
    have a1 : |F (t+2) (A,A+1)| ≤ 1 := by
      unfold F; rw [l1,div_one]
      have := dd_seg ((it_le (t+2)).2 (Nat.le_succ A))
      have e := DZ.Ray.abs_dR (seg (P^[t+2] A) (P^[t+2] (A+1)))
      rw [← this,length_seg] at e
      unfold D; dsimp only
      refine e.trans ?_
      rw [← l1]; unfold L; dsimp only
      rw [Nat.cast_sub ((it_le (t+2)).2 (Nat.le_succ A))]
    have a2 := F_abs (v := (A+1,A+2)) (Or.inl ⟨rfl,h1⟩) (t+2)
    have := abs_sub (F (t+2) (A,A+1)) (F (t+2) (A+1,A+2))
    linarith
  have p := small_share (t+1) (P A)
  rw [← l2] at p
  have lp := len_pos (show A < A+2 by omega) (t+2)
  have : |F (t+2) (A,A+2)-F (t+2) (A+1,A+2)| ≤ 2/L (t+2) (A,A+2) := by
    rw [c,l1,div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right g lp.le
  have d := abs_sub_le (F (t+2) (A,A+2)) (F (t+2) (A+1,A+2)) (F (t+2) (A+2,A+3))
  linarith

/-- Lemma 12, second case, for 2|21. -/
theorem twelve_b' (h0 : k A = true) (h1 : k (A+1) = true) (h2 : k (A+2) = false)
    (ht : 2 ≤ t) (w : ∀ i < t-1, Col (A+2) i = false) :
    |F t (A,A+1)-F t (A+1,A+3)| ≤ bb t+5*(3/4)^t := by
  obtain ⟨t,rfl⟩ : ∃ r, t = r+2 := ⟨t-2,by omega⟩
  have b := bb_ge h0 h1 (t+2)
  have c := mix_l' (Nat.lt_succ_self (A+1)) (Nat.lt_succ_self (A+2)) (t+2)
  change |F (t+2) (A+1,A+3)-F (t+2) (A+1,A+2)| = L (t+2) (A+2,A+3)/L (t+2) (A+1,A+3)*
    |F (t+2) (A+1,A+2)-F (t+2) (A+2,A+3)| at c
  have l1 : L (t+2) (A+2,A+3) = 1 := one_len h2 w
  have l2 : L (t+2) (A+1,A+3) = L (t+1) (P (A+1),P (A+1)+3) := by
    rw [← (P21 h1 h2).2]; rfl
  have g : |F (t+2) (A+1,A+2)-F (t+2) (A+2,A+3)| ≤ 2 := by
    have a1 : |F (t+2) (A+2,A+3)| ≤ 1 := by
      unfold F; rw [l1,div_one]
      have := dd_seg ((it_le (t+2)).2 (Nat.le_succ (A+2)))
      have e := DZ.Ray.abs_dR (seg (P^[t+2] (A+2)) (P^[t+2] (A+2+1)))
      rw [← this,length_seg] at e
      unfold D; dsimp only
      refine e.trans ?_
      rw [← l1]; unfold L; dsimp only
      rw [Nat.cast_sub ((it_le (t+2)).2 (Nat.le_succ (A+2)))]
    have a2 := F_abs (v := (A+1,A+2)) (Or.inl ⟨rfl,h1⟩) (t+2)
    have := abs_sub (F (t+2) (A+1,A+2)) (F (t+2) (A+2,A+3))
    linarith
  have p := small_share (t+1) (P (A+1))
  rw [← l2] at p
  have lp := len_pos (show A+1 < A+3 by omega) (t+2)
  have : |F (t+2) (A+1,A+3)-F (t+2) (A+1,A+2)| ≤ 2/L (t+2) (A+1,A+3) := by
    rw [c,l1,div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right g lp.le
  rw [abs_sub_comm] at this
  have d := abs_sub_le (F (t+2) (A,A+1)) (F (t+2) (A+1,A+2)) (F (t+2) (A+1,A+3))
  linarith

/-! ### All splits of the tree, and (7.1) -/

/-- Every split of the tree is 2|2, a release or a shed. -/
theorem split_cases (hr : v ∈ Tr.row j) (s : Sp v) :
    (∃ A, k A = true ∧ k (A+1) = true ∧ lc v = (A,A+1) ∧ rc v = (A+1,A+2)) ∨ Rel v ∨
    (∃ A, k A = false ∧ k (A+1) = true ∧ k (A+2) = true ∧ lc v = (A,A+2) ∧ rc v = (A+2,A+3)) ∨
    (∃ A, k A = true ∧ k (A+1) = true ∧ k (A+2) = false ∧ lc v = (A,A+1) ∧ rc v = (A+1,A+3)) := by
  obtain ⟨p,q⟩ := v
  rcases row_pc hr with ⟨h,l⟩ | ⟨h,l⟩ <;> dsimp only at h l <;> subst h
  · left
    have e := Restart.P_two l
    have e2 := (second_eq l).trans (k_P p)
    cases b : p.bodd
    · exfalso
      unfold Sp mid at s; dsimp only at s
      rw [ite_eq_left ((k_P p).trans b),e] at s; omega
    · rw [b] at e2
      have m : mid (P p) (P (p+1)) = P p+1 := by
        unfold mid
        rw [ite_eq_right (by rw [k_P,b]; decide),ite_eq_right (by rw [e2]; simp)]
      refine ⟨P p,(k_P p).trans b,e2,?_,?_⟩
      · unfold lc; dsimp only; rw [m]
      · unfold rc; dsimp only; rw [m,e]
  · right
    cases e0 : k p <;> cases e1 : k (p+1)
    · exfalso
      have a := Restart.P_one e0
      have c : P (p+2) = P (p+1)+1 := Restart.P_one e1
      have d := k_P (p+1)
      rw [a,Nat.bodd_succ] at d
      unfold Sp mid at s; dsimp only at s
      rw [k_P,c,a] at s
      cases b : p.bodd
      · rw [b,ite_eq_left rfl] at s; omega
      · rw [b] at d s
        rw [ite_eq_right (by decide),ite_eq_left ⟨rfl,d⟩] at s; omega
    · cases b : p.bodd
      · right; left
        obtain ⟨-,y,z⟩ := sp12_even e0 e1 b
        obtain ⟨k0,k1,k2⟩ := kP1 e0 e1
        rw [b] at k0 k1 k2
        exact ⟨P p,k0,k1,k2,y,z⟩
      · exact Or.inl (rel12 e0 e1 b)
    · cases b : p.bodd
      · exact Or.inl (rel21 e0 e1 b)
      · right; right
        obtain ⟨-,y,z⟩ := sp21_odd e0 e1 b
        obtain ⟨k0,k1,k2⟩ := kP2 e0 e1
        rw [b] at k0 k1 k2
        exact ⟨P p,k0,k1,k2,y,z⟩
    · exact absurd ⟨e0,e1⟩ l

lemma wait_or (C t : ℕ) : (∃ n < t, Wt C n) ∨ ∀ i < t, Col C i = false := by
  by_cases h : ∃ n, n < t ∧ Col C n = true
  · left
    classical
    obtain ⟨a,b⟩ := Nat.find_spec h
    exact ⟨Nat.find h,a,fun i hi => by
      have := Nat.find_min h hi
      rw [← Bool.not_eq_true]; exact fun g => this ⟨by omega,g⟩,b⟩
  · right; intro i hi
    rw [← Bool.not_eq_true]; exact fun g => h ⟨i,hi,g⟩

/-- b_t, the b_{t-j} and one c* are at most the sum of the y_{t-j}, 0 ≤ j ≤ D. -/
lemma sum_yy {E0 : ℕ} (hn : n < E0) (t : ℕ) :
    bb t+(sb t n+cc (t-n-1)) ≤ ∑ i ∈ range (E0+1), yy (t-i) := by
  have a : ∑ i ∈ range (n+2), yy (t-i) ≤ ∑ i ∈ range (E0+1), yy (t-i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ => yy_nonneg _
  refine le_trans ?_ a
  rw [Finset.sum_range_succ,Finset.sum_range_succ',sb]
  have b : ∑ i ∈ range n, bb (t-1-i) ≤ ∑ i ∈ range n, yy (t-(i+1)) :=
    Finset.sum_le_sum fun i _ => by
      rw [show t-1-i = t-(i+1) by omega]; exact le_max_left _ _
  have c : bb t ≤ yy (t-0) := le_max_left _ _
  have d : cc (t-n-1) ≤ yy (t-(n+1)) := le_max_right _ _
  linarith

/-- One split. -/
lemma split_le {E0 : ℕ} (hE : ∀ C n, k C = false → Wt C n → n < E0) (hr : v ∈ Tr.row j) (s : Sp v)
    (ht : 2 ≤ t) {Y r : ℝ} (r0 : 0 ≤ r) (h1 : bb t ≤ Y) (h2 : cc t ≤ Y)
    (h3 : ∀ n < E0, bb t+(sb t n+cc (t-n-1)) ≤ Y)
    (h4 : 5*(3/4:ℝ)^t ≤ r) : gp v t ≤ Y+r := by
  have R1 := row_kid hr (lc_kid s)
  have R2 := row_kid hr (rc_kid s)
  rcases split_cases hr s with ⟨A,k0,k1,y,z⟩ | h | ⟨A,k0,k1,k2,y,z⟩ | ⟨A,k0,k1,k2,y,z⟩
  · rw [gp,ite_eq_left s,y,z]
    exact ((bb_ge k0 k1 t).trans h1).trans (le_add_of_nonneg_right r0)
  · exact ((cc_ge hr h t).trans h2).trans (le_add_of_nonneg_right r0)
  · rw [gp,ite_eq_left s,y,z]
    rw [y] at R1
    rcases wait_or A (t-1) with ⟨n,hn,w⟩ | w
    · exact ((twelve_a R1 k0 k1 k2 w (by omega)).trans (h3 n (hE A n k0 w))).trans
        (le_add_of_nonneg_right r0)
    · exact (twelve_b k0 k1 k2 ht w).trans (add_le_add h1 h4)
  · rw [gp,ite_eq_left s,y,z]
    rw [z] at R2
    rcases wait_or (A+2) (t-1) with ⟨n,hn,w⟩ | w
    · exact ((twelve_a' R2 k0 k1 k2 w (by omega)).trans (h3 n (hE _ n k2 w))).trans
        (le_add_of_nonneg_right r0)
    · exact (twelve_b' k0 k1 k2 ht w).trans (add_le_add h1 h4)

/-- **(7.1)**: if K misses a smooth word. -/
theorem seven_one (hD : ¬ Tgt.Dekking) : ∃ E0, ∀ t, 2 ≤ t →
    xs t ≤ ∑ i ∈ range (E0+1), yy (t-i)+5*(3/4)^t := by
  obtain ⟨E0,h0,hE⟩ := lemma_eleven hD
  refine ⟨E0,fun t ht => ?_⟩
  have r0 : (0:ℝ) ≤ 5*(3/4)^t := by positivity
  have s0 : yy t ≤ ∑ i ∈ range (E0+1), yy (t-i) := by
    rw [Finset.sum_range_succ',Nat.sub_zero]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => yy_nonneg _)
  have sn := (yy_nonneg t).trans s0
  refine Real.iSup_le (fun v => ?_) (add_nonneg sn r0)
  obtain ⟨j,hr⟩ := v.2
  by_cases s : Sp v.1
  · exact split_le hE hr s ht r0 ((le_max_left _ _).trans s0) ((le_max_right _ _).trans s0)
      (fun n hn => sum_yy hn t) le_rfl
  · rw [gp,ite_eq_right s]; exact add_nonneg sn r0

end Kol.Op
