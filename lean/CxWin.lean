import CxK
import KolakoskiCore.ReversalThm
import KolakoskiCore.Squares

/-! complexity-exponent, Section 4.6: a window of K, its derivatives, and Step 3 of Proposition 4.4
(the window determines the record). A block (s,e] of K is given by its two cuts. Its derivative is the
block (dn s, up e] of its inner runs. -/
namespace Kol.CX
open List Kol.ReturnGaps
variable {a b c d e g i j k' m n h s t s' g' l : ℕ} {p q u v w x y z z' : List Bool}

/-- The number of the run that contains the site after the cut j. -/
noncomputable def ru (j : ℕ) : ℕ := (exists_run j).choose
lemma ru_le (j : ℕ) : P (ru j) ≤ j := (exists_run j).choose_spec.1
lemma lt_ru (j : ℕ) : j < P (ru j+1) := (exists_run j).choose_spec.2
lemma le_ru : c ≤ ru j ↔ P c ≤ j := by
  constructor
  · intro h; exact (P_mono h).trans (ru_le j)
  · intro h
    by_contra! q
    have := P_mono (show ru j+1 ≤ c by omega)
    have := lt_ru j; omega
lemma ru_lt : ru j < c ↔ j < P c := by
  rw [← not_le,le_ru,not_le]
lemma ru_mono (h : i ≤ j) : ru i ≤ ru j := le_ru.2 ((ru_le i).trans h)
lemma k_ru (j : ℕ) : k j = (ru j).bodd := k_run (ru_le j) (lt_ru j)
lemma ru_succ_le (j : ℕ) : ru (j+1) ≤ ru j+1 := by
  have h : ru (j+1) < ru j+2 := ru_lt.2 (by
    have := lt_ru j; have := P_lt_succ (ru j+1)
    have e : ru j+1+1 = ru j+2 := rfl
    rw [e] at this; omega)
  omega
lemma ru_step (j : ℕ) : ru (j+1) = ru j+if k (j+1) = k j then 0 else 1 := by
  have h1 := ru_mono (show j ≤ j+1 by omega)
  have h2 := ru_succ_le j
  split_ifs with h
  · by_contra q
    have e : ru (j+1) = ru j+1 := by omega
    rw [k_ru,k_ru j,e,Nat.bodd_succ] at h
    cases (ru j).bodd <;> simp at h
  · by_contra q
    have e : ru (j+1) = ru j := by omega
    exact h (by rw [k_ru,k_ru j,e])

/-- The first cut and the last cut of the derivative. -/
noncomputable def dn (s : ℕ) : ℕ := ru s+1
noncomputable def up (e : ℕ) : ℕ := ru (e-1)

lemma dn_le : dn s ≤ c ↔ s < P c := by unfold dn; rw [Nat.succ_le_iff,ru_lt]
lemma lt_dn (s : ℕ) : s < P (dn s) := dn_le.1 le_rfl
lemma P_dn (s : ℕ) : P (dn s) ≤ s+2 := by
  have := ru_le s; have h := P_succ (ru s)
  unfold dn; rw [h]; cases k (ru s) <;> simp [val] <;> omega
lemma le_up (he : 1 ≤ e) : c ≤ up e ↔ P c < e := by unfold up; rw [le_ru]; omega
lemma up_ge (he : 1 ≤ e) : e ≤ P (up e)+2 := by
  have h1 := lt_ru (e-1); have h := P_succ (ru (e-1))
  unfold up; rw [h] at h1; revert h1; cases k (ru (e-1)) <;> simp only [val] <;> intro h1 <;> grind
lemma dn_up (h : s+3 ≤ e) : dn s ≤ up e := by
  rw [le_up (by omega)]; have := P_dn s; omega

/-- Two windows of length n with the same word. -/
def Sim (s s' n : ℕ) : Prop := ∀ i < n, k (s+i) = k (s'+i)

lemma Sim.ru (H : Sim s s' n) : ∀ i < n, ru (s+i)+Kol.CX.ru s' = Kol.CX.ru (s'+i)+Kol.CX.ru s
  | 0, _ => by rw [Nat.add_zero,Nat.add_zero,Nat.add_comm]
  | i+1, h => by
    have ih := Sim.ru H i (by omega)
    have e1 := ru_step (s+i)
    have e2 := ru_step (s'+i)
    have h1 := H i (by omega)
    have h2 := H (i+1) h
    rw [← Nat.add_assoc,← Nat.add_assoc] at h2
    rw [h1,h2] at e1
    rw [← Nat.add_assoc,← Nat.add_assoc,e1,e2]
    omega

/-- The ends of the inner runs lie at the same places. -/
lemma Sim.ends (H : Sim s s' n) (h : P (dn s+m) < s+n) : P (dn s+m)+s' = P (dn s'+m)+s := by
  have h0 := (lt_dn s).trans_le (P_mono (Nat.le_add_right (dn s) m))
  obtain ⟨t,ht⟩ : ∃ t, P (dn s+m) = s+(t+1) := ⟨P (dn s+m)-s-1,by omega⟩
  have r1 := H.ru (t+1) (by omega)
  have r2 := H.ru t (by omega)
  have a1 : dn s+m ≤ Kol.CX.ru (s+(t+1)) := le_ru.2 ht.le
  have a2 : Kol.CX.ru (s+t) < dn s+m := ru_lt.2 (by omega)
  have b1 : P (dn s'+m) ≤ s'+(t+1) := le_ru.1 (by unfold dn at a1 ⊢; omega)
  have b2 : s'+t < P (dn s'+m) := ru_lt.1 (by unfold dn at a2 ⊢; omega)
  omega

/-- The derivatives of two windows with the same word have the same word. -/
lemma Sim.next (H : Sim s s' n) (hn : 3 ≤ n) :
    up (s+n)+dn s' = up (s'+n)+dn s ∧ (dn s).bodd = (dn s').bodd ∧
      P (dn s)+s' = P (dn s')+s ∧ Sim (dn s) (dn s') (up (s+n)-dn s) := by
  have p0 := P_dn s
  have p1 := lt_dn s
  have e0 : P (dn s)+s' = P (dn s')+s := H.ends (m := 0) (by rw [Nat.add_zero]; omega)
  refine ⟨?_,?_,e0,fun i hi => ?_⟩
  · have := H.ru (n-1) (by omega)
    unfold up dn
    rw [show s+n-1 = s+(n-1) by omega,show s'+n-1 = s'+(n-1) by omega]; omega
  · have := H (P (dn s)-s) (by omega)
    rwa [show s+(P (dn s)-s) = P (dn s) by omega,show s'+(P (dn s)-s) = P (dn s') by omega,
      k_P,k_P] at this
  · have l1 : P (dn s+(i+1)) < s+n := (le_up (by omega)).1 (by omega)
    have l0 : P (dn s+i) < s+n := (P_mono (by omega)).trans_lt l1
    have h1 := H.ends l1
    have h0 := H.ends l0
    rw [← Nat.add_assoc,← Nat.add_assoc,P_succ,P_succ] at h1
    have : val (k (dn s+i)) = val (k (dn s'+i)) := by omega
    revert this; cases k (dn s+i) <;> cases k (dn s'+i) <;> simp [val]

/-- The length of the i-th derivative of the window (s,s+n]. -/
noncomputable def ln (n s i : ℕ) : ℕ := up^[i] (s+n)-dn^[i] s

lemma ln_succ (n s i : ℕ) : ln n s (i+1) = up (dn^[i] s+ln n s i)-dn (dn^[i] s) ∨
    up^[i] (s+n) < dn^[i] s := by
  by_cases h : dn^[i] s ≤ up^[i] (s+n)
  · left; unfold ln
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Nat.add_sub_cancel' h]
  · right; omega

/-- As long as the lengths are at least 3, the two cuts are in order. -/
lemma order (h : ∀ j < i, 3 ≤ ln n s j) : dn^[i] s ≤ up^[i] (s+n) := by
  cases i with
  | zero => exact Nat.le_add_right _ _
  | succ i =>
    have := h i (by omega)
    unfold ln at this
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact dn_up (by omega)

lemma Sim.iter (H : Sim s s' n) : ∀ i, (∀ j < i, 3 ≤ ln n s j) →
    ln n s i = ln n s' i ∧ dn^[i] s' ≤ up^[i] (s'+n) ∧ Sim (dn^[i] s) (dn^[i] s') (ln n s i)
  | 0, _ => by simp [ln,H]
  | i+1, h => by
    obtain ⟨h1,h2,h3⟩ := Sim.iter H i fun j hj => h j (by omega)
    have h0 := order (i := i) (n := n) (s := s) fun j hj => h j (by omega)
    have l := h i (by omega)
    obtain ⟨n1,-,-,n4⟩ := h3.next l
    have e : dn^[i] s+ln n s i = up^[i] (s+n) := by unfold ln; omega
    have e' : dn^[i] s'+ln n s i = up^[i] (s'+n) := by rw [h1]; unfold ln; omega
    rw [e,e'] at n1
    rw [e] at n4
    have o := order h
    have o' : dn (dn^[i] s') ≤ up (up^[i] (s'+n)) := dn_up (by omega)
    have a1 : dn^[i+1] s = dn (dn^[i] s) := Function.iterate_succ_apply' _ _ _
    have a2 : dn^[i+1] s' = dn (dn^[i] s') := Function.iterate_succ_apply' _ _ _
    have a3 : up^[i+1] (s+n) = up (up^[i] (s+n)) := Function.iterate_succ_apply' _ _ _
    have a4 : up^[i+1] (s'+n) = up (up^[i] (s'+n)) := Function.iterate_succ_apply' _ _ _
    rw [a1,a3] at o
    unfold ln
    rw [a1,a2,a3,a4]
    exact ⟨by omega,o',n4⟩

/-- The derivative is shorter by a factor 3/4. -/
lemma ln_short (h : ∀ j ≤ i, 3 ≤ ln n s j) : 4*ln n s (i+1) < 3*ln n s i := by
  have o := order (i := i) fun j hj => h j hj.le
  have o' := order (i := i+1) fun j hj => h j (by omega)
  have l := h i le_rfl
  unfold ln at *
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at *
  have h1 := lt_dn (dn^[i] s)
  have h2 := (le_up (show 1 ≤ up^[i] (s+n) by omega)).1 le_rfl
  have h3 := P_growth o'
  omega

/-- The number of derivatives until the length is at most 30. -/
lemma stop_window (n s : ℕ) : ∃ h, ln n s h ≤ 30 := by
  by_contra! q
  have : ∀ i, ln n s i+i ≤ n := fun i => by
    induction i with
    | zero => simp [ln]
    | succ i ih =>
      have := ln_short (i := i) (n := n) (s := s) fun j _ => by have := q j; omega
      omega
  have := this (n+1); omega

noncomputable def HH (n s : ℕ) : ℕ := by classical exact Nat.find (stop_window n s)
lemma HH_le (n s : ℕ) : ln n s (HH n s) ≤ 30 := by
  classical exact Nat.find_spec (stop_window n s)
lemma HH_lt (h : i < HH n s) : 31 ≤ ln n s i := by
  classical
  have := Nat.find_min (stop_window n s) h
  omega
lemma lt_HH (h : ∀ j ≤ i, 31 ≤ ln n s j) : i < HH n s := by
  by_contra! q
  have := h _ q; have := HH_le n s; omega
lemma HH_bound (n s : ℕ) : HH n s ≤ n := by
  have : ∀ i ≤ HH n s, ln n s i+i ≤ n := fun i => by
    induction i with
    | zero => intro _; simp [ln]
    | succ i ih =>
      intro hi
      have := ln_short (i := i) (n := n) (s := s) fun j hj => by have := HH_lt (show j < HH n s by omega); omega
      have := ih (by omega); omega
  have := this _ le_rfl; omega

lemma Sim.HH (H : Sim s s' n) : HH n s = Kol.CX.HH n s' := by
  have e : ∀ i ≤ Kol.CX.HH n s, ln n s i = ln n s' i := fun i hi =>
    (H.iter i fun j hj => by have := HH_lt (show j < Kol.CX.HH n s by omega); omega).1
  apply le_antisymm
  · by_contra! q
    have h1 := HH_lt q
    rw [e _ q.le] at h1
    have := HH_le n s'; omega
  · by_contra! q
    have h1 := HH_lt q
    rw [← e _ le_rfl] at h1
    have := HH_le n s; omega

/-- The record z at the gap g: M of its ancestors are the padded words at g. -/
structure Frame (z : List Bool) (g : ℕ) : Prop where
  pos : ∀ i < z.length, 1 ≤ left^[i] g
  word : seg (left^[z.length] g) (right^[z.length] g) = Mk z

lemma Frame.cons {e : Bool} (F : Frame (e :: w) g) :
    Frame w g ∧ 1 ≤ left^[w.length] g ∧ e = (right^[w.length] g).bodd := by
  have h0 := F.pos w.length (by simp)
  have q := F.word
  rw [length_cons,Function.iterate_succ_apply',Function.iterate_succ_apply',
    pad_seg h0 (iter_le g _),Mk] at q
  have := (Pd_inj q).1
  rw [k_P] at this
  exact ⟨⟨fun i hi => F.pos i (by simp; omega),(Pd_inj q).2⟩,h0,this.symm⟩

lemma Frame.drop (F : Frame z g) : ∀ h, Frame (z.drop h) g
  | 0 => F
  | h+1 => by
    have ih := Frame.drop F h
    rcases e : z.drop h with - | ⟨c,w⟩
    · have : z.drop (h+1) = [] := by rw [← tail_drop,e]; rfl
      rw [this,← e]; exact ih
    · have : z.drop (h+1) = w := by rw [← tail_drop,e]; rfl
      rw [this]; rw [e] at ih; exact ih.cons.1

/-- The two cuts of the ancestor h generations back. -/
def lo (z : List Bool) (g h : ℕ) : ℕ := left^[(z.drop h).length] g
def hi (z : List Bool) (g h : ℕ) : ℕ := right^[(z.drop h).length] g

lemma lo_le (z : List Bool) (g h : ℕ) : lo z g h ≤ hi z g h := iter_le g _
lemma Frame.length (F : Frame z g) (h : ℕ) : hi z g h = lo z g h+(Mk (z.drop h)).length := by
  have := congrArg List.length (F.drop h).word
  rw [length_seg] at this
  have := lo_le z g h
  unfold lo hi at *; omega

/-- One generation, as numbers. -/
lemma Frame.gen (F : Frame z g) (hh : h < z.length) :
    lo z g h = left (lo z g (h+1)) ∧ hi z g h = right (hi z g (h+1)) ∧ 1 ≤ lo z g (h+1) ∧
      z.drop h = (hi z g (h+1)).bodd :: z.drop (h+1) := by
  have e := drop_eq_getElem_cons hh
  have F' := F.drop h
  rw [e] at F'
  obtain ⟨-,c2,c3⟩ := F'.cons
  have l : (z.drop h).length = (z.drop (h+1)).length+1 := by rw [e,length_cons]
  refine ⟨?_,?_,c2,by rw [e]; exact congrArg (· :: _) c3⟩
  · unfold lo; rw [l,Function.iterate_succ_apply']
  · unfold hi; rw [l,Function.iterate_succ_apply']

/-- The derivatives of a block of M(z) are blocks of the words M of the ancestors. -/
lemma Frame.inside (F : Frame z g) (h0 : lo z g 0 ≤ s) (h1 : s+n ≤ hi z g 0) :
    ∀ i ≤ z.length, (∀ j < i, 3 ≤ ln n s j) → lo z g i ≤ dn^[i] s ∧ up^[i] (s+n) ≤ hi z g i
  | 0, _, _ => ⟨h0,h1⟩
  | i+1, hi', h => by
    obtain ⟨a1,a2⟩ := Frame.inside F h0 h1 i (by omega) fun j hj => h j (by omega)
    obtain ⟨g1,g2,g3,-⟩ := F.gen (show i < z.length by omega)
    have l := h i (by omega)
    unfold ln at l
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have b1 := lt_dn (dn^[i] s)
    have b2 := (le_up (show 1 ≤ up^[i] (s+n) by omega)).1 le_rfl
    unfold left at g1
    unfold right at g2
    exact ⟨RO.P_strictMono.le_iff_le.1 (by omega),RO.P_strictMono.le_iff_le.1 (by omega)⟩

/-- Step 3: the word of a window, the ancestor and the place of the last derivative in it determine
the record and the place of the window. -/
theorem decode_window (F : Frame z g) (F' : Frame z' g') (len : z.length = z'.length)
    (H : Sim s s' n) (h0 : lo z g 0 ≤ s) (h1 : s+n ≤ hi z g 0)
    (hh : ∀ j < h, 3 ≤ ln n s j) (hk : h ≤ z.length) (anc : z.drop h = z'.drop h)
    (place : dn^[h] s+lo z' g' h = dn^[h] s'+lo z g h) :
    z = z' ∧ s+lo z' g' 0 = s'+lo z g 0 := by
  have main : ∀ m ≤ h, z.drop (h-m) = z'.drop (h-m) ∧
      dn^[h-m] s+lo z' g' (h-m) = dn^[h-m] s'+lo z g (h-m) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨anc,place⟩
    | succ m ih =>
      intro hm
      obtain ⟨i1,i2⟩ := ih (by omega)
      obtain ⟨i,hi1,hi2⟩ : ∃ i, h-m = i+1 ∧ h-(m+1) = i := ⟨h-(m+1),by omega,rfl⟩
      rw [hi1] at i1 i2
      rw [hi2]
      obtain ⟨g1,g2,g3,g4⟩ := F.gen (show i < z.length by omega)
      obtain ⟨f1,f2,f3,f4⟩ := F'.gen (show i < z'.length by omega)
      obtain ⟨-,o',S⟩ := H.iter i fun j hj => hh j (by omega)
      obtain ⟨-,n2,n3,-⟩ := S.next (hh i (by omega))
      rw [← Function.iterate_succ_apply' dn i s,← Function.iterate_succ_apply' dn i s'] at n2 n3
      have l1 := F.length (i+1)
      have l2 := F'.length (i+1)
      rw [← i1] at l2
      obtain ⟨b1,b2⟩ := F.inside h0 h1 (i+1) (by omega) fun j hj => hh j (by omega)
      have o := order (i := i+1) fun j hj => hh j (show j < h by omega)
      have par : (hi z g (i+1)).bodd = (hi z' g' (i+1)).bodd := by
        have e : hi z g (i+1)+dn^[i+1] s' = hi z' g' (i+1)+dn^[i+1] s := by omega
        have := congrArg Nat.bodd e
        rw [Nat.bodd_add,Nat.bodd_add,n2] at this
        revert this
        cases (hi z g (i+1)).bodd <;> cases (hi z' g' (i+1)).bodd <;>
          cases (dn^[i+1] s').bodd <;> simp
      refine ⟨by rw [g4,f4,par,i1],?_⟩
      -- the sums of the letters before the place agree
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le b1
      have ht' : dn^[i+1] s' = lo z' g' (i+1)+t := by omega
      have w1 := (F.drop (i+1)).word
      have w2 := (F'.drop (i+1)).word
      have ww : seg (lo z g (i+1)) (hi z g (i+1)) = seg (lo z' g' (i+1)) (hi z' g' (i+1)) :=
        w1.trans ((congrArg Mk i1).trans w2.symm)
      have tk (a b : ℕ) (hab : a+t ≤ b) : (seg a b).take t = seg a (a+t) := by
        rw [← seg_append (show a ≤ a+t by omega) hab,take_left' (by rw [length_seg]; omega)]
      have v := congrArg (fun x => valsum (x.take t)) ww
      rw [tk _ _ (by omega),tk _ _ (by omega)] at v
      have p1 := P_eq_add (show lo z g (i+1) ≤ lo z g (i+1)+t by omega)
      have p2 := P_eq_add (show lo z' g' (i+1) ≤ lo z' g' (i+1)+t by omega)
      rw [ht,ht'] at n3
      have q1 := le_P (lo z g (i+1))
      have q2 := le_P (lo z' g' (i+1))
      unfold left at g1 f1
      omega
  have := main h le_rfl
  rwa [Nat.sub_self,drop_zero,drop_zero] at this

/-- Step 2, one end: the derivative loses at most four sites at each end. -/
lemma dn_loss (h : s ≤ P a+4) : dn s ≤ a+4 := by
  rw [dn_le]
  have h1 := SQ.P_add3 a; have h2 := P_lt_succ (a+3)
  have e : a+3+1 = a+4 := rfl
  rw [e] at h2; omega

lemma up_loss (he : 1 ≤ e) (h : P b ≤ e+4) : b ≤ up e+4 := by
  rcases lt_or_ge b 4 with q | q
  · omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' q
  have h1 := SQ.P_add3 a; have h2 := P_lt_succ (a+3)
  have e' : a+3+1 = a+4 := rfl
  rw [e'] at h2
  have := (le_up (c := a) he).2 (by omega)
  omega

lemma image_len (h : a ≤ b) : ∀ r, b-a ≤ P^[r] b-P^[r] a ∧ P^[r] a ≤ P^[r] b
  | 0 => ⟨le_rfl,h⟩
  | r+1 => by
    obtain ⟨h1,h2⟩ := image_len h r
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have := SQ.P_add_ge h2
    omega

/-- Step 2: a window that contains the m-fold image of 40 consecutive sites has more than m
derivatives, and the m-th one contains the middle of these sites. -/
theorem deep (h1 : s ≤ P^[m] a) (h2 : P^[m] (a+40) ≤ s+n) :
    m < HH n s ∧ dn^[m] s ≤ a+4 ∧ a+36 ≤ up^[m] (s+n) := by
  have main : ∀ i ≤ m, dn^[i] s ≤ P^[m-i] a+4 ∧ P^[m-i] (a+40) ≤ up^[i] (s+n)+4 := by
    intro i
    induction i with
    | zero => intro _; exact ⟨h1.trans (Nat.le_add_right _ _),h2.trans (Nat.le_add_right _ _)⟩
    | succ i ih =>
      intro hi
      obtain ⟨i1,i2⟩ := ih (by omega)
      have e : m-i = m-(i+1)+1 := by omega
      have l := (image_len (show a ≤ a+40 by omega) (m-i)).1
      rw [e,Function.iterate_succ_apply'] at i1 i2
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      refine ⟨dn_loss i1,up_loss ?_ i2⟩
      rw [e,Function.iterate_succ_apply',Function.iterate_succ_apply'] at l
      omega
  refine ⟨lt_HH fun j hj => ?_,?_,?_⟩
  · obtain ⟨m1,m2⟩ := main j hj
    have := (image_len (show a ≤ a+40 by omega) (m-j)).1
    unfold ln; omega
  · have := (main m le_rfl).1; rwa [Nat.sub_self] at this
  · have := (main m le_rfl).2; rw [Nat.sub_self] at this
    exact Nat.le_of_add_le_add_right (b := 4) this
end Kol.CX
#print axioms Kol.CX.decode_window
#print axioms Kol.CX.deep
