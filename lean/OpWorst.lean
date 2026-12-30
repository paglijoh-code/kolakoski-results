import OpShed
import LcCut
import TrHis
import DkCount

/-! structure/one-path, section 7: Lemma 13, the comparison with the worst columns e_m = η_{m+1}. -/
namespace Kol.Op
open List Function Filter Kol.Tr
open Kol.Hist (Col)
open Kol.Lc (Ray co)
open Kol.Lc.Cut (psi ex)
open Kol.Lc.Schr (Ag)
open Kol.FS (Ex)
variable {a b c : Bool} {m n p q s x t j : ℕ} {u v w : List Bool} {y : Ray}

/-! ### Biases of images as biases of 2-tiles -/

lemma F_ex (h : p ≤ q) (n : ℕ) : F n (p,q) =
    (d (Ex n (seg p q) (Col p)):ℝ)/(Ex n (seg p q) (Col p)).length := by
  have e : Ex n (seg p q) (Col p) = seg (P^[n] p) (P^[n] q) := FS.ex_seg n p q h
  have l := (it_le (x := p) (y := q) n).2 h
  rw [e,← dd_seg l,length_seg,Nat.cast_sub l]
  rfl

lemma F_2 (h : k p = true) (n : ℕ) : F n (p,p+1) = psi n (Col p) := by
  rw [F_ex (Nat.le_succ p),seg_single,h]; rfl

lemma seg_two (p : ℕ) : seg p (p+2) = [k p,k (p+1)] := by
  rw [seg_cons (by omega),seg_single]

lemma F_11 (h : k p = false) (h' : k (p+1) = false) (n : ℕ) :
    F n (p,p+2) = psi (n+1) (co false (Col p)) := by
  rw [F_ex (by omega),seg_two,h,h']; rfl
lemma F_12 (h : k p = false) (h' : k (p+1) = true) (n : ℕ) :
    F n (p,p+2) = psi (n+2) (co false (co false (Col p))) := by
  rw [F_ex (by omega),seg_two,h,h']; rfl
lemma F_21 (h : k p = true) (h' : k (p+1) = false) (n : ℕ) :
    F n (p,p+2) = psi (n+2) (co false (co true (Col p))) := by
  rw [F_ex (by omega),seg_two,h,h']; rfl

lemma eta0 (n : ℕ) : 0 ≤ Lc.Cut.eta n := Lc.Cut.eta_nonneg n

/-- The bias of any part is near that of the 2-tile with the same column. -/
lemma part_near {v : ℕ × ℕ} (h : Pc v) (n : ℕ) :
    |F n v-psi n (Col v.1)| ≤ Lc.Cut.eta (n+2)+3*Lc.Cut.eta (n+1)+2*Lc.Cut.eta n := by
  obtain ⟨p,q⟩ := v
  have z0 := eta0 n
  have z1 := eta0 (n+1)
  have z2 := eta0 (n+2)
  have two (i j : Bool) : |psi (n+2) (co i (co j (Col p)))-psi n (Col p)| ≤
      Lc.Cut.eta (n+2)+3*Lc.Cut.eta (n+1)+2*Lc.Cut.eta n := by
    have a := Lc.Cut.lemma_seven_a (n+1) i (co j (Col p))
    have b := Lc.Cut.lemma_seven_a n j (Col p)
    have c := abs_sub_le (psi (n+2) (co i (co j (Col p)))) (psi (n+1) (co j (Col p))) (psi n (Col p))
    change |psi (n+2) (co i (co j (Col p)))-psi (n+1) (co j (Col p))| ≤ Lc.Cut.eta (n+2)+2*Lc.Cut.eta (n+1) at a
    linarith
  rcases h with ⟨h,l⟩ | ⟨h,l⟩ <;> dsimp only at h l ⊢ <;> subst h
  · rw [F_2 l,sub_self,abs_zero]; linarith
  · cases e0 : k p <;> cases e1 : k (p+1)
    · rw [F_11 e0 e1]
      have := Lc.Cut.lemma_seven_a n false (Col p); linarith
    · rw [F_12 e0 e1]; exact two _ _
    · rw [F_21 e0 e1]; exact two _ _
    · exact absurd ⟨e0,e1⟩ l

lemma next (x n : ℕ) : |psi n (Col (x+1))-psi n (Col x)| ≤ Lc.Cut.AA n := by
  rw [col_next,gr_g]; exact Lc.Cut.lemma_seven_b n _ _

/-- Every split has a part that is one letter 2. -/
lemma one_two {v : ℕ × ℕ} (hr : v ∈ Tr.row j) (s : Sp v) :
    (F n (lc v) = psi n (Col (lc v).1) ∨ F n (rc v) = psi n (Col (rc v).1)) := by
  obtain ⟨l,r⟩ := sp_pc (row_pc hr) s
  have key {w : ℕ × ℕ} (h : Pc w) (e : w.2 = w.1+1) : F n w = psi n (Col w.1) := by
    obtain ⟨p,q⟩ := w
    dsimp only at e; subst e
    rcases h with ⟨-,h⟩ | ⟨h,-⟩
    · exact F_2 h n
    · dsimp only at h; omega
  rcases split_cases hr s with ⟨A,-,-,y,z⟩ | ⟨-,h | h⟩ | ⟨A,-,-,-,y,z⟩ | ⟨A,-,-,-,y,z⟩
  · exact Or.inl (key l (by rw [y]))
  · exact Or.inl (key l h.1)
  · exact Or.inr (key r h.2.2.2)
  · exact Or.inr (key r (by rw [z]))
  · exact Or.inl (key l (by rw [y]))

/-- **Lemma 13(a)**, first claim, in the sharper form of its proof. -/
theorem thirteen_a (n : ℕ) : xs n ≤ 12*Lc.Cut.eta n+13*Lc.Cut.eta (n+1)+5*Lc.Cut.eta (n+2) := by
  have z0 := eta0 n
  have z1 := eta0 (n+1)
  have z2 := eta0 (n+2)
  unfold xs
  refine Real.iSup_le (fun v => ?_) (by linarith)
  obtain ⟨j,hr⟩ := v.2
  by_cases s : Sp v.1
  · obtain ⟨l,r⟩ := sp_pc (row_pc hr) s
    have a := part_near l n
    have b := part_near r n
    have cr : |psi n (Col (lc v.1).1)-psi n (Col (rc v.1).1)| ≤ 2*Lc.Cut.AA n := by
      have e : (rc v.1).1 = (lc v.1).2 := rfl
      have g := l.le
      have g' := l.lt
      have aa := (Lc.Cut.eta_AA n).2
      rw [e]
      rcases (show (lc v.1).2 = (lc v.1).1+1 ∨ (lc v.1).2 = (lc v.1).1+1+1 by omega) with h | h
      · rw [h,abs_sub_comm]; linarith [next (lc v.1).1 n]
      · rw [h,abs_sub_comm]
        have := abs_sub_le (psi n (Col ((lc v.1).1+1+1))) (psi n (Col ((lc v.1).1+1)))
          (psi n (Col (lc v.1).1))
        linarith [next (lc v.1).1 n,next ((lc v.1).1+1) n]
    unfold Lc.Cut.AA at cr
    rw [gp,ite_eq_left s]
    rcases one_two (n := n) hr s with e | e <;> rw [e] at *
    · have := abs_sub_le (psi n (Col (lc v.1).1)) (psi n (Col (rc v.1).1)) (F n (rc v.1))
      rw [abs_sub_comm (psi n (Col (rc v.1).1))] at this
      linarith
    · have := abs_sub_le (F n (lc v.1)) (psi n (Col (lc v.1).1)) (psi n (Col (rc v.1).1))
      linarith
  · rw [gp,ite_eq_right s]; linarith

/-- The left letter of a word 22, read backwards. -/
lemma left_two (h : k p = true) (n : ℕ) : F n (p,p+1) = psi n (Lc.C (Col (p+1))) := by
  have l := (it_le (x := p) (y := p+1) n).2 (Nat.le_succ p)
  have e : Ex n (seg p (p+1)).reverse (Lc.C (Col (p+1))) = (seg (P^[n] p) (P^[n] (p+1))).reverse :=
    FS.ex_seg_rev n p (p+1) (Nat.le_succ p)
  rw [seg_single,h] at e
  change ex n (Lc.C (Col (p+1))) = _ at e
  have r : (d (seg (P^[n] p) (P^[n] (p+1))).reverse:ℝ) = d (seg (P^[n] p) (P^[n] (p+1))) := by
    simp [d]
  rw [psi,e,r,length_reverse,← dd_seg l,length_seg,Nat.cast_sub l]
  rfl

lemma gap_22 (h : k p = true) (h' : k (p+1) = true) (n : ℕ) :
    |F n (p,p+1)-F n (p+1,p+2)| = |psi n (Col (p+1))-psi n (Lc.C (Col (p+1)))| := by
  rw [left_two h,F_2 h',abs_sub_comm]

/-- **Lemma 13(a)**, second claim: b_n ≤ e_{n-1}. -/
theorem thirteen_b_le (n : ℕ) : bb n ≤ Lc.Cut.eta n :=
  Real.iSup_le (fun a => by
    rw [gap_22 a.2.1 a.2.2]; exact Lc.Cut.eta_le n _) (eta0 n)

/-! ### Lemma 13(b): if K contains every smooth word, every column stands inside a word 22 -/

lemma occ_split (h : seg s (s+(u++v).length) = u++v) :
    seg s (s+u.length) = u ∧ seg (s+u.length) (s+u.length+v.length) = v := by
  rw [length_append,← Nat.add_assoc,← seg_append (Nat.le_add_right s u.length)
    (Nat.le_add_right (s+u.length) v.length)] at h
  exact append_inj h (by rw [length_seg]; omega)

lemma smooth_E (h : DB.Smooth w) (b : Bool) : DB.Smooth (E b w) :=
  (CX.smooth_E_iff b w).2 (DB.smooth_infix (DB.Dw_E_infix b w) h)

/-- Reading the parents of complete runs. -/
lemma parents_of (c : Bool) : ∀ w s, seg (P s) (P s+(E s.bodd (w++[c])).length) = E s.bodd (w++[c]) →
    seg s (s+w.length) = w := by
  intro w
  induction w with
  | nil => intro s _; exact seg_self s
  | cons a w ih =>
    intro s h
    have hd : ∀ (b : Bool), ∃ r, E b (w++[c]) = b :: r := by
      intro b
      cases w with
      | nil => cases c <;> exact ⟨_,rfl⟩
      | cons x w => cases x <;> exact ⟨_,rfl⟩
    have e : E s.bodd (a::w++[c]) = replicate (val a) s.bodd ++ E (!s.bodd) (w++[c]) := by
      cases a <;> rfl
    rw [e] at h
    obtain ⟨h1,h2⟩ := occ_split h
    rw [length_replicate] at h1 h2
    obtain ⟨r,hr⟩ := hd (!s.bodd)
    have hk : k (P s+val a) = !s.bodd := by
      rw [hr,length_cons,seg_cons (by omega)] at h2
      exact (cons.inj h2).1
    have ka : k s = a := by
      cases a
      · cases g : k s
        · rfl
        · exfalso
          have := (second_eq g).trans (k_P s)
          change k (P s+1) = _ at hk
          rw [this] at hk; cases s.bodd <;> simp at hk
      · cases g : k s
        · exfalso
          have q := k_P (s+1)
          rw [Restart.P_one g,Nat.bodd_succ] at q
          change seg (P s) (P s+2) = [s.bodd,s.bodd] at h1
          rw [seg_two,q] at h1
          have := (cons.inj (cons.inj h1).2).1
          cases s.bodd <;> simp at this
        · rfl
    have pn : P s+val a = P (s+1) := by rw [P_succ,ka]
    rw [pn,← Nat.bodd_succ] at h2
    have := ih (s+1) h2
    rw [length_cons,seg_cons (by omega),ka,show s+(w.length+1) = s+1+w.length by omega,this]

/-- A complete expansion with one more letter at each end. -/
lemma parents_in {c c' : Bool} (hw : w ≠ []) (h : seg s (s+(E b (c::w++[c'])).length) = E b (c::w++[c'])) :
    ∃ r, P r = s+val c ∧ r.bodd = !b ∧ seg r (r+w.length) = w := by
  have e : E b (c::w++[c']) = replicate (val c) b ++ E (!b) (w++[c']) := by cases c <;> rfl
  rw [e] at h
  obtain ⟨h1,h2⟩ := occ_split h
  rw [length_replicate] at h1 h2
  obtain ⟨r,hr⟩ : ∃ r, E (!b) (w++[c']) = (!b) :: r := by
    cases w with
    | nil => exact absurd rfl hw
    | cons x w => cases x <;> exact ⟨_,rfl⟩
  have k1 : k (s+val c) = !b := by
    rw [hr,length_cons,seg_cons (by omega)] at h2
    exact (cons.inj h2).1
  have k0 : k (s+val c-1) = b := by
    cases c
    · change seg s (s+1) = [b] at h1
      rw [seg_single] at h1
      exact (cons.inj h1).1
    · change seg s (s+2) = [b,b] at h1
      rw [seg_two] at h1
      exact (cons.inj (cons.inj h1).2).1
  obtain ⟨r,hr⟩ := Restart.start (x := s+val c) (by have := val_pos c; omega)
    (by rw [k0,k1]; cases b <;> decide)
  have rb : r.bodd = !b := by rw [← k_P r,hr,k1]
  refine ⟨r,hr,rb,parents_of c' w r ?_⟩
  rw [hr,rb]; exact h2

/-- For every column y and every n there is a smooth word with a marked cut, such that the marked cut in each
occurrence of this word in K is the n-th image of the middle cut of a 22 whose column begins with y. -/
theorem marked (y : Ray) : ∀ n, ∃ u v, u ≠ [] ∧ DB.Smooth (u++v) ∧ ∀ s, seg s (s+(u++v).length) = u++v →
    ∃ z, k z = true ∧ k (z+1) = true ∧ P^[n] (z+1) = s+u.length ∧ ∀ i < n, Col (z+1) i = y i := by
  intro n
  induction n with
  | zero =>
    refine ⟨[true],[true],by simp,?_,fun s h => ?_⟩
    · have := DB.smooth_seg 1 3
      rwa [show seg 1 3 = [true]++[true] by decide] at this
    · change seg s (s+2) = [true,true] at h
      rw [seg_two] at h
      exact ⟨s,(cons.inj h).1,(cons.inj (cons.inj h).2).1,rfl,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨u,v,hu,sm,H⟩ := ih
    obtain ⟨c',s1⟩ := CX.smooth_ext sm
    obtain ⟨c,s2⟩ := Dk.smooth_extl s1
    obtain ⟨b,hb⟩ : ∃ b : Bool, (!b ^^ u.length.bodd) = y n := by
      refine ⟨!(y n ^^ u.length.bodd),?_⟩
      cases y n <;> cases u.length.bodd <;> rfl
    have e : E b (c::(u++v)++[c']) = E b (c::u)++E (b ^^ (c::u).length.bodd) (v++[c']) := by
      rw [← E_append]; simp
    have s3 := smooth_E s2 b
    change DB.Smooth (E b (c::(u++v)++[c'])) at s3
    refine ⟨E b (c::u),_,?_,e ▸ s3,fun s h => ?_⟩
    · cases c <;> simp [E]
    · rw [← e] at h
      obtain ⟨r,r1,r2,r3⟩ := parents_in (by simp [hu]) h
      obtain ⟨z,z1,z2,z3,z4⟩ := H r r3
      have hh := (occ_split r3).1
      refine ⟨z,z1,z2,?_,fun i hi => ?_⟩
      · rw [iterate_succ_apply',z3,P_eq_add (Nat.le_add_right r u.length),hh,r1,length_E]
        cases c <;> simp [valsum,val] <;> omega
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with l | rfl
        · exact z4 i l
        · unfold Col; rw [z3,Nat.bodd_add,r2]; exact hb

/-- **Lemma 13(b).** -/
theorem thirteen_b (hD : Tgt.Dekking) (n : ℕ) : bb n = Lc.Cut.eta n := by
  refine le_antisymm (thirteen_b_le n) (ciSup_le fun y => ?_)
  obtain ⟨u,v,-,sm,H⟩ := marked y n
  obtain ⟨s,hs⟩ := hD _ sm
  obtain ⟨z,z1,z2,-,z4⟩ := H s hs
  have a : Ag n (Col (z+1)) y := z4
  have b : Ag n (Lc.C (Col (z+1))) (Lc.C y) := fun i hi => by
    change (!Col (z+1) i) = !y i; rw [z4 i hi]
  have := bb_ge z1 z2 n
  rwa [gap_22 z1 z2,Lc.Cut.psi_congr a,Lc.Cut.psi_congr b] at this

/-- **(7.2)**, with e_{t-1} = b_t. -/
theorem seven_two (hD : Tgt.Dekking) (t : ℕ) : xs t ≤ 13*(bb t+bb (t+1)+bb (t+2)) := by
  have := thirteen_a t
  rw [thirteen_b hD,thirteen_b hD,thirteen_b hD]
  linarith [eta0 t,eta0 (t+1),eta0 (t+2)]

end Kol.Op
