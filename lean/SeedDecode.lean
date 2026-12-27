import SeedGeneration

/-! The standalone decoding converse, including an empty interior. -/
namespace Kol.Seeds
open Kol.ReturnPads Kol.ReturnGaps Kol.RO Kol.FC Kol.MR Kol.Dek

variable {a b u v n m : ℕ} {s : Bool}

lemma boundary_pair (h : seg u v = orient s (seg a b)) (wide : a+2 ≤ b)
    (uv : u ≤ v) (l : bd (a+1)) (r : bd (b-1)) : bd (u+1) ∧ bd (v-1) := by
  let d := b-a
  have len : v-u = d := by
    have q := congrArg List.length h
    cases s <;> simpa [orient,length_seg,d] using q
  have ab : b = a+d := by omega
  have endv : v = u+d := by omega
  have x : a+(d-1) = b-1 := by omega
  rw [ab,endv] at h
  rw [← x] at r
  cases s
  · have sp : SP false a u d := by
      intro i hi
      change seg u (u+d) = seg a (a+d) at h
      have e := congrArg (·[i]?) h
      rw [seg_get _ _ _ hi,seg_get _ _ _ hi] at e
      simpa using e
    have q := (bd_match sp (j := d-1) (by omega) (by omega)).mp r
    rw [show u+(d-1) = v-1 by omega] at q
    exact ⟨(bd_match sp (j := 1) (by omega) (by omega)).mp l,q⟩
  · have rp : RP false a u d := by
      intro i hi
      change seg u (u+d) = (seg a (a+d)).reverse at h
      have e := congrArg (·[i]?) h
      rw [seg_get _ _ _ hi,List.getElem?_reverse (by rw [length_seg]; omega),
        length_seg,seg_get _ _ _ (by omega)] at e
      rw [show a+(a+d-a-1-i) = a+d-1-i by omega] at e
      simpa using e
    have q := (bd_mirror rp (j := d-1) (by omega) (by omega)).mp r
    rw [show u+d-(d-1) = u+1 by omega] at q
    rw [endv]
    exact ⟨q,(bd_mirror rp (j := 1) (by omega) (by omega)).mp l⟩

lemma cancel {x y z t : Bool} {p q : Word}
    (h : [x] ++ p ++ [y] = [z] ++ q ++ [t]) : x = z ∧ p = q ∧ y = t := by
  have e := List.append_inj_right' h (by simp)
  have f := List.append_inj_left' h (by simp)
  exact ⟨(List.cons.inj f).1,(List.cons.inj f).2,(List.cons.inj e).1⟩

lemma recover (h : Match s n (left a) (right b) (left u) (right v))
    (ha : 1 ≤ a) (ab : a ≤ b) (hu : 1 ≤ u) (uv : u ≤ v) : Match s (n+1) a b u v := by
  obtain ⟨w,e⟩ := h
  rw [padded_word hu uv,padded_word ha ab] at w
  cases s
  · change _ = [!a.bodd] ++ E a.bodd (seg a b) ++ [b.bodd] at w
    obtain ⟨eq,mid,_⟩ := cancel w
    have bit : u.bodd = a.bodd := by simpa using congrArg Bool.not eq
    rw [bit] at mid
    refine ⟨E_inj _ _ _ mid,?_⟩
    change phs n (P u-1) = phs n (P a-1) at e
    have q := (phs_step_iff (show k (P u-1) = k (P a-1) by
      rw [SQ.k_pred_P hu,SQ.k_pred_P ha,bit])).mpr e
    rw [Nat.sub_add_cancel (hu.trans (le_P u)),Nat.sub_add_cancel (ha.trans (le_P a))] at q
    change phs (n+1) u = phs (n+1) a
    rw [phs_succ,phs_succ,bit,q]
  · simp only [orient,ite_true,List.reverse_append,List.reverse_singleton,← List.append_assoc,
      E_reverse] at w
    obtain ⟨eq,mid,bit⟩ := cancel w
    have col : u.bodd = (a.bodd ^^ !(seg a b).length.bodd) := by
      rw [length_seg]
      have hb : b.bodd = (a.bodd ^^ (b-a).bodd) := by
        rw [← Nat.bodd_add,Nat.add_sub_of_le ab]
      rw [hb] at eq
      revert eq
      cases u.bodd <;> cases a.bodd <;> cases (b-a).bodd <;> decide
    rw [col] at mid
    refine ⟨E_inj _ _ _ mid,?_⟩
    change phs n (P v+1) = flip (phs n (P a-1)) at e
    have q := (reflect_step (show k (P a-1) = k (P v) by rw [SQ.k_pred_P ha,k_P,bit])).mp e
    rw [Nat.sub_add_cancel (ha.trans (le_P a))] at q
    change phs (n+1) v = flip (phs (n+1) a)
    rw [phs_succ,phs_succ,bit,q]; rfl

lemma descend_one (h : Match s n (left a) (right b) u v)
    (ha : 1 ≤ a) (ab : a ≤ b) (uv : u ≤ v) :
    ∃ x y, 1 ≤ x ∧ x ≤ y ∧ left x = u ∧ right y = v ∧ Match s (n+1) a b x y := by
  have pa := ha.trans (le_P a)
  have pm := P_mono ab
  have e : left a + 1 = P a := Nat.sub_add_cancel pa
  have f : right b - 1 = P b := Nat.add_sub_cancel _ _
  have wide : left a + 2 ≤ right b := by unfold right; omega
  have len := congrArg List.length h.word
  have big : u+2 ≤ v := by
    cases s <;> simp only [orient,ite_true,Bool.false_eq_true,ite_false,List.length_reverse,
      length_seg] at len <;> omega
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := boundary_pair h.word wide uv ⟨a,e.symm⟩ ⟨b,f.symm⟩
  have pos : 1 ≤ x := by
    by_contra! lt
    rw [show x = 0 by omega,P_zero] at hx
    omega
  have xy : x ≤ y := P_le_iff.mp (by omega)
  have l : left x = u := by unfold left; omega
  have r : right y = v := by unfold right; omega
  exact ⟨x,y,pos,xy,l,r,recover (by rwa [l,r]) ha ab pos xy⟩

theorem decode_many (h : Match s n (left^[m] a) (right^[m] b) u v)
    (ha : 3 ≤ a) (ab : a ≤ b) (hu : 1 ≤ u) (uv : u ≤ v) :
    ∃ x, 1 ≤ x ∧ left^[m] x = u ∧ right^[m] (x+(b-a)) = v ∧
      Match s (n+m) a b x (x+(b-a)) := by
  induction m generalizing n u v with
  | zero =>
    have len := congrArg List.length h.word
    have eq : u+(b-a) = v := by
      cases s <;> simp [orient,length_seg] at len <;> omega
    refine ⟨u,hu,rfl,eq,by rw [eq]; exact h⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at h
    have := FirstStart.grows ha m
    obtain ⟨x,y,hx,xy,l,r,q⟩ := descend_one h (by omega) (iter_order ab m) uv
    obtain ⟨z,hz,ex,ey,p⟩ := ih q hx xy
    refine ⟨z,hz,?_,?_,?_⟩
    · rw [Function.iterate_succ_apply',ex,l]
    · rw [Function.iterate_succ_apply',ey,r]
    · rw [show n+m.succ = n+1+m by omega]; exact p

theorem word_converse (h : seg u v = orient s (padWord a b (m+1)))
    (ha : 3 ≤ a) (ab : a ≤ b) (uv : u ≤ v) :
    ∃ x, 1 ≤ x ∧ left^[m+1] x = u ∧ right^[m+1] (x+(b-a)) = v ∧
      Match s (m+1) a b x (x+(b-a)) := by
  have q : Match s 0 (left^[m+1] a) (right^[m+1] b) u v :=
    ⟨h, by simp [phs,flip]⟩
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at q
  have := FirstStart.grows ha m
  obtain ⟨i,k,hi,ik,l,r,e⟩ := descend_one q (by omega) (iter_order ab m) uv
  obtain ⟨x,hx,ex,ey,p⟩ := decode_many e ha ab hi ik
  refine ⟨x,hx,?_,?_,?_⟩
  · rw [Function.iterate_succ_apply',ex,l]
  · rw [Function.iterate_succ_apply',ey,r]
  · rw [show m+1 = 0+1+m by omega]; exact p

#print axioms word_converse
end Kol.Seeds
