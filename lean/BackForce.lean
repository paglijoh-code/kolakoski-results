import PairBase
import SeedDetails

/-! The letters after a site from 3 onwards determine it at every other occurrence. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c x y z r q n m N t e l u : ℕ}

lemma triple_start (h : k x = k (x+1)) (hx : 1 ≤ x) : k (x-1) = !k x := by
  have u := no_111 (x-1)
  have v := no_222 (x-1)
  rw [show x-1+1 = x by omega,show x-1+2 = x+1 by omega,← h] at u v
  revert u v
  cases k x <;> cases k (x-1) <;> simp

/-- Decoding of a copy on either side. -/
theorem At.decode (h : At q l u y) (ab : a ≤ b) (lo : l < P a) (hi : P b < u) :
    ∃ c, At (q+1) a b c ∧ P c = y+(P a-l) ∧ P (c+(b-a)) = y+(P b-l) := by
  have mono := P_mono ab
  have change {v : ℕ} (hv : bd v) (l' : l < v) (h' : v < u) : bd (y+(v-l)) := by
    apply (bd_iff (by omega)).mpr
    have g := (bd_iff (by omega : 1 ≤ v)).mp hv
    rw [h.letter l'.le h',show y+(v-l)-1 = y+(v-1-l) by omega,h.letter (by omega) (by omega)]
    exact g
  obtain ⟨c,hc⟩ := change ⟨a,rfl⟩ lo (by omega)
  obtain ⟨f,hf⟩ := change ⟨b,rfl⟩ (by omega) hi
  have cf : c ≤ f := P_le_iff.mp (by omega)
  have bit : c.bodd = a.bodd := by
    rw [← k_P,← k_P,hc]
    exact h.letter lo.le (by omega)
  have inner := h.sub lo.le mono hi.le
  have eq : seg c f = seg a b := by
    apply E_inj a.bodd
    rw [E_seg ab,← bit,E_seg cf,hc,hf,← inner.word]
    congr 1; omega
  have len := congrArg List.length eq
  rw [length_seg,length_seg] at len
  have ef : c+(b-a) = f := by omega
  exact ⟨c,⟨by rw [ef,eq],by rw [phs_succ,phs_succ,bit,hc,inner.bits]⟩,hc,by rw [ef,hf]⟩

/-- No other left letter at t is compatible with an agreement passing site e. -/
def Bound (t e : ℕ) := ∀ y ≥ 1, ∀ m, k (y-1) ≠ k (t-1) →
  seg y (y+m) = seg t (t+m) → t+m ≤ e

lemma word_at (h : seg y (y+m) = seg t (t+m)) : At 0 t (t+m) y :=
  ⟨by rwa [Nat.add_sub_cancel_left],rfl⟩

lemma root (ht : 1 ≤ t) (h : k t = k (t+1)) : Bound t (t+1) := by
  intro y hy m ne same
  by_contra! l
  have w := word_at same
  have p := w.letter (x := t) le_rfl (by omega)
  have q := w.letter (x := t+1) (by omega) (by omega)
  rw [Nat.sub_self,Nat.add_zero] at p
  rw [Nat.add_sub_cancel_left] at q
  exact ne (by rw [triple_start (p.trans (h.trans q.symm)) hy,triple_start h ht,p])

lemma step (hr : 3 ≤ r) (re : r ≤ e) (h : Bound r e) : Bound (left r) (right e) := by
  intro y hy m ne same
  by_contra! l
  have pr := le_P r
  have pe := P_mono re
  unfold left right at *
  have w := word_at same
  obtain ⟨c,p,hc,hf⟩ := w.decode re (by omega) (by omega)
  have c2 : 2 ≤ c := by
    by_contra! g
    have := P_mono (show c ≤ 1 by omega)
    rw [show P 1 = 1 by decide] at this
    omega
  have right : k (c+(e-r)) = k e := by
    apply Bool.eq_iff_iff.mpr
    rw [SQ.run_len,SQ.run_len,hf]
    have i := w.letter (x := P e) (by omega) (by omega)
    have j := w.letter (x := P e+1) (by omega) (by omega)
    rw [show y+(P e+1-(P r-1)) = y+(P e-(P r-1))+1 by omega] at j
    rw [i,j]
  have g := p.right re right
  have v := h c (by omega) (e+1-r) ?_ (by rw [Nat.add_sub_of_le (by omega)]; exact g.word)
  · omega
  intro s
  apply ne
  have i := prev_double r (by omega)
  have j := prev_double c c2
  have f := w.letter (x := P r-1) le_rfl (by omega)
  rw [Nat.sub_self,Nat.add_zero] at f
  rw [hc,show y+(P r-(P r-1))-2 = y-1 by omega,show y+(P r-(P r-1))-1 = y by omega,s,i,f] at j
  rw [show P r-1-1 = P r-2 by omega]
  revert j
  cases k (y-1) <;> cases k (P r-2) <;> cases k (P r-1) <;> simp

lemma lam_add (ha : 3 ≤ a) (ab : a ≤ b) (j : ℕ) : left^[j] a+(b-a) ≤ left^[j] b := by
  induction j with
  | zero => simp only [Function.iterate_zero_apply]; omega
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have p := SQ.P_add_ge (show left^[j] a ≤ left^[j] b by omega)
    have := le_P (left^[j] a)
    have := grows ha j
    have e : left (left^[j] a) = P (left^[j] a)-1 := rfl
    have f : left (left^[j] b) = P (left^[j] b)-1 := rfl
    omega

def Small (t : ℕ) := t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 8 ∨ t = 11

lemma chain : Bound 3 4 ∧ Bound 4 7 ∧ Bound 5 11 ∧ Bound 6 18 ∧ Bound 8 28 ∧ Bound 11 43 ∧
    Bound 16 65 := by
  have a := root (t := 3) (by decide) (by decide)
  have b := step (by decide) (by decide) a
  rw [show left 3 = 4 by decide,show right (3+1) = 7 by decide] at b
  have c := step (by decide) (by decide) b
  rw [show left 4 = 5 by decide,show right 7 = 11 by decide] at c
  have d := step (by decide) (by decide) c
  rw [show left 5 = 6 by decide,show right 11 = 18 by decide] at d
  have e := step (by decide) (by decide) d
  rw [show left 6 = 8 by decide,show right 18 = 28 by decide] at e
  have f := step (by decide) (by decide) e
  rw [show left 8 = 11 by decide,show right 28 = 43 by decide] at f
  have g := step (by decide) (by decide) f
  rw [show left 11 = 16 by decide,show right 43 = 65 by decide] at g
  exact ⟨a,b,c,d,e,f,g⟩

theorem fourth (ht : 3 ≤ t) (no : ¬ Small t) :
    ∃ e ≥ t, Bound t e ∧ e+6 ≤ left^[4] t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have t4 : 4 ≤ t := by unfold Small at no; omega
    by_cases h : k t = k (t+1)
    · refine ⟨t+1,by omega,root (by omega) h,?_⟩
      have := lam_add (by decide : 3 ≤ 4) t4 4
      rw [show left^[4] 4 = 11 by decide] at this
      omega
    obtain ⟨r,hr⟩ := (bd_iff (show 1 ≤ t+1 by omega)).mpr h
    have r3 : 3 ≤ r := by
      by_contra! g
      have := P_mono (show r ≤ 2 by omega)
      rw [show P 2 = 3 by decide] at this
      omega
    have er : left r = t := by unfold left; omega
    have lt := left_grows r3
    by_cases s : Small r
    · have big : t = 16 := by
        unfold Small at s no
        rcases s with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [show left 3 = 4 by decide] at er; omega
        · rw [show left 4 = 5 by decide] at er; omega
        · rw [show left 5 = 6 by decide] at er; omega
        · rw [show left 6 = 8 by decide] at er; omega
        · rw [show left 8 = 11 by decide] at er; omega
        · rw [show left 11 = 16 by decide] at er; omega
      subst big
      exact ⟨65,by decide,chain.2.2.2.2.2.2,by decide⟩
    obtain ⟨e,re,g,hi⟩ := ih r (by omega) r3 s
    have u := SQ.P_add3 e
    have v := SQ.P_add3 (e+3)
    have w := P_mono hi
    have pe := le_P e
    have ge := P_mono re
    refine ⟨right e,by unfold right; omega,er ▸ step r3 re g,?_⟩
    rw [← er,← Function.iterate_succ_apply,Function.iterate_succ_apply']
    have : left (left^[4] r) = P (left^[4] r)-1 := rfl
    unfold right
    rw [show e+3+3 = e+6 by omega] at v
    omega

lemma P_third (x : ℕ) : 3*P x ≤ 5*x+2 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h : x < 3
    · interval_cases x <;> decide
    have p := ih (x-3) (by omega)
    have s : P (x-3+3) ≤ P (x-3)+5 := by
      have q := no_222 (x-3)
      rw [show x-3+3 = x-3+2+1 by omega,P_succ,show x-3+2 = x-3+1+1 by omega,P_succ,P_succ]
      revert q
      cases k (x-3) <;> cases k (x-3+1) <;> cases k (x-3+1+1) <;> simp [val]
    rw [show x-3+3 = x by omega] at s
    omega

/-- Theorem A(a), restricted to occurrences in K. -/
theorem forced (ht : 3 ≤ t) : ∃ e < 8*t, Bound t e := by
  by_cases s : Small t
  · obtain ⟨a,b,c,d,e,f,_⟩ := chain
    unfold Small at s
    rcases s with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_,by decide,a⟩
    · exact ⟨_,by decide,b⟩
    · exact ⟨_,by decide,c⟩
    · exact ⟨_,by decide,d⟩
    · exact ⟨_,by decide,e⟩
    · exact ⟨_,by decide,f⟩
  obtain ⟨e,_,b,h⟩ := fourth ht s
  refine ⟨e,?_,b⟩
  have p := P_third t
  have q := P_third (left t)
  have r := P_third (left^[2] t)
  have s := P_third (left^[3] t)
  have f (i : ℕ) : left^[i+1] t = P (left^[i] t)-1 := Function.iterate_succ_apply' _ _ _
  have a := f 0
  have b := f 1
  have c := f 2
  have d := f 3
  simp only [Function.iterate_zero_apply,Nat.zero_add,Function.iterate_one,Nat.reduceAdd] at a b c d
  omega

/-- Corollary A1(a) in K. Site s starts a block of length d. -/
theorem past {s d : ℕ} (hs : 3 ≤ s) (hy : d ≤ y)
    (h : seg y (y+7*(s+d)) = seg (s+d-1) (s+d-1+7*(s+d))) :
    seg (y-d) (y+7*(s+d)) = seg (s-1) (s+d-1+7*(s+d)) := by
  have go : ∀ i ≤ d, seg (y-i) (y+7*(s+d)) = seg (s+d-1-i) (s+d-1+7*(s+d)) := by
    intro i
    induction i with
    | zero => intro _; exact h
    | succ i ih =>
      intro hi
      have w := ih (by omega)
      let t := s+d-1-i
      obtain ⟨e,lt,b⟩ := forced (show 3 ≤ t by unfold t; omega)
      have same : k (y-i-1) = k (t-1) := by
        by_contra ne
        have := b (y-i) (by omega) (i+7*(s+d)) ne (by
          rw [show y-i+(i+7*(s+d)) = y+7*(s+d) by omega,
            show t+(i+7*(s+d)) = s+d-1+7*(s+d) by unfold t; omega]
          exact w)
        unfold t at *
        omega
      rw [seg_cons (show y-(i+1) < y+7*(s+d) by omega),
        seg_cons (show s+d-1-(i+1) < s+d-1+7*(s+d) by omega),
        show y-(i+1) = y-i-1 by omega,show s+d-1-(i+1) = t-1 by unfold t; omega,same,
        show y-i-1+1 = y-i by omega,show t-1+1 = s+d-1-i by unfold t; omega,w]
  have g := go d le_rfl
  rwa [show s+d-1-d = s-1 by omega] at g

/-- Corollary A1(b), with t and u as cuts immediately after the two sites. -/
theorem prefix_bound (ht : 3 ≤ t) (tu : t < u) (ne : k (t-1) ≠ k (u-1))
    (h : seg u (u+m) = seg t (t+m)) : m < 7*t := by
  obtain ⟨e,l,b⟩ := forced ht
  have := b u (by omega) m ne.symm h
  omega

/-- Recurrence of all prefixes of the suffix starting after cut N. -/
def Suffix (N : ℕ) := ∀ b ≥ N, ∀ M, ∃ u ≥ M, seg u (u+(b-N)) = seg N b

lemma tail_iff : Suffix 2 ↔ TailRec := by
  constructor
  · intro h a b ha ab M
    obtain ⟨u,hu,e⟩ := h b (by omega) M
    have w : At 0 2 b u := ⟨e,rfl⟩
    exact ⟨u+(a-2),u+(a-2)+(b-a),by omega,by omega,(w.sub ha ab le_rfl).word⟩
  · intro h b hb M
    obtain ⟨u,v,hu,uv,e⟩ := h 2 b le_rfl hb M
    have len := congrArg List.length e
    rw [length_seg,length_seg] at len
    exact ⟨u,hu,by rwa [show u+(b-2) = v by omega]⟩

/-- Corollary C1. -/
theorem suffix_tail (h : Suffix N) : TailRec := by
  apply tail_iff.mp
  intro b hb M
  by_cases s : N ≤ 2
  · obtain ⟨u,hu,e⟩ := h b (by omega) M
    have w : At 0 N b u := ⟨e,rfl⟩
    exact ⟨u+(2-N),by omega,(w.sub s hb le_rfl).word⟩
  let L := 7*(3+(N-2))
  obtain ⟨u,hu,e⟩ := h (N+L+b) (by omega) (M+N)
  have w : At 0 N (N+L+b) u := ⟨e,rfl⟩
  have p := (w.sub le_rfl (Nat.le_add_right N L) (by omega)).word
  rw [Nat.sub_self,Nat.add_zero,Nat.add_sub_cancel_left] at p
  have q := past (y := u) (d := N-2) (le_refl 3) (by omega) (by
    rw [show 3+(N-2)-1 = N by omega]; exact p)
  rw [show 3+(N-2)-1 = N by omega,show 3-1 = 2 by rfl] at q
  have r : seg (u-(N-2)) (u+(L+b)) = seg 2 (N+L+b) := by
    rw [← seg_append (show u-(N-2) ≤ u+L by omega) (show u+L ≤ u+(L+b) by omega),
      ← seg_append (show 2 ≤ N+L by omega) (show N+L ≤ N+L+b by omega)]
    congr 1
    have g := (w.sub (show N ≤ N+L by omega) (show N+L ≤ N+L+b by omega) le_rfl).word
    rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at g
    rw [← g,Nat.add_assoc]
  have v : At 0 2 (N+L+b) (u-(N-2)) := ⟨by
    rw [show u-(N-2)+(N+L+b-2) = u+(L+b) by omega,r],rfl⟩
  refine ⟨u-(N-2),by omega,?_⟩
  have g := (v.sub (le_refl 2) hb (by omega)).word
  rwa [Nat.sub_self,Nat.add_zero] at g

#print axioms forced
#print axioms past
#print axioms suffix_tail
end Kol.Pairs
