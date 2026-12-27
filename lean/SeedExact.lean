import SeedLimit

/-! Exact matches keep the same endpoints at all precisions. -/
namespace Kol.Seeds
open Kol.Dek Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart

def Full (s : Bool) (a b u v : ℕ) := ∀ n, Match s n a b u v

variable {s : Bool} {a b u v x y j w l r t : ℕ}

lemma Full.width (h : Full s a b u v) : v-u = b-a := by
  have e := congrArg List.length (h 0).word
  cases s <;> simpa [length_seg,orient] using e

lemma Full.trim (h : Full s a b u v) (ab : a < b) (uv : u ≤ v) :
    (∃ c d, u ≤ c ∧ c ≤ d ∧ d ≤ v ∧ Full s (a+1) b c d) ∧
    (∃ c d, u ≤ c ∧ c ≤ d ∧ d ≤ v ∧ Full s a (b-1) c d) := by
  have len := h.width
  have e := (h 0).word
  have sl := seg_cons ab
  have sr : seg a b = seg a (b-1) ++ [k (b-1)] := by
    rw [← seg_snoc (by omega),Nat.sub_add_cancel (by omega)]
  have tl := seg_cons (show u < v by omega)
  have tr : seg u v = seg u (v-1) ++ [k (v-1)] := by
    rw [← seg_snoc (by omega),Nat.sub_add_cancel (by omega)]
  cases s
  · change seg u v = seg a b at e
    constructor
    · rw [sl,tl,List.cons.injEq] at e
      exact ⟨u+1,v,by omega,by omega,le_rfl,fun n =>
        ⟨e.2,(phs_step_iff e.1).mpr (h n).hist⟩⟩
    · rw [sr,tr] at e
      exact ⟨u,v-1,le_rfl,by omega,by omega,fun n =>
        ⟨List.append_inj_left' e (by simp),(h n).hist⟩⟩
  · change seg u v = (seg a b).reverse at e
    constructor
    · rw [sl,tr,List.reverse_cons] at e
      have letter := (List.cons.inj (List.append_inj_right' e (by simp))).1
      refine ⟨u,v-1,le_rfl,by omega,by omega,fun n => ⟨List.append_inj_left' e (by simp),?_⟩⟩
      apply (reflect_step letter.symm).mp
      rw [Nat.sub_add_cancel (by omega)]
      exact (h n).hist
    · rw [sr,tl,List.reverse_append,List.reverse_singleton,List.singleton_append,
          List.cons.injEq] at e
      exact ⟨u+1,v,by omega,by omega,le_rfl,fun n => ⟨e.2,(h n).hist⟩⟩

theorem Full.inner (h : Full s a b u v) (uv : u ≤ v) (ax : a ≤ x) (xy : x ≤ y) (yb : y ≤ b) :
    ∃ c d, u ≤ c ∧ c ≤ d ∧ d ≤ v ∧ Full s x y c d := by
  induction k : b-a generalizing a b u v with
  | zero =>
    obtain rfl : x = a := by omega
    obtain rfl : y = b := by omega
    exact ⟨u,v,le_rfl,uv,le_rfl,h⟩
  | succ k ih =>
    by_cases ha : a < x
    · obtain ⟨c,d,l,o,r,t⟩ := (h.trim (by omega) uv).1
      obtain ⟨i,j,p,q,z,e⟩ := ih t o (by omega) yb (by omega)
      exact ⟨i,j,by omega,q,by omega,e⟩
    by_cases hb : y < b
    · obtain ⟨c,d,l,o,r,t⟩ := (h.trim (by omega) uv).2
      obtain ⟨i,j,p,q,z,e⟩ := ih t o ax (by omega) (by omega)
      exact ⟨i,j,by omega,q,by omega,e⟩
    obtain rfl : x = a := by omega
    obtain rfl : y = b := by omega
    exact ⟨u,v,le_rfl,uv,le_rfl,h⟩

lemma Full.end_hist (h : Full true a b u v) (ab : a ≤ b) (uv : u ≤ v) (n : ℕ) :
    phs n u = flip (phs n b) := by
  induction k : b-a generalizing a v with
  | zero =>
    have := h.width
    rw [show b = a by omega,show u = v by omega]
    exact (h n).hist
  | succ k ih =>
    have := h.width
    have w : seg u v = (seg a b).reverse := (h n).word
    rw [seg_cons (show a < b by omega),List.reverse_cons] at w
    have q : seg u v = seg u (v-1) ++ [Kol.k (v-1)] := by
      rw [← seg_snoc (by omega),Nat.sub_add_cancel (by omega)]
    rw [q] at w
    have e := (List.cons.inj (List.append_inj_right' w (by simp))).1
    apply ih (v := v-1) (a := a+1) _ (by omega) (by omega) (by omega)
    intro i
    refine ⟨List.append_inj_left' w (by simp),?_⟩
    apply (reflect_step e.symm).mp
    rw [Nat.sub_add_cancel (by omega)]
    exact (h i).hist

lemma Full.cancel (h : Full s a b u v) (f : Full s u v x y) (uv : u ≤ v) (xy : x ≤ y) :
    Full false a b x y := by
  intro n
  cases s
  · exact ⟨(f n).word.trans (h n).word,(f n).hist.trans (h n).hist⟩
  · have g := f.end_hist uv xy n
    have w : seg x y = (seg u v).reverse := (f n).word
    have t : seg u v = (seg a b).reverse := (h n).word
    rw [t,List.reverse_reverse] at w
    have q : phs n v = flip (phs n a) := (h n).hist
    rw [q] at g
    exact ⟨w,by simpa [flip,List.map_map,Function.comp_def] using g⟩

lemma Full.lift (h : Full s a b u v) (ha : 3 ≤ a) (ab : a ≤ b)
    (hu : 3 ≤ u) (uv : u ≤ v) (i : ℕ) :
    Full s (left^[i] a) (right^[i] b) (left^[i] u) (right^[i] v) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have al := grows ha i
    have ul := grows hu i
    simp only [Function.iterate_succ_apply']
    exact fun n => (ih (n+1)).pad (by omega) (iter_order ab i) (by omega) (iter_order uv i)

def Fits (s : Bool) (a b x y : ℕ) := ∃ u v, x ≤ u ∧ u ≤ v ∧ v ≤ y ∧ Full s a b u v

lemma Full.place (p : Full s a (a+w) u (u+w)) (au : a < u)
    (hc : Contact a w j l r t) (ha : 3 ≤ a) (hw : w ≤ 1) (m : ℕ) :
    ∃ i, m+j ≤ i ∧ Fits s (left^[m] a) (right^[m] (a+w)) (left^[i] a) (right^[i] (a+w)) := by
  obtain ⟨el,er,et,ov,exclude⟩ := hc
  change left^[j] a = l at el
  change right^[j] (a+w) = r at er
  have lo : left^[j] a ≤ u := by
    rw [el]
    by_contra! bad
    have e := (p 12).hist
    cases s
    · exact (exclude u au (by omega)).1 e
    · exact (exclude (u+w) (by omega) (by omega)).2 e
  have high : left^[j+1] a+w ≤ right^[j] (a+w) := by
    rw [Function.iterate_succ_apply',el,er,left,et]; exact ov
  obtain ⟨i,ji,a1,b1⟩ := cover ha hw high lo
  refine ⟨m+i,by omega,?_⟩
  rw [Function.iterate_add_apply,Function.iterate_add_apply]
  exact ⟨_,_,lm.iterate m a1,iter_order (by omega) m,rm.iterate m b1,
    p.lift ha (by omega) (by omega) (by omega) m⟩

lemma Fits.twice {c d : ℕ} (h : Fits s a b u v) (f : Fits s u v c d) : Fits false a b c d := by
  obtain ⟨x,y,l,o,r,e⟩ := h
  obtain ⟨p,q,k,g,i,t⟩ := f
  obtain ⟨z,w,hz,zw,hw,m⟩ := t.inner g l o r
  exact ⟨z,w,by omega,zw,by omega,e.cancel m o zw⟩

def OftenExact (a w : ℕ) := ∀ N, ∃ u, N ≤ u ∧ Full false a (a+w) u (u+w)

theorem exact_nest (p : Full s a (a+w) u (u+w)) (au : a < u)
    (hc : Contact a w j l r t) (ha : 3 ≤ a) (hw : w ≤ 1) (hj : 1 ≤ j) :
    OftenExact a w := by
  have embeds (N : ℕ) : ∃ i, N ≤ i ∧ Fits false a (a+w) (left^[i] a) (right^[i] (a+w)) := by
    induction N with
    | zero => exact ⟨0,le_rfl,a,a+w,le_rfl,by omega,le_rfl,fun _ => ⟨rfl,rfl⟩⟩
    | succ N ih =>
      obtain ⟨i,hi,x,y,lx,xy,ry,t⟩ := ih
      obtain ⟨k,hk,e⟩ := p.place au hc ha hw i
      obtain ⟨z,hz,f⟩ := p.place au hc ha hw k
      obtain ⟨c,d,l,o,r,g⟩ := e.twice f
      obtain ⟨b,q,cb,bq,qd,m⟩ := g.inner o lx xy ry
      exact ⟨z,by omega,b,q,by omega,bq,by omega,t.cancel m xy bq⟩
  intro N
  obtain ⟨i,hi,x,y,l,xy,_,t⟩ := embeds N
  have := grows ha i
  have len := t.width
  exact ⟨x,by omega,by rw [show x+w = y by omega]; exact t⟩

#print axioms Full.cancel
#print axioms exact_nest
end Kol.Seeds
