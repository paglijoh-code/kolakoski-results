import BreakReach

/-! Bounded gaps among finite breaks at cut 3 characterize full occurrence. -/
namespace Kol.Breaks
open Kol.Seeds Kol.DB Kol.Dek Kol.ReturnGaps Kol.FirstStart Kol.ReturnPads

def Gaps (H : ℕ → Prop) := ∃ L M : ℕ, ∀ a, M ≤ a → ∃ i, a ≤ i ∧ i ≤ a+L ∧ H i
def EitherHeight (i : ℕ) := Heights false i ∨ Heights true i
def Enough (s : Bool) := Large s ∧ Gaps (fun i => ∃ t, Allowed s t ∧ Heights t i)
def Often (w : Word) := ∀ N, ∃ x, N ≤ x ∧ seg x (x+w.length) = w

variable {s p : Bool} {w : Word} {i : ℕ}

lemma choose_sign (g : Gaps EitherHeight) : ∃ s, Enough s := by
  obtain ⟨L,M,h⟩ := g
  by_cases e : Large true
  · refine ⟨true,e,L,M,fun a ha => ?_⟩
    obtain ⟨i,l,r,t|t⟩ := h a ha
    · exact ⟨i,l,r,false,by simp [Allowed],t⟩
    · exact ⟨i,l,r,true,id,t⟩
  unfold Large at e
  push Not at e
  obtain ⟨n,u⟩ := e
  have q (a : ℕ) (l : M+n ≤ a) : ∃ i, a ≤ i ∧ i ≤ a+L ∧ Heights false i := by
    obtain ⟨i,b,c,t⟩ := h a (by omega)
    exact ⟨i,b,c,t.resolve_right (u i (by omega))⟩
  refine ⟨false,fun j => ?_,L,M+n,fun a ha => ?_⟩
  · obtain ⟨i,l,_,t⟩ := q (M+n+j) (by omega)
    exact ⟨i,by omega,t⟩
  · obtain ⟨i,l,r,t⟩ := q a ha
    exact ⟨i,l,r,false,id,t⟩

lemma forward (h : Large s) (q : Reach s w p i) :
    ∃ x, i ≤ x ∧ x.bodd = p ∧ seg x (x+w.length) = w := by
  obtain ⟨t,x,z,b,l,m,r,e,g⟩ := q
  cases t
  · have len := congrArg List.length e
    simp only [orient,Bool.false_eq_true,ite_false,length_seg] at len
    have a : 3+i ≤ A i := grows (by decide) _
    exact ⟨x,by omega,by simpa [mark] using g,by rw [show x+w.length = z by omega]; exact e⟩
  · have eq := b rfl
    subst s
    obtain ⟨y,hy,t⟩ := distant h (i+1)
    have by3 : 3 < y := by rw [show A 2 = 5 by decide] at hy; omega
    obtain ⟨c,d,lc,cd,_,v,a,_⟩ := move by3 (smaller t (Nat.le_succ i)) l m r e
    have j := (a.mpr t).trans g
    have := grows by3.le i
    have e' : seg c d = w := v
    have len := congrArg List.length e'
    rw [length_seg] at len
    exact ⟨c,by omega,by simpa [mark] using j,by rwa [show c+w.length = d by omega]⟩

theorem opposite (h : Enough s) (q : Reach s w p i) (N : ℕ) :
    ∃ x, N ≤ x ∧ x.bodd = !p ∧ seg x (x+w.length) = w := by
  obtain ⟨u,L,M,g⟩ := h
  obtain ⟨a,l,f⟩ := interval u q (N+L+M)
  obtain ⟨j,lo,hi,t,b,y,hy,pj,stop⟩ := g a (by omega)
  obtain ⟨k,hk,ky,yk⟩ := locate (show A 1 ≤ y by rw [show A 1 = 4 by decide]; omega)
  have r := (yk.le.trans (inc.monotone (by omega : k+1 ≤ k+2))).trans (overlap k hk)
  have v := carry (f j lo (by omega)) b hy pj ky r
  rw [ite_eq_right stop] at v
  obtain ⟨x,hx,bit,e⟩ := forward u v
  exact ⟨x,by omega,bit,e⟩

lemma both (h : Enough s) (q : Often w) (c : Bool) (N : ℕ) :
    ∃ x, N ≤ x ∧ x.bodd = c ∧ seg x (x+w.length) = w := by
  obtain ⟨x,l,e⟩ := q (A (N+w.length+1))
  obtain ⟨i,lo,r⟩ := start (s := s) (j := N) l e
  by_cases t : x.bodd = c
  · have := grows (by decide : 3 ≤ 3) (N+w.length+1)
    unfold A at l
    exact ⟨x,by omega,t,e⟩
  obtain ⟨y,ly,p,v⟩ := opposite h r N
  exact ⟨y,ly,by rw [p]; revert t; cases x.bodd <;> cases c <;> decide,v⟩

lemma frequent (h : Enough s) (w : Word) (hw : Smooth w) : Often w := by
  induction n : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    intro N
    by_cases z : w = []
    · exact ⟨N,le_rfl,by simp [z,seg_self]⟩
    obtain ⟨lt,c,f⟩ := smooth_infix_E hw z
    have r := ih _ (lt.trans_eq n) (Dw w) (smooth_Dw hw) rfl
    obtain ⟨x,l,b,e⟩ := both h r (!c) (N+1)
    let y := x+(Dw w).length
    have xy : x ≤ y := Nat.le_add_right _ _
    have bit : (x-1).bodd = c := by
      have a := congrArg Nat.bodd (Nat.sub_add_cancel (by omega : 1 ≤ x))
      rw [Nat.bodd_succ,b] at a
      simpa using congrArg Bool.not a
    have q := E_seg (show x-1 ≤ y+1 by omega)
    rw [bit,seg_cons (by omega),Nat.sub_add_cancel (by omega),seg_snoc xy] at q
    change seg x y = Dw w at e
    rw [e] at q
    have t : w <:+: seg (P (x-1)) (P (y+1)) := by rw [← q]; exact f _ _
    have a := le_P (x-1)
    have o := P_mono (show x-1 ≤ y+1 by omega)
    obtain ⟨u,lu,eq⟩ := occ_infix (a := P (x-1)) (by rw [length_seg,Nat.add_sub_of_le o]) t
    exact ⟨u,by omega,eq⟩

theorem union_full (g : Gaps EitherHeight) : Universal := by
  obtain ⟨s,h⟩ := choose_sign g
  intro w hw
  obtain ⟨x,_,e⟩ := frequent h w hw 0
  exact ⟨x,e⟩

theorem ordinary_full : Universal ↔ Gaps (Heights false) := by
  constructor
  · intro h
    refine ⟨0,0,fun a _ => ?_⟩
    obtain ⟨y,_,t⟩ := every h false a 0
    exact ⟨a,le_rfl,le_rfl,y,t⟩
  · rintro ⟨L,M,f⟩
    apply union_full
    refine ⟨L,M,fun a ha => ?_⟩
    obtain ⟨i,l,r,t⟩ := f a ha
    exact ⟨i,l,r,Or.inl t⟩

theorem either_full : Universal ↔ Gaps EitherHeight := by
  refine ⟨fun h => ⟨0,0,fun a _ => ?_⟩,union_full⟩
  obtain ⟨y,_,t⟩ := every h false a 0
  exact ⟨a,le_rfl,le_rfl,Or.inl ⟨y,t⟩⟩

theorem published :
    ({w | RO.IsFactor w} = {w | TailTwo.Lang w} ↔ Gaps (Heights false)) ∧
    ({w | RO.IsFactor w} = {w | TailTwo.Lang w} ↔ Gaps EitherHeight) ∧
    (Universal → ∀ s i, Heights s i) := by
  refine ⟨TailTwo.language_eq.trans ordinary_full,TailTwo.language_eq.trans either_full,?_⟩
  intro h s i
  obtain ⟨y,_,t⟩ := every h s i 0
  exact ⟨y,t⟩

#print axioms published
#print axioms frequent
#print axioms opposite
end Kol.Breaks
