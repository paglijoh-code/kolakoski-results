import PairBase

/-! Weak marked returns force two isolated copies of an empty or one-letter interval. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c x y z r q n m N : ℕ}

/-- Exactly two starts at some precision, with disagreement at both exterior letters. -/
structure Iso (x y n : ℕ) : Prop where
  lx : 4 ≤ x
  ly : 4 ≤ y
  ne : x ≠ y
  full : Full x (x+n) y
  only : ∃ R, ∀ c, At R x (x+n) c → c = x ∨ c = y
  left : k (x-1) ≠ k (y-1)
  right : k (x+n) ≠ k (y+n)

/-- Inclusion-maximal among intervals starting at cuts at least four with another copy at every
precision. -/
def Maximal (a b : ℕ) := 4 ≤ a ∧ a ≤ b ∧ Other a b ∧
  ∀ u v, 4 ≤ u → u ≤ a → b ≤ v → Other u v → u = a ∧ v = b

lemma Iso.symm (h : Iso x y n) : Iso y x n := by
  obtain ⟨R,o⟩ := h.only
  refine ⟨h.ly,h.lx,h.ne.symm,?_,⟨R,fun c p => ?_⟩,h.left.symm,h.right.symm⟩
  · simpa using h.full.symm (by omega)
  · have t := (h.full R).trans (y := c) (by simpa using p)
    exact (o c t).symm

lemma Iso.maximal (h : Iso x y n) : Maximal x (x+n) := by
  refine ⟨h.lx,by omega,h.full.other h.ne.symm,?_⟩
  intro u v hu ux xv s
  obtain ⟨R,o⟩ := h.only
  obtain ⟨c,ne,p⟩ := s R
  have t := p.sub ux (Nat.le_add_right x n) xv
  have e : c+(x-u) = y := (o _ t).resolve_left (by omega)
  constructor
  · by_contra ne'
    have q := p.letter (x := x-1) (by omega) (by omega)
    rw [show c+(x-1-u) = y-1 by omega] at q
    exact h.left q.symm
  · by_contra ne'
    have q := p.letter (x := x+n) (by omega) (by omega)
    rw [show c+(x+n-u) = y+n by omega] at q
    exact h.right q.symm

lemma opposite_start (h : k x = k (x+1)) (hx : 1 ≤ x) : k (x-1) = !k x := by
  have u := no_111 (x-1)
  have v := no_222 (x-1)
  rw [show x-1+1 = x by omega,show x-1+2 = x+1 by omega,← h] at u v
  revert u v
  cases k x <;> cases k (x-1) <;> simp

lemma opposite_end (h : k x = k (x+1)) : k (x+2) = !k x := by
  have u := no_111 x
  have v := no_222 x
  rw [← h] at u v
  revert u v
  cases k x <;> cases k (x+2) <;> simp

variable (A : ¬ Supply 3 3)
include A

lemma Iso.descend (h : Iso x y n) (hn : 2 ≤ n) :
    ∃ a c m, m < n ∧ Iso a c m ∧ ReturnGaps.left a = x ∧ ReturnGaps.right (a+m) = x+n := by
  have lx := h.lx
  have ly := h.ly
  have f (i : ℕ) (hi : i < n) : k (y+i) = k (x+i) := by
    have q := (h.full 0).letter (x := x+i) (by omega) (by omega)
    rwa [Nat.add_sub_cancel_left] at q
  have d₁ : k x ≠ k (x+1) := by
    intro e
    apply h.left
    rw [opposite_start e (by omega),opposite_start (by rw [← f 1 (by omega)] at e; have := f 0 (by omega); simp only [Nat.add_zero] at this; rw [this,e]) (by omega)]
    have := f 0 (by omega)
    simp only [Nat.add_zero] at this
    rw [this]
  have d₂ : k (x+n-2) ≠ k (x+n-2+1) := by
    intro e
    apply h.right
    have u := f (n-2) (by omega)
    have v := f (n-1) (by omega)
    rw [show x+(n-2) = x+n-2 by omega] at u
    rw [show x+(n-1) = x+n-2+1 by omega,show y+(n-1) = y+(n-2)+1 by omega] at v
    rw [show x+n = x+n-2+2 by omega,opposite_end e,show y+n = y+(n-2)+2 by omega,
      opposite_end (u.trans (e.trans v.symm)),u]
  obtain ⟨a,ha⟩ := (bd_iff (show 1 ≤ x+1 by omega)).mpr d₁
  obtain ⟨b,hb⟩ := (bd_iff (show 1 ≤ x+n-1 by omega)).mpr (by
    rwa [show x+n-1-1 = x+n-2 by omega,show x+n-1 = x+n-2+1 by omega])
  have ab : a ≤ b := P_le_iff.mp (by omega)
  have big {t : ℕ} (l : 5 ≤ P t) : 3 ≤ t := by
    by_contra! g
    have := P_mono (show t ≤ 2 by omega)
    rw [show P 2 = 3 by decide] at this
    omega
  have a3 : 3 ≤ a := big (by omega)
  have ea : ReturnGaps.left a = x := by unfold ReturnGaps.left; omega
  have eb : ReturnGaps.right b = x+n := by unfold ReturnGaps.right; omega
  have full : ∀ r, At r (ReturnGaps.left a) (ReturnGaps.right b) y := by
    rw [ea,eb]; exact h.full
  obtain ⟨c,hc,ec,_⟩ := unpad_at (by omega) ab (full 0)
  have fc : Full a b c := by
    intro r
    obtain ⟨e,he,ee,p⟩ := unpad_at (by omega) ab (full r)
    rw [left_inj hc he (ec.trans ee.symm)]
    exact p.weaken (Nat.le_succ _)
  have pc : P c = y+1 := by unfold ReturnGaps.left at ec; omega
  have c3 : 3 ≤ c := big (by omega)
  have ne : a ≠ c := by
    rintro rfl
    exact h.ne (ea.symm.trans ec)
  have a4 : 4 ≤ a := by
    by_contra! l
    rw [show a = 3 by omega] at fc ne
    exact not_three A (by omega : 3 < c) (all_bits.mpr fun j => (fc j).bits.symm)
  have c4 := fc.late A a4
  obtain ⟨R,o⟩ := h.only
  obtain ⟨S,g⟩ := early_cut A a4
  have len := P_mono ab
  have wid := SQ.P_add_ge ab
  refine ⟨a,c,b-a,by omega,?_,ea,by rw [Nat.add_sub_of_le ab,eb]⟩
  refine ⟨a4,c4,ne,by rwa [Nat.add_sub_of_le ab],⟨R+S+1,?_⟩,?_,?_⟩
  · intro t p
    rw [Nat.add_sub_of_le ab] at p
    have t4 := g t (truncBits (by omega) p.bits)
    have q := pad_at (r := R) (by omega) ab (by omega) (p.weaken (by omega))
    rw [ea,eb] at q
    rcases o _ q with e | e
    · exact Or.inl (left_inj (by omega) (by omega) (e.trans ea.symm))
    · exact Or.inr (left_inj (by omega) (by omega) (e.trans ec.symm))
  · intro e
    apply h.left
    have u := prev_double a (by omega)
    have v := prev_double c (by omega)
    have w := f 0 (by omega)
    rw [ha,show x+1-2 = x-1 by omega,Nat.add_sub_cancel] at u
    rw [pc,show y+1-2 = y-1 by omega,Nat.add_sub_cancel] at v
    simp only [Nat.add_zero] at w
    rw [e,v,w] at u
    revert u
    cases k (x-1) <;> cases k (y-1) <;> cases k x <;> simp
  · intro e
    apply h.right
    rw [Nat.add_sub_of_le ab] at e
    have cb : P (c+(b-a)) = y+n-1 := by
      have w := (pad_at (r := 0) (by omega) ab hc (fc 1)).word
      have m := fc 0
      have s : E a.bodd (seg a b) = E c.bodd (seg c (c+(b-a))) := by
        have bit := (fc 1).bits
        rw [phs_succ,phs_succ,List.cons.injEq] at bit
        rw [m.word,bit.1]
      rw [E_seg ab,E_seg (by omega)] at s
      have l := congrArg List.length s
      rw [length_seg,length_seg] at l
      have := P_mono (show c ≤ c+(b-a) by omega)
      omega
    have u := SQ.run_len b
    have v := SQ.run_len (c+(b-a))
    have w := f (n-1) (by omega)
    rw [hb,show x+n-1+1 = x+n by omega] at u
    rw [cb,show y+n-1+1 = y+n by omega,← e] at v
    rw [show x+(n-1) = x+n-1 by omega,show y+(n-1) = y+n-1 by omega] at w
    rw [v,w] at u
    revert u
    cases k (x+n) <;> cases k (y+n) <;> cases k (x+n-1) <;> simp

theorem Iso.reduce (h : Iso x y n) : ∃ a c m t, m ≤ 1 ∧ Iso a c m ∧
    ReturnGaps.left^[t] a = x ∧ ReturnGaps.right^[t] (a+m) = x+n := by
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases s : n ≤ 1
    · exact ⟨x,y,n,0,s,h,rfl,rfl⟩
    obtain ⟨u,v,j,lt,p,l,r⟩ := h.descend A (by omega)
    obtain ⟨a,c,m,t,sm,q,l',r'⟩ := ih j lt p
    exact ⟨a,c,m,t+1,sm,q,by rw [Function.iterate_succ_apply',l',l],
      by rw [Function.iterate_succ_apply',r',r]⟩

/-- The longest supplied interval above an exact copy of a weak interval. -/
theorem top (ha : 4 ≤ a) (ab : a ≤ b) (w : Weak a b) :
    ∃ x y n z, Iso x y n ∧ Full a b z ∧ x ≤ z ∧ z+(b-a) ≤ x+n := by
  classical
  obtain ⟨s,ns⟩ := w
  obtain ⟨R,M,fin⟩ := finite_full ab ns
  obtain ⟨B,bound⟩ := lengths_upto A M
  let Q (n : ℕ) := ∃ x z, 4 ≤ x ∧ x ≤ z ∧ Full a b z ∧ z+(b-a) ≤ x+n ∧ Other x (x+n)
  have self : Full a b a := fun r => ⟨by rw [Nat.add_sub_of_le ab],rfl⟩
  have small {n : ℕ} (h : Q n) : n ≤ B := by
    obtain ⟨x,z,hx,xz,f,_,o⟩ := h
    have := bound x hx (xz.trans (fin z (f R)).1) (x+n) (by omega) o
    omega
  have start : Q (b-a) := ⟨a,a,ha,le_rfl,self,le_rfl,by rwa [Nat.add_sub_of_le ab]⟩
  have good := Nat.findGreatest_spec (small start) start
  have big {n : ℕ} (h : Q n) : n ≤ Nat.findGreatest Q B := Nat.le_findGreatest (small h) h
  generalize Nat.findGreatest Q B = n at good big
  obtain ⟨x,z,hx,xz,fz,zn,o⟩ := good
  have weak : ¬ Strong x (x+n) := fun p => ns (strong_at ab fz (p.sub xz (by omega) zn))
  obtain ⟨S,M',fin'⟩ := finite_full (Nat.le_add_right x n) weak
  obtain ⟨y,ne,py⟩ := o S
  have fy := (fin' y py).2
  have y4 := fy.late A hx
  -- every full match contains a match of the original interval
  have inside {u : ℕ} (f : Full x (x+n) u) : Full a b (u+(z-x)) := by
    refine fz.trans fun r => ?_
    exact (f r).sub xz (by omega) zn
  have base : Full x (x+n) x := fun r => ⟨by rw [Nat.add_sub_cancel_left],rfl⟩
  have sameL {u v : ℕ} (fu : Full x (x+n) u) (fv : Full x (x+n) v) (d : u ≠ v) :
      k (u-1) ≠ k (v-1) := by
    intro e
    have u4 := fu.late A hx
    have v4 := fv.late A hx
    have g : Full u (u+n) v := by
      have := (fu.symm (by omega)).trans (y := v) (by
        rw [show u+(x+n-x) - u = n by omega]
        exact fv)
      rwa [show u+(x+n-x) = u+n by omega] at this
    have p : Full (u-1) (u+n) (v-1) := fun r =>
      (g r).left (by omega) (by omega) (by omega) e.symm
    have u5 : 4 ≤ u-1 := by
      by_contra! l
      rw [show u-1 = 3 by omega] at p
      exact not_three A (by omega : 3 < v-1) (all_bits.mpr fun j => (p j).bits.symm)
    have q : Q (n+1) := ⟨u-1,u+(z-x),u5,by omega,inside fu,by omega,by
      rw [show u-1+(n+1) = u+n by omega]
      exact p.other (by omega)⟩
    have := big q
    omega
  have sameR {u v : ℕ} (fu : Full x (x+n) u) (fv : Full x (x+n) v) (d : u ≠ v) :
      k (u+n) ≠ k (v+n) := by
    intro e
    have g : Full u (u+n) v := by
      have := (fu.symm (by omega)).trans (y := v) (by
        rw [show u+(x+n-x) - u = n by omega]
        exact fv)
      rwa [show u+(x+n-x) = u+n by omega] at this
    have p : Full u (u+n+1) v := fun r => (g r).right (by omega) (by
      rw [Nat.add_sub_cancel_left]; exact e.symm)
    have q : Q (n+1) := ⟨u,u+(z-x),fu.late A hx,by omega,inside fu,by omega,p.other d.symm⟩
    have := big q
    omega
  refine ⟨x,y,n,z,⟨hx,y4,ne.symm,fy,⟨S,fun c p => ?_⟩,sameL base fy ne.symm,
    sameR base fy ne.symm⟩,fz,xz,zn⟩
  by_contra! h
  have fc := (fin' c p).2
  have i := sameL base fy ne.symm
  have j := sameL base fc h.1.symm
  have l := sameL fy fc h.2.symm
  revert i j l
  cases k (x-1) <;> cases k (y-1) <;> cases k (c-1) <;> simp

/-- The published claim, including the padded image that contains an exact copy. -/
theorem isolated (ha : 4 ≤ a) (ab : a ≤ b) (w : Weak a b) :
    ∃ x y n t z, n ≤ 1 ∧ Iso x y n ∧ Maximal x (x+n) ∧ Maximal y (y+n) ∧ Full a b z ∧
      ReturnGaps.left^[t] x ≤ z ∧ z+(b-a) ≤ ReturnGaps.right^[t] (x+n) := by
  obtain ⟨u,v,j,z,h,f,l,r⟩ := top A ha ab w
  obtain ⟨x,y,n,t,s,p,eu,ev⟩ := h.reduce A
  exact ⟨x,y,n,t,z,s,p,p.maximal,p.symm.maximal,f,by rwa [eu],by rwa [ev]⟩

theorem all_strong (no : ¬ ∃ x y n, n ≤ 1 ∧ Iso x y n) (ha : 4 ≤ a) (ab : a ≤ b)
    (s : Other a b) : Strong a b := by
  by_contra h
  obtain ⟨x,y,n,_,_,l,p,_⟩ := isolated A ha ab ⟨s,h⟩
  exact no ⟨x,y,n,l,p⟩

#print axioms isolated
#print axioms all_strong
end Kol.Pairs
