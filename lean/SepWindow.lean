import GapParity
import RankPlace

/-! separating-copies: a wide window at the next centre 1221 determines the window at this one. -/
namespace Kol.Pairs
open List Function
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d e x y z r q n N M B i j u v L T K s t R : ℕ} {β : Bool} {W w m : List Bool}

lemma sum_steps (a k : ℕ) : P (a+k) ≤ P a+2*k := by
  induction k with
  | zero => simp
  | succ k ih => have := P_next (a+k); rw [← Nat.add_assoc]; omega

/-- The R letters on each side of cut x. -/
def win (R x : ℕ) : List Bool := seg (x-R) (x+R)
lemma length_win (h : R ≤ x) : (win R x).length = 2*R := by unfold win; rw [length_seg]; omega

lemma At.P (h : At r a b c) (lo : a ≤ x) (hi : x ≤ b) :
    Kol.P (c+(x-a)) = Kol.P c+(Kol.P x-Kol.P a) := by
  have := (h.sub (x := a) (z := x) le_rfl lo hi).valsum lo
  rw [Nat.sub_self,Nat.add_zero] at this
  have := P_mono lo
  omega

/-- A window of radius 4R+4 and r bits at the moved cut determine a window of radius R and r+2
bits at the original cut. -/
theorem pull_window (hx : R+3 ≤ x) (hz : 4*R+7 ≤ z)
    (w : win (4*R+4) z = win (4*R+4) (Paired.nx x)) (e : phs r z = phs r (Paired.nx x)) :
    ∃ y, R+3 ≤ y ∧ Paired.nx y = z ∧ win R y = win R x ∧ phs (r+2) y = phs (r+2) x := by
  let a := x-R
  let b := x+R
  have a3 : 3 ≤ a := by omega
  have ab : a ≤ b := by omega
  have l1 : left^[2] a = P (left a)-1 := rfl
  have l0 : left a = P a-1 := rfl
  have r1 : right^[2] b = P (right b)+1 := rfl
  have r0 : right b = P b+1 := rfl
  have s1 : P x ≤ P a+2*R := by
    have := sum_steps a R; rwa [show a+R = x by omega] at this
  have s2 : P b ≤ P x+2*R := sum_steps x R
  have pa := le_P a
  have ax : P a ≤ P x := P_mono (by omega)
  have xb : P x ≤ P b := P_mono (by omega)
  have s3 : P (P x) ≤ P (left a)+2*(2*R+1) :=
    (P_mono (by omega)).trans (sum_steps (left a) (2*R+1))
  have s4 : P (right b) ≤ P (P x)+2*(2*R+1) :=
    (P_mono (by omega)).trans (sum_steps (P x) (2*R+1))
  have m1 : P (left a) ≤ P (P x) := P_mono (by omega)
  have m2 : P (P x) ≤ P (right b) := P_mono (by omega)
  have g1 := le_P (left a)
  have big : 3 ≤ P (left a)-1 := by have := left3' a3 2; omega
  have nz : Paired.nx x = P (P x)+1 ∨ Paired.nx x = P (P x)-1 := by
    unfold Paired.nx; split_ifs <;> simp
  let g := Paired.nx x
  have gd : g = Paired.nx x := rfl
  have xx := le_P x
  have xxx := le_P (P x)
  by_cases low : 4*R+4 ≤ g
  swap
  · -- the window would reach the origin
    exfalso
    have s : P (R+3) ≤ P x := P_mono hx
    have t := le_P (R+3)
    have u : R+3+(R+3)/3 ≤ P (R+3) := P_extra (R+3)
    have u' : P x+P x/3 ≤ P (P x) := P_extra (P x)
    unfold win at w
    have := congrArg List.length w
    rw [length_seg,length_seg] at this
    omega
  unfold win at w
  rw [← gd] at w e nz
  have back : phs r (z-(4*R+4)) = phs r (g-(4*R+4)) := by
    refine Kol.Place.back (n := 4*R+4) ?_ ?_
    · have := congrArg (List.take (4*R+4)) w
      rwa [PL.seg_take (by omega),PL.seg_take (by omega)] at this
    · rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel low]; exact e
  have big' : At r (g-(4*R+4)) (g+(4*R+4)) (z-(4*R+4)) := by
    refine ⟨?_,back⟩
    rw [show z-(4*R+4)+(g+(4*R+4)-(g-(4*R+4))) = z+(4*R+4) by omega]; exact w
  have inner := big'.sub (x := left^[2] a) (z := right^[2] b) (by omega) (by omega) (by omega)
  obtain ⟨c,c3,ce,h⟩ := decode_pads a3 ab (by omega) 2 inner
  have h1 := pad_at (by omega) ab (by omega) h
  have l0' : left c = P c-1 := rfl
  have l1' : left^[2] c = P (left c)-1 := rfl
  have pc := le_P c
  have pc' := le_P (left c)
  have y1 := h.P (x := x) (by omega) (by omega)
  have y2 := h1.P (x := P x) (by omega) (by omega)
  have sub := h.sub (x := x) (z := x) (by omega) le_rfl (by omega)
  have pos : left c+(P x-left a) = P (c+(x-a)) := by omega
  rw [pos] at y2
  have par : (c+(x-a)).bodd = x.bodd := by
    have := sub.bits
    rw [phs_succ (r+1) (c+(x-a)),phs_succ (r+1) x] at this
    exact (List.cons.inj this).1
  refine ⟨c+(x-a),by omega,?_,?_,sub.bits⟩
  · unfold Paired.nx
    rw [par,y2]
    have : g = if x.bodd then P (P x)+1 else P (P x)-1 := gd
    cases o : x.bodd <;> rw [o] at this <;> simp only [Bool.false_eq_true,ite_false,ite_true] at this ⊢
      <;> omega
  · have := h.word
    unfold win
    rw [show c+(x-a)-R = c by omega,show c+(x-a)+R = c+(b-a) by omega]
    exact this

section
variable (G : Good Strong M)
include G

/-- The motion between centres. -/
lemma V.nx (h : V M e) (d : IsD e) : Paired.Ok (e+2) ∧ Paired.nx (e+2) = right^[2] e+2 := by
  have s := (h.next G).shape G
  rw [← h.edge G] at s
  exact (Paired.centre (h.shape G) s d).2

lemma V.nx_iter (h : V M e) (d : IsD e) (n : ℕ) : Paired.nx^[n] (e+2) = right^[2*n] e+2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih,((h.iter G _).nx G (h.even G d n)).2,← iterate_add_apply,
      show 2+2*n = 2*(n+1) by omega]

/-- A record of radius R and t bits that recurs, and at late cuts only at centres. -/
def Mk (M R t : ℕ) (W m : List Bool) := (∀ N, ∃ x ≥ N, win R x = W ∧ phs t x = m) ∧
  ∃ Y, ∀ x ≥ Y, win R x = W → phs t x = m → ∃ e, V M e ∧ IsD e ∧ x = e+2

omit G in
lemma Mk.more (h : Mk M R t W m) : ∃ m', Mk M R (t+1) W m' := by
  obtain ⟨r,Y,hY⟩ := h
  obtain ⟨m',hm⟩ := pigeon (phs (t+1)) (phs_range _) r
  obtain ⟨x0,_,⟨_,p0⟩,e0⟩ := hm 0
  refine ⟨m',fun N => ?_,Y,fun x l w e => hY x l w ?_⟩
  · obtain ⟨x,l,⟨w,_⟩,e⟩ := hm N
    exact ⟨x,l,w,e⟩
  · rw [← p0]; exact truncBits (Nat.le_succ t) (e.trans e0.symm)

omit G in
lemma win_range (R : ℕ) : (Set.range (win R)).Finite := by
  refine (List.finite_length_le Bool (2*R)).subset ?_
  rintro _ ⟨x,rfl⟩
  show (win R x).length ≤ 2*R
  unfold win; rw [length_seg]; omega

/-- Two bits are traded for a wider window. -/
theorem Mk.trade (h : Mk M R (t+2) W m) : ∃ W' m', Mk M (4*R+4) t W' m' := by
  obtain ⟨r,Y,hY⟩ := h
  obtain ⟨⟨W',m'⟩,hm⟩ := pigeon (fun x => (win (4*R+4) (Paired.nx x),phs t (Paired.nx x)))
    (((win_range (4*R+4)).prod (phs_range t)).subset (by
      rintro _ ⟨x,rfl⟩; exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩)) r
  obtain ⟨x0,l0,⟨w0,p0⟩,e0⟩ := hm (R+3)
  obtain ⟨e1,e2⟩ := Prod.mk.inj e0
  refine ⟨W',m',fun N => ?_,4*R+7+Paired.nx (Y+2)+Paired.nx (Y+2),fun z l w e => ?_⟩
  · obtain ⟨x,l,_,e⟩ := hm (N+2)
    obtain ⟨a,b⟩ := Prod.mk.inj e
    exact ⟨_,by have := Paired.nx_gt (show 2 ≤ x by omega); omega,a,b⟩
  · obtain ⟨y,y3,rfl,wy,py⟩ := pull_window l0 (by omega) (w.trans e1.symm) (e.trans e2.symm)
    have ly : Y ≤ y := by
      by_contra! q
      have a : P (P y)+1 ≤ P (P (Y+2)) := by
        have := P_strictMono (P_strictMono (show y < Y+2 by omega)); omega
      have b : Paired.nx y ≤ P (P y)+1 := by unfold Paired.nx; split_ifs <;> omega
      have c : P (P (Y+2)) ≤ Paired.nx (Y+2)+1 := by unfold Paired.nx; split_ifs <;> omega
      have := Paired.nx_gt (show 2 ≤ Y+2 by omega)
      omega
    obtain ⟨e,v,d,rfl⟩ := hY y ly (wy.trans w0) (py.trans p0)
    exact ⟨_,v.iter G 2,(v.steps G d).2.2,(v.nx G d).2⟩

/-- A centred bit string gives a centred ordinary window. -/
theorem ordinary (hr : Recur [] m) (h : Centred M m) : ∃ R W m', Mk M R 0 W m' := by
  have key : ∀ t R W m, Mk M R t W m → ∃ R W m', Mk M R 0 W m' := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro R W m h
      rcases t with _ | _ | t
      · exact ⟨R,W,m,h⟩
      · obtain ⟨m',h'⟩ := h.more
        obtain ⟨W',m2,h2⟩ := h'.trade G
        exact ⟨_,W',m2,h2⟩
      · obtain ⟨W',m2,h2⟩ := h.trade G
        exact ih t (by omega) _ W' m2 h2
  obtain ⟨Y,hY⟩ := h
  refine key m.length 0 [] m ⟨fun N => ?_,Y,fun x l _ e => hY x l e⟩
  obtain ⟨x,l,_,e⟩ := hr N
  exact ⟨x,l,seg_self _,e⟩
end

#print axioms pull_window
#print axioms Mk.trade
#print axioms ordinary
end Kol.Pairs
