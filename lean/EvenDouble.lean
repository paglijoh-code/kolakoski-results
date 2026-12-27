import GapSigned

/-! even-double, first claim: returns of the second prefix sum along the even site of a double. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
open Filter
variable {a b c d x y z r q n m N M B i j u v a' b' : ℕ} {S : ℕ → ℕ → Prop}

/-- Cut x lies between the two letters of a double 22. -/
def Mid (x : ℕ) := 1 ≤ x ∧ k (x-1) = true ∧ k x = true

/-- The even-numbered site of the double at cut x (its sites are x and x+1). -/
def start (x : ℕ) : ℕ := 2*((x+1)/2)

/-- The path of even sites. -/
def ev (x : ℕ) : ℕ → ℕ
  | 0 => start x
  | j+1 => 2*(P (ev x j)/2)

/-- S_j = L: the site after e_j also carries a 2. -/
def side (x j : ℕ) : Bool := k (ev x j)

lemma start_even (x : ℕ) : start x%2 = 0 ∧ (start x = x ∨ start x = x+1) := by
  unfold start; omega

lemma val_two {y : ℕ} (h : P (y+1) = P y+2) : k y = true := by
  have := P_succ y
  unfold val at this
  split at this
  · assumption
  · omega

lemma val_one {y : ℕ} (h : P (y+1) = P y+1) : k y = false := by
  have := P_succ y
  unfold val at this
  split at this
  · omega
  · rename_i w; exact Bool.eq_false_iff.mpr w

lemma two_at {y : ℕ} (z : ℕ) (e : z = y+1) (h : P z = P y+2) : k y = true := by
  subst e; exact val_two h

lemma one_at {y : ℕ} (z : ℕ) (e : z = y+1) (h : P z = P y+1) : k y = false := by
  subst e; exact val_one h

/-- The path stays on even sites that carry a 2, and at each time exactly one neighbour of the site
carries a 2, on the side that `side` records. -/
theorem path (h : Mid x) : ∀ j, 2 ≤ ev x j ∧ ev x j%2 = 0 ∧ k (ev x j-1) = true ∧
    (side x j = true ↔ k (ev x j-2) = false) := by
  have no (e : ℕ) (e2 : 2 ≤ e) (t : k (e-1) = true)
      (o : k (e-2) = true ∨ k e = true) : (k e = true ↔ k (e-2) = false) := by
    have n := no_222 (e-2)
    rw [show e-2+1 = e-1 by omega,show e-2+2 = e by omega] at n
    cases p : k (e-2) <;> cases q : k e <;> simp_all
  intro j
  induction j with
  | zero =>
    obtain ⟨x1,l,r⟩ := h
    obtain ⟨e,o⟩ := start_even x
    show 2 ≤ start x ∧ start x%2 = 0 ∧ k (start x-1) = true ∧
      (k (start x) = true ↔ k (start x-2) = false)
    have s2 : 2 ≤ start x := by omega
    rcases o with o | o
    · exact ⟨s2,e,by rw [o]; exact l,no _ s2 (by rw [o]; exact l) (Or.inr (by rw [o]; exact r))⟩
    · have w : k (start x-1) = true := by rw [o]; exact r
      exact ⟨s2,e,w,no _ s2 w (Or.inl (by rw [o]; exact l))⟩
  | succ j ih =>
    obtain ⟨e2,e0,t,-⟩ := ih
    show 2 ≤ 2*(P (ev x j)/2) ∧ 2*(P (ev x j)/2)%2 = 0 ∧ k (2*(P (ev x j)/2)-1) = true ∧
      (k (2*(P (ev x j)/2)) = true ↔ k (2*(P (ev x j)/2)-2) = false)
    generalize ev x j = e at *
    have p := P_succ (e-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ e),t] at p
    have p : P e = P (e-1)+2 := p
    have w : k (P (e-1)) = true := by
      rw [k_P]
      have : (e-1)%2 = 1 := by omega
      rw [Nat.mod_two_of_bodd] at this
      cases q : (e-1).bodd
      · rw [q] at this; exact absurd this (by decide)
      · rfl
    have w' : k (P (e-1)+1) = true := by
      rw [k_P_succ t,← k_P]; exact w
    have p1 := le_P (e-1)
    have s2 : 2 ≤ 2*(P e/2) := by omega
    rcases (show 2*(P e/2) = P (e-1)+1 ∨ 2*(P e/2) = P (e-1)+2 by omega) with q | q
    · have z : k (2*(P e/2)-1) = true := by rw [q]; exact w
      exact ⟨s2,Nat.mul_mod_right _ _,z,no _ s2 z (Or.inr (by rw [q]; exact w'))⟩
    · have z : k (2*(P e/2)-1) = true := by rw [q]; exact w'
      exact ⟨s2,Nat.mul_mod_right _ _,z,no _ s2 z (Or.inl (by rw [q]; exact w))⟩

/-- The even site of the double in a gap that starts at cut b. -/
def even (b : ℕ) : ℕ := 2*((b+3)/2)

/-- One step along a chain of gaps: the even site goes to the even site, and from a gap 1221 the
two sides are opposite. -/
lemma gap_even (h : Shape b a') (h' : Shape (right b) (left a')) :
    2*(P (even b)/2) = even (right b) ∧ (IsD b → k (even b) ≠ k (even (right b))) ∧
    (IsD b → ¬ IsD (right b)) ∧ (¬ IsD b → IsD (right b)) := by
  obtain ⟨-,-,g⟩ := kinds h
  obtain ⟨-,-,g'⟩ := kinds h'
  have r : right b = P b+1 := rfl
  unfold even
  rcases g with ⟨d,e,n⟩ | ⟨d,e,n⟩ | ⟨d,e,n⟩ | ⟨d,e,n⟩
  · have q : (right b)%2 = 0 := by
      rcases g' with ⟨d',_⟩ | ⟨d',_⟩ | ⟨_,q,_⟩ | ⟨d',_⟩
      · exact (not_DX d' n).elim
      · exact (not_DX d' n).elim
      · exact q
      · exact (not_XY n d').elim
    refine ⟨?_,fun _ => ?_,fun _ d' => not_DX d' n,fun x => absurd d x⟩
    · rw [show 2*((b+3)/2) = b+2 by omega]; have := d.2.1; omega
    · rw [show 2*((b+3)/2) = b+2 by omega,show 2*((right b+3)/2) = right b+2 by omega,
        two_at (y := b+2) (b+3) rfl (by have := d.2; omega),
        one_at (y := right b+2) (right b+3) rfl (by have := n.2; omega)]
      decide
  · have q : (right b)%2 = 1 := by
      rcases g' with ⟨d',_⟩ | ⟨d',_⟩ | ⟨d',_⟩ | ⟨_,q,_⟩
      · exact (not_DY d' n).elim
      · exact (not_DY d' n).elim
      · exact (not_XY d' n).elim
      · exact q
    refine ⟨?_,fun _ => ?_,fun _ d' => not_DY d' n,fun x => absurd d x⟩
    · rw [show 2*((b+3)/2) = b+3 by omega]; have := d.2.2.1; omega
    · rw [show 2*((b+3)/2) = b+3 by omega,show 2*((right b+3)/2) = right b+3 by omega,
        one_at (y := b+3) (b+4) rfl (by have := d.2.2; omega),
        two_at (y := right b+3) (right b+4) rfl (by have := n.2.2; omega)]
      decide
  · refine ⟨?_,fun x => (not_DX x d).elim,fun x => (not_DX x d).elim,fun _ => n⟩
    rw [show 2*((b+3)/2) = b+2 by omega]; have := d.2.1; omega
  · refine ⟨?_,fun x => (not_DY x d).elim,fun x => (not_DY x d).elim,fun _ => n⟩
    rw [show 2*((b+3)/2) = b+3 by omega]; have := d.2.2.1; omega

section
variable (H : Sup S) (G : Good S M)
include H G

/-- A late cut whose second image lacks supply is the middle of a gap 1221. -/
lemma middle (h : Nx S a b a' b') (l : M ≤ a) (lo : a ≤ x) (hi : x ≤ a')
    (no : ¬ S (P (P x)) (P (P x))) : IsD b ∧ x = b+2 ∧ b < a' := by
  have a4 := h.1.1
  have n1 : ¬ S (P x) (P x) := fun s => no (bare_pad H (by have := le_P x; omega) s)
  have n0 : ¬ S x x := fun s => n1 (bare_pad H (by omega) s)
  have i0 := h.bare H lo hi n0
  obtain ⟨u1,v1,s1⟩ := cube_step H G h l i0.1 i0.2 n1
  have g1 := left_grows (show 3 ≤ a by omega)
  obtain ⟨_,_,s2⟩ := cube_step H G (G.pad h l) (by omega) u1 v1 no
  rcases s1 with ⟨d,_,e⟩ | ⟨d1,p1,_⟩
  · exact ⟨d,e,by omega⟩
  · rcases s2 with ⟨_,_,p⟩ | ⟨_,_,n⟩
    · exact (p1 p).elim
    · exact (n d1).elim

omit H in
/-- A positive late gap continues forever. -/
lemma run_on (h : Nx S a b a' b') (l : M ≤ a) (pos : b < a') (j : ℕ) :
    Nx S (left^[j] a) (right^[j] b) (left^[j] a') (right^[j] b') ∧ M ≤ left^[j] a ∧
    Shape (right^[j] b) (left^[j] a') := by
  induction j with
  | zero => exact ⟨h,l,(G.shape h l).resolve_left (by omega)⟩
  | succ j ih =>
    obtain ⟨n,m,s⟩ := ih
    have n' := G.pad n m
    have g := left_grows (show 3 ≤ left^[j] a by have := n.1.1; omega)
    simp only [Function.iterate_succ_apply']
    exact ⟨n',by omega,(G.shape n' (by omega)).resolve_left (by have := (kinds s).2.1; omega)⟩

omit H in
/-- Along the chain of a gap 1221 the path of its middle stays on the even site of the double, and
at every even time the next side is opposite. -/
theorem follow (h : Nx S a b a' b') (l : M ≤ a) (pos : b < a') (d : IsD b) :
    ∀ i, ev (b+2) i = even (right^[i] b) ∧ (IsD (right^[i] b) ↔ i%2 = 0) := by
  intro i
  induction i with
  | zero => exact ⟨by show start (b+2) = even b; unfold start even; omega,fun _ => rfl,fun _ => d⟩
  | succ i ih =>
    obtain ⟨e,f⟩ := ih
    have s := (run_on G h l pos i).2.2
    have s' := (run_on G h l pos (i+1)).2.2
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at s'
    obtain ⟨p,-,q,r⟩ := gap_even s s'
    rw [Function.iterate_succ_apply']
    refine ⟨by show 2*(P (ev (b+2) i)/2) = _; rw [e,p],fun w => ?_,fun w => ?_⟩
    · by_contra n
      exact q (f.mpr (by omega)) w
    · exact r fun w' => by have := f.mp w'; omega

omit H in
theorem opposite_sides (h : Nx S a b a' b') (l : M ≤ a) (pos : b < a') (d : IsD b) (i : ℕ) :
    side (b+2) (2*i) ≠ side (b+2) (2*i+1) := by
  have F := follow G h l pos d
  have s := (run_on G h l pos (2*i)).2.2
  have s' := (run_on G h l pos (2*i+1)).2.2
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at s'
  have := (gap_even s s').2.1 ((F (2*i)).2.mpr (by omega))
  unfold side
  rw [(F (2*i)).1,(F (2*i+1)).1,Function.iterate_succ_apply']
  exact this

/-- The two tests, for a relation with the gap classification. -/
theorem second_sum : ∃ N, ∀ x ≥ N, (¬ Mid x ∨ ∃ i, side x (2*i) = side x (2*i+1)) →
    S (P (P x)) (P (P x)) := by
  obtain ⟨N,hN⟩ := G.between
  refine ⟨N,fun x hx t => ?_⟩
  by_contra no
  obtain ⟨a,b,a',b',h,l,lo,hi⟩ := hN x hx
  obtain ⟨d,rfl,pos⟩ := middle H G h l lo hi.le no
  rcases t with t | ⟨i,t⟩
  · refine t ⟨by omega,?_,?_⟩
    · rw [show b+2-1 = b+1 by omega]; exact two_at (b+2) rfl (by have := d.1; have := d.2.1; omega)
    · exact two_at (b+3) rfl (by have := d.2; omega)
  · exact opposite_sides G h l pos d i t

end

section
variable (A : ¬ Supply 3 3) (H : Sup S) (G : Good S M)
include A H G

/-- If the second image of every late cut has supply, then no late positive gap is left. -/
theorem no_gaps (h : ∃ N, ∀ x ≥ N, S (P (P x)) (P (P x))) :
    ∃ N, ∀ a b a' b', Nx S a b a' b' → N ≤ a → a' ≤ b := by
  obtain ⟨N,hN⟩ := h
  refine ⟨M+N,fun a b a' b' n l => ?_⟩
  by_contra! pos
  -- the middle of a gap 1221 fails two steps later
  have key {a b a' b' : ℕ} (n : Nx S a b a' b') (l : M+N ≤ a) (pos : b < a') (d : IsD b) :
      False := by
    have C : Nx S (left (left a)) (right (right b)) (left (left a')) (right (right b')) ∧
        M ≤ left (left a) ∧ Shape (right (right b)) (left (left a')) :=
      run_on G n (by omega) pos 2
    have s : Shape b a' := (run_on G n (by omega) pos 0).2.2
    have g := (kinds s).2.2
    have a4 := n.1.1
    have ab := n.1.2.1
    have p1 := le_P (b+2)
    have p2 := le_P (P (b+2))
    have r : right b = P b+1 := rfl
    have r' : right (right b) = P (right b)+1 := rfl
    have w : right (right b) < P (P (b+2)) ∧ P (P (b+2)) < right (right b)+4 := by
      rw [show P (b+2) = right b+2 by have := d.2.1; omega]
      rcases g with ⟨_,_,g⟩ | ⟨_,_,g⟩ | ⟨g,_⟩ | ⟨g,_⟩
      · have := g.2.1; omega
      · have := g.2.1; omega
      · exact (not_DX d g).elim
      · exact (not_DY d g).elim
    have q := (kinds C.2.2).1
    exact C.1.cut H A le_rfl w.1 (by omega) (by omega) (hN (b+2) (by omega))
  have s : Shape b a' := (run_on G n (by omega) pos 0).2.2
  have g := left_grows (show 3 ≤ a by have := n.1.1; omega)
  obtain ⟨-,e,o⟩ := kinds s
  rcases o with ⟨d,_⟩ | ⟨d,_⟩ | ⟨_,_,d⟩ | ⟨_,_,d⟩
  · exact key n l pos d
  · exact key n l pos d
  · exact key (G.pad n (by omega)) (by omega) (by omega) d
  · exact key (G.pad n (by omega)) (by omega) (by omega) d

omit A H G in
/-- Maximal intervals that start before K end before some T. -/
lemma ends (K : ℕ) : ∃ T, ∀ a b, Mx S a b → a ≤ K → b ≤ T := by
  induction K with
  | zero => exact ⟨0,fun a b h l => absurd h.1 (by omega)⟩
  | succ K ih =>
    obtain ⟨T,hT⟩ := ih
    by_cases e : ∃ b, Mx S (K+1) b
    · obtain ⟨c,hc⟩ := e
      refine ⟨max T c,fun a b h l => ?_⟩
      rcases Nat.lt_or_ge K a with w | w
      · obtain rfl : a = K+1 := by omega
        rw [h.first hc]; exact le_max_right _ _
      · exact (hT a b h w).trans (le_max_left _ _)
    · refine ⟨T,fun a b h l => hT a b h ?_⟩
      by_contra! w
      obtain rfl : a = K+1 := by omega
      exact e ⟨b,h⟩

/-- The central 22 of 212212: its second prefix sum returns. -/
theorem central (R : Rows S B) : ∃ N, ∀ x ≥ N,
    seg x (x+6) = [true,false,true,true,false,true] → S (P (P (x+3))) (P (P (x+3))) := by
  obtain ⟨N,hN⟩ := G.between
  obtain ⟨Z,hZ⟩ := roots A H R
  obtain ⟨T,hT⟩ := ends (S := S) (Z+left M)
  refine ⟨N+T+1,fun x hx w => ?_⟩
  by_contra no
  obtain ⟨a,b,a',b',h,l,lo,hi⟩ := hN (x+3) (by omega)
  obtain ⟨d,e,pos⟩ := middle H G h l lo hi.le no
  have big : Z+left M < a := by
    by_contra! g
    have := hT a b h.1 g
    omega
  obtain rfl : b = x+1 := by omega
  obtain ⟨c,y,c',y',n,e1,e2,e3,e4⟩ := h.parent A H hZ (by omega)
  have cM : M ≤ c := by
    by_contra! g
    have := P_mono g.le
    unfold left at e1 big
    omega
  have pos' : y < c' := by
    by_contra! g
    have := P_mono g
    unfold left at e3
    unfold right at e2
    omega
  have k0 : k x = true ∧ k (x+5) = true := by
    rw [seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),
      seg_cons (by omega),seg_cons (by omega)] at w
    simp only [List.cons.injEq] at w
    exact ⟨w.1,w.2.2.2.2.2.1⟩
  have ey : P y = x := by unfold right at e2; omega
  obtain ⟨-,-,g⟩ := kinds ((G.shape n cM).resolve_left (by omega))
  rw [e2] at g
  rcases g with ⟨_,_,g⟩ | ⟨_,_,g⟩ | ⟨g,_,_⟩ | ⟨g,_,_⟩
  · exact not_DX d g
  · exact not_DY d g
  · have t : k (P y+1) = k (P y) := (k_P_succ (val_two g.1)).trans (k_P _).symm
    rw [ey,k0.1,val_one (y := x+1) d.1] at t
    exact Bool.noConfusion t
  · have t : k (P (y+3)+1) = k (P (y+3)) :=
      (k_P_succ (two_at (y := y+3) (y+4) rfl (by have := g.2.2; omega))).trans (k_P _).symm
    rw [show P (y+3) = x+4 by have := g.2.2.1; omega,
      one_at (y := x+4) (x+5) rfl (by
        have d3 : P (x+4) = P (x+1)+5 := d.2.2.1
        have d4 : P (x+5) = P (x+1)+6 := d.2.2.2
        omega)] at t
    exact Bool.noConfusion (t.symm.trans k0.2)
end

/-! The statements of the note. -/

/-- First claim of even-double, under the row bound. -/
theorem even_double (R : Rows Strong B) :
    ∃ N, ∀ x ≥ N, (¬ Mid x ∨ ∃ i, side x (2*i) = side x (2*i+1)) →
      Strong (P (P x)) (P (P x)) := by
  by_cases A : Supply 3 3
  · obtain ⟨Z,h⟩ := all_late A 0
    exact ⟨Z,fun x hx _ => h _ _ (le_trans hx ((le_P x).trans (le_P _))) le_rfl le_rfl⟩
  · obtain ⟨M,G⟩ := good A sup_strong R
    exact second_sum sup_strong G

/-- The same under the count hypothesis of the note. -/
theorem even_double_count {L : NNReal}
    (h : liminf (fun n : ℕ => (F n : ENNReal)/n) atTop = L) :
    ∃ N, ∀ x ≥ N, (¬ Mid x ∨ ∃ i, side x (2*i) = side x (2*i+1)) →
      Strong (P (P x)) (P (P x)) := by
  obtain ⟨B,R⟩ := strong_rows h
  exact even_double R

/-- The central 22 in a late 212212. -/
theorem central_double (R : Rows Strong B) : ∃ N, ∀ x ≥ N,
    seg x (x+6) = [true,false,true,true,false,true] →
      Strong (P (P (x+3))) (P (P (x+3))) := by
  by_cases A : Supply 3 3
  · obtain ⟨Z,h⟩ := all_late A 0
    exact ⟨Z,fun x hx _ => h _ _ (by have := le_P (x+3); have := le_P (P (x+3)); omega)
      le_rfl le_rfl⟩
  · obtain ⟨M,G⟩ := good A sup_strong R
    exact central A sup_strong G R

/-- The conclusion for all late cuts would exclude every late positive gap. -/
theorem all_cuts (A : ¬ Supply 3 3) (R : Rows Strong B)
    (h : ∃ N, ∀ x ≥ N, Strong (P (P x)) (P (P x))) :
    ∃ N, ∀ a b a' b', Nx Strong a b a' b' → N ≤ a → a' ≤ b := by
  obtain ⟨M,G⟩ := good A sup_strong R
  exact no_gaps A sup_strong G h

#print axioms path
#print axioms even_double
#print axioms even_double_count
#print axioms central_double
#print axioms all_cuts
end Kol.Pairs
