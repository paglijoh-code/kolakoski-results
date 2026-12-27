import GapThree

/-! simultaneous-losses: an ancestor gap at which the precision jumps. -/
namespace Kol.Pairs
open List Function
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d e x y z r q n N M B i j u v w L T K s g h p : ℕ} {wd m : List Bool}

/-- Finitely many parities along ρ determine the history. -/
lemma itin (r : ℕ) : ∀ x y, (∀ s < r, (right^[s] x).bodd = (right^[s] y).bodd) →
    phs r x = phs r y := by
  induction r with
  | zero => intro x y _; rfl
  | succ r ih =>
    intro x y h
    have e : x.bodd = y.bodd := h 0 (Nat.succ_pos r)
    have q := ih (right x) (right y) fun s hs => by
      rw [← iterate_succ_apply,← iterate_succ_apply]
      exact h (s+1) (by omega)
    have l : k (P x) = k (P y) := by rw [k_P,k_P,e]
    rw [phs_succ,phs_succ,e,(Dek.phs_step_iff l).mp q]

lemma itin_par (hx : 3 ≤ x) (hy : 3 ≤ y) (h : phs r y = phs r x) (sr : s < r) :
    (right^[s] y).bodd = (right^[s] x).bodd := by
  have e := bits_right (r := 1) hx hy s (truncBits (show 1+s ≤ r by omega) h)
  change [_] = [_] at e
  exact (List.cons.inj e).1

lemma itin_par' (hx : 3 ≤ x) (hy : 3 ≤ y) (h : phs r y = phs r x) (sr : s < r) :
    (left^[s] y).bodd = (left^[s] x).bodd := by
  have e := bits_left (r := 1) hx hy s (truncBits (show 1+s ≤ r by omega) h)
  change [_] = [_] at e
  exact (List.cons.inj e).1

/-- Every late record at a fixed precision and length recurs. -/
lemma late_far (p L : ℕ) : ∃ Z, ∀ x ≥ Z, Far p x (x+L) := by
  by_contra! no
  have fin : (Set.range fun x => (seg x (x+L),phs p x)).Finite := by
    refine ((List.finite_length_eq Bool L).prod (List.finite_length_eq Bool p)).subset ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨(length_seg _ _).trans (Nat.add_sub_cancel_left _ _),length_phs _ _⟩
  obtain ⟨t,ht⟩ := pigeon _ fin no
  obtain ⟨x,_,f,e⟩ := ht 0
  refine f fun N => ?_
  obtain ⟨y,l,_,e'⟩ := ht N
  have q := Prod.ext_iff.1 (e'.trans e.symm)
  exact ⟨y,l,⟨by rw [Nat.add_sub_cancel_left]; exact q.1,q.2⟩⟩

lemma strong_of_far (ab : a ≤ b) (h : ∀ r, Far r a b) : Strong a b := by
  intro q N
  obtain ⟨c,l,p⟩ := h q (a+N+1)
  exact ⟨c-a,by omega,(shift_at ab _ (by omega)).2 (by
    rwa [Nat.add_sub_cancel' (show a ≤ c by omega)])⟩

lemma Strong.far (h : Strong a b) (ab : a ≤ b) (r : ℕ) : Far r a b := by
  intro N
  obtain ⟨d,l,s⟩ := h r N
  exact ⟨a+d,by omega,(shift_at ab d s.pos).1 s⟩

lemma seg_D' (h : IsD b) : seg b (b+4) = [false,true,true,false] := by
  obtain ⟨p,q,r,s⟩ := letters_D h
  show seg b (b+1+1+1+1) = _
  rw [seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_self]
  exact congrArg₂ _ p (congrArg₂ _ q (congrArg₂ _ r (congrArg₂ _ s rfl)))

/-- Two gaps 1221 with equal initial parities along ρ are copies. -/
lemma at_D (d : IsD u) (e : IsD y) (h : phs r y = phs r u) : At r u (u+4) y :=
  ⟨by rw [Nat.add_sub_cancel_left,seg_D' d,seg_D' e],h⟩

lemma Forced.mono (h : Forced M p y c i) (l : p ≤ q) : Forced M q y c i :=
  fun z lz e => h z lz (truncBits l e)

section
variable (G : Good Strong M)
include G

lemma V.foot (v : V M c) (j : ℕ) : left^[j] (c+4) = right^[j] c+4 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply',iterate_succ_apply',ih]; exact (v.iter G j).edge G

/-- The next gap 1221 lies in the second pad of the present one. -/
lemma far_next (v : V M w) (w4 : 3 ≤ w) (f : Far (r+2) w (w+4)) :
    Far r (right^[2] w) (right^[2] w+4) := by
  have g := (full_far w4 (Nat.le_add_right w 4) 2 r).2 f
  refine g.sub (pads_le le_rfl 2) (Nat.le_add_right _ _) ?_
  rw [← v.foot G 2]
  exact pads_le le_rfl 2

/-- Forced centres make the last precision of a gap 1221 even. -/
lemma even_top (v : V M g) (d : IsD g) (g4 : 4 ≤ g) (Fc : Forced M p y g 2) (pa : p ≤ 2*b+1)
    (f : Far (2*b+1) g (g+4)) : Far (2*b+2) g (g+4) := by
  intro N
  obtain ⟨c,l,t⟩ := f (N+y+4)
  have t2 := (t.sub (x := g+2) (z := g+2) (by omega) le_rfl (by omega)).bits
  rw [Nat.add_sub_cancel_left] at t2
  obtain ⟨e,ve,de,o⟩ := (Fc.mono pa) (c+2) (by omega) t2
  obtain rfl : c = e := by omega
  refine ⟨c,by omega,at_D d de (itin _ _ _ fun s hs => ?_)⟩
  by_cases q : s < 2*b+1
  · exact itin_par (by omega) (by omega) t.bits q
  · obtain rfl : s = 2*b+1 := by omega
    rw [iterate_succ_apply',iterate_succ_apply',
      bodd_mod ((ve.iter G _).steps G (ve.even G de b)).2.1,
      bodd_mod ((v.iter G _).steps G (v.even G d b)).2.1]
    exact itin_par (by omega) (by omega) t.bits (by omega)

variable (A : ¬ Supply 3 3)
include A

/-- Late gaps whose ancestors have all three interior cuts forced. -/
lemma base (R : Rows Strong B) (hr : Recur wd m) (no : ¬ Deep wd m) : ∃ p, ∀ K, ∃ c ≥ K,
    V M c ∧ IsD c ∧ ∀ i u, 4 ≤ u → V M u → IsD u → right^[2*i] u = c → ∀ o, 1 ≤ o → o ≤ 3 →
      ∃ Y, Forced M (p+2*i) Y u o := by
  obtain ⟨m,rm,cm⟩ := centred G A R hr no
  obtain ⟨S,hS⟩ := force_all G A R cm
  refine ⟨m.length+2*S,fun K => ?_⟩
  obtain ⟨Z,hZ⟩ := V.backs A R (2*S) K
  obtain ⟨X,hX⟩ := cm
  obtain ⟨x,lx,_,px⟩ := rm (X+Z+2)
  obtain ⟨g,vg,dg,rfl⟩ := hX x (by omega) px
  obtain ⟨c,lc,vc,rfl⟩ := hZ g (by omega) vg
  refine ⟨c,lc,vc,vc.back_even G S dg,?_⟩
  rintro i u u4 vu du rfl o o1 o3
  obtain ⟨Y,hY⟩ := hS (S+i) (by omega)
  refine ⟨Y,?_⟩
  rw [show m.length+2*S+2*i = m.length+2*(S+i) by omega]
  refine hY u u4 vu du ?_ o o1 o3
  rw [show 2*(S+i) = 2*S+2*i by omega,iterate_add_apply]
  exact px

/-- The jump: a late gap 1221 recurring through exactly 2s bits, whose predecessor does not recur
through 2s+2 bits, with all three interior cuts forced. -/
theorem jump (R : Rows Strong B) (hr : Recur wd m) (no : ¬ Deep wd m) (K : ℕ) :
    ∃ u ≥ K, ∃ s ≥ K, V M u ∧ IsD u ∧ Far (2*s) u (u+4) ∧ ¬ Far (2*s+1) u (u+4) ∧
      (∀ o, 1 ≤ o → o ≤ 3 → ∃ Y, Forced M (2*s) Y u o) ∧
      ∃ w, 4 ≤ w ∧ V M w ∧ IsD w ∧ right^[2] w = u ∧ ¬ Far (2*s+2) w (w+4) := by
  classical
  obtain ⟨p,hp⟩ := base G A R hr no
  obtain ⟨Zb,hb⟩ := V.backs A R 2 4
  have nf : ∀ e, ∃ n, V M e → 4 ≤ e → ¬ Far n e (e+4) := by
    intro e
    by_contra! q
    obtain ⟨v,e4,_⟩ := q 0
    exact v.fail G A (y := e+4) (z := e) (by omega) (by omega) (by omega) e4
      (strong_of_far (Nat.le_add_right _ _) fun r => (q r).2.2)
  choose τ hτ using nf
  let K' := K+Zb+4
  let T := (Finset.range K').sup fun e => right^[τ e] e
  obtain ⟨Z1,h1⟩ := late_far (p+2*K) 4
  obtain ⟨g,lg,vg,dg,force⟩ := hp (T+Z1+K'+1)
  have ex : ∃ n, ¬ Far n g (g+4) := ⟨_,hτ g vg (by omega)⟩
  obtain ⟨a,ha⟩ : ∃ a, Nat.find ex = a+1 := by
    refine ⟨Nat.find ex-1,?_⟩
    have : Nat.find ex ≠ 0 := fun q => Nat.find_spec ex (by
      rw [q]; exact (h1 g (by omega)).weaken (Nat.zero_le _))
    omega
  have a1 : ¬ Far (a+1) g (g+4) := by rw [← ha]; exact Nat.find_spec ex
  have a0 : Far a g (g+4) := by
    by_contra q
    exact Nat.find_min ex (show a < Nat.find ex by omega) q
  have pa : p+2*K ≤ a := by
    by_contra! q
    exact a1 ((h1 g (by omega)).weaken (by omega))
  obtain ⟨b,rfl⟩ : ∃ b, a = 2*b := by
    rcases Nat.even_or_odd' a with ⟨b,o | o⟩
    · exact ⟨b,o⟩
    · exfalso
      subst o
      obtain ⟨Y,hY⟩ := force 0 g (by omega) vg dg rfl 2 (by omega) (by omega)
      exact a1 (even_top G vg dg (by omega) hY (by omega) a0)
  let Φ : ℕ → Prop := fun i => ∃ u, right^[2*i] u = g ∧ V M u ∧ IsD u ∧ 4 ≤ u ∧
    Far (2*b+2*i) u (u+4) ∧ ¬ Far (2*b+2*i+1) u (u+4)
  have p0 : Φ 0 := ⟨g,rfl,vg,dg,by omega,a0,a1⟩
  obtain ⟨i,hi,hn⟩ : ∃ i, Φ i ∧ ¬ Φ (i+1) := by
    by_contra! q
    have all : ∀ i, Φ i := fun i => by
      induction i with
      | zero => exact p0
      | succ i ih => exact q i ih
    obtain ⟨u,e,_⟩ := all (g+1)
    have := right_far' u (2*(g+1))
    omega
  obtain ⟨u,eu,vu,du,u4,f,nf⟩ := hi
  have lu : K' ≤ u := by
    by_contra! q
    have t : 2*b+2*i < τ u := by
      by_contra! q'
      exact hτ u vu u4 (f.weaken q')
    have le : right^[τ u] u ≤ T :=
      Finset.le_sup (f := fun e => right^[τ e] e) (Finset.mem_range.2 q)
    rw [show τ u = (τ u-2*i)+2*i by omega,iterate_add_apply,eu] at le
    have := right_far' g (τ u-2*i)
    omega
  obtain ⟨w,w4,vw,ew⟩ := hb u (by omega) vu
  have dw : IsD w := vw.back_two G (by rw [ew]; exact du)
  refine ⟨u,by omega,b+i,by omega,vu,du,?_,?_,?_,w,w4,vw,dw,ew,?_⟩
  · rw [show 2*(b+i) = 2*b+2*i by omega]; exact f
  · rw [show 2*(b+i) = 2*b+2*i by omega]; exact nf
  · intro o o1 o3
    obtain ⟨Y,hY⟩ := force i u u4 vu du eu o o1 o3
    exact ⟨Y,hY.mono (by omega)⟩
  · intro q
    refine hn ⟨w,?_,vw,dw,w4,?_,fun q' => nf ?_⟩
    · rw [show 2*(i+1) = 2*i+2 by omega,iterate_add_apply,ew,eu]
    · rw [show 2*b+2*(i+1) = 2*(b+i)+2 by omega]; exact q
    · rw [← ew]
      exact far_next G vw (by omega) (by
        rwa [show 2*b+2*i+1+2 = 2*b+2*(i+1)+1 by omega])
end

#print axioms jump
end Kol.Pairs
