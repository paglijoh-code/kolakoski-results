import GapParity

/-! gap-centres: the test at the 3h interior cuts of consecutive gaps 1221. -/
namespace Kol.Pairs
open List Function
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d e x y z r q n N M B i j u v L T K s g h p : ℕ} {β : Bool} {w m : List Bool}

/-- One of the 3h interior cuts of each late block has a later match elsewhere. -/
def Test (M h : ℕ) := ∀ p, ∃ U, ∀ u ≥ U, V M u → IsD u → ∃ i < h, ∃ r, 1 ≤ r ∧ r ≤ 3 ∧
  ∃ y > right^[2*i] u+r, phs p y = phs p (right^[2*i] u+r) ∧ ¬ ∃ e, V M e ∧ IsD e ∧ y = e+r

/-- At precision p, matches after Y to the cut at offset o all sit at offset o of a gap 1221. -/
def Forced (M p Y c o : ℕ) := ∀ y ≥ Y, phs p y = phs p (c+o) → ∃ e, V M e ∧ IsD e ∧ y = e+o

section
variable (G : Good Strong M)
include G

lemma two_right (h : V M c) (d : IsD c) : right^[2] (c+1) = right^[2] c+(if c.bodd then 1 else 2) ∧
    left^[2] (c+3) = right^[2] c+(if c.bodd then 2 else 3) := by
  have d0 := d
  obtain ⟨d1,_,_,d4⟩ := d
  have r : right c = P c+1 := rfl
  have a : right (c+1) = right c+1 := by unfold right; omega
  have b : left (c+3) = right c+3 := by unfold left; omega
  show right (right (c+1)) = right (right c)+_ ∧ left (left (c+3)) = right (right c)+_
  rw [a,b]
  have r0 : right (right c) = P (right c)+1 := rfl
  have r1 : right (right c+1) = P (right c+1)+1 := rfl
  have r3 : left (right c+3) = P (right c+3)-1 := rfl
  rcases (h.steps G d0).1 with ⟨p,x1,_,x3,_⟩ | ⟨p,x1,_,x3,_⟩
  · rw [show c.bodd = false by rw [par_two,p]; rfl]
    simp only [Bool.false_eq_true,ite_false]
    omega
  · rw [show c.bodd = true by rw [par_two,p]; rfl]
    simp only [ite_true]
    omega

variable (A : ¬ Supply 3 3)
include A

/-- A gap 1221 around ρ²(y) comes from offset 1, and one around λ²(y) from offset 3. -/
lemma pull_two (R : Rows Strong B) : ∃ Z, ∀ g ≥ Z, V M g → IsD g → ∀ y,
    (Ins g (right^[2] y) → ∃ e, V M e ∧ IsD e ∧ y = e+1) ∧
    (Ins g (left^[2] y) → ∃ e, V M e ∧ IsD e ∧ y = e+3) := by
  obtain ⟨Z,hZ⟩ := V.pull G A R
  have gen : ∀ g ≥ right Z, V M g → IsD g → ∀ y (f : ℕ → ℕ), (∀ t, f t = left t ∨ f t = right t) →
      Ins g (f (f y)) → ∃ e, V M e ∧ IsD e ∧ right^[2] e = g ∧ Ins e y ∧ Ins (right e) (f y) := by
    intro g l v d y f hf i
    obtain ⟨e1,v1,rfl,i1⟩ := hZ g _ (by have := le_P Z; unfold right at l; omega) v i (f y)
      (Or.inr (hf _))
    have l1 : Z ≤ e1 := by
      by_contra! q
      have := P_strictMono q
      unfold right at l; omega
    obtain ⟨e,v0,rfl,i0⟩ := hZ e1 _ l1 v1 i1 y (Or.inr (hf _))
    exact ⟨e,v0,v0.back_two G d,rfl,i0,i1⟩
  refine ⟨right Z,fun g l v d y => ⟨fun i => ?_,fun i => ?_⟩⟩
  · obtain ⟨e,ve,de,rfl,i0,i1⟩ := gen g l v d y right (fun _ => Or.inr rfl) i
    refine ⟨e,ve,de,?_⟩
    have o : y = e+1 ∨ y = e+2 ∨ y = e+3 := by unfold Ins at i0; omega
    have d0 := de
    obtain ⟨d1,d2,d3,_⟩ := de
    have r : right e = P e+1 := rfl
    rcases o with rfl | rfl | rfl
    · rfl
    · exfalso
      have a : right (e+2) = right e+3 := by unfold right; omega
      change Ins (right (right e)) (right (right (e+2))) at i
      rw [a] at i
      have r0 : right (right e) = P (right e)+1 := rfl
      have r3 : right (right e+3) = P (right e+3)+1 := rfl
      unfold Ins at i
      rcases (ve.steps G d0).1 with ⟨_,_,_,x3,_⟩ | ⟨_,_,_,x3,_⟩ <;> omega
    · exfalso
      have a : right (e+3) = right e+5 := by unfold right; omega
      unfold Ins at i1; omega
  · obtain ⟨e,ve,de,rfl,i0,i1⟩ := gen g l v d y left (fun _ => Or.inl rfl) i
    refine ⟨e,ve,de,?_⟩
    have o : y = e+1 ∨ y = e+2 ∨ y = e+3 := by unfold Ins at i0; omega
    have d0 := de
    obtain ⟨d1,d2,d3,_⟩ := de
    have r : right e = P e+1 := rfl
    rcases o with rfl | rfl | rfl
    · exfalso
      have a : left (e+1) = P (e+1)-1 := rfl
      unfold Ins at i1; omega
    · exfalso
      have a : left (e+2) = right e+1 := by unfold left; omega
      change Ins (right (right e)) (left (left (e+2))) at i
      rw [a] at i
      have r0 : right (right e) = P (right e)+1 := rfl
      have r3 : left (right e+1) = P (right e+1)-1 := rfl
      unfold Ins at i
      rcases (ve.steps G d0).1 with ⟨_,x1,_⟩ | ⟨_,x1,_⟩ <;> omega
    · rfl

/-- The centres of the ancestors of a centred cut are forced. -/
lemma force_two (R : Rows Strong B) (h : Centred M m) (n : ℕ) : ∃ Y, ∀ c ≥ 4, V M c → IsD c →
    phs m.length (right^[2*n] c+2) = m → Forced M (m.length+2*n) Y c 2 := by
  obtain ⟨Z,hZ⟩ := two_back G A R
  induction n with
  | zero =>
    obtain ⟨Y,hY⟩ := h
    exact ⟨Y,fun c _ _ _ e y l q => hY y l (q.trans e)⟩
  | succ n ih =>
    obtain ⟨Y,hY⟩ := ih
    refine ⟨Y+Z+4,fun c lc v d e y l q => ?_⟩
    have a := le_P y
    have b := le_P (c+2)
    have q' : phs (m.length+2*n) (side' c.bodd (P y)) = phs (m.length+2*n) (right^[2] c+2) := by
      rw [← (centre_two G v d).2]
      exact bits_side (by omega) (by omega) (bits_P (n := m.length+2*n+1) q)
    have ge : y ≤ side' c.bodd (P y) := a.trans (side_ge (by omega))
    have cg := right_far' c 2
    obtain ⟨g,vg,dg,p⟩ := hY (right^[2] c) (by omega) (v.iter G 2) (v.steps G d).2.2 (by
      rw [← iterate_add_apply,show 2*n+2 = 2*(n+1) by omega]; exact e) _ (by omega) q'
    obtain ⟨e0,v0,_,_,o⟩ := hZ g y c.bodd (by omega) vg (by rw [p]; unfold Ins; omega)
    rcases o with ⟨d0,q0⟩ | ⟨_,_,q0⟩
    · exact ⟨e0,v0,d0,q0⟩
    · exfalso
      rw [p] at q0
      revert q0
      cases c.bodd <;> simp [off]

/-- A cut that returns to its own offset until a certain digit takes it to the centre is
forced as well. -/
lemma force_side (R : Rows Strong B) (h : Centred M m) (f : ℕ → ℕ) (o : ℕ) (τ : Bool)
    (hge : ∀ y ≥ 3, y ≤ f y)
    (hbits : ∀ p x y, 3 ≤ x → 3 ≤ y → phs (p+2) y = phs (p+2) x → phs p (f y) = phs p (f x))
    (hstep : ∀ c, V M c → IsD c → f (c+o) = right^[2] c+(if c.bodd = τ then 2 else o))
    (hpull : ∃ Z, ∀ g ≥ Z, V M g → IsD g → ∀ y, Ins g (f y) → ∃ e, V M e ∧ IsD e ∧ y = e+o)
    (o1 : 1 ≤ o) (o3 : o ≤ 3) (n : ℕ) :
    ∃ Y, ∀ c ≥ 4, V M c → IsD c → (∃ i < n, (right^[2*i] c).bodd = τ) →
      phs m.length (right^[2*n] c+2) = m → Forced M (m.length+2*n) Y c o := by
  obtain ⟨Z,hZ⟩ := hpull
  induction n with
  | zero => exact ⟨0,fun c _ _ _ ⟨i,hi,_⟩ => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨Y,hY⟩ := ih
    obtain ⟨Y2,h2⟩ := force_two G A R h n
    refine ⟨Y+Y2+Z+4,fun c lc v d ⟨i,hi,di⟩ e y l q => ?_⟩
    have ge := hge y (by omega)
    have cg := right_far' c 2
    have q' := hbits (m.length+2*n) (c+o) y (by omega) (by omega) q
    rw [hstep c v d] at q'
    have e' : phs m.length (right^[2*n] (right^[2] c)+2) = m := by
      rw [← iterate_add_apply,show 2*n+2 = 2*(n+1) by omega]; exact e
    have v2 := v.iter G 2
    have d2 := (v.steps G d).2.2
    have hit : ∃ g, V M g ∧ IsD g ∧ Ins g (f y) ∧ f y ≤ g+3 := by
      by_cases t : c.bodd = τ
      · rw [ite_eq_left t] at q'
        obtain ⟨g,vg,dg,p⟩ := h2 _ (by omega) v2 d2 e' _ (by omega) q'
        exact ⟨g,vg,dg,by unfold Ins; omega,by omega⟩
      · rw [ite_eq_right t] at q'
        obtain ⟨g,vg,dg,p⟩ := hY _ (by omega) v2 d2 (by
          cases i with
          | zero => exact (t di).elim
          | succ i =>
            refine ⟨i,by omega,?_⟩
            rw [← iterate_add_apply]; exact di) e' _ (by omega) q'
        exact ⟨g,vg,dg,by unfold Ins; omega,by omega⟩
    obtain ⟨g,vg,dg,ig,lg⟩ := hit
    exact hZ g (by omega) vg dg y ig

/-- All three interior cuts are forced, once enough later digits are available. -/
theorem force_all (R : Rows Strong B) (h : Centred M m) : ∃ S, ∀ n ≥ S, ∃ Y, ∀ c ≥ 4, V M c →
    IsD c → phs m.length (right^[2*n] c+2) = m → ∀ r, 1 ≤ r → r ≤ 3 →
      Forced M (m.length+2*n) Y c r := by
  obtain ⟨S,hS⟩ := V.digits G A
  obtain ⟨Z,hZ⟩ := pull_two G A R
  refine ⟨S,fun n ln => ?_⟩
  obtain ⟨Y2,h2⟩ := force_two G A R h n
  obtain ⟨Y1,h1⟩ := force_side G A R h (right^[2]) 1 false (fun y _ => by
      have := right_far' y 2; omega) (fun p x y hx hy e => bits_right hx hy 2 e)
    (fun c v d => by
      rw [(two_right G v d).1]
      cases c.bodd <;> simp)
    ⟨Z,fun g l v d y => (hZ g l v d y).1⟩ le_rfl (by omega) n
  obtain ⟨Y3,h3⟩ := force_side G A R h (left^[2]) 3 true (fun y hy => by
      have := left_iter_ge hy 2; omega) (fun p x y hx hy e => bits_left hx hy 2 e)
    (fun c v d => by
      rw [(two_right G v d).2])
    ⟨Z,fun g l v d y => (hZ g l v d y).2⟩ (by omega) le_rfl n
  refine ⟨Y1+Y2+Y3,fun c lc v d e r r1 r3 y ly q => ?_⟩
  obtain ⟨i,hi,di⟩ := hS c v d false
  obtain ⟨i',hi',di'⟩ := hS c v d true
  have o : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases o with rfl | rfl | rfl
  · exact h1 c (by omega) v d ⟨i,by omega,di⟩ e y (by omega) q
  · exact h2 c (by omega) v d e y (by omega) q
  · exact h3 c (by omega) v d ⟨i',by omega,di'⟩ e y (by omega) q

/-- The test of the note. -/
theorem three_cuts (R : Rows Strong B) (h1 : 1 ≤ h) :
    (∀ w m, Recur w m → Deep w m) ↔ Test M h := by
  constructor
  · intro all p
    have fin := phs_range p
    have late : ∀ t : List Bool, ∃ U, ∀ x ≥ U, phs p x = t → Recur [] t := by
      intro t
      by_cases c : Recur [] t
      · exact ⟨0,fun _ _ _ => c⟩
      · unfold Recur at c
        push Not at c
        obtain ⟨N,hN⟩ := c
        refine ⟨N,fun x l e => (hN x l ⟨seg_self x,?_⟩).elim⟩
        rw [← e,length_phs]
    choose U hU using late
    refine ⟨fin.toFinset.sup U,fun u l v d => ⟨0,by omega,2,by omega,by omega,?_⟩⟩
    have mem := Finset.le_sup (f := U) (fin.mem_toFinset.2 ⟨u+2,rfl⟩)
    have rc := hU (phs p (u+2)) (u+2) (by omega) rfl
    obtain ⟨y,ly,r,_,far⟩ := deep_far G A (all _ _ rc) 0 (u+3)
    refine ⟨y,ly,?_,?_⟩
    · have := r.2
      rwa [length_phs] at this
    · rintro ⟨e,ve,_,o⟩
      have := far e ve
      simp only [List.length_nil] at this
      omega
  · intro t
    by_contra! no
    obtain ⟨w,m0,rc,nd⟩ := no
    obtain ⟨m,rm,cm⟩ := centred G A R rc nd
    obtain ⟨S,hS⟩ := force_all G A R cm
    choose! Y hY using hS
    let N := h+S
    obtain ⟨U,hU⟩ := t (m.length+2*N)
    let T := (Finset.range h).sup fun i => Y (N-i)
    obtain ⟨Z,hZ⟩ := V.backs A R (2*N) (U+T)
    obtain ⟨X,hX⟩ := cm
    obtain ⟨x,lx,_,px⟩ := rm (X+Z+2)
    obtain ⟨g,vg,dg,rfl⟩ := hX x (by omega) px
    obtain ⟨u,lu,vu,rfl⟩ := hZ g (by omega) vg
    have du := vu.back_even G N dg
    obtain ⟨i,hi,r,r1,r3,y,ly,ey,none⟩ := hU u (by omega) vu du
    have Yi : Y (N-i) ≤ T := Finset.le_sup (f := fun i => Y (N-i)) (Finset.mem_range.2 hi)
    have ge := right_far' u (2*i)
    have u4 : 4 ≤ u := by
      obtain ⟨_,_,_,hn,_⟩ := vu
      exact hn.1.1.trans hn.1.2.1
    refine none (hY (N-i) (by omega) (right^[2*i] u) (by omega) (vu.iter G _) (vu.even G du i) ?_
      r r1 r3 y (by omega) (truncBits (by omega) ey))
    rw [← iterate_add_apply,show 2*(N-i)+2*i = 2*N by omega]
    exact px

omit A G in
/-- If the test fails, one array of prefixes occurs in arbitrarily late blocks, and each of them
forces its offset at every late match. -/
theorem fixed_array (no : ¬ Test M h) : ∃ p, ∃ t : ℕ → ℕ → List Bool, ∃ U,
    (∀ N, ∃ u ≥ N, V M u ∧ IsD u ∧ ∀ i < h, ∀ r, 1 ≤ r → r ≤ 3 → phs p (right^[2*i] u+r) = t i r) ∧
    ∀ i < h, ∀ r, 1 ≤ r → r ≤ 3 → ∀ y ≥ U, phs p y = t i r → ∃ e, V M e ∧ IsD e ∧ y = e+r := by
  unfold Test at no
  push Not at no
  obtain ⟨p,hp⟩ := no
  let f : ℕ → Fin h → Fin 4 → {l : List Bool // l.length = p} := fun u i r =>
    ⟨phs p (right^[2*i.val] u+r.val),length_phs _ _⟩
  have : Finite {l : List Bool // l.length = p} := (List.finite_length_eq Bool p).to_subtype
  obtain ⟨t,ht⟩ := pigeon f (Set.toFinite _) hp
  obtain ⟨u0,_,⟨_,_,force⟩,e0⟩ := ht 0
  have val : ∀ u, f u = t → ∀ i < h, ∀ r, 1 ≤ r → r ≤ 3 →
      phs p (right^[2*i] u+r) = phs p (right^[2*i] u0+r) := by
    intro u e i hi r _ r3
    have := congrFun (congrFun (e.trans e0.symm) ⟨i,hi⟩) ⟨r,by omega⟩
    exact congrArg Subtype.val this
  refine ⟨p,fun i r => phs p (right^[2*i] u0+r),
    (Finset.range h).sup (fun i => right^[2*i] u0+4),fun N => ?_,fun i hi r r1 r3 y ly e => ?_⟩
  · obtain ⟨u,l,⟨v,d,_⟩,e⟩ := ht N
    exact ⟨u,l,v,d,val u e⟩
  · have b := Finset.le_sup (f := fun i => right^[2*i] u0+4) (Finset.mem_range.2 hi)
    exact force i hi r r1 r3 y (by omega) e
end

/-- Any one of the three interior prefixes of a gap 1221 determines the other two. -/
theorem same_stage (hd : IsD d) (he : IsD e) (p : ℕ) :
    (phs p (d+1) = phs p (e+1) ↔ phs p (d+2) = phs p (e+2)) ∧
    (phs p (d+2) = phs p (e+2) ↔ phs p (d+3) = phs p (e+3)) := by
  obtain ⟨_,a,b,_⟩ := letters_D hd
  obtain ⟨_,a',b',_⟩ := letters_D he
  exact ⟨(Dek.phs_step_iff (j := d+1) (i := e+1) (a.trans a'.symm)).symm,
    (Dek.phs_step_iff (j := d+2) (i := e+2) (b.trans b'.symm)).symm⟩

#print axioms three_cuts
#print axioms fixed_array
#print axioms same_stage
end Kol.Pairs
