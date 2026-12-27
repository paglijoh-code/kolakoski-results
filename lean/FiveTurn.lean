import FiveSite
import RankPlace
import KolakoskiCore.DZLR

/-! five-cycle-gaps: the designated site and the forced arrows. -/
namespace Kol.Pairs.Five
open List Function
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Kol.TailTwo
variable {a b c d e x y z r q n m N M B i j u v t s : ℕ} {w : List Bool}

lemma lft_end (i : ℕ) : ∃ p, lft (i+1) = p ++ [false,true] := by
  change ∃ p, (lft i).length.bodd :: (Kol.E (!(lft i).length.bodd) (lft i) ++ [true]) = _
  rcases List.eq_nil_or_concat' (lft i) with h | ⟨w,x,h⟩
  · rw [h]; exact ⟨[],rfl⟩
  · obtain ⟨p,hp⟩ := DZ.Cy.E_snoc_last (!(lft i).length.bodd) x w
    have b : ((!(lft i).length.bodd) ^^ w.length.bodd) = false := by
      have l : (lft i).length = w.length+1 := by rw [h,length_append]; rfl
      rw [l,Nat.bodd_succ]; cases w.length.bodd <;> rfl
    rw [b,← h] at hp
    rw [hp]
    exact ⟨(lft i).length.bodd :: p,by simp⟩

lemma rgt_start (i : ℕ) : ∃ p, rgt (i+1) = true :: false :: p := by
  change ∃ p, true :: (Kol.E false (rgt i) ++ [(rgt i).length.bodd]) = _
  cases h : rgt i with
  | nil => exact ⟨[],rfl⟩
  | cons x w =>
    obtain ⟨p,hp⟩ := DZ.Cy.E_cons_head false x w
    rw [hp]; exact ⟨_,rfl⟩

/-- The nine local letters around the five, read off a late occurrence. -/
lemma Oc.letters (o : Oc (i+1) u) : 2 ≤ u ∧ k (u-2) = false ∧ k (u-1) = true ∧
    k (u+5) = true ∧ k (u+6) = false ∧
    [k u,k (u+1),k (u+2),k (u+3),k (u+4)] = five (i+1) := by
  obtain ⟨p,hp⟩ := lft_end i
  obtain ⟨p',hp'⟩ := rgt_start i
  have l := congrArg List.length hp
  have l' := congrArg List.length hp'
  rw [length_append] at l
  change _ = p.length+2 at l
  change _ = p'.length+2 at l'
  have lp : (p ++ [false,true]).length = p.length+2 := length_append
  have lp' : (true :: false :: p').length = p'.length+2 := rfl
  have r := o.room
  have h := o.left
  have h' := o.right
  have h5 := o.mid
  rw [hp,show u = u-1+1 by omega,seg_snoc (by omega),show u-1 = u-2+1 by omega,
    seg_snoc (by omega),append_assoc] at h
  have h := (append_inj_right' h rfl)
  rw [hp',seg_cons (by omega),seg_cons (by omega)] at h'
  rw [seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),
    seg_cons (by omega),show u+5 = u+1+1+1+1+1 by omega,seg_self] at h5
  simp only [singleton_append,List.cons.injEq,and_true] at h h'
  have c : u-2+1 = u-1 := by omega
  rw [c] at h
  exact ⟨by omega,h.1,h.2,h'.1,h'.2.1,h5⟩

lemma sum_of (h : k x = false) : P (x+1) = P x+1 := by rw [P_succ,h]; rfl
lemma sum_of' (h : k x = true) : P (x+1) = P x+2 := by rw [P_succ,h]; rfl

/-- The nine letters as prefix sums, 11221 case. -/
lemma sums_even (o : Oc (i+1) u) (p : (i+1).bodd = false) : 2 ≤ u ∧
    P (u-1) = P (u-2)+1 ∧ P u = P (u-1)+2 ∧ P (u+1) = P u+1 ∧ P (u+2) = P (u+1)+1 ∧
    P (u+3) = P (u+2)+2 ∧ P (u+4) = P (u+3)+2 ∧ P (u+5) = P (u+4)+1 ∧
    P (u+6) = P (u+5)+2 ∧ P (u+7) = P (u+6)+1 := by
  obtain ⟨u2,a,b,c,d,h⟩ := o.letters
  unfold five at h
  rw [p] at h
  simp only [Bool.false_eq_true,ite_false,List.cons.injEq,and_true] at h
  have a := sum_of a
  have b := sum_of' b
  rw [show u-2+1 = u-1 by omega] at a
  rw [show u-1+1 = u by omega] at b
  exact ⟨u2,a,b,sum_of h.1,sum_of h.2.1,sum_of' h.2.2.1,sum_of' h.2.2.2.1,sum_of h.2.2.2.2,
    sum_of' c,sum_of d⟩

/-- The nine letters as prefix sums, 12211 case. -/
lemma sums_odd (o : Oc (i+1) u) (p : (i+1).bodd = true) : 2 ≤ u ∧
    P (u-1) = P (u-2)+1 ∧ P u = P (u-1)+2 ∧ P (u+1) = P u+1 ∧ P (u+2) = P (u+1)+2 ∧
    P (u+3) = P (u+2)+2 ∧ P (u+4) = P (u+3)+1 ∧ P (u+5) = P (u+4)+1 ∧
    P (u+6) = P (u+5)+2 ∧ P (u+7) = P (u+6)+1 := by
  obtain ⟨u2,a,b,c,d,h⟩ := o.letters
  unfold five at h
  rw [p] at h
  simp only [ite_true,List.cons.injEq,and_true] at h
  have a := sum_of a
  have b := sum_of' b
  rw [show u-2+1 = u-1 by omega] at a
  rw [show u-1+1 = u by omega] at b
  exact ⟨u2,a,b,sum_of h.1,sum_of' h.2.1,sum_of' h.2.2.1,sum_of h.2.2.2.1,sum_of h.2.2.2.2,
    sum_of' c,sum_of d⟩

section
variable (G : Good Strong M)
include G

/-- A gap is D, or X at an even cut, or Y at an odd cut. -/
lemma types (v : V M e) : IsD e ∨ (IsX e ∧ e%2 = 0) ∨ (IsY e ∧ e%2 = 1) := by
  rcases (kinds (v.shape G)).2.2 with ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,p,_⟩ | ⟨d,p,_⟩
  · exact Or.inl d
  · exact Or.inl d
  · exact Or.inr (Or.inl ⟨d,p⟩)
  · exact Or.inr (Or.inr ⟨d,p⟩)

lemma only_even (o : Oc (i+1) u) (p : (i+1).bodd = false) (ev : u%2 = 0) (u3 : 3 ≤ u) (v : V M e)
    (l : e < u+5) (h : u < e+4) : e = u+1 ∧ IsD e := by
  have s := sums_even o p
  have ty := types G v
  unfold IsD IsX IsY at *
  have c : e = u-3 ∨ e = u-2 ∨ e = u-1 ∨ e = u ∨ e = u+1 ∨ e = u+2 ∨ e = u+3 ∨ e = u+4 := by
    omega
  rcases c with q | q | q | q | q | q | q | q
  · have c1 : P (e+1) = P (u-2) := congrArg P (by omega)
    have c2 : P (e+2) = P (u-1) := congrArg P (by omega)
    have c3 : P (e+3) = P (u) := congrArg P (by omega)
    have c4 : P (e+4) = P (u+1) := congrArg P (by omega)
    omega
  · have c0 : P e = P (u-2) := congrArg P (by omega)
    have c1 : P (e+1) = P (u-1) := congrArg P (by omega)
    have c2 : P (e+2) = P (u) := congrArg P (by omega)
    have c3 : P (e+3) = P (u+1) := congrArg P (by omega)
    have c4 : P (e+4) = P (u+2) := congrArg P (by omega)
    omega
  · have c0 : P e = P (u-1) := congrArg P (by omega)
    have c1 : P (e+1) = P (u) := congrArg P (by omega)
    have c2 : P (e+2) = P (u+1) := congrArg P (by omega)
    have c3 : P (e+3) = P (u+2) := congrArg P (by omega)
    have c4 : P (e+4) = P (u+3) := congrArg P (by omega)
    omega
  · have c0 : P e = P (u) := congrArg P (by omega)
    have c1 : P (e+1) = P (u+1) := congrArg P (by omega)
    have c2 : P (e+2) = P (u+2) := congrArg P (by omega)
    have c3 : P (e+3) = P (u+3) := congrArg P (by omega)
    have c4 : P (e+4) = P (u+4) := congrArg P (by omega)
    omega
  · have c0 : P e = P (u+1) := congrArg P (by omega)
    have c1 : P (e+1) = P (u+2) := congrArg P (by omega)
    have c2 : P (e+2) = P (u+3) := congrArg P (by omega)
    have c3 : P (e+3) = P (u+4) := congrArg P (by omega)
    have c4 : P (e+4) = P (u+5) := congrArg P (by omega)
    omega
  · have c0 : P e = P (u+2) := congrArg P (by omega)
    have c1 : P (e+1) = P (u+3) := congrArg P (by omega)
    have c2 : P (e+2) = P (u+4) := congrArg P (by omega)
    have c3 : P (e+3) = P (u+5) := congrArg P (by omega)
    have c4 : P (e+4) = P (u+6) := congrArg P (by omega)
    omega
  · have c0 : P e = P (u+3) := congrArg P (by omega)
    have c1 : P (e+1) = P (u+4) := congrArg P (by omega)
    have c2 : P (e+2) = P (u+5) := congrArg P (by omega)
    have c3 : P (e+3) = P (u+6) := congrArg P (by omega)
    have c4 : P (e+4) = P (u+7) := congrArg P (by omega)
    omega
  · have c0 : P e = P (u+4) := congrArg P (by omega)
    have c1 : P (e+1) = P (u+5) := congrArg P (by omega)
    have c2 : P (e+2) = P (u+6) := congrArg P (by omega)
    have c3 : P (e+3) = P (u+7) := congrArg P (by omega)
    omega

lemma only_odd (o : Oc (i+1) u) (p : (i+1).bodd = true) (ev : u%2 = 0) (u3 : 3 ≤ u) (v : V M e)
    (l : e < u+5) (h : u < e+4) : e = u ∧ IsD e := by
  have s := sums_odd o p
  have ty := types G v
  unfold IsD IsX IsY at *
  have c : e = u-3 ∨ e = u-2 ∨ e = u-1 ∨ e = u ∨ e = u+1 ∨ e = u+2 ∨ e = u+3 ∨ e = u+4 := by
    omega
  rcases c with q | q | q | q | q | q | q | q
  · have c1 : P (e+1) = P (u-2) := congrArg P (by omega)
    have c2 : P (e+2) = P (u-1) := congrArg P (by omega)
    have c3 : P (e+3) = P (u) := congrArg P (by omega)
    have c4 : P (e+4) = P (u+1) := congrArg P (by omega)
    omega
  · have c0 : P e = P (u-2) := congrArg P (by omega)
    have c1 : P (e+1) = P (u-1) := congrArg P (by omega)
    have c2 : P (e+2) = P (u) := congrArg P (by omega)
    have c3 : P (e+3) = P (u+1) := congrArg P (by omega)
    have c4 : P (e+4) = P (u+2) := congrArg P (by omega)
    omega
  · have c0 : P e = P (u-1) := congrArg P (by omega)
    have c1 : P (e+1) = P (u) := congrArg P (by omega)
    have c2 : P (e+2) = P (u+1) := congrArg P (by omega)
    have c3 : P (e+3) = P (u+2) := congrArg P (by omega)
    have c4 : P (e+4) = P (u+3) := congrArg P (by omega)
    omega
  · have c0 : P e = P (u) := congrArg P (by omega)
    have c1 : P (e+1) = P (u+1) := congrArg P (by omega)
    have c2 : P (e+2) = P (u+2) := congrArg P (by omega)
    have c3 : P (e+3) = P (u+3) := congrArg P (by omega)
    have c4 : P (e+4) = P (u+4) := congrArg P (by omega)
    omega
  · have c0 : P e = P (u+1) := congrArg P (by omega)
    have c1 : P (e+1) = P (u+2) := congrArg P (by omega)
    have c2 : P (e+2) = P (u+3) := congrArg P (by omega)
    have c3 : P (e+3) = P (u+4) := congrArg P (by omega)
    have c4 : P (e+4) = P (u+5) := congrArg P (by omega)
    omega
  · have c0 : P e = P (u+2) := congrArg P (by omega)
    have c1 : P (e+1) = P (u+3) := congrArg P (by omega)
    have c2 : P (e+2) = P (u+4) := congrArg P (by omega)
    have c3 : P (e+3) = P (u+5) := congrArg P (by omega)
    have c4 : P (e+4) = P (u+6) := congrArg P (by omega)
    omega
  · have c0 : P e = P (u+3) := congrArg P (by omega)
    have c1 : P (e+1) = P (u+4) := congrArg P (by omega)
    have c2 : P (e+2) = P (u+5) := congrArg P (by omega)
    have c3 : P (e+3) = P (u+6) := congrArg P (by omega)
    have c4 : P (e+4) = P (u+7) := congrArg P (by omega)
    omega
  · have c0 : P e = P (u+4) := congrArg P (by omega)
    have c1 : P (e+1) = P (u+5) := congrArg P (by omega)
    have c2 : P (e+2) = P (u+6) := congrArg P (by omega)
    have c3 : P (e+3) = P (u+7) := congrArg P (by omega)
    omega

/-- The last column of the table: predecessor, gap and successor. -/
theorem arrows (A : ¬ Supply 3 3) (R : Rows Strong B) (no : ¬ Often (mark (i+1+1))) :
    ∃ N, ∀ u ≥ N, Oc (i+1) u → ∀ e, V M e → e < u+5 → u < e+4 →
      IsD e ∧ ∃ c, V M c ∧ right c = e ∧
        if (i+1).bodd then e = u ∧ IsY c ∧ IsX (right e)
        else e = u+1 ∧ IsX c ∧ IsY (right e) := by
  obtain ⟨N,hN⟩ := even_late no
  obtain ⟨Z,hZ⟩ := V.back A R
  refine ⟨N+Z+8,fun u l o e v lo hi => ?_⟩
  have ev := hN u (by omega) o
  obtain ⟨c,vc,rfl⟩ := hZ e (by omega) v
  have cp := le_P c
  have c1 : 1 ≤ c := by
    by_contra! q
    have : c = 0 := by omega
    subst this
    have : ReturnGaps.right 0 = 1 := by decide
    omega
  have notD : IsD (right c) → ¬ IsD c := by
    intro d d'
    rcases (vc.steps G d').1 with ⟨_,h⟩ | ⟨_,h⟩ <;> unfold IsD at d <;>
      [unfold IsX at h; unfold IsY at h] <;> omega
  have ed := vc.edge G
  have ls := o.letters
  cases p : (i+1).bodd with
  | false =>
    obtain ⟨h,d⟩ := only_even G o p ev (by omega) v lo hi
    refine ⟨d,c,vc,rfl,?_⟩
    rw [ite_eq_right Bool.false_ne_true]
    have f : k u = false := by
      have := ls.2.2.2.2.2
      unfold five at this; rw [p] at this
      exact (List.cons.inj this).1
    have g : c.bodd = false := by
      rw [← k_P c,← f]; congr 1
      have : ReturnGaps.right c = P c+1 := rfl
      omega
    have g : c%2 = 0 := by rw [Nat.mod_two_of_bodd,g]; rfl
    refine ⟨h,?_,?_⟩
    · rcases types G vc with q | q | q
      · exact absurd q (notD d)
      · exact q.1
      · omega
    · rcases (v.steps G d).1 with ⟨q,_⟩ | ⟨_,q⟩
      · omega
      · exact q
  | true =>
    obtain ⟨h,d⟩ := only_odd G o p ev (by omega) v lo hi
    refine ⟨d,c,vc,rfl,?_⟩
    rw [ite_eq_left rfl]
    have f : k (u+4) = false := by
      have := ls.2.2.2.2.2
      unfold five at this; rw [p] at this
      simp only [ite_true,List.cons.injEq,and_true] at this
      exact this.2.2.2.2
    have g : (c+4).bodd = true := by
      have a := SQ.k_pred_P (i := c+4) (by omega)
      have : ReturnGaps.left (c+4) = P (c+4)-1 := rfl
      rw [show P (c+4)-1 = u+4 by omega,f] at a
      revert a; cases (c+4).bodd <;> decide
    have g : c%2 = 1 := by
      have := Nat.mod_two_of_bodd (c+4)
      rw [g] at this
      change (c+4)%2 = 1 at this; omega
    refine ⟨h,?_,?_⟩
    · rcases types G vc with q | q | q
      · exact absurd q (notD d)
      · omega
      · exact q.1
    · rcases (v.steps G d).1 with ⟨_,q⟩ | ⟨q,_⟩
      · exact q
      · omega
end

/-- Cut before the designated 1: the first site of 11221 or the last of 12211. -/
def spot (t u : ℕ) := if t.bodd then u+4 else u

/-- The designated 1 has strong supply at every sufficiently late occurrence. -/
theorem designated (R : Rows Strong B) (no : ¬ Often (mark (i+1+1))) :
    ∃ N, ∀ u ≥ N, Oc (i+1) u → Strong (spot (i+1) u) (spot (i+1) u+1) := by
  by_cases S : Supply 3 3
  · obtain ⟨Z,hZ⟩ := all_late S 1
    refine ⟨Z,fun u l _ => hZ _ _ ?_ (Nat.le_succ _) le_rfl⟩
    unfold spot; split <;> omega
  obtain ⟨M,G⟩ := good S sup_strong R
  obtain ⟨N,hN⟩ := even_late no
  obtain ⟨Z,hZ⟩ := bad_inside S R G 1
  obtain ⟨Y,hY⟩ := V.at_fail G
  refine ⟨N+Z+Y+3,fun u l o => ?_⟩
  have su : u ≤ spot (i+1) u := by unfold spot; split <;> omega
  by_contra h
  obtain ⟨x,x1,x2,xb⟩ := hZ _ _ (by omega) (Nat.le_succ _) le_rfl h
  obtain ⟨e,v,i1,i2⟩ := hY x (by omega) xb
  have ev := hN u (by omega) o
  unfold spot at x1 x2
  cases p : (i+1).bodd with
  | false =>
    rw [p,ite_eq_right Bool.false_ne_true] at x1 x2
    have := only_even G o p ev (by omega) v (by omega) (by omega)
    omega
  | true =>
    rw [p,ite_eq_left rfl] at x1 x2
    have := only_odd G o p ev (by omega) v (by omega) (by omega)
    omega

lemma dec (b2 : 2 ≤ b) (q : ℕ) : ∀ r y, 1 ≤ y → At r 2 (right^[q] b) y →
    ∃ c, 1 ≤ c ∧ left^[q] c = y ∧ At (r+q) 2 b c := by
  induction q with
  | zero => intro r y h a; exact ⟨y,h,rfl,a⟩
  | succ q ih =>
    intro r y _ a
    have g : 2 ≤ right^[q] b := b2.trans (right_ge b q)
    have a : At r (left 2) (right (right^[q] b)) y := by
      rwa [iterate_succ_apply'] at a
    obtain ⟨c,c1,ec,a'⟩ := unpad_at (by decide) g a
    obtain ⟨d,d1,ed,a''⟩ := ih (r+1) c c1 a'
    exact ⟨d,d1,by rw [iterate_succ_apply',ed,ec],by rwa [show r+(q+1) = r+1+q by omega]⟩

/-- A recurrent tail supplies every interval from cut 2 on. -/
theorem tail_strong (h : TailRec) (a2 : 2 ≤ a) (ab : a ≤ b) : Strong a b := by
  intro q N
  have b2 := a2.trans ab
  have g : 2 ≤ right^[q] b := b2.trans (right_ge b q)
  obtain ⟨u,v,l,uv,w⟩ := h 2 (right^[q] b) le_rfl g (left^[q] (N+b+3))
  have len := congrArg List.length w
  rw [length_seg,length_seg] at len
  have u1 := left_iter_ge (show 3 ≤ N+b+3 by omega) q
  have a0 : At 0 2 (right^[q] b) u := ⟨by rw [show u+(right^[q] b-2) = v by omega]; exact w,rfl⟩
  obtain ⟨c,c1,e,p⟩ := dec b2 q 0 u (by omega) a0
  have cN : N+b+3 ≤ c := by
    by_contra! s
    have t := left_iter_mono le_rfl (show 3 < N+b+3 by omega) q
    rcases le_total 3 c with c3 | c3
    · have := left_iter_mono c3 s q
      omega
    · have m := (show Monotone left from fun _ _ h => Kol.Place.left_mono h).iterate q c3
      omega
  have p := p.sub (x := a) (z := b) a2 ab le_rfl
  rw [Nat.zero_add] at p
  refine ⟨c-2,by omega,(shift_at ab (c-2) (by omega)).2 ?_⟩
  rwa [show a+(c-2) = c+(a-2) by omega]

/-- Under the row bound alone some recurrent word of the family has the designated supply. -/
theorem some_word (R : Rows Strong B) : ∃ t ≥ 1, Often (mark t) ∧
    ∃ N, ∀ u ≥ N, Oc t u → Strong (spot t u) (spot t u+1) := by
  by_cases h : TailRec
  · refine ⟨1,le_rfl,first_often,2,fun u l _ => tail_strong h ?_ (Nat.le_succ _)⟩
    unfold spot; split <;> omega
  · obtain ⟨t,t1,o,m⟩ := last_word h
    obtain ⟨i,rfl⟩ : ∃ i, t = i+1 := ⟨t-1,by omega⟩
    exact ⟨_,t1,o,designated R (m _ (Nat.lt_succ_self _))⟩

#print axioms last_word
#print axioms arrows
#print axioms designated
#print axioms some_word
end Kol.Pairs.Five
#print axioms Kol.Pairs.Five.tail_strong
