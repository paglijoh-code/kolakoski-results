import WmTail

/-!
# structure/self-reading-model, 4.4: the balance of 1 and 2 (Theorem 1 (d))
-/

namespace Kol.Wm
open Finset

variable {D j1 : ℕ} {X : St} {p : Par}

open Classical in
/-- The number of boundaries in [y, y'). -/
noncomputable def nB (X : St) (y y' : ℕ) : ℕ := #{z ∈ Ico y y' | X.B z}

open Classical in
/-- The number of changed letters in [y, y'). -/
noncomputable def ch (W : ℕ → Bool) (y y' : ℕ) : ℕ := #{z ∈ Ico y y' | W z ≠ raw W z}

lemma nB_add {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) : nB X a c = nB X a b+nB X b c := by
  classical
  unfold nB
  rw [← Ico_union_Ico_eq_Ico h h',filter_union,card_union_of_disjoint]
  exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive a b c)

lemma nB_le (a b : ℕ) : nB X a b ≤ b-a := by
  classical
  unfold nB; exact (card_filter_le _ _).trans (by rw [Nat.card_Ico])

lemma nB_pos {a b : ℕ} (h : X.B a) (l : a < b) : 1 ≤ nB X a b := by
  classical
  exact card_pos.2 ⟨a,mem_filter.2 ⟨mem_Ico.2 ⟨le_rfl,l⟩,h⟩⟩

/-- Two words of the same length: #2 − #1 changes by at most two for each change. -/
lemma d_ws_diff (W W' : ℕ → Bool) (a n : ℕ) :
    |d (ws W a n)-d (ws W' a n)| ≤ 2*(∑ i ∈ range n, if W (a+i) = W' (a+i) then 0 else 1) := by
  induction n with
  | zero => simp [ws]
  | succ n ih =>
    rw [ws_succ,ws_succ,d_app,d_app,sum_range_succ]
    have : |d [W (a+n)]-d [W' (a+n)]| ≤ 2*(if W (a+n) = W' (a+n) then 0 else 1) := by
      cases W (a+n) <;> cases W' (a+n) <;> decide
    have := abs_add_le (d (ws W a n)-d (ws W' a n)) (d [W (a+n)]-d [W' (a+n)])
    rw [show d (ws W a n)+d [W (a+n)]-(d (ws W' a n)+d [W' (a+n)]) =
      d (ws W a n)-d (ws W' a n)+(d [W (a+n)]-d [W' (a+n)]) by ring]
    linarith

/-- One step below: #2 − #1 of the expansion changes by at most one for each change. -/
lemma dE_ws_diff (c : Bool) (W W' : ℕ → Bool) (a n : ℕ) :
    |d (E c (ws W a n))-d (E c (ws W' a n))| ≤ ∑ i ∈ range n, if W (a+i) = W' (a+i) then 0 else 1 := by
  induction n with
  | zero => simp [ws]
  | succ n ih =>
    rw [ws_succ,ws_succ,E_append,E_append,ws_length,ws_length,d_app,d_app,sum_range_succ]
    have : ∀ e, |d (E e [W (a+n)])-d (E e [W' (a+n)])| ≤ (if W (a+n) = W' (a+n) then 0 else 1) := by
      intro e
      cases W (a+n) <;> cases W' (a+n) <;> cases e <;> decide
    have := this (c ^^ n.bodd)
    have := abs_add_le (d (E c (ws W a n))-d (E c (ws W' a n)))
      (d (E (c ^^ n.bodd) [W (a+n)])-d (E (c ^^ n.bodd) [W' (a+n)]))
    rw [show d (E c (ws W a n))+d (E (c ^^ n.bodd) [W (a+n)])-
      (d (E c (ws W' a n))+d (E (c ^^ n.bodd) [W' (a+n)])) =
      d (E c (ws W a n))-d (E c (ws W' a n))+
      (d (E (c ^^ n.bodd) [W (a+n)])-d (E (c ^^ n.bodd) [W' (a+n)])) by ring]
    linarith

lemma ch_sum (W : ℕ → Bool) (a n : ℕ) :
    ((ch W a (a+n) : ℕ) : ℤ) = ∑ i ∈ range n, if W (a+i) = raw W (a+i) then 0 else 1 := by
  classical
  unfold ch
  rw [card_filter,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  by_cases c : W (a+i) = raw W (a+i) <;> simp [c]

lemma ws_split (W : ℕ → Bool) {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) :
    ws W a (c-a) = ws W a (b-a)++ws W b (c-b) := by
  rw [show c-a = (b-a)+(c-b) by omega,ws_add,Nat.add_sub_cancel' h]

/-- #2 − #1 in [x, y). -/
def dd (W : ℕ → Bool) (x y : ℕ) : ℤ := d (ws W x (y-x))

lemma dd_add (W : ℕ → Bool) {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) : dd W a c = dd W a b+dd W b c := by
  unfold dd; rw [ws_split W h h',d_app]

lemma dd_le (W : ℕ → Bool) (a b : ℕ) : |dd W a b| ≤ (b-a : ℕ) := by
  unfold dd
  have : ∀ w : List Bool, |d w| ≤ w.length := by
    intro w
    have := w.count_le_length (a := true)
    rw [BD.d_eq,abs_le]; constructor <;> omega
  simpa only [ws_length] using this (ws W a (b-a))

section
variable (h : Full p X)
include h

lemma Full.big (z : ℕ) : z < A X.W (z+1) := by have := (h.pre 0).1.A_ge (z+1); omega

lemma Full.nxg {z : ℕ} (hz : 384 ≤ z) : ∃ b b', Nx X.B b b' ∧ 384 ≤ b ∧ b ≤ z ∧ z < b' := by
  obtain ⟨j,a,b⟩ := h.lev' z (by omega)
  obtain ⟨b,b',k,k1,k2,k3,-⟩ := (h.pre j).nx le_rfl a b
  refine ⟨b,b',k,?_,k2,k3⟩
  by_contra f
  exact k.2.2.2 384 (by omega) (by omega) (((h.pre 0).1.b 384 le_rfl).2 (Or.inr rfl))

lemma Full.blkg {b : ℕ} (hb : X.B b) (h0 : 384 ≤ b) : ∃ b' s, Nx X.B b b' ∧ Blk X.W (X.β b) b b' s := by
  obtain ⟨b',s,k,-,hs⟩ := (h.pre b).blk_at hb h0 (h.big b)
  exact ⟨b',s,k,hs⟩

lemma Full.even {b : ℕ} (hb : X.B b) : b.bodd = false := (h.pre b).even hb (h.big b).le
lemma Full.sum_even {b : ℕ} (hb : X.B b) : (PW X.W b).bodd = false := (h.pre b).sum_even hb (h.big b).le

/-- P maps boundaries to boundaries. -/
lemma Full.im {b : ℕ} (hb : X.B b) (h0 : 256 ≤ b) : X.B (PW X.W b) := by
  obtain ⟨j,a,c⟩ := h.lev' b h0
  exact ((h.pre (j+1)).2 j (by omega)).im b hb a c.le

/-- At most 41 letters are changed for each boundary. -/
lemma Full.ch_le {y y' : ℕ} (hy : X.B y) (h0 : 384 ≤ y) : ch X.W y y' ≤ 41*nB X y y' := by
  classical
  have bl : ∀ b, ∃ b' s, X.B b → 384 ≤ b → Nx X.B b b' ∧ Blk X.W (X.β b) b b' s := by
    intro b
    by_cases c : X.B b ∧ 384 ≤ b
    · obtain ⟨b',s,k⟩ := h.blkg c.1 c.2; exact ⟨b',s,fun _ _ => k⟩
    · exact ⟨0,0,fun a b => absurd ⟨a,b⟩ c⟩
  choose e s hes using bl
  have ch : ∀ z, ∃ b c, y ≤ z → X.W z ≠ raw X.W z → X.B b ∧ y ≤ b ∧ b ≤ z ∧ c < 41 ∧
      b+22 ≤ s b ∧ s b+21 ≤ e b ∧
      ((z < b+21 ∧ c = z-b) ∨ (s b ≤ z ∧ z < s b+9 ∧ c = 21+(z-s b)) ∨
        (z < e b ∧ e b ≤ z+11 ∧ c = 30+(e b-1-z))) := by
    intro z
    by_cases c : y ≤ z ∧ X.W z ≠ raw X.W z
    swap
    · exact ⟨0,0,fun a b => absurd ⟨a,b⟩ c⟩
    obtain ⟨c1,z3⟩ := c
    obtain ⟨b,b',k,k1,k2,k3⟩ := h.nxg (h0.trans c1)
    obtain ⟨k',hs⟩ := hes b k.1 k1
    have s1 := hs.s1; have s2 := hs.s2
    have k5 : y ≤ b := by
      by_contra f; exact k.2.2.2 y (by omega) (by omega) hy
    have k4 : z < e b := by
      by_contra f; exact k.2.2.2 (e b) k'.2.2.1 (by omega) k'.2.1
    by_cases d1 : z < b+21
    · exact ⟨b,z-b,fun _ _ => ⟨k.1,k5,k2,by omega,s1,s2,Or.inl ⟨d1,rfl⟩⟩⟩
    by_cases d2 : s b ≤ z ∧ z < s b+9
    · exact ⟨b,21+(z-s b),fun _ _ => ⟨k.1,k5,k2,by omega,s1,s2,Or.inr (Or.inl ⟨d2.1,d2.2,rfl⟩)⟩⟩
    have d3 : e b ≤ z+11 := by
      by_contra f
      exact z3 (hs.same z (by omega) (by omega) (by omega))
    exact ⟨b,30+(e b-1-z),fun _ _ => ⟨k.1,k5,k2,by omega,s1,s2,Or.inr (Or.inr ⟨k4,d3,rfl⟩)⟩⟩
  choose b c hz using ch
  have : #{z ∈ Ico y y' | X.W z ≠ raw X.W z} ≤ #({b ∈ Ico y y' | X.B b} ×ˢ range 41) := by
    refine card_le_card_of_injOn (fun p => (b p,c p)) (fun p hp => ?_) fun p hp q hq ee => ?_
    · obtain ⟨p1,p2⟩ := mem_filter.1 hp
      obtain ⟨p1,p3⟩ := mem_Ico.1 p1
      obtain ⟨a2,a3,a4,a5,-⟩ := hz p p1 p2
      exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_Ico.2 ⟨a3,a4.trans_lt p3⟩,a2⟩,mem_range.2 a5⟩)
    · obtain ⟨p1,p2⟩ := mem_filter.1 hp
      obtain ⟨-,-,a4,-,a5,a6,a7⟩ := hz p (mem_Ico.1 p1).1 p2
      obtain ⟨q1,q2⟩ := mem_filter.1 hq
      obtain ⟨-,-,c4,-,c5,c6,c7⟩ := hz q (mem_Ico.1 q1).1 q2
      simp only [Prod.mk.injEq] at ee
      obtain ⟨e1,e2⟩ := ee
      rw [← e1] at c4 c5 c6 c7
      omega
  rw [card_product,card_range] at this
  unfold Wm.ch nB; omega

/-- (5) for one block. -/
lemma Full.five_one {b b' : ℕ} (k : Nx X.B b b') (h0 : 384 ≤ b) :
    |dd X.W (it X.W 2 b) (it X.W 2 b')| ≤ 254+41*nB X (it X.W 1 b) (it X.W 1 b')+
      82*nB X (it X.W 2 b) (it X.W 2 b') := by
  obtain ⟨b'',s,k',hs⟩ := h.blkg k.1 h0
  obtain rfl : b'' = b' := by
    rcases Nat.lt_trichotomy b'' b' with q | q | q
    · exact absurd k'.2.1 (k.2.2.2 b'' k'.2.2.1 q)
    · exact q
    · exact absurd k.2.1 (k'.2.2.2 b' k.2.2.1 q)
  have l : b < b'' := k.2.2.1
  have b1 := h.im k.1 (by omega)
  have g0 : b+(b''-b) = b'' := by omega
  have o1 := le_PW (W := X.W) b
  change |dd X.W (PW X.W (PW X.W b)) (PW X.W (PW X.W b''))| ≤
    254+41*nB X (PW X.W b) (PW X.W b'')+82*nB X (PW X.W (PW X.W b)) (PW X.W (PW X.W b''))
  have e1 : E false (ws X.W b (b''-b)) = ws (raw X.W) (PW X.W b) (PW X.W b''-PW X.W b) := by
    have := E_ws (W := X.W) b (b''-b)
    have v := valsum_ws (W := X.W) b (b''-b)
    rw [h.even k.1] at this
    rw [g0] at v
    rw [this,v,Nat.add_sub_cancel_left]
  set c := PW X.W b
  set c' := PW X.W b''
  have cl : c ≤ c' := (PW_strict l).le
  have e2 : E false (ws X.W c (c'-c)) = ws (raw X.W) (PW X.W c) (PW X.W c'-PW X.W c) := by
    have := E_ws (W := X.W) c (c'-c)
    have v := valsum_ws (W := X.W) c (c'-c)
    rw [h.even b1] at this
    rw [show c+(c'-c) = c' by omega] at v
    rw [this,v,Nat.add_sub_cancel_left]
  have o2 := le_PW (W := X.W) c
  have cl2 : PW X.W c ≤ PW X.W c' := PW_strict.monotone cl
  have x1 := dE_ws_diff false X.W (raw X.W) c (c'-c)
  have x2 := d_ws_diff X.W (raw X.W) (PW X.W c) (PW X.W c'-PW X.W c)
  rw [← ch_sum,show c+(c'-c) = c' by omega,← e1] at x1
  rw [← ch_sum,show PW X.W c+(PW X.W c'-PW X.W c) = PW X.W c' by omega,← e2] at x2
  have x3 := hs.bal
  unfold G at x3
  have y1 := h.ch_le (y' := c') b1 (by omega)
  have y2 := h.ch_le (y' := PW X.W c') (h.im b1 (by omega)) (by omega)
  unfold dd
  rw [abs_le] at *
  zify at y1 y2
  constructor <;> omega

lemma Full.nB_im {b b' : ℕ} (h0 : 256 ≤ b) : nB X b b' ≤ nB X (it X.W 1 b) (it X.W 1 b') := by
  classical
  refine card_le_card_of_injOn (PW X.W) (fun z hz => ?_) (PW_strict.injective.injOn)
  obtain ⟨z1,z2⟩ := mem_filter.1 hz
  obtain ⟨z1,z3⟩ := mem_Ico.1 z1
  exact mem_coe.2 (mem_filter.2 ⟨mem_Ico.2 ⟨PW_strict.monotone z1,PW_strict z3⟩,h.im z2 (h0.trans z1)⟩)

/-- (5): between images of boundaries. -/
theorem Full.five {b b' : ℕ} (hb : X.B b) (h0 : 384 ≤ b) (hb' : X.B b') (l : b ≤ b') :
    |dd X.W (it X.W 2 b) (it X.W 2 b')| ≤ 377*nB X (it X.W 2 b) (it X.W 2 b') := by
  have key : |dd X.W (it X.W 2 b) (it X.W 2 b')| ≤ 254*nB X b b'+41*nB X (it X.W 1 b) (it X.W 1 b')+
      82*nB X (it X.W 2 b) (it X.W 2 b') := by
    induction b' using Nat.strong_induction_on with
    | _ b' ih =>
      rcases l.eq_or_lt with rfl | l
      · have : dd X.W (it X.W 2 b) (it X.W 2 b) = 0 := by unfold dd; rw [Nat.sub_self]; rfl
        rw [this,abs_zero]; positivity
      obtain ⟨c,c',k,k1,k2⟩ := h.nxg (z := b'-1) (by omega)
      have q1 : c' = b' := by
        have : ¬ b' < c' := fun f => k.2.2.2 b' (by omega) f hb'
        omega
      subst q1
      have q2 : b ≤ c := by
        by_contra f
        exact k.2.2.2 b (by omega) l hb
      have i1 := ih c (by omega) k.1 q2
      have i2 := h.five_one k k1
      have m := fun i => (it_strict (W := X.W) i).monotone
      rw [dd_add X.W (m 2 q2) (m 2 k.2.2.1.le),nB_add q2 k.2.2.1.le,nB_add (m 1 q2) (m 1 k.2.2.1.le),
        nB_add (m 2 q2) (m 2 k.2.2.1.le)]
      have i3 := nB_pos k.1 k.2.2.1
      have := abs_add_le (dd X.W (it X.W 2 b) (it X.W 2 c)) (dd X.W (it X.W 2 c) (it X.W 2 c'))
      push_cast
      zify at i3
      linarith
  have a1 := h.nB_im (b' := b') (by omega : 256 ≤ b)
  have a2 := h.nB_im (b := it X.W 1 b) (b' := it X.W 1 b') ((by omega : 256 ≤ b).trans (le_it _ _))
  rw [← it_add,← it_add] at a2
  zify at a1 a2
  change _ ≤ ((nB X (it X.W 2 b) (it X.W 2 b') : ℕ) : ℤ) at a2
  linarith

/-- (5) between any two places. -/
theorem Full.five' {m x y : ℕ} (hx : it X.W 2 384 ≤ x) (l : x ≤ y) (hy : y < A X.W (m+1)) :
    |dd X.W x y| ≤ 377*nB X x y+1520*(m+2)^(7*(p.E+1)+41) := by
  have loc : ∀ z, it X.W 2 384 ≤ z → z < A X.W (m+1) → ∃ b, X.B b ∧ 384 ≤ b ∧ it X.W 2 b ≤ z ∧
      z ≤ it X.W 2 b+4*(m+2)^(7*(p.E+1)+41) ∧ ∀ c, X.B c → it X.W 2 c ≤ z → c ≤ b := by
    intro z h1 h2
    set v := up X.W (up X.W z) with hv
    obtain ⟨u1,u2⟩ := up_spec (W := X.W) z
    obtain ⟨v1,v2⟩ := up_spec (W := X.W) (up X.W z)
    rw [← hv] at v1 v2
    have a1 : it X.W 2 v ≤ z := (PW_strict.monotone v1).trans u1
    have a2 : z < it X.W 2 (v+1) := u2.trans_le (PW_strict.monotone v2)
    have a3 : 384 ≤ v := by
      have := (it_strict (W := X.W) 2).lt_iff_lt.1 (h1.trans_lt a2)
      omega
    obtain ⟨b,b',k,k1,k2,k3⟩ := h.nxg a3
    obtain ⟨j,j1,j2⟩ := h.lev' b (by omega)
    have hj : j ≤ m := by
      by_contra f
      have := A_mono X.W (show m+1 ≤ j by omega)
      have := le_it (W := X.W) 2 b
      have := (it_strict (W := X.W) 2).monotone k2
      omega
    have hb' : b' ≤ A X.W (j+1) := by
      by_contra f
      exact k.2.2.2 _ j2 (by omega) ((h.pre j).bA le_rfl)
    have sz := ((h.pre j).size le_rfl k j1 hb').2
    have j0 : 1 ≤ j := by
      by_contra f
      obtain rfl : j = 0 := by omega
      have := (h.pre 0).1.A1
      rw [zero_add] at j2; omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' j0
    have sz2 : b' ≤ b+(m+2)^(7*(p.E+1)+41) := by
      refine sz.trans (Nat.add_le_add_left ((hi_le (p := p) i).trans ?_) _)
      exact Nat.pow_le_pow_left (by omega) _
    have di := (it_dist (W := X.W) k.2.2.1.le 2).2
    have mm := (it_strict (W := X.W) 2).monotone (show v+1 ≤ b' from k3)
    refine ⟨b,k.1,k1,((it_strict 2).monotone k2).trans a1,?_,fun c hc hcz => ?_⟩
    · have := (it_strict (W := X.W) 2).monotone k.2.2.1.le
      omega
    · by_contra f
      have := (it_strict (W := X.W) 2).lt_iff_lt.1 (hcz.trans_lt a2)
      exact k.2.2.2 c (by omega) (by omega) hc
  obtain ⟨b,b1,b2,b3,b4,b5⟩ := loc x hx (l.trans_lt hy)
  obtain ⟨c,c1,c2,c3,c4,c5⟩ := loc y (hx.trans l) hy
  have bc : b ≤ c := c5 b b1 (b3.trans l)
  have g := h.five b1 b2 c1 bc
  set w := (m+2)^(7*(p.E+1)+41)
  have m2 := (it_strict (W := X.W) 2).monotone bc
  set u := it X.W 2 b
  set u' := it X.W 2 c
  have e1 := dd_add X.W b3 l
  have e2 := dd_add X.W m2 c3
  have n1 := nB_add (X := X) b3 l
  have n2 := nB_add (X := X) m2 c3
  have o1 := nB_le (X := X) u x
  have o2 := dd_le X.W u x
  have o3 := dd_le X.W u' y
  rw [abs_le] at *
  zify at n1 n2 o1
  have o4 : ((x-u : ℕ) : ℤ) ≤ 4*w := by zify [b3]; zify at b4; linarith
  have o5 : ((y-u' : ℕ) : ℤ) ≤ 4*w := by zify [c3]; zify at c4; linarith
  have hw : (((m:ℤ)+2)^(7*(p.E+1)+41)) = (w:ℤ) := by simp only [w]; push_cast; rfl
  rw [hw]
  have : (0:ℤ) ≤ nB X u' y := by positivity
  constructor <;> linarith

end

end Kol.Wm
