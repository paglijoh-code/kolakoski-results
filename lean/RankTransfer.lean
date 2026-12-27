import RankPlace

/-! rank-transfer-at-splits: a finite split forces higher rank on long later runs of rows. -/
namespace Kol.Place
open Kol.OM Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Kol.Pairs Function
variable {a b c x y z i j k h q r s t d m n L N A B : ℕ} {V : List Bool}

/-- Two-return rank plus one (0 for a word that is not mixed). -/
noncomputable def rk (V : List Bool) : ℕ := by
  classical exact Nat.findGreatest (fun n => n = 0 ∨ InB (n-1) V) V.length

lemma lt_rk : s < rk V ↔ InB s V := by
  classical
  have e : rk V = Nat.findGreatest (fun n => n = 0 ∨ InB (n-1) V) V.length := by
    unfold rk; congr
  rw [e]
  constructor
  · intro h
    have := Nat.findGreatest_spec (P := fun n => n = 0 ∨ InB (n-1) V) (Nat.zero_le V.length)
      (Or.inl rfl)
    rcases this with g|g
    · omega
    · exact g.mono (by omega)
  · intro h
    exact Nat.le_findGreatest (P := fun n => n = 0 ∨ InB (n-1) V) h.length (Or.inr h)

/-- The row I_i. -/
def row (i : ℕ) := seg (Kol.u i) (Kol.u (i+1))

lemma u_succ (i : ℕ) : Kol.u (i+1) = P (Kol.u i) := iterate_succ_apply' _ _ _

lemma u_step (i : ℕ) : Kol.u i ≤ Kol.u (i+1) := by rw [u_succ]; exact le_P _

lemma two_rows (i : ℕ) : row i ++ row (i+1) = seg (Kol.u i) (Kol.u (i+2)) :=
  seg_append (u_step i) (u_step (i+1))

lemma sub_seg (l : A ≤ x) (h : x ≤ y) (r : y ≤ B) (g : InB s (seg x y)) : InB s (seg A B) := by
  rw [← seg_append (l.trans h) r,← seg_append l h]
  exact g.append _ _

/-- A return between two different starts, in terms of the marks. -/
lemma ret {U : List Bool} (ne : x ≠ y) (lx : A ≤ x) (ly : A ≤ y) (hx : x+n ≤ B) (hy : y+n ≤ B)
    (ux : seg x (x+n) = U) (uy : seg y (y+n) = U) : ∃ p q, p < q ∧ Occ U (seg A B) p ∧
      Occ U (seg A B) q ∧ (x.bodd ^^ y.bodd) =
        ((dv (slice (seg A B) p q)).1 ^^ (dv (slice (seg A B) p q)).2) ∧
      ((P x).bodd ^^ (P y).bodd) = (dv (slice (seg A B) p q)).1 := by
  have aux : ∀ {x y}, x < y → A ≤ x → y+n ≤ B → seg x (x+n) = U → seg y (y+n) = U →
      ∃ p q, p < q ∧ Occ U (seg A B) p ∧ Occ U (seg A B) q ∧ (x.bodd ^^ y.bodd) =
        ((dv (slice (seg A B) p q)).1 ^^ (dv (slice (seg A B) p q)).2) ∧
      ((P x).bodd ^^ (P y).bodd) = (dv (slice (seg A B) p q)).1 := by
    intro x y lt lx hy ux uy
    refine ⟨x-A,y-A,by omega,?_,?_,?_⟩
    · rw [← ux]; exact Strips.inside lx (by omega) (by omega)
    · rw [← uy]; exact Strips.inside (by omega) (by omega) hy
    · rw [Strips.portion lx lt.le (by omega)]
      obtain ⟨e,f⟩ := Strips.coords lt.le
      rw [← e,← f,← Bool.xor_assoc,← Bool.xor_assoc]
      simp
  rcases lt_or_gt_of_ne ne with l|l
  · exact aux l lx hy ux uy
  · obtain ⟨p,q,h1,h2,h3,h4,h5⟩ := aux l ly hx uy ux
    exact ⟨p,q,h1,h2,h3,by rw [Bool.xor_comm]; exact h4,by rw [Bool.xor_comm]; exact h5⟩

/-- Three starts of one word with three different two-bit marks raise the rank. -/
lemma three {U : List Bool} (h : InB r U) (lx : A ≤ x) (ly : A ≤ y) (lz : A ≤ z)
    (hx : x+n ≤ B) (hy : y+n ≤ B) (hz : z+n ≤ B)
    (ux : seg x (x+n) = U) (uy : seg y (y+n) = U) (uz : seg z (z+n) = U)
    (e1 : x.bodd = y.bodd) (e2 : (P x).bodd ≠ (P y).bodd) (e3 : x.bodd ≠ z.bodd) :
    InB (r+1) (seg A B) := by
  obtain ⟨p,q,pq,o1,o2,b1,b2⟩ := ret (by rintro rfl; exact e2 rfl) lx ly hx hy ux uy
  obtain ⟨p',q',pq',o3,o4,b3,-⟩ := ret (by rintro rfl; exact e3 rfl) lx lz hx hz ux uz
  refine ⟨U,p,q,U,p',q',pq,pq',h,h,o1,o2,o3,o4,?_⟩
  revert b1 b2 b3
  generalize dv (slice (seg A B) p q) = v
  generalize dv (slice (seg A B) p' q') = w
  revert e1 e2 e3
  generalize x.bodd = i
  generalize y.bodd = j
  generalize z.bodd = k
  generalize (P x).bodd = l
  generalize (P y).bodd = m
  obtain ⟨v1,v2⟩ := v
  obtain ⟨w1,w2⟩ := w
  unfold indep
  dsimp only
  revert i j k l m v1 v2 w1 w2
  decide

/-- Rows t-1 and t lie in both bands W_{t-1} and W_t. -/
lemma rows_in (n : ℕ) : left^[n+6] 3 ≤ Kol.u (n+6) ∧ left^[n+7] 3 ≤ Kol.u (n+6) ∧
    Kol.u (n+8) ≤ right^[n+6] 3 ∧ Kol.u (n+8) ≤ right^[n+7] 3 := by
  have lo : ∀ m, left^[m] 23 ≤ P^[m] 23 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      have := P_mono ih; unfold left at *; omega
  have hi : ∀ m, P^[m] 10 ≤ right^[m] 10 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      have := P_mono ih; unfold right at *; omega
  have e1 : left^[n+7] 3 = left^[n] 23 := by
    rw [iterate_add_apply]; congr 1
  have e2 : Kol.u (n+6) = P^[n] 23 := by
    unfold Kol.u; rw [iterate_add_apply]; congr 1
  have e3 : Kol.u (n+8) = P^[n+4] 10 := by
    unfold Kol.u; rw [show n+8 = n+4+4 by omega,iterate_add_apply]; congr 1
  have e4 : right^[n+6] 3 = right^[n+4] 10 := by
    rw [show n+6 = n+4+2 by omega,iterate_add_apply]; congr 1
  have a := lo n
  have b := hi (n+4)
  have s := band_step (n+6)
  rw [show n+6+1 = n+7 by omega] at s
  exact ⟨by omega,by omega,by omega,by omega⟩

lemma row_in (n : ℕ) : left^[n+2] 3 ≤ Kol.u (n+2) ∧ Kol.u (n+3) ≤ right^[n+2] 3 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have s1 : left^[n+2+1] 3 = P (left^[n+2] 3)-1 := iterate_succ_apply' _ _ _
    have s2 : right^[n+2+1] 3 = P (right^[n+2] 3)+1 := iterate_succ_apply' _ _ _
    have a := P_mono ih.1
    have b := P_mono ih.2
    rw [show n+1+2 = n+2+1 by omega,show n+1+3 = n+3+1 by omega,s1,s2,u_succ (n+2),u_succ (n+3)]
    omega

/-- One copy of a marked interval through any cut y ≥ 5 lies in some band. -/
lemma In.copy {i : ℕ} (hy : 5 ≤ y) (e : phs i y = phs i 3) (ab : a ≤ b)
    (l1 : left^[i] 3 ≤ a) (l2 : b ≤ right^[i] 3) (r : ℕ) :
    seg (left^[i] y+(a-left^[i] 3)) (left^[i] y+(a-left^[i] 3)+(b-a)) = seg a b ∧
    ∃ I, In r (left^[i] y+(a-left^[i] 3)) (left^[i] y+(a-left^[i] 3)+(b-a)) I := by
  obtain ⟨d1,d2,d3⟩ := Place.copy (q := 0) (r := 0) (a := a) (b := b) (by omega : 3 < y)
    (by rwa [zero_add]) le_rfl ⟨by rw [Nat.add_sub_cancel' ab],rfl⟩ l1 (by omega)
  obtain ⟨k,k2,m1,m2⟩ := index hy
  obtain ⟨f1,f2⟩ := band_index k2 m1 m2 i
  have s := band_step (i+(k-1))
  rw [show i+(k-1)+1 = i+k by omega] at s
  refine ⟨d3.word,i+k,_,by omega,?_,⟨?_,rfl⟩⟩
  · rw [Nat.add_sub_cancel_left]; omega
  · rw [Nat.add_sub_cancel_left]

/-- The claim, rank by rank. -/
theorem transfer_all (S : Unb) (sp : Sp t y) (t7 : 7 ≤ t) (M N : ℕ) : ∃ D ≥ N, ∀ j ≤ M, ∀ r,
    InB r (seg (Kol.u (t-1)) (Kol.u (t+1))) → InB (r+1) (row (D+j)) := by
  obtain ⟨n,rfl⟩ : ∃ n, t = n+7 := ⟨t-7,by omega⟩
  rw [show n+7-1 = n+6 by omega,show n+7+1 = n+8 by omega]
  obtain ⟨w1,w2,w3,w4⟩ := rows_in n
  have ab : Kol.u (n+6) ≤ Kol.u (n+8) := row_mono (by omega)
  obtain ⟨y3,e,ne⟩ := sp
  have y5 : 5 ≤ y := by
    by_contra! l
    obtain rfl : y = 4 := by omega
    have := truncBits (by omega : 1 ≤ n+7) e
    rw [one,one] at this
    exact absurd this (by decide)
  have c1 := In.copy y5 (truncBits (by omega : n+6 ≤ n+7) e) ab w1 w3 2
  have c2 := In.copy y5 e ab w2 w4 2
  -- the marks of the two copies
  have p1 : At 1 (left^[n+6] 3) (right^[n+6] 3) (left^[n+6] y) :=
    (pads le_rfl le_rfl y3.le _ _).2 ⟨by simp [seg_self],by rwa [show 1+(n+6) = n+7 by omega]⟩
  have p2 : At 0 (left^[n+7] 3) (right^[n+7] 3) (left^[n+7] y) :=
    (pads le_rfl le_rfl y3.le _ _).2 ⟨by simp [seg_self],by rwa [zero_add]⟩
  have q1 : ¬ At 2 (left^[n+6] 3) (right^[n+6] 3) (left^[n+6] y) := fun h =>
    ne (by simpa only [show 2+(n+6) = n+7+1 by omega] using ((pads le_rfl le_rfl y3.le _ _).1 h).bits)
  have q2 : ¬ At 1 (left^[n+7] 3) (right^[n+7] 3) (left^[n+7] y) := fun h =>
    ne (by simpa only [show 1+(n+7) = n+7+1 by omega] using ((pads le_rfl le_rfl y3.le _ _).1 h).bits)
  have m1 := (p1.sub w1 ab w3).bits
  have m2 : ¬ phs 2 (left^[n+6] y+(Kol.u (n+6)-left^[n+6] 3)) = phs 2 (Kol.u (n+6)) := fun h =>
    q1 (At.back p1 w1 ab w3 h)
  have m3 : ¬ phs 1 (left^[n+7] y+(Kol.u (n+6)-left^[n+7] 3)) = phs 1 (Kol.u (n+6)) := fun h =>
    q2 (At.back p2 w2 ab w4 h)
  generalize left^[n+6] y+(Kol.u (n+6)-left^[n+6] 3) = c at *
  generalize left^[n+7] y+(Kol.u (n+6)-left^[n+7] 3) = d at *
  obtain ⟨u1,I1,g1⟩ := c1
  obtain ⟨u2,I2,g2⟩ := c2
  have g0 : In 2 (Kol.u (n+6)) (Kol.u (n+8)) (n+6) :=
    ⟨_,w1,by omega,by rw [Nat.add_sub_cancel' ab],rfl⟩
  obtain ⟨D,DN,H⟩ := placement S 2 (max (n+6) (max I1 I2)) M N
  refine ⟨D,DN,fun j hj r hr => ?_⟩
  obtain ⟨x0,l0,h0,k0⟩ := H 2 le_rfl _ (le_max_left _ _) _ _ g0 j hj
  obtain ⟨x1,l1,h1,k1⟩ := H 2 le_rfl _ ((le_max_left _ _).trans (le_max_right _ _)) _ _ g1 j hj
  obtain ⟨x2,l2,h2,k2⟩ := H 2 le_rfl _ ((le_max_right _ _).trans (le_max_right _ _)) _ _ g2 j hj
  have v0 := k0.word
  have v1 := k1.word
  have v2 := k2.word
  have b0 := k0.bits
  have b1 := k1.bits
  have b2 := k2.bits
  rw [Nat.add_sub_cancel_left] at h1 h2 v1 v2
  rw [u1] at v1
  rw [u2] at v2
  have two : ∀ x : ℕ, phs 2 x = [x.bodd,(P x).bodd] := fun x => rfl
  rw [two,two] at b0 b1 b2 m2
  rw [one,one] at m1 m3
  simp only [List.cons.injEq,and_true] at b0 b1 b2 m1 m2 m3
  refine three hr l0 l1 l2 h0 h1 h2 v0 v1 v2 ?_ ?_ ?_
  · rw [b0.1,b1.1,m1]
  · rw [b0.2,b1.2]; exact fun g => m2 ⟨m1,g.symm⟩
  · rw [b0.1,b2.1]; exact fun g => m3 g.symm

/-- Four or more letters contain both letters. -/
lemma mixed (h : a+3 ≤ b) : InB 0 (seg a b) := by
  refine sub_seg le_rfl (by omega) h ?_
  rw [seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_self]
  have x := no_111 a
  have y := FC.no_222 a
  unfold InB
  revert x y
  cases k a <;> cases k (a+1) <;> cases k (a+1+1) <;> simp_all

/-- rank-transfer-at-splits, the claim: strict increase on m consecutive rows, arbitrarily late. -/
theorem transfer (S : Unb) (sp : Sp t y) (t7 : 7 ≤ t) (M N : ℕ) : ∃ D ≥ N, ∀ j < M,
    rk (row (t-1) ++ row t) < rk (row (D+j)) := by
  obtain ⟨D,DN,H⟩ := transfer_all S sp t7 M N
  have e : row (t-1) ++ row t = seg (Kol.u (t-1)) (Kol.u (t+1)) := by
    have := two_rows (t-1)
    rwa [show t-1+1 = t by omega,show t-1+2 = t+1 by omega] at this
  refine ⟨D,DN,fun j hj => ?_⟩
  rw [e]
  have mix : InB 0 (seg (Kol.u (t-1)) (Kol.u (t+1))) := by
    refine mixed ?_
    have a := P_extra (Kol.u (t-1))
    have b := u_ge (t-1)
    have c := u_step t
    have d := u_succ (t-1)
    rw [show t-1+1 = t by omega] at d
    have f := P_extra (Kol.u t)
    have g := u_succ t
    omega
  have p := lt_rk.2 mix
  have q := H j hj.le _ (lt_rk.1 (by omega : rk (seg (Kol.u (t-1)) (Kol.u (t+1)))-1 < _))
  rw [Nat.sub_add_cancel (by omega)] at q
  exact lt_rk.2 q

/-- If K omits a smooth word, the row ranks attain their maximum on arbitrarily long late
intervals, and both rows at each split t ≥ 7 are strictly below it. -/
theorem maximum (S : Unb) {w : List Bool} (sm : DB.Smooth w)
    (om : ¬ ∃ a, seg a (a+w.length) = w) : ∃ R, (∀ i, rk (row i) ≤ R) ∧
      (∀ M N, ∃ D ≥ N, ∀ j < M, rk (row (D+j)) = R) ∧
      ∀ t ≥ 7, (∃ y, Sp t y) → rk (row (t-1)) < R ∧ rk (row t) < R := by
  obtain ⟨h,y,p⟩ := misses_of_omitted sm om
  have bound (i : ℕ) : rk (row i) ≤ 2^h-1 := by
    by_contra! l
    have := lt_rk.1 l
    rw [row,← Nat.add_sub_cancel' (u_step i)] at this
    exact rank_le p _ _ this
  classical
  have ex : ∃ R, ∀ i, rk (row i) ≤ R := ⟨_,bound⟩
  have top := Nat.find_spec ex
  have hit : ∃ i, rk (row i) = Nat.find ex := by
    by_contra! g
    have pos : 0 < Nat.find ex := by have := top 0; have := g 0; omega
    refine Nat.find_min ex (Nat.sub_lt pos one_pos) fun i => ?_
    have := top i; have := g i; omega
  generalize Nat.find ex = R at top hit
  obtain ⟨i,hi⟩ := hit
  have r2 : 0 < rk (row 2) := lt_rk.2 (by unfold InB row; decide +kernel)
  have i2 : 2 ≤ i := by
    by_contra! l
    have := top 2
    have g : InB 0 (row i) := lt_rk.1 (by omega)
    revert g
    unfold InB row
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl <;> decide +kernel
  have run : ∀ M N, ∃ D ≥ N, ∀ j < M, rk (row (D+j)) = R := by
    intro M N
    obtain ⟨n,rfl⟩ : ∃ n, i = n+2 := ⟨i-2,by omega⟩
    obtain ⟨w1,w2⟩ := row_in n
    have ab := u_step (n+2)
    obtain ⟨D,DN,H⟩ := placement S 0 (n+2) M N
    refine ⟨D,DN,fun j hj => le_antisymm (top _) ?_⟩
    obtain ⟨c,c1,c2,c3⟩ := H 0 le_rfl _ le_rfl _ _
      ⟨_,w1,by rw [Nat.add_sub_cancel' ab]; exact w2,by rw [Nat.add_sub_cancel' ab],rfl⟩ j hj.le
    have pos := (r2.trans_le (top 2))
    have q : InB (R-1) (row (n+2)) := lt_rk.1 (by omega)
    rw [row,← c3.word] at q
    have := lt_rk.2 (sub_seg c1 (by omega) c2 q)
    change _ < rk (row (D+j)) at this
    omega
  refine ⟨R,top,run,fun t t7 ⟨y,sp⟩ => ?_⟩
  obtain ⟨D,-,H⟩ := transfer S sp t7 1 0
  have a := (H 0 one_pos).trans_le (top _)
  have inc {A B : List Bool} (V : List Bool) (h : ∀ s, InB s V → InB s (A++V++B)) :
      rk V ≤ rk (A++V++B) := by
    by_contra! l
    exact lt_irrefl _ (lt_rk.2 (h _ (lt_rk.1 l)))
  have b1 := inc (A := []) (B := row t) (row (t-1)) fun s g => g.append _ _
  have b2 := inc (A := row (t-1)) (B := []) (row t) fun s g => g.append _ _
  rw [List.nil_append] at b1
  rw [List.append_nil] at b2
  exact ⟨b1.trans_lt a,b2.trans_lt a⟩

/-- Under omission the row ranks do not stabilize. -/
theorem unstable (S : Unb) {w : List Bool} (sm : DB.Smooth w)
    (om : ¬ ∃ a, seg a (a+w.length) = w) : ¬ ∃ R N, ∀ i ≥ N, rk (row i) = R := by
  rintro ⟨R,N,h⟩
  obtain ⟨T,-,run,low⟩ := maximum S sm om
  obtain ⟨D,DN,g⟩ := run 1 N
  obtain ⟨t,ht,sp⟩ := S (max 7 N)
  have a := g 0 one_pos
  have b := h (D+0) (by omega)
  have c := (low t (by omega) sp).2
  have d := h t (by omega)
  omega

end Kol.Place
#print axioms Kol.Place.transfer
#print axioms Kol.Place.maximum
#print axioms Kol.Place.unstable
