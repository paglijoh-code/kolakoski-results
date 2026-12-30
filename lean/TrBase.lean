import FrFour

/-! The expansion tree at cut 1 (structure/mean-square-gaps, section 1.1): pieces 2, 11, 12, 21, their
children, the rows, lengths and biases of images. A piece is stored as the pair of its cuts. -/
namespace Kol.Tr
open List Function Filter Kol.Hist Kol.Fr
variable {a b c h i j n s x y : ℕ} {u v w : ℕ × ℕ}

/-- K(v.1, v.2] is one of the words 2, 11, 12, 21. -/
def Pc (v : ℕ × ℕ) : Prop := (v.2 = v.1+1 ∧ k v.1 = true) ∨
  (v.2 = v.1+2 ∧ ¬(k v.1 = true ∧ k (v.1+1) = true))

/-- The end of the first piece of the expansion K(a, b] of a piece. -/
def mid (a b : ℕ) : ℕ :=
  if k a = false then a+2 else if b = a+2 ∧ k (a+1) = false then b else a+1

/-- The children of a piece: 2 → 11 or 2|2, 11 → 12 or 21, 12 → 12|2 or 2|11, 21 → 2|21 or 11|2. -/
def kids (v : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  if mid (P v.1) (P v.2) < P v.2 then {(P v.1,mid (P v.1) (P v.2)),(mid (P v.1) (P v.2),P v.2)}
  else {(P v.1,P v.2)}

/-- The descendants h levels below v. -/
def desc : ℕ → ℕ × ℕ → Finset (ℕ × ℕ)
  | 0, v => {v}
  | h+1, v => (desc h v).biUnion kids

/-- The root is the piece K₂ = 2. -/
def root : ℕ × ℕ := (1,2)
/-- The vertices at depth j. -/
def row (j : ℕ) : Finset (ℕ × ℕ) := desc j root

lemma Pc.lt (h : Pc v) : v.1 < v.2 := by rcases h with h | h <;> omega
lemma Pc.le (h : Pc v) : v.2 ≤ v.1+2 := by rcases h with h | h <;> omega
lemma root_pc : Pc root := Or.inl ⟨rfl,by decide⟩

lemma second_eq (h : k a = true) : k (P a+1) = k (P a) := by
  rw [Restart.second,k_P,h]; simp

/-- The two halves of the expansion are pieces again. -/
lemma mid_spec (h : Pc v) : P v.1 < mid (P v.1) (P v.2) ∧ mid (P v.1) (P v.2) ≤ P v.2 ∧
    (mid (P v.1) (P v.2) < P v.2 →
      Pc (P v.1,mid (P v.1) (P v.2)) ∧ Pc (mid (P v.1) (P v.2),P v.2)) ∧
    (¬ mid (P v.1) (P v.2) < P v.2 → Pc (P v.1,P v.2)) := by
  obtain ⟨p,q⟩ := v
  have r0 := k_P p
  have r1 : k (P (p+1)) = !p.bodd := by rw [k_P]; simp
  have s0 := P_succ p
  have s1 : P (p+2) = _ := P_succ (p+1)
  rcases h with ⟨h,l⟩ | ⟨h,l⟩ <;> dsimp only at h l ⊢ <;> subst h
  · have t := second_eq l
    simp only [l,val,ite_true] at s0
    rw [s0]
    have : k (P p+1) = p.bodd := t.trans r0
    unfold mid Pc
    dsimp only
    rw [r0,this]
    generalize p.bodd = e at *
    cases e <;> simp_all
  · cases e0 : k p <;> cases e1 : k (p+1) <;> rw [e0,e1] at l <;> simp only [e0,e1,val,ite_true,
      ite_false,Bool.false_eq_true] at s0 s1
    · rw [s1,s0]
      rw [s0] at r1
      unfold mid Pc
      dsimp only
      rw [r0,r1]
      cases p.bodd <;> simp
    · have t := second_eq e1
      rw [s1,s0]
      rw [s0] at r1 t
      rw [r1] at t
      unfold mid Pc
      dsimp only
      rw [r0,r1]
      generalize p.bodd = e at *
      cases e <;> simp_all
    · have t := second_eq e0
      rw [r0] at t
      rw [s1,s0]
      rw [s0] at r1
      unfold mid Pc
      dsimp only
      rw [r0,t]
      generalize p.bodd = e at *
      cases e <;> simp_all
    · simp at l

lemma mem_kids : w ∈ kids v ↔ (mid (P v.1) (P v.2) < P v.2 ∧
    (w = (P v.1,mid (P v.1) (P v.2)) ∨ w = (mid (P v.1) (P v.2),P v.2))) ∨
    (¬ mid (P v.1) (P v.2) < P v.2 ∧ w = (P v.1,P v.2)) := by
  unfold kids; split_ifs with h <;> simp [h]

lemma kids_pc (h : Pc v) (m : w ∈ kids v) : Pc w ∧ P v.1 ≤ w.1 ∧ w.2 ≤ P v.2 := by
  obtain ⟨m1,m2,m3,m4⟩ := mid_spec h
  rcases mem_kids.1 m with ⟨l,rfl | rfl⟩ | ⟨l,rfl⟩
  · exact ⟨(m3 l).1,le_rfl,m2⟩
  · exact ⟨(m3 l).2,m1.le,le_rfl⟩
  · exact ⟨m4 l,le_rfl,le_rfl⟩

lemma kids_cover (h1 : P v.1 ≤ s) (h2 : s < P v.2) :
    ∃ w ∈ kids v, w.1 ≤ s ∧ s < w.2 := by
  by_cases l : mid (P v.1) (P v.2) < P v.2
  · by_cases g : s < mid (P v.1) (P v.2)
    · exact ⟨_,mem_kids.2 (Or.inl ⟨l,Or.inl rfl⟩),h1,g⟩
    · exact ⟨_,mem_kids.2 (Or.inl ⟨l,Or.inr rfl⟩),not_lt.1 g,h2⟩
  · exact ⟨_,mem_kids.2 (Or.inr ⟨l,rfl⟩),h1,h2⟩

lemma kids_one (hu : u ∈ kids v) (hw : w ∈ kids v) (a1 : u.1 ≤ s) (a2 : s < u.2)
    (b1 : w.1 ≤ s) (b2 : s < w.2) : u = w := by
  rcases mem_kids.1 hu with ⟨l,rfl | rfl⟩ | ⟨l,rfl⟩ <;>
    rcases mem_kids.1 hw with ⟨l',rfl | rfl⟩ | ⟨l',rfl⟩ <;> first | rfl | (exfalso; dsimp only at *; omega)

lemma kids_card (v : ℕ × ℕ) : (kids v).card ≤ 2 := by
  unfold kids; split_ifs
  · exact Finset.card_le_two
  · simp

lemma kids_sum (h : Pc v) (f : ℕ → ℝ) :
    ∑ w ∈ kids v, (f w.2-f w.1) = f (P v.2)-f (P v.1) := by
  obtain ⟨m1,-⟩ := mid_spec h
  unfold kids
  split_ifs with l
  · rw [Finset.sum_pair (fun e => by have := congrArg Prod.fst e; dsimp only at this; omega)]
    dsimp only; ring
  · simp

lemma it_lt (h : ℕ) : P^[h] x < P^[h] y ↔ x < y := (RO.P_strictMono.iterate h).lt_iff_lt
lemma it_le (h : ℕ) : P^[h] x ≤ P^[h] y ↔ x ≤ y := (RO.P_strictMono.iterate h).le_iff_le

theorem desc_pc (hv : Pc v) (m : w ∈ desc h v) :
    Pc w ∧ P^[h] v.1 ≤ w.1 ∧ w.2 ≤ P^[h] v.2 := by
  induction h generalizing w with
  | zero => obtain rfl := Finset.mem_singleton.1 m; exact ⟨hv,le_rfl,le_rfl⟩
  | succ h ih =>
    obtain ⟨u,hu,m⟩ := Finset.mem_biUnion.1 m
    obtain ⟨a,b,c⟩ := ih hu
    obtain ⟨x,y,z⟩ := kids_pc a m
    rw [iterate_succ_apply',iterate_succ_apply']
    exact ⟨x,(P_mono b).trans y,z.trans (P_mono c)⟩

theorem desc_cover (h1 : P^[h] v.1 ≤ s) (h2 : s < P^[h] v.2) :
    ∃ w ∈ desc h v, w.1 ≤ s ∧ s < w.2 := by
  induction h generalizing s with
  | zero => exact ⟨v,Finset.mem_singleton_self v,h1,h2⟩
  | succ h ih =>
    rw [iterate_succ_apply'] at h1 h2
    obtain ⟨c,c1,c2⟩ := exists_run s
    obtain ⟨u,hu,u1,u2⟩ := ih (Nat.lt_succ_iff.1 (RO.P_lt_iff.1 (h1.trans_lt c2)))
      (RO.P_lt_iff.1 (c1.trans_lt h2))
    obtain ⟨w,hw,g⟩ := kids_cover ((P_mono u1).trans c1)
      (c2.trans_le (P_mono u2))
    exact ⟨w,Finset.mem_biUnion.2 ⟨u,hu,hw⟩,g⟩

theorem desc_one (hv : Pc v) (hu : u ∈ desc h v) (hw : w ∈ desc h v) (a1 : u.1 ≤ s) (a2 : s < u.2)
    (b1 : w.1 ≤ s) (b2 : s < w.2) : u = w := by
  induction h generalizing s u w with
  | zero => rw [Finset.mem_singleton.1 hu,Finset.mem_singleton.1 hw]
  | succ h ih =>
    obtain ⟨u',hu',m⟩ := Finset.mem_biUnion.1 hu
    obtain ⟨w',hw',m'⟩ := Finset.mem_biUnion.1 hw
    obtain ⟨-,x1,x2⟩ := kids_pc (desc_pc hv hu').1 m
    obtain ⟨-,y1,y2⟩ := kids_pc (desc_pc hv hw').1 m'
    obtain ⟨c,c1,c2⟩ := exists_run s
    have := ih hu' hw' (s := c)
      (Nat.lt_succ_iff.1 (RO.P_lt_iff.1 ((x1.trans a1).trans_lt c2)))
      (RO.P_lt_iff.1 (c1.trans_lt (a2.trans_le x2)))
      (Nat.lt_succ_iff.1 (RO.P_lt_iff.1 ((y1.trans b1).trans_lt c2)))
      (RO.P_lt_iff.1 (c1.trans_lt (b2.trans_le y2)))
    subst this
    exact kids_one m m' a1 a2 b1 b2

lemma kids_disjoint (hv : Pc v) (h : ℕ) : ((desc h v : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint kids := by
  intro u hu w hw ne
  refine Finset.disjoint_left.2 fun z z1 z2 => ne ?_
  obtain ⟨p,x1,x2⟩ := kids_pc (desc_pc hv hu).1 z1
  obtain ⟨-,y1,y2⟩ := kids_pc (desc_pc hv hw).1 z2
  obtain ⟨c,c1,c2⟩ := exists_run z.1
  have l := p.lt
  exact desc_one hv hu hw (s := c)
    (Nat.lt_succ_iff.1 (RO.P_lt_iff.1 (x1.trans_lt c2))) (RO.P_lt_iff.1 (by omega))
    (Nat.lt_succ_iff.1 (RO.P_lt_iff.1 (y1.trans_lt c2))) (RO.P_lt_iff.1 (by omega))

/-- Descendants partition the image. -/
theorem desc_sum (hv : Pc v) (h : ℕ) (f : ℕ → ℝ) :
    ∑ w ∈ desc h v, (f w.2-f w.1) = f (P^[h] v.2)-f (P^[h] v.1) := by
  induction h generalizing f with
  | zero => simp [desc]
  | succ h ih =>
    rw [desc,Finset.sum_biUnion (kids_disjoint hv h),
      Finset.sum_congr rfl fun w hw => kids_sum (desc_pc hv hw).1 f,iterate_succ_apply',
      iterate_succ_apply']
    exact ih (f ∘ P)

lemma desc_card (h : ℕ) (v : ℕ × ℕ) : (desc h v).card ≤ 2^h := by
  induction h with
  | zero => simp [desc]
  | succ h ih =>
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 2 fun w _ => kids_card w).trans ?_)
    rw [smul_eq_mul,pow_succ]; omega

lemma desc_add (h i : ℕ) (v : ℕ × ℕ) : desc (h+i) v = (desc h v).biUnion (desc i) := by
  induction i with
  | zero => ext; simp [desc]
  | succ i ih =>
    rw [← Nat.add_assoc,desc,ih,Finset.biUnion_biUnion]; rfl

/-- Images of different vertices of one depth are disjoint. -/
lemma img_one (hv : Pc v) (hu : u ∈ desc j v) (hw : w ∈ desc j v) (a1 : P^[h] u.1 ≤ s)
    (a2 : s < P^[h] u.2) (b1 : P^[h] w.1 ≤ s) (b2 : s < P^[h] w.2) : u = w := by
  have x1 := (it_lt h).1 (a1.trans_lt b2)
  have x2 := (it_lt h).1 (b1.trans_lt a2)
  have y1 := (desc_pc hv hu).1.lt
  have y2 := (desc_pc hv hw).1.lt
  exact desc_one hv hu hw (s := max u.1 w.1) (le_max_left _ _) (by omega) (le_max_right _ _) (by omega)

lemma desc_disjoint (hv : Pc v) (h i : ℕ) :
    ((desc h v : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint (desc i) := by
  intro u hu w hw ne
  refine Finset.disjoint_left.2 fun z z1 z2 => ne ?_
  obtain ⟨p,x1,x2⟩ := desc_pc (desc_pc hv hu).1 z1
  obtain ⟨-,y1,y2⟩ := desc_pc (desc_pc hv hw).1 z2
  have l := p.lt
  exact img_one hv hu hw x1 (by omega) y1 (by omega)

/-! ### Lengths and biases -/

/-- L_h(v): the length of the h-th image. -/
def L (h : ℕ) (v : ℕ × ℕ) : ℝ := (P^[h] v.2:ℝ)-P^[h] v.1
/-- The number of 2s minus the number of 1s in K₁…K_x. -/
def dd (x : ℕ) : ℝ := (d (seg 0 x):ℝ)
/-- #2 - #1 in the h-th image. -/
def D (h : ℕ) (v : ℕ × ℕ) : ℝ := dd (P^[h] v.2)-dd (P^[h] v.1)
/-- F_h(v): the bias of the h-th image. -/
noncomputable def F (h : ℕ) (v : ℕ × ℕ) : ℝ := D h v/L h v
/-- A_j: the number of letters of row j. -/
def A (j : ℕ) : ℝ := L j root
/-- M_h: the bias of row h. -/
noncomputable def M (h : ℕ) : ℝ := F h root
/-- N_j = P^j(2). -/
def N (j : ℕ) : ℕ := P^[j] 2

lemma dd_seg (l : a ≤ b) : dd b-dd a = (d (seg a b):ℝ) := by
  unfold dd
  rw [← seg_append (Nat.zero_le a) l,d_append]; push_cast; ring

lemma P_dd (x : ℕ) : 2*(P x:ℝ) = 3*x+dd x := by
  have a := P_eq_add (Nat.zero_le x)
  have l := length_seg 0 x
  have c := valsum_eq (seg 0 x)
  have t := DZ.count_add (seg 0 x)
  rw [P_zero,Nat.zero_add] at a
  have c' : (P x:ℝ) = (seg 0 x).length+(seg 0 x).count true := by exact_mod_cast a.trans c
  have t' : ((seg 0 x).count true:ℝ)+(seg 0 x).count false = (seg 0 x).length := by exact_mod_cast t
  have l' : ((seg 0 x).length:ℝ) = x := by rw [l,Nat.sub_zero]
  rw [dd,d]; push_cast; linarith

lemma it_one (h : ℕ) : P^[h] 1 = 1 := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply',ih]; decide

lemma A_eq (j : ℕ) : A j = N j-1 := by simp [A,L,root,N,it_one]
lemma A_zero : A 0 = 1 := by rw [A_eq]; norm_num [N]

lemma L_pos (hv : Pc v) (h : ℕ) : 1 ≤ L h v := by
  have := (it_lt h).2 hv.lt
  have : (P^[h] v.1:ℝ)+1 ≤ P^[h] v.2 := by exact_mod_cast this
  unfold L; linarith

lemma A_pos (j : ℕ) : 1 ≤ A j := L_pos root_pc j

/-- (1.1): the length of an expansion is the letter sum. -/
lemma L_step (h : ℕ) (v : ℕ × ℕ) : 2*L (h+1) v = 3*L h v+D h v := by
  have a := P_dd (P^[h] v.1)
  have b := P_dd (P^[h] v.2)
  unfold L D
  rw [iterate_succ_apply',iterate_succ_apply']; linarith

lemma D_abs (hv : Pc v) (h : ℕ) : |D h v| ≤ L h v := by
  have l := (it_le h).2 hv.lt.le
  have := DZ.Ray.abs_dR (seg (P^[h] v.1) (P^[h] v.2))
  rwa [← dd_seg l,length_seg,Nat.cast_sub l] at this

lemma F_abs (hv : Pc v) (h : ℕ) : |F h v| ≤ 1 := by
  have := L_pos hv h
  rw [F,abs_div,abs_of_pos (by linarith : 0 < L h v),div_le_one (by linarith)]
  exact D_abs hv h

lemma FL (hv : Pc v) (h : ℕ) : F h v*L h v = D h v :=
  div_mul_cancel₀ _ (by linarith [L_pos hv h])

lemma M_abs (h : ℕ) : |M h| ≤ 1 := F_abs root_pc h

lemma L_growth (hv : Pc v) (h : ℕ) : L (h+1) v = L h v*(3+F h v)/2 := by
  have := L_step h v
  have := FL hv h
  linarith

lemma L_double (hv : Pc v) (h : ℕ) : L (h+1) v ≤ 2*L h v := by
  have := L_step h v
  have := (abs_le.1 (D_abs hv h)).2
  linarith

lemma L_le (hv : Pc v) (h : ℕ) : L h v ≤ 2^(h+1) := by
  induction h with
  | zero =>
    have : (v.2:ℝ) ≤ v.1+2 := by exact_mod_cast hv.le
    simp only [L,iterate_zero,id]; norm_num; linarith
  | succ h ih => rw [pow_succ]; linarith [L_double hv h]

/-- first-conflict, (5.1). -/
theorem A_four (h : ℕ) : 4/3*A h ≤ A (h+1) := by
  have key : 4*(N h)-1 ≤ 3*N (h+1) := by
    rcases h with _ | h
    · decide
    · have big : 3 ≤ N (h+1) := by
        have := (it_le h (x := 1) (y := 2)).2 (by omega)
        have g : P^[h] 2 < P^[h] 3 := (it_lt h).2 (by omega)
        have := iter_big (show 2 ≤ 2 by omega) (h+1)
        unfold N; omega
      have := P_growth big
      have e : N (h+1+1) = P (N (h+1)) := iterate_succ_apply' _ _ _
      have p : P 3 = 5 := by decide
      have m := P_mono big
      omega
  have g : (4*(N h:ℝ)) ≤ 3*N (h+1)+1 := by exact_mod_cast (by omega : 4*N h ≤ 3*N (h+1)+1)
  rw [A_eq,A_eq]; linarith

lemma A_double (h : ℕ) : A (h+1) ≤ 2*A h := L_double root_pc h
lemma A_pow (i j : ℕ) : (4/3)^i*A j ≤ A (j+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := A_four (j+i)
    rw [pow_succ,← Nat.add_assoc]; linarith
lemma A_two (i j : ℕ) : A (j+i) ≤ 2^i*A j := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := A_double (j+i)
    rw [pow_succ,← Nat.add_assoc]; linarith
lemma A_mono : Monotone A := monotone_nat_of_le_succ fun h => by linarith [A_four h,A_pos h]

lemma row_pc (m : v ∈ row j) : Pc v := (desc_pc root_pc m).1
lemma row_add (j h : ℕ) : row (j+h) = (row j).biUnion (desc h) := desc_add j h root

lemma it_add (h j x : ℕ) : P^[h] (P^[j] x) = P^[j+h] x := by
  rw [Nat.add_comm,iterate_add_apply]

lemma L_desc (hv : Pc v) (h i : ℕ) : ∑ w ∈ desc h v, L i w = L (h+i) v := by
  have := desc_sum hv h fun x => (P^[i] x:ℝ)
  simp only [it_add] at this
  exact this
lemma D_desc (hv : Pc v) (h i : ℕ) : ∑ w ∈ desc h v, D i w = D (h+i) v := by
  have := desc_sum hv h fun x => dd (P^[i] x)
  simp only [it_add] at this
  exact this
lemma L_row (j h : ℕ) : ∑ v ∈ row j, L h v = A (j+h) := L_desc root_pc j h
lemma D_row (j h : ℕ) : ∑ v ∈ row j, D h v = D (j+h) root := D_desc root_pc j h

/-- The root is its own left child. -/
lemma root_kid : root ∈ kids root := by decide
lemma root_row (j : ℕ) : root ∈ row j := by
  induction j with
  | zero => exact Finset.mem_singleton_self _
  | succ j ih => exact Finset.mem_biUnion.2 ⟨_,ih,root_kid⟩

/-! ### Types -/

/-- The type: the word and the column of the left cut. -/
def ty (v : ℕ × ℕ) : List Bool × (ℕ → Bool) := (seg v.1 v.2,Col v.1)

lemma images (e : seg a (a+n) = seg b (b+n)) (h : ℕ) (c : ∀ i < h, Col a i = Col b i) :
    ∃ m, P^[h] (a+n) = P^[h] a+m ∧ P^[h] (b+n) = P^[h] b+m ∧
      seg (P^[h] a) (P^[h] a+m) = seg (P^[h] b) (P^[h] b+m) := by
  induction h with
  | zero => exact ⟨n,rfl,rfl,e⟩
  | succ h ih =>
    obtain ⟨m,m1,m2,g⟩ := ih fun i hi => c i (by omega)
    obtain ⟨g1,g2⟩ := expand g (c h (by omega))
    have o1 := P_mono (show P^[h] a ≤ P^[h] a+m by omega)
    have o2 := P_mono (show P^[h] b ≤ P^[h] b+m by omega)
    simp only [iterate_succ_apply',m1,m2]
    exact ⟨P (P^[h] a+m)-P (P^[h] a),by omega,by omega,win_iff.2 fun i hi => g2 i hi.le⟩

lemma ty_len (e : ty v = ty w) : v.2-v.1 = w.2-w.1 := by
  have := congrArg List.length (congrArg Prod.fst e)
  simpa only [ty,length_seg] using this

/-- The type fixes all images. -/
theorem ty_images (hv : Pc v) (hw : Pc w) (e : ty v = ty w) (h : ℕ) :
    P^[h] v.2-P^[h] v.1 = P^[h] w.2-P^[h] w.1 ∧
      seg (P^[h] v.1) (P^[h] v.2) = seg (P^[h] w.1) (P^[h] w.2) := by
  have l := ty_len e
  have v2 : v.2 = v.1+(v.2-v.1) := by have := hv.lt; omega
  have w2 : w.2 = w.1+(v.2-v.1) := by have := hw.lt; omega
  have e1 : seg v.1 v.2 = seg w.1 w.2 := congrArg Prod.fst e
  rw [v2,w2] at e1
  obtain ⟨m,m1,m2,g⟩ := images e1 h fun i _ => congrFun (congrArg Prod.snd e) i
  rw [← v2] at m1; rw [← w2] at m2
  rw [m1,m2]
  exact ⟨by omega,g⟩

lemma ty_L (hv : Pc v) (hw : Pc w) (e : ty v = ty w) (h : ℕ) : L h v = L h w := by
  have a := (ty_images hv hw e h).1
  have b := (it_le h).2 hv.lt.le
  have c := (it_le h).2 hw.lt.le
  unfold L
  rw [← Nat.cast_sub b,← Nat.cast_sub c,a]
lemma ty_D (hv : Pc v) (hw : Pc w) (e : ty v = ty w) (h : ℕ) : D h v = D h w := by
  unfold D
  rw [dd_seg ((it_le h).2 hv.lt.le),dd_seg ((it_le h).2 hw.lt.le),(ty_images hv hw e h).2]
lemma ty_F (hv : Pc v) (hw : Pc w) (e : ty v = ty w) (h : ℕ) : F h v = F h w := by
  rw [F,F,ty_L hv hw e,ty_D hv hw e]

end Kol.Tr
