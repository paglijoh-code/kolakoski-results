import GroupSelect

/-! # Ordered groups of copies: covering ancestors, the number of words of one length, and the
finite form of the theorem (results/returns/ordered-groups) -/
namespace Kol.Groups
open Function Finset

variable {a c d i j n m q x y H J L M N R : ℕ} {S : Finset ℕ}

lemma iter0 (j : ℕ) : P^[j] 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply',ih]; rfl

/-- The tile of level j containing the first site, and the end of the shortest cover. -/
def an (j x : ℕ) : ℕ := Nat.findGreatest (fun a => P^[j] a ≤ x) x

lemma an_le : P^[j] (an j x) ≤ x :=
  Nat.findGreatest_spec (P := fun a => P^[j] a ≤ x) (Nat.zero_le x) (by rw [iter0]; exact Nat.zero_le _)

lemma le_an (h : P^[j] a ≤ x) : a ≤ an j x := Nat.le_findGreatest ((le_P_iter j a).trans h) h

lemma an_lt : x < P^[j] (an j x+1) := by
  by_contra! w
  have := le_an w
  omega

lemma ex_bn (j y : ℕ) : ∃ b, y ≤ P^[j] b := ⟨y,le_P_iter j y⟩
def bn (j y : ℕ) : ℕ := Nat.find (ex_bn j y)
lemma le_bn : y ≤ P^[j] (bn j y) := Nat.find_spec (ex_bn j y)
lemma bn_le (h : y ≤ P^[j] a) : bn j y ≤ a := Nat.find_min' (ex_bn j y) h

lemma an_bn (h : x < y) : an j x < bn j y := by
  by_contra! w
  have := P_iter_mono j w
  have := an_le (j := j) (x := x)
  have := le_bn (j := j) (y := y)
  omega

lemma an0 : an 0 x = x := le_antisymm (an_le (j := 0)) (le_an (j := 0) le_rfl)
lemma bn0 : bn 0 y = y := le_antisymm (bn_le (j := 0) le_rfl) (le_bn (j := 0))

lemma an1 : P (an (j+1) x) ≤ an j x := le_an (by rw [← iterate_succ_apply]; exact an_le)

lemma an2 : an j x < P (an (j+1) x+1) := by
  by_contra! w
  have a := P_iter_mono j w
  rw [← iterate_succ_apply] at a
  exact absurd (a.trans an_le) (not_le.mpr an_lt)

lemma bn1 : bn j y ≤ P (bn (j+1) y) := bn_le (by rw [← iterate_succ_apply]; exact le_bn)

lemma bn2 (h : 0 < bn (j+1) y) : P (bn (j+1) y-1) < bn j y := by
  by_contra! w
  have a := P_iter_mono j w
  rw [← iterate_succ_apply] at a
  have : bn (j+1) y ≤ bn (j+1) y-1 := bn_le (le_bn.trans a)
  omega

lemma P_add3s (u q : ℕ) : P u+4*q ≤ P (u+3*q) := by
  induction q with
  | zero => exact le_rfl
  | succ q ih =>
    have := SQ.P_add3 (u+3*q)
    rw [show u+3*(q+1) = u+3*q+3 by omega]; omega

/-- The width of the cover of level j. -/
def wd (j x y : ℕ) : ℕ := bn j y-an j x

lemma wd_down (h : x < y) (big : 50 ≤ wd j x y) : 5*wd (j+1) x y ≤ 4*wd j x y := by
  have p := an_bn (j := j+1) h
  have p' := an_bn (j := j) h
  have u := an2 (j := j) (x := x)
  have v := bn2 (j := j) (y := y) (by omega)
  by_cases w : bn (j+1) y < an (j+1) x+2
  · unfold wd at *; omega
  have g := P_add3s (an (j+1) x+1) ((bn (j+1) y-an (j+1) x-2)/3)
  have g' := P_mono (show an (j+1) x+1+3*((bn (j+1) y-an (j+1) x-2)/3) ≤ bn (j+1) y-1 by omega)
  unfold wd at *; omega

lemma P_width (h : a ≤ c) : P c ≤ P a+2*(c-a) := by
  induction c,h using Nat.le_induction with
  | base => omega
  | succ c h ih =>
    have := P_succ c
    have : val (k c) ≤ 2 := by cases k c <;> decide
    omega

lemma wd_up (h : x < y) : wd j x y ≤ 2*wd (j+1) x y := by
  have p := an_bn (j := j+1) h
  have := P_width p.le
  have := an1 (j := j) (x := x)
  have := bn1 (j := j) (y := y)
  unfold wd; omega

/-- The first level at which the cover has width at most H. -/
theorem stop (h : x < y) (H50 : 50 ≤ H) (big : H < y-x) : ∃ j, wd j x y ≤ H ∧ H < 2*wd j x y ∧
    5^(j-1) ≤ 4^(j-1)*(y-x) ∧ y-x ≤ 2^j*H := by
  have w0 : wd 0 x y = y-x := by unfold wd; rw [an0,bn0]
  have dec : ∀ j, (∀ i < j, H < wd i x y) → 5^j*wd j x y ≤ 4^j*(y-x) := by
    intro j
    induction j with
    | zero => intro _; rw [w0,pow_zero,pow_zero]
    | succ j ih =>
      intro g
      have a := ih fun i hi => g i (by omega)
      have b := wd_down h (H50.trans (g j (Nat.lt_succ_self j)).le)
      calc 5^(j+1)*wd (j+1) x y = 5^j*(5*wd (j+1) x y) := by ring
        _ ≤ 5^j*(4*wd j x y) := Nat.mul_le_mul_left _ b
        _ = 4*(5^j*wd j x y) := by ring
        _ ≤ 4*(4^j*(y-x)) := Nat.mul_le_mul_left _ a
        _ = _ := by ring
  have pos (j) : 1 ≤ wd j x y := by have := an_bn (j := j) h; unfold wd; omega
  have ex : ∃ j, wd j x y ≤ H := by
    by_contra! w
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((y-x:ℕ):ℝ) (show (1:ℝ) < 5/4 by norm_num)
    have a := (Nat.le_mul_of_pos_right (5^j) (pos j)).trans (dec j fun i _ => w i)
    have a : (5:ℝ)^j ≤ 4^j*((y-x:ℕ):ℝ) := by exact_mod_cast a
    rw [div_pow,lt_div_iff₀ (by positivity)] at hj
    linarith
  have s := Nat.find_spec ex
  have mn : ∀ i < Nat.find ex, H < wd i x y := fun i hi => not_le.mp (Nat.find_min ex hi)
  have j0 : 0 < Nat.find ex := by
    by_contra! z
    rw [Nat.le_zero.mp z,w0] at s; omega
  refine ⟨Nat.find ex,s,?_,?_,?_⟩
  · have a := mn (Nat.find ex-1) (by omega)
    have b := wd_up (j := Nat.find ex-1) h
    rw [Nat.sub_add_cancel j0] at b
    omega
  · exact (Nat.le_mul_of_pos_right _ (pos _)).trans (dec _ fun i hi => mn i (by omega))
  · have up : ∀ j, y-x ≤ 2^j*wd j x y := by
      intro j
      induction j with
      | zero => rw [w0,pow_zero,one_mul]
      | succ j ih =>
        have := Nat.mul_le_mul_left (2^j) (wd_up (j := j) h)
        rw [pow_succ,mul_assoc]; exact ih.trans this
    exact (up _).trans (Nat.mul_le_mul_left _ s)

/-- The word of length L at cut x is the last occurrence among those with the same first j bits. -/
def LastAt (j L x : ℕ) : Prop := ∀ c > x, seg c (c+L) = seg x (x+L) → phs j c ≠ phs j x
/-- The word of length n at cut x has no later copy. -/
def NoLater (n x : ℕ) : Prop := ∀ y > x, seg y (y+n) ≠ seg x (x+n)

lemma expand (e : seg c (c+L) = seg a (a+L)) (f : phs j c = phs j a) :
    seg (P^[j] c) (P^[j] (c+L)) = seg (P^[j] a) (P^[j] (a+L)) := by
  rw [← Wf_seg j (Nat.le_add_right c L),← Wf_seg j (Nat.le_add_right a L),e,f]

lemma iter_strict (j : ℕ) : StrictMono (P^[j]) := (strictMono_nat_of_lt_succ P_lt_succ).iterate j

lemma anc_last (h : NoLater n x) (n0 : 0 < n) : LastAt j (wd j x (x+n)) (an j x) := by
  intro c hc e f
  have ab := an_bn (j := j) (show x < x+n by omega)
  have w := expand e f
  have sc := P_iter_mono j (Nat.le_add_right c (wd j x (x+n)))
  have sa := P_iter_mono j (Nat.le_add_right (an j x) (wd j x (x+n)))
  have l := congrArg List.length w
  rw [length_seg,length_seg] at l
  have ea : an j x+wd j x (x+n) = bn j (x+n) := by unfold wd; omega
  have hb := le_bn (j := j) (y := x+n)
  have ha := an_le (j := j) (x := x)
  have st := iter_strict j hc
  rw [ea] at w sa l
  rw [← Nat.add_sub_cancel' sa,← Nat.add_sub_cancel' sc,l] at w
  have r := MR.seg_sub w.symm ha (show x+n ≤ P^[j] (an j x)+(P^[j] (bn j (x+n))-P^[j] (an j x)) by omega)
  exact h (x-P^[j] (an j x)+P^[j] c) (by omega) r.symm

lemma anc_disj (h : x+n ≤ y) : bn j (x+n) ≤ an j y+1 := bn_le (h.trans an_lt.le)

open Classical in
/-- The words of length L in K. -/
noncomputable def Wd (L : ℕ) : Finset (List Bool) := {w ∈ Scale.all L | ∃ x, seg x (x+L) = w}

open Classical in
lemma mem_Wd (x L : ℕ) : seg x (x+L) ∈ Wd L := by
  refine mem_filter.mpr ⟨?_,x,rfl⟩
  have := Scale.mem_all (seg x (x+L))
  rwa [length_seg,Nat.add_sub_cancel_left] at this

lemma card_all (n : ℕ) : #(Scale.all n) ≤ 2^n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Scale.all]
    have a := card_image_le (s := Scale.all n) (f := fun l => false :: l)
    have b := card_image_le (s := Scale.all n) (f := fun l => true :: l)
    have c := card_union_le ((Scale.all n).image (false :: ·)) ((Scale.all n).image (true :: ·))
    rw [pow_succ]; omega

/-- A word is determined by its first run index modulo 2, its offset and a shorter word. -/
lemma parent_count (h : 3*L+11 ≤ 4*m) : #(Wd L) ≤ 4*#(Wd m) := by
  classical
  have ex (w) (hw : w ∈ Wd L) : ∃ x, seg x (x+L) = w := (mem_filter.mp hw).2
  choose! f hf using ex
  let g (w : List Bool) := (seg (an 1 (f w)) (an 1 (f w)+m),(an 1 (f w)).bodd,f w-P (an 1 (f w)) == 0)
  have c := card_le_card_of_injOn (s := Wd L) (t := Wd m ×ˢ (univ : Finset (Bool × Bool))) g
    (fun w _ => mem_product.mpr ⟨mem_Wd _ _,mem_univ _⟩) (by
      intro w hw v hv e
      simp only [g,Prod.mk.injEq] at e
      obtain ⟨e1,e2,e3⟩ := e
      rw [← hf w hw,← hf v hv]
      set x := f w
      set y := f v
      have a1 : P (an 1 x) ≤ x := an_le (j := 1)
      have a2 : x < P (an 1 x+1) := an_lt (j := 1)
      have b1 : P (an 1 y) ≤ y := an_le (j := 1)
      have b2 : y < P (an 1 y+1) := an_lt (j := 1)
      set a := an 1 x
      set b := an 1 y
      have a3 : P (a+1) ≤ P a+2*(a+1-a) := P_width (Nat.le_succ a)
      have b3 : P (b+1) ≤ P b+2*(b+1-b) := P_width (Nat.le_succ b)
      have o : x-P a = y-P b := by
        by_cases z : x-P a = 0
        · rw [z] at e3 ⊢
          exact (beq_iff_eq.mp e3.symm).symm
        · have : ¬ y-P b = 0 := fun z' => z (beq_iff_eq.mp (e3.trans (by rw [z']; rfl)))
          omega
      have E1 := E_seg (Nat.le_add_right a m)
      rw [e1,e2,E_seg (Nat.le_add_right b m)] at E1
      have l := congrArg List.length E1
      rw [length_seg,length_seg] at l
      have g1 := P_add3s a (m/3)
      have g2 := P_mono (show a+3*(m/3) ≤ a+m by omega)
      have ma := P_mono (Nat.le_add_right a m)
      have mb := P_mono (Nat.le_add_right b m)
      rw [← Nat.add_sub_cancel' ma,← Nat.add_sub_cancel' mb,l] at E1
      have r := MR.seg_sub E1.symm a1 (show x+L ≤ P a+(P (a+m)-P a) by omega)
      rw [r,show x-P a+P b = y by omega])
  rw [card_product,card_univ,Fintype.card_prod,Fintype.card_bool] at c
  omega

/-- K has O(L⁵) words of length L. -/
theorem word_count : ∃ C, 0 < C ∧ ∀ L ≥ 1, #(Wd L) ≤ C*L^5 := by
  classical
  have ex : ∀ M, ∃ C, 0 < C ∧ ∀ L ≤ M, 2^L ≤ C := fun M =>
    ⟨2^M,Nat.pow_pos (by decide),fun L h => Nat.pow_le_pow_right (by decide) h⟩
  obtain ⟨C,C0,base⟩ := ex 600
  refine ⟨C,C0,fun L => ?_⟩
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro L1
    by_cases h : L ≤ 600
    · have p : 1 ≤ L^5 := Nat.one_le_pow _ _ L1
      exact ((card_le_card (filter_subset _ _)).trans ((card_all L).trans (base L h))).trans
        (Nat.le_mul_of_pos_right _ p)
    · have a := parent_count (L := L) (m := 3*L/4+4) (by omega)
      have b := ih (3*L/4+4) (by omega) (by omega)
      have p := Nat.pow_le_pow_left (show 400*(3*L/4+4) ≤ 303*L by omega) 5
      rw [mul_pow,mul_pow] at p
      have p : 4*(3*L/4+4)^5 ≤ L^5 := by norm_num at p; omega
      calc _ ≤ 4*(C*(3*L/4+4)^5) := a.trans (Nat.mul_le_mul_left _ b)
        _ = C*(4*(3*L/4+4)^5) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ p

/-- Among intervals sharing at most one site, half are disjoint. -/
lemma thin (hL : 2 ≤ L) (S : Finset ℕ) (h : ∀ a ∈ S, ∀ c ∈ S, a < c → a+L ≤ c+1) :
    ∃ T ⊆ S, #S ≤ 2*#T ∧ ∀ a ∈ T, ∀ c ∈ T, a < c → a+L ≤ c := by
  classical
  let r (a : ℕ) := #{s ∈ S | s < a}
  have key : ∀ a ∈ S, ∀ c ∈ S, a < c → (Even (r a) ↔ Even (r c)) → a+L ≤ c := by
    intro a ha c hc l e
    by_contra! w
    have : {s ∈ S | s < c} = insert a {s ∈ S | s < a} := by
      ext s
      simp only [mem_filter,mem_insert]
      constructor
      · rintro ⟨u,v⟩
        by_contra! z
        have := z.2 u
        have := h a ha s u (by omega)
        have := h s u c hc v
        omega
      · rintro (rfl | ⟨u,v⟩)
        · exact ⟨ha,l⟩
        · exact ⟨u,v.trans l⟩
    have f : r c = r a+1 := by
      simp only [r]
      rw [this,card_insert_of_notMem (by simp only [mem_filter,lt_irrefl,and_false,not_false_eq_true])]
    rw [f,Nat.even_add_one] at e
    tauto
  have c := card_filter_add_card_filter_not (s := S) (fun a => Even (r a))
  by_cases w : #S ≤ 2*#{a ∈ S | Even (r a)}
  · refine ⟨_,filter_subset _ _,w,fun a ha c hc l => ?_⟩
    obtain ⟨a1,a2⟩ := mem_filter.mp ha
    obtain ⟨c1,c2⟩ := mem_filter.mp hc
    exact key a a1 c c1 l (iff_of_true a2 c2)
  · refine ⟨{a ∈ S | ¬ Even (r a)},filter_subset _ _,by omega,fun a ha c hc l => ?_⟩
    obtain ⟨a1,a2⟩ := mem_filter.mp ha
    obtain ⟨c1,c2⟩ := mem_filter.mp hc
    exact key a a1 c c1 l (iff_of_false a2 c2)

lemma dbl (h : 2 ≤ a) (hj : 7 ≤ j) : 2*a ≤ P^[j] a := by
  have p2 : P 2 = 3 := by decide +kernel
  have big (x) (h : 2 ≤ x) : x+1 ≤ P x := by
    have := SQ.P_add_ge h; omega
  have st (x) (h : a+1 ≤ x) : x+(a+1)/3 ≤ P x := by
    have := Kol.Pairs.P_extra x; omega
  have h1 := big a h
  have h2 := st _ h1
  have h3 := st (P (P a)) (by omega)
  have h4 := st (P (P (P a))) (by omega)
  have h5 := st (P (P (P (P a)))) (by omega)
  have h6 := st (P (P (P (P (P a))))) (by omega)
  have h7 := st (P (P (P (P (P (P a)))))) (by omega)
  have e : P^[j] a = P^[j-7] (P (P (P (P (P (P (P a))))))) := by
    rw [show j = j-7+7 by omega,iterate_add_apply,Nat.add_sub_cancel]; rfl
  rw [e]
  refine le_trans ?_ (le_P_iter _ _)
  omega

lemma ex_row (a : ℕ) : ∃ i, a < Kol.u i := ⟨a,by have := Kol.Pairs.u_ge a; omega⟩

/-- Many disjoint last starts give many disjoint occurrences of one shorter word in one row, all
last at one precision. -/
theorem classes {B : Finset ℕ} {C : ℕ} (hC : ∀ L ≥ 1, #(Wd L) ≤ C*L^5) (H50 : 50 ≤ H)
    (Hn : 128*H < n) (last : ∀ x ∈ B, x+n ≤ N ∧ NoLater n x)
    (disj : ∀ x ∈ B, ∀ y ∈ B, x < y → x+n ≤ y) (hR : N < Kol.u R) (hJ : 4^J*n < 5^J) (m1 : 1 ≤ m)
    (big : (J+1)*(H*(C*H^5))*(R+1)*(2*m) < #B) :
    ∃ (j L i : ℕ) (W : List Bool) (S : Finset ℕ), j ≤ J ∧ L ≤ H ∧ H < 2*L ∧ Kol.u (i+1) ≤ N ∧
      m ≤ #S ∧ (∀ a ∈ S, Kol.u i ≤ a ∧ a+L ≤ Kol.u (i+1) ∧ seg a (a+L) = W ∧ LastAt j L a) ∧
      ∀ a ∈ S, ∀ c ∈ S, a < c → a+L ≤ c := by
  classical
  have ex (x) (hx : x ∈ B) := stop (show x < x+n by omega) H50 (by omega)
  choose! f f1 f2 f3 f4 using ex
  simp only [Nat.add_sub_cancel_left] at f3 f4
  let a (x : ℕ) := an (f x) x
  let W (x : ℕ) := seg (a x) (a x+wd (f x) x (x+n))
  let r (x : ℕ) := Nat.find (ex_row (a x))
  have fJ (x) (hx : x ∈ B) : f x ≤ J := by
    by_contra! w
    have e := f3 x hx
    rw [show f x-1 = J+(f x-1-J) by omega,pow_add,pow_add] at e
    have p : 4^(f x-1-J) ≤ 5^(f x-1-J) := Nat.pow_le_pow_left (by decide) _
    have q : 0 < 5^(f x-1-J) := by positivity
    have := Nat.mul_lt_mul_of_pos_right hJ q
    have := Nat.mul_le_mul_left (4^J*n) p
    nlinarith
  have f7 (x) (hx : x ∈ B) : 7 ≤ f x := by
    by_contra! w
    have p : 2^f x ≤ 2^6 := Nat.pow_le_pow_right (by decide) (by omega)
    have := (f4 x hx).trans (Nat.mul_le_mul_right H p)
    omega
  have ax (x) : a x ≤ x := (le_P_iter _ _).trans an_le
  let T := (range (J+1) ×ˢ (Icc 1 H).biUnion Wd) ×ˢ range (R+1)
  have cW : #((Icc 1 H).biUnion Wd) ≤ H*(C*H^5) := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (C*H^5) fun L hL => ?_).trans ?_)
    · have := mem_Icc.mp hL
      exact (hC L this.1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this.2 5))
    · rw [Nat.card_Icc,smul_eq_mul,Nat.add_sub_cancel]
  have cT : #T*(2*m) < #B := by
    refine lt_of_le_of_lt ?_ big
    simp only [T,card_product,card_range]
    gcongr
  obtain ⟨⟨⟨j,w⟩,s⟩,-,big⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun x => ((f x,W x),r x)) (t := T) (fun x hx => by
      refine mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (fJ x hx)),
        mem_biUnion.mpr ⟨wd (f x) x (x+n),mem_Icc.mpr ⟨?_,f1 x hx⟩,mem_Wd _ _⟩⟩,?_⟩
      · have := f2 x hx; omega
      · refine mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' _ ?_))
        have := ax x
        have := (last x hx).1
        omega) cT
  set D := {x ∈ B | ((f x,W x),r x) = ((j,w),s)} with hD
  have mD {x} (h : x ∈ D) : x ∈ B ∧ f x = j ∧ W x = w ∧ r x = s := by
    obtain ⟨u,v⟩ := mem_filter.mp h
    simp only [Prod.mk.injEq] at v
    exact ⟨u,v.1.1,v.1.2,v.2⟩
  obtain ⟨x₀,h₀⟩ := card_pos.mp (Nat.zero_lt_of_lt big)
  set L := w.length with hL
  have wL {x} (h : x ∈ D) : wd j x (x+n) = L := by
    obtain ⟨-,e,v,-⟩ := mD h
    have := congrArg List.length v
    simp only [W] at this
    rw [length_seg,Nat.add_sub_cancel_left,e] at this
    exact this
  have L1 : L ≤ H := by have := f1 x₀ (mD h₀).1; rwa [(mD h₀).2.1,wL h₀] at this
  have L2 : H < 2*L := by have := f2 x₀ (mD h₀).1; rwa [(mD h₀).2.1,wL h₀] at this
  have ap {x y} (hx : x ∈ D) (hy : y ∈ D) (l : x < y) : an j x+L ≤ an j y+1 := by
    have := anc_disj (j := j) (disj x (mD hx).1 y (mD hy).1 l)
    have := an_bn (j := j) (show x < x+n by omega)
    have := wL hx
    unfold wd at this; omega
  have inj : Set.InjOn (an j) D := by
    intro x hx y hy e
    rcases Nat.lt_trichotomy x y with l | l | l
    · have := ap hx hy l; omega
    · exact l
    · have := ap hy hx l; omega
  set S₀ := D.image (an j) with hS
  have c₀ : #S₀ = #D := card_image_of_injOn inj
  have nest : ∀ a ∈ S₀, ∀ c ∈ S₀, a < c → a+L ≤ c+1 := by
    intro a ha c hc l
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
    refine ap hx hy ?_
    by_contra! z
    rcases z.eq_or_lt with z | z
    · rw [z] at l; exact lt_irrefl _ l
    · have := ap hy hx z; omega
  have row : ∀ a ∈ S₀, a < Kol.u s ∧ ∀ i < s, Kol.u i ≤ a := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨-,e,-,v⟩ := mD hx
    have p := Nat.find_spec (ex_row (an j x))
    have q := fun i => Nat.find_min (ex_row (an j x)) (m := i)
    have v : Nat.find (ex_row (an j x)) = s := by rw [← v]; simp only [r,a,e]
    rw [v] at p
    exact ⟨p,fun i hi => not_lt.mp (q i (by rw [v]; exact hi))⟩
  have s0 : 0 < s := by
    by_contra! z
    have sub : S₀ ⊆ range 2 := fun a ha => mem_range.mpr (by
      have := (row a ha).1
      rwa [Nat.le_zero.mp z] at this)
    have := card_le_card sub
    rw [card_range] at this
    omega
  obtain ⟨T,T1,T2,T3⟩ := thin (by omega) S₀ nest
  -- drop the last interval of the row
  have ne : T.Nonempty := card_pos.mp (by omega)
  have ne₀ := ne.mono T1
  set z := S₀.max' ne₀ with hz
  obtain ⟨U,U1,U2,U3⟩ : ∃ U ⊆ T, m ≤ #U ∧ ∀ a ∈ U, a < z := by
    by_cases zT : z ∈ T
    · have nest' : ∀ a ∈ S₀.erase z, ∀ c ∈ S₀.erase z, a < c → a+L ≤ c+1 :=
        fun a ha c hc => nest a (mem_of_mem_erase ha) c (mem_of_mem_erase hc)
      refine ⟨T.erase z,erase_subset _ _,?_,fun a ha => ?_⟩
      · rw [card_erase_of_mem zT]; omega
      · exact lt_of_le_of_ne (le_max' _ _ (T1 (mem_of_mem_erase ha))) (ne_of_mem_erase ha)
    · exact ⟨T,Subset.rfl,by omega,fun a ha =>
        lt_of_le_of_ne (le_max' _ _ (T1 ha)) fun e => zT (e ▸ ha)⟩
  refine ⟨j,L,s-1,w,U,?_,L1,L2,?_,U2,fun a ha => ?_,fun a ha c hc => T3 a (U1 ha) c (U1 hc)⟩
  · rw [← (mD h₀).2.1]; exact fJ _ (mD h₀).1
  · have g := (row _ (mem_image_of_mem _ h₀)).2 (s-1) (by omega)
    have t := Kol.Pairs.u_ge (s-1)
    have v := dbl (a := an j x₀) (j := j) (by omega) (by rw [← (mD h₀).2.1]; exact f7 _ (mD h₀).1)
    have := an_le (j := j) (x := x₀)
    have := (last x₀ (mD h₀).1).1
    have := Kol.Pairs.u_double (s-1) 1
    rw [pow_one] at this
    omega
  · have ha' := T1 (U1 ha)
    have := nest a ha' z (max'_mem _ _) (U3 a ha)
    have := (row z (max'_mem _ _)).1
    refine ⟨(row a ha').2 _ (by omega),by rw [Nat.sub_add_cancel s0]; omega,?_⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha'
    obtain ⟨xB,e,v,-⟩ := mD hx
    have l := anc_last (j := j) (last x xB).2 (by omega)
    rw [wL hx] at l
    refine ⟨?_,l⟩
    rw [← v]; simp only [W,a]; rw [e,wL hx]

/-- The words at x and y agree over L letters, and the columns agree for exactly t bits. -/
def Split (L t x y : ℕ) : Prop :=
  seg x (x+L) = seg y (y+L) ∧ phs t x = phs t y ∧ phs (t+1) x ≠ phs (t+1) y

/-- 2^d groups of 2^d disjoint occurrences of one word of length L in one row ending by N, in
spatial order, with d common split heights, every occurrence being last at precision j. -/
def Ordered (N L d j : ℕ) : Prop :=
  ∃ (i : ℕ) (W : List Bool) (t : Fin d → ℕ) (G : (Fin d → Bool) → Finset ℕ),
    W.length = L ∧ Kol.u (i+1) ≤ N ∧ StrictMono t ∧ (∀ r, d ≤ t r ∧ t r+2*d ≤ j) ∧
    (∀ a, #(G a) = 2^d) ∧
    (∀ a, ∀ x ∈ G a, Kol.u i ≤ x ∧ x+L ≤ Kol.u (i+1) ∧ seg x (x+L) = W ∧ LastAt j L x) ∧
    (∀ a, ∀ x ∈ G a, ∀ y ∈ G a, x < y → x+L ≤ y) ∧
    (∀ a c, a ≠ c → (∀ x ∈ G a, ∀ y ∈ G c, x+L ≤ y) ∨ ∀ x ∈ G a, ∀ y ∈ G c, y+L ≤ x) ∧
    ∀ a c r, (∀ s < r, a s = c s) → a r ≠ c r → ∀ x ∈ G a, ∀ y ∈ G c, Split L (t r) x y

lemma phs_all (h : ℕ) : phs h x = phs h y ↔ ∀ s < h, (P^[s] x).bodd = (P^[s] y).bodd := by
  unfold phs
  rw [List.map_inj_left]
  exact forall_congr' fun s => by rw [List.mem_range]

theorem core {W : List Bool} {z : ℝ} (z0 : 0 < z) (z1 : z ≤ 1) (hN : Kol.u (i+1) ≤ N)
    (hS : ∀ a ∈ S, Kol.u i ≤ a ∧ a+L ≤ Kol.u (i+1) ∧ seg a (a+L) = W ∧ LastAt j L a)
    (disj : ∀ a ∈ S, ∀ c ∈ S, a < c → a+L ≤ c) (big : (1+z)^j < (#S:ℝ)*z^(4*d)) :
    Ordered N L d j := by
  have ne : S.Nonempty := by
    by_contra! w
    rw [w,card_empty,Nat.cast_zero,zero_mul] at big
    exact absurd big (not_lt.mpr (by positivity))
  obtain ⟨x₀,h₀⟩ := ne
  obtain ⟨t,G,g1,g2,g3,g4,g5⟩ := select (b := fun x s => (P^[s] x).bodd) z0 z1 (by
    intro x hx y hy e
    have e := (phs_all j).mpr e
    rcases Nat.lt_trichotomy x y with l | l | l
    · exact absurd e.symm ((hS x hx).2.2.2 y l ((hS y hy).2.2.1.trans (hS x hx).2.2.1.symm))
    · exact l
    · exact absurd e ((hS y hy).2.2.2 x l ((hS x hx).2.2.1.trans (hS y hy).2.2.1.symm))) big
  have m (a) {x} (h : x ∈ G a) := (g3 a).1 h
  refine ⟨i,W,t,G,?_,hN,g1,fun r => ⟨(g2 r).1,(g2 r).2.le⟩,fun a => (g3 a).2,
    fun a x hx => hS x (m a hx),fun a x hx y hy => disj x (m a hx) y (m a hy),?_,?_⟩
  · rw [← (hS x₀ h₀).2.2.1,length_seg,Nat.add_sub_cancel_left]
  · intro a c h
    rcases g4 a c h with w | w
    · exact Or.inl fun x hx y hy => disj x (m a hx) y (m c hy) (w x hx y hy)
    · exact Or.inr fun x hx y hy => disj y (m c hy) x (m a hx) (w x hx y hy)
  · intro a c r e d x hx y hy
    obtain ⟨u,v⟩ := g5 a c r e d x hx y hy
    refine ⟨(hS x (m a hx)).2.2.1.trans (hS y (m c hy)).2.2.1.symm,(phs_all _).mpr u,fun w => ?_⟩
    exact v ((phs_all _).mp w _ (Nat.lt_succ_self _))

/-- The same pairs keep their split heights at every offset. -/
theorem Split.offset {t o : ℕ} (h : Split L t x y) (ho : o ≤ L) :
    Split (L-o) t (x+o) (y+o) := by
  have w (o l : ℕ) (hl : o+l ≤ L) : seg (x+o) (x+o+l) = seg (y+o) (y+o+l) := by
    have := MR.seg_sub h.1 (Nat.le_add_right x o) (show x+o+l ≤ x+L by omega)
    rwa [show x+o-x+y = y+o by omega] at this
  have col (s o : ℕ) (ho : o ≤ L) : phs s (x+o) = phs s (y+o) ↔ phs s x = phs s y := by
    induction o with
    | zero => exact Iff.rfl
    | succ o ih =>
      have e := w o 1 ho
      rw [seg_single,seg_single] at e
      exact (Dek.phs_step_iff (List.cons.inj e).1).trans (ih (by omega))
  exact ⟨w o _ (by omega),(col t o ho).mpr h.2.1,fun e => h.2.2 ((col _ o ho).mp e)⟩

/-- The first group has 2^d common strictly later witnesses at every height. -/
theorem Ordered.witnesses (h : Ordered N L d j) (L0 : 0 < L) : ∃ (t : Fin d → ℕ) (A : Finset ℕ)
    (V : Fin d → Finset ℕ), StrictMono t ∧ (∀ r, d ≤ t r ∧ t r+2*d ≤ j) ∧ #A = 2^d ∧
    (∀ r, #(V r) = 2^d) ∧ (∀ x ∈ A, x+L ≤ N ∧ LastAt j L x) ∧
    ∀ r, ∀ x ∈ A, ∀ y ∈ V r, x+L ≤ y ∧ ∀ o ≤ L, Split (L-o) (t r) (x+o) (y+o) := by
  classical
  obtain ⟨i,W,t,G,-,hN,g1,g2,g3,g4,-,g6,g7⟩ := h
  have ne (a) : (G a).Nonempty := card_pos.mp (by rw [g3 a]; positivity)
  obtain ⟨a,-,ha⟩ := exists_min_image (univ : Finset (Fin d → Bool)) (fun a => (G a).min' (ne a))
    univ_nonempty
  refine ⟨t,G a,fun r => G fun s => if s = r then !(a s) else a s,g1,g2,g3 a,fun r => g3 _,
    fun x hx => ⟨(g4 a x hx).2.1.trans hN,(g4 a x hx).2.2.2⟩,fun r x hx y hy => ?_⟩
  have d1 : a r ≠ (if r = r then !(a r) else a r) := by
    rw [ite_eq_left rfl]; cases a r <;> decide
  refine ⟨?_,fun o ho => (g7 a _ r (fun s hs => by rw [ite_eq_right hs.ne]) d1 x hx y hy).offset ho⟩
  rcases g6 a (fun s => if s = r then !(a s) else a s) (fun e => d1 (congrFun e r)) with w | w
  · exact w x hx y hy
  · have p := w _ (min'_mem _ (ne a)) _ (min'_mem _ (ne fun s => if s = r then !(a s) else a s))
    have q := ha (fun s => if s = r then !(a s) else a s) (mem_univ _)
    omega

#print axioms word_count
#print axioms classes
#print axioms core
#print axioms Ordered.witnesses
end Kol.Groups
