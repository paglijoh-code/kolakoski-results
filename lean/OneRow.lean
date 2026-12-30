import OneRange
import OneNative
import KolakoskiCore.ReturnsScan

/-! one-defect: one row of the finite search contains every list that starts there. -/
namespace Kol.One
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Kol.Pairs Kol.RN
variable {a b c d e f x y z w m s u g q hi lo i j n N B M T b' : ℕ}

/-! ### Bits -/

lemma sh {n i j s : ℕ} (h : n.testBit i = true) (e : j = i+s) : (n <<< s).testBit j = true := by
  subst e
  rw [Nat.testBit_shiftLeft,Nat.add_sub_cancel,h]
  simp

lemma or_l {m n i : ℕ} (h : m.testBit i = true) : (m ||| n).testBit i = true := by
  rw [Nat.testBit_or,h,Bool.true_or]
lemma or_r {m n i : ℕ} (h : n.testBit i = true) : (m ||| n).testBit i = true := by
  rw [Nat.testBit_or,h,Bool.or_true]
lemma and_i {m n i : ℕ} (h : m.testBit i = true) (g : n.testBit i = true) :
    (m &&& n).testBit i = true := by
  rw [Nat.testBit_and,h,g,Bool.true_and]

lemma low (h : w < 160) : (2^160-1 : ℕ).testBit w = true := by
  rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true h

lemma fld_bit (h : w < 160) : (fld m).testBit (320*m+w) = true := sh (low h) (Nat.add_comm _ _)

lemma pick_bit {p : ℕ → Bool} (hm : m < 6) (h : w < 160) (hp : p m = true) :
    (pick p).testBit (320*m+w) = true := by
  have t : (if p m then fld m else 0).testBit (320*m+w) = true := by
    rw [hp]; exact fld_bit h
  clear hp
  unfold pick
  interval_cases m
  · exact or_l (or_l (or_l (or_l (or_l t))))
  · exact or_l (or_l (or_l (or_l (or_r t))))
  · exact or_l (or_l (or_l (or_r t)))
  · exact or_l (or_l (or_r t))
  · exact or_l (or_r t)
  · exact or_r t

lemma ones_bit (hm : m < 6) : ones.testBit (320*m) = true := by
  interval_cases m <;> decide +kernel

lemma put {v : ℕ} (hv : v.testBit (320*u+w) = true) (f : fits s u = true) (hu : u < 6)
    (hw : w < 160) (e : m = s+u) : ((v &&& pick (fits s)) <<< (320*s)).testBit (320*m+w) = true :=
  sh (and_i hv (pick_bit hu hw f)) (by omega)

lemma acc_bit {pt : Array ℕ} {last : Bool} {L : ℕ → Row} {v : ℕ} (G : ℕ) :
    ∀ r, (r.testBit i = true ∨ ∃ g < G, okg pt last v hi b x g = true ∧
      ((L (b+g)).c <<< g).testBit i = true) → (acc pt last L v hi b x G r).testBit i = true := by
  induction G with
  | zero =>
    rintro r (h | ⟨g,h,_⟩)
    · exact h
    · omega
  | succ G ih =>
    rintro r h
    unfold acc
    refine ih _ ?_
    rcases h with h | ⟨g,l,o,h⟩
    · left; split
      · exact or_l h
      · exact h
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | l
      · left; rw [ite_eq_left o]; exact or_r h
      · exact Or.inr ⟨g,l,o,h⟩

/-! ### What a row means -/

/-- The labels below the range from x to y are allowed by m. -/
def Fit (m x y : ℕ) := lab none x y ≤ m/3 ∧ lab (some false) x y+lab (some true) x y ≤ m%3

/-- What can follow a gap that ends at the start b. -/
def Tail (m b y b' : ℕ) := y = b ∨ ∃ f, (f = b ∨ f = b+1) ∧ Strip b f y b' ∧ Fit m b y

structure Spec (hi b : ℕ) (r : Row) : Prop where
  q : ∀ x e f, Quiet x b e f → e ≤ hi → r.q = e-b
  Q : ∀ x y b' m w, 5 ≤ x → Strip x b y b' → (∃ e f, Quiet x b e f) → y = b+w → y ≤ hi →
    m < 6 → Fit m x y → r.Q.testBit (320*m+w) = true
  n : ∀ x y b' m w, 5 ≤ x → Strip x b y b' → (¬ ∃ e f, Quiet x b e f) → y = b+w → y ≤ hi →
    m < 6 → Fit m x y → r.n.testBit (320*m+w) = true
  u : r.u = r.Q ||| r.n
  c : ∀ y b' m w, 5 ≤ b → Tail m b y b' → y = b+w → y ≤ hi → m < 6 → r.c.testBit (320*m+w) = true

lemma Spec.bit {r : Row} (S : Spec hi b r) (hx : 5 ≤ x) (h : Strip x b y b') (e : y = b+w)
    (l : y ≤ hi) (hm : m < 6) (F : Fit m x y) : r.u.testBit (320*m+w) = true := by
  rw [S.u]
  by_cases q : ∃ e f, Quiet x b e f
  · exact or_l (S.Q x y b' m w hx h q e l hm F)
  · exact or_r (S.n x y b' m w hx h q e l hm F)

/-- The letters and the positions below M. -/
structure Tab (a : ByteArray) (pt : Array ℕ) (M : ℕ) : Prop where
  k : Kb a M
  p : ∀ c < M, pt[c]! = P c

section
variable {a : ByteArray} {pt : Array ℕ} {last : Bool} {L : ℕ → Row} (t : Tab a pt M)
include t

lemma sides_ok (hc : c+1 < M) (h : k (c-1) ≠ k (c+1)) : sides a c = true := by
  unfold sides
  rw [t.k _ (by omega),t.k _ hc]
  revert h
  cases k (c-1) <;> cases k (c+1) <;> decide

lemma one_bit {F : Row → ℕ} (hM : hi+6 < M) (hc : 5 ≤ c) (l : c+1 ≤ hi) (m1 : Mx Supply c (c+1))
    (h : (F (L (c+1))).testBit i = true) : (one a L hi c F).testBit i = true := by
  unfold one
  rw [sides_ok t (by omega) (single_sides m1 hc),decide_eq_true l]
  exact h

section
variable (A : ¬ Supply 3 3) (R : Rows Supply B)
include A R

lemma word_ok (h : Quiet x b e f) (hM : b+5 < M) : word a b = e-b := by
  have l := h.lt
  have w := h.width A R
  have s4 : seg b (b+4) = [k b,k (b+1),k (b+2),k (b+3)] := by
    rw [seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_self]
  have s5 : seg b (b+5) = [k b,k (b+1),k (b+2),k (b+3),k (b+4)] := by
    rw [seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),
      seg_cons (by omega),seg_self]
  have par := Nat.mod_two_of_bodd b
  have st := h.step A R
  unfold word
  rw [t.k b (by omega),t.k (b+1) (by omega),t.k (b+2) (by omega),t.k (b+3) (by omega),
    t.k (b+4) (by omega)]
  rcases w with rfl | rfl
  · rw [s4] at st
    rcases st with ⟨p,o,_⟩ | ⟨p,o,_⟩ | ⟨p,o,_⟩ | ⟨p,o,_⟩ | ⟨p,o,_⟩ <;>
      simp only [Gap.D,Gap.X,Gap.Y,Gap.Z,List.cons.injEq,reduceCtorEq,and_false] at p
    all_goals (rw [o] at par; simp only [p,bb,par]; simp)
  · rw [s5] at st
    rcases st with ⟨p,o,_⟩ | ⟨p,o,_⟩ | ⟨p,o,_⟩ | ⟨p,o,_⟩ | ⟨p,o,_⟩ <;>
      simp only [Gap.D,Gap.X,Gap.Y,Gap.Z,List.cons.injEq,reduceCtorEq,and_false] at p
    rw [o] at par
    simp only [p,bb,par]
    simp

end
end

/-! ### Labels of a first gap and of the rest -/

lemma arith {m κ j : ℕ} (h : m < 6) (_ : κ ≤ 1) (h2 : j ≤ 2) (h3 : κ ≤ m/3) (h4 : j ≤ m%3) :
    3*κ+j ≤ m ∧ (m-(3*κ+j))/3 = m/3-κ ∧ (m-(3*κ+j))%3 = m%3-j ∧
      fits (3*κ+j) (m-(3*κ+j)) = true := by
  have a1 : 3*κ+j ≤ m := by omega
  have a2 : (m-(3*κ+j))/3 = m/3-κ := by omega
  have a3 : (m-(3*κ+j))%3 = m%3-j := by omega
  refine ⟨a1,a2,a3,?_⟩
  unfold fits
  rw [a2,a3,Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff]
  omega

/-- The label of the range from x to e. -/
noncomputable def tag (x e : ℕ) := 3*lab none x e+(lab (some false) x e+lab (some true) x e)

section
variable (A : ¬ Supply 3 3) (R : Rows Supply B) (U : OneContact)
include A R U

lemma Fit.split (F : Fit m x y) (hm : m < 6) (hx : 3 ≤ x) (xe : x < e) (ey : e < y)
    (n : y ≤ left x) : tag x e ≤ m ∧ fits (tag x e) (m-tag x e) = true ∧ Fit (m-tag x e) e y := by
  have h0 := lab_add A R U hx xe le_rfl ey.le n none
  have h1 := lab_add A R U hx xe le_rfl ey.le n (some false)
  have h2 := lab_add A R U hx xe le_rfl ey.le n (some true)
  have l0 := lab_le none x e
  have l1 := lab_le (some false) x e
  have l2 := lab_le (some true) x e
  obtain ⟨F1,F2⟩ := F
  obtain ⟨p,q,r,s⟩ := arith hm l0 (show lab (some false) x e+lab (some true) x e ≤ 2 by omega)
    (by omega) (by omega)
  refine ⟨p,s,?_,?_⟩ <;> unfold tag
  · rw [q]; omega
  · rw [r]; omega
end

lemma Fit.self (F : Fit m x e) (hm : m < 6) :
    tag x e ≤ m ∧ fits (tag x e) (m-tag x e) = true := by
  have l0 := lab_le none x e
  have l1 := lab_le (some false) x e
  have l2 := lab_le (some true) x e
  obtain ⟨p,_,_,s⟩ := arith hm l0 (show lab (some false) x e+lab (some true) x e ≤ 2 by omega)
    F.1 F.2
  exact ⟨p,s⟩

lemma tag_facts (x e : ℕ) : tag x e < 6 ∧ tag x e/3 = lab none x e ∧
    tag x e%3 = lab (some false) x e+lab (some true) x e := by
  have l0 := lab_le none x e
  have l1 := lab_le (some false) x e
  have l2 := lab_le (some true) x e
  unfold tag; omega

lemma fit_child (x e : ℕ) : Fit (tag x e) (left x) (left e) := by
  have (i : Option Bool) : lab i (left x) (left e) ≤ lab i x e :=
    lab_mono fun ⟨lo,hi,e,u⟩ => ⟨lo,hi,e,u.child⟩
  obtain ⟨_,p,q⟩ := tag_facts x e
  have h0 := this none
  have h1 := this (some false)
  have h2 := this (some true)
  exact ⟨by rw [p]; exact h0,by rw [q]; omega⟩

/-! ### The row that the program computes -/

section
variable {a : ByteArray} {pt : Array ℕ} {last : Bool} {L nx : ℕ → Row} (t : Tab a pt M)
  (A : ¬ Supply 3 3) (R : Rows Supply B) (U : OneContact) (G : ∀ u ≥ 5, GapBound u)
  (hM : hi+6 < M) (hb : b ≤ hi)
  (IL : ∀ c, b < c → c ≤ hi → Spec hi c (L c))
  (IN : last = true ∨ (right b ≤ left hi → Spec (left hi) (right b) (nx (right b))))

include t A R hM hb IN in
lemma q_ok (h : Quiet x b e f) (l : e ≤ hi) :
    qOf a pt last (nx (right b)) hi b (right b) = e-b := by
  have lt := h.lt
  have w := word_ok t A R h (by omega)
  have ne : (e-b != 0) = true := by simp only [bne_iff_ne]; omega
  have be : b+(e-b) = e := by omega
  unfold qOf
  dsimp only
  rw [w,ne,be,decide_eq_true l,t.p e (by omega)]
  have o : (last || (nx (right b)).q == P e-1-right b) = true := by
    rcases IN with r | r
    · rw [r,Bool.true_or]
    · have pl := h.pad.lt
      have le : left e ≤ left hi := Nat.sub_le_sub_right (P_mono l) 1
      rw [(r (by omega)).q _ _ _ h.pad le]
      simp [left]
  rw [o]
  rfl

include t A R U G hM IL in
lemma Q_ok (hx : 5 ≤ x) (h : Strip x b y b') (Qu : Quiet x b e f) (ew : y = b+w) (l : y ≤ hi)
    (hm : m < 6) (F : Fit m x y) : (QOf a L hi b (e-b)).testBit (320*m+w) = true := by
  have lt := Qu.lt
  have wd := (list_bound A R U hx (fun u hu => G u (by omega)) h).1
  have cl := cost_le x y
  have ne : ¬ (e-b == 0) = true := by simp only [beq_iff_eq]; omega
  have be : b+(e-b) = e := by omega
  unfold QOf
  rw [ite_eq_right ne]
  dsimp only
  rw [be]
  obtain ⟨e',f',nx',o⟩ := h.next
  obtain ⟨_,rfl,rfl⟩ := Qu.nx.first nx'
  rcases o with ⟨rfl,_⟩ | ⟨ey,_,ef,fe,st⟩
  · exact or_l (or_l (or_l (sh (ones_bit hm) (by omega))))
  have xe := Qu.nx.2.2.1
  have mono (i : Option Bool) : lab i e y ≤ lab i x y := by
    have := lab_add A R U (show 3 ≤ x by omega) xe le_rfl ey.le h.near i; omega
  have F' : Fit m e y := ⟨(mono _).trans F.1,(Nat.add_le_add (mono _) (mono _)).trans F.2⟩
  have Sf := fun c h1 h2 => IL c h1 h2
  by_cases q : ∃ g i, Quiet e f g i
  · obtain ⟨g,i,q⟩ := q
    obtain rfl : f = e := by
      by_contra ne
      obtain rfl : f = e+1 := by omega
      exact no_single A R Qu q (by omega)
    obtain ⟨g',i',nx2,o⟩ := st.next
    have gg : g = g' := (q.nx.first nx2).2.1
    have gy : g ≤ y := by rcases o with o | o <;> omega
    have ev : Evt (some b.bodd) x g := ⟨b,f,i,⟨Qu,q⟩,rfl⟩
    obtain ⟨c1,c2⟩ := lab_front A R U (show 3 ≤ x by omega) ev xe gy ey.le
    have c3 := c2 (some false)
    have c4 := c2 (some true)
    have sm : lab (some false) f y+lab (some true) f y+1 ≤
        lab (some false) x y+lab (some true) x y := by
      generalize b.bodd = p at c1
      cases p <;> omega
    obtain ⟨F1,F2⟩ := F
    have c5 := c2 none
    have b1 := (Sf f lt (by omega)).Q f y b' (m-1) (y-f) (by omega) st ⟨g,i,q⟩ (by omega) l
      (by omega) ⟨by omega,by omega⟩
    refine or_l (or_r (sh (i := 320*m+(y-f)) ?_ (by omega)))
    refine put (s := 1) (u := m-1) b1 ?_ (by omega) (by omega) (by omega)
    unfold fits
    rw [Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff]
    omega
  · rcases Nat.eq_or_lt_of_le ef with rfl | ef
    · exact or_l (or_l (or_r (sh ((Sf e lt (by omega)).n e y b' m (y-e) (by omega) st q
        (by omega) l hm F') (by omega))))
    · obtain rfl : f = e+1 := by omega
      refine or_r (sh (i := 320*m+(y-(e+1))) (one_bit t hM (by omega) (by omega) st.first ?_)
        (by omega))
      exact (Sf (e+1) (by omega) (by omega)).n e y b' m _ (by omega) st q (by omega) l hm F'

include t hM IL in
lemma u1_ok (hb : 5 ≤ b) (h : y = b ∨ (Strip b (b+1) y b' ∧ Fit m b y)) (ew : y = b+w)
    (l : y ≤ hi) (hm : m < 6) :
    (ones ||| one a L hi b Row.u <<< 1).testBit (320*m+w) = true := by
  rcases h with h | ⟨h,F⟩
  · obtain rfl : w = 0 := by omega
    exact or_l (ones_bit hm)
  · have := h.lt
    refine or_r (sh (i := 320*m+(y-(b+1))) (one_bit t hM hb (by omega) h.first ?_) (by omega))
    exact (IL (b+1) (by omega) (by omega)).bit hb h (by omega) l hm F

include t A R U G hM hb IL IN in
lemma n_ok (hx : 5 ≤ x) (h : Strip x b y b') (nq : ¬ ∃ e f, Quiet x b e f) (ew : y = b+w)
    (l : y ≤ hi) (hm : m < 6) (F : Fit m x y) :
    (nOf pt last (nx (right b)) L hi b (right b)
      (ones ||| one a L hi b Row.u <<< 1)).testBit (320*m+w) = true := by
  have wd := (list_bound A R U hx (fun u hu => G u (by omega)) h).1
  have cl := cost_le x y
  obtain ⟨e,f,n,o⟩ := h.next
  have xe := n.2.2.1
  have xb := h.first.2.1
  have bf := h.first.lt n.2.1 xe
  have ey : e ≤ y := by rcases o with o | o <;> omega
  have be : b ≤ e := by rcases o with o | o <;> omega
  have near := h.near
  obtain ⟨G1,G2⟩ := G x hx b e f n (by omega) (by omega)
  have G2 := G2.resolve_left fun q => nq ⟨e,f,q⟩
  obtain ⟨t6,t3,tm⟩ := tag_facts x e
  have cs : cost x e = lab none x e+(lab (some false) x e+lab (some true) x e) := by
    unfold cost; omega
  -- the label of the first gap and the rest
  obtain ⟨sm,ft,tl⟩ : tag x e ≤ m ∧ fits (tag x e) (m-tag x e) = true ∧
      Tail (m-tag x e) e y b' := by
    rcases o with ⟨rfl,_⟩ | ⟨ey,_,ef,fe,st⟩
    · obtain ⟨p,q⟩ := F.self hm
      exact ⟨p,q,Or.inl rfl⟩
    · obtain ⟨p,q,r⟩ := F.split A R U hm (by omega) xe ey near
      exact ⟨p,q,Or.inr ⟨f,by omega,st,r⟩⟩
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le be
  have cbit (hg : 1 ≤ g) : ((L (b+g)).c <<< g).testBit (320*(m-tag x (b+g))+w) = true :=
    sh ((IL (b+g) (by omega) (by omega)).c y b' _ (y-(b+g)) (by omega) tl (by omega) l
      (by omega)) (by omega)
  -- a wide gap passes the test
  have wide (g4 : 4 ≤ g) :
      okg pt last (fieldOf (nx (right b)) (tag x (b+g))) hi b (right b) g = true := by
    have cs := child_strip A n (by omega) (by omega)
    have lx := left_grows (show 3 ≤ x by omega)
    have ww := (list_bound A R U (show 5 ≤ left x by omega) (fun u hu => G u (by omega)) cs).1
    have cl := cost_le (left x) (left (b+g))
    have pl := cs.close
    have pg := SQ.P_add_ge (show b ≤ b+g by omega)
    have le : left (b+g) ≤ left hi := Nat.sub_le_sub_right (P_mono (by omega)) 1
    unfold okg
    rw [t.p (b+g) (by omega)]
    change (decide (4 ≤ g) && decide (b+g ≤ hi) && (decide (left (b+g)-right b ≤ 158) &&
      (last || (fieldOf (nx (right b)) (tag x (b+g))).testBit (left (b+g)-right b)))) = true
    have rl : right b ≤ left (b+g) := by unfold left right; omega
    rw [decide_eq_true g4,decide_eq_true (show b+g ≤ hi by omega),
      decide_eq_true (show left (b+g)-right b ≤ 158 by omega),Bool.true_and,Bool.true_and,
      Bool.true_and]
    rcases IN with r | r
    · rw [r,Bool.true_or]
    · have := (r (by omega)).bit (by omega) cs (w := left (b+g)-right b) (by omega) le t6
        (fit_child _ _)
      unfold fieldOf
      rw [and_i (m := (nx (right b)).u >>> (320*tag x (b+g)))
        (by rw [Nat.testBit_shiftRight]; exact this) (low (by omega)),Bool.or_true]
  have m6 : m-tag x (b+g) < 6 := by omega
  have w1 : w < 160 := by omega
  have em : m = tag x (b+g)+(m-tag x (b+g)) := by omega
  -- the bit in the accumulator
  have key (W r : ℕ) (hr : 4 ≤ g ∨ r.testBit (320*(m-tag x (b+g))+w) = true)
      (hW : g ≤ W) : (((acc pt last L (fieldOf (nx (right b)) (tag x (b+g))) hi b (right b)
        (min W (hi-b)+1) r) &&& pick (fits (tag x (b+g)))) <<< (320*tag x (b+g))).testBit
          (320*m+w) = true := by
    refine put (acc_bit _ _ ?_) ft m6 w1 em
    rcases hr with hr | hr
    · exact Or.inr ⟨g,by omega,wide hr,cbit (by omega)⟩
    · exact Or.inl hr
  have small (g3 : ¬ 4 ≤ g) : tag x (b+g) = 3 := by
    have s1 := lab_zero (short_gap A R n (by omega) false)
    have s2 := lab_zero (short_gap A R n (by omega) true)
    have := lab_le none x (b+g)
    unfold tag; omega
  unfold nOf
  dsimp only
  have cases : tag x (b+g) = 1 ∨ tag x (b+g) = 2 ∨ tag x (b+g) = 3 ∨ tag x (b+g) = 4 ∨
    tag x (b+g) = 5 := by omega
  have W4 (h : tag x (b+g) ≠ 3) : 4 ≤ g := by by_contra q; exact h (small q)
  rcases cases with v | v | v | v | v
  · have z := key 44 0 (Or.inl (W4 (by omega))) (by omega)
    rw [v] at z
    exact or_l (or_l (or_l (or_l z)))
  · have z := key 83 0 (Or.inl (W4 (by omega))) (by omega)
    rw [v] at z
    exact or_l (or_l (or_l (or_r z)))
  · have z := key 44 ((ones ||| one a L hi b Row.u <<< 1) ||| One.near L hi b 1 ||| One.near L hi b 2 |||
        One.near L hi b 3) ?_ (by omega)
    · rw [v] at z
      exact or_l (or_l (or_r z))
    · by_cases g4 : 4 ≤ g
      · exact Or.inl g4
      right
      have nb (g1 : 1 ≤ g) : (One.near L hi b g).testBit (320*(m-tag x (b+g))+w) = true := by
        unfold One.near
        rw [decide_eq_true (show b+g ≤ hi by omega)]
        exact cbit g1
      rcases (show g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 by omega) with rfl | rfl | rfl | rfl
      · refine or_l (or_l (or_l (u1_ok (b' := b') t hM IL (by omega) ?_ ew l m6)))
        rcases tl with tl | ⟨f',_,st,F'⟩
        · exact Or.inl tl
        · have q1 := st.first
          have : b < f' := by
            have := h.first.lt q1 (by omega); omega
          obtain rfl : f' = b+1 := by omega
          exact Or.inr ⟨st,F'⟩
      · exact or_l (or_l (or_r (nb (by omega))))
      · exact or_l (or_r (nb (by omega)))
      · exact or_r (nb (by omega))
  · have z := key 83 0 (Or.inl (W4 (by omega))) (by omega)
    rw [v] at z
    exact or_l (or_r z)
  · have z := key 122 0 (Or.inl (W4 (by omega))) (by omega)
    rw [v] at z
    exact or_r z

include t A R U G hM hb IL IN in
theorem row_ok : Spec hi b (mkRow a pt last nx L hi b) := by
  have px : pt[b]!+1 = right b := by rw [t.p b (by omega)]; rfl
  unfold mkRow
  rw [px]
  dsimp only
  have h1 : ∀ x y b' m w, 5 ≤ x → Strip x b y b' → (∃ e f, Quiet x b e f) → y = b+w → y ≤ hi →
      m < 6 → Fit m x y → (QOf a L hi b (qOf a pt last (nx (right b)) hi b (right b))).testBit
        (320*m+w) = true := by
    rintro x y b' m w hx h ⟨e,f,q⟩ ew l hm F
    have el : e ≤ y := by
      obtain ⟨e',f',n,o⟩ := h.next
      have := (q.nx.first n).2.1
      rcases o with o | o <;> omega
    rw [q_ok t A R hM hb IN q (by omega)]
    exact Q_ok t A R U G hM IL hx h q ew l hm F
  have h2 : ∀ x y b' m w, 5 ≤ x → Strip x b y b' → (¬ ∃ e f, Quiet x b e f) → y = b+w → y ≤ hi →
      m < 6 → Fit m x y → (nOf pt last (nx (right b)) L hi b (right b)
        (ones ||| one a L hi b Row.u <<< 1)).testBit (320*m+w) = true :=
    fun x y b' m w hx h q ew l hm F => n_ok t A R U G hM hb IL IN hx h q ew l hm F
  refine ⟨fun x e f h l => q_ok t A R hM hb IN h l,h1,h2,rfl,?_⟩
  rintro y b' m w b5 h ew l hm
  rcases h with h | ⟨f,rfl | rfl,st,F⟩
  · exact or_l (u1_ok (b' := b') t hM IL b5 (Or.inl h) ew l hm)
  · by_cases q : ∃ e g, Quiet f f e g
    · exact or_r (or_l (h1 _ _ _ _ _ b5 st q ew l hm F))
    · exact or_r (or_r (h2 _ _ _ _ _ b5 st q ew l hm F))
  · exact or_l (u1_ok t hM IL b5 (Or.inr ⟨st,F⟩) ew l hm)
end

#print axioms row_ok
end Kol.One
