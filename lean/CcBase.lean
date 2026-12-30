import KolakoskiCore.Crossing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Two tables without letters

A finite word is read from a column of digits. The sites of the word are its letters with the columns before them. The
counts of columns in the word and in its first image, and the two end columns, determine the counts of columns with
letters up to one number.
-/

namespace Kol.Cc

open List

/-- The letters of `W` with the columns before them. -/
def sites : List Bool → List Bool → List (List Bool × Bool)
  | [], _ => []
  | a :: W, c => (c, a) :: sites W (g a c)

/-- The sites of the image that come from one site. -/
def kids : List Bool × Bool → List (List Bool × Bool)
  | ([], _) => []
  | (e :: z, a) => (z, e) :: if a then [(g e z, e)] else []

lemma sites_append (U V c : List Bool) : sites (U ++ V) c = sites U c ++ sites V (Bf U c) := by
  induction U generalizing c with
  | nil => rw [Bf_nil_left]; rfl
  | cons a U ih =>
    have : Bf (a :: U) c = Bf U (g a c) := by rw [← singleton_append, Bf_append]; rfl
    rw [cons_append, sites, sites, ih, this, cons_append]

lemma length_sites (W c : List Bool) : (sites W c).length = W.length := by
  induction W generalizing c with
  | nil => rfl
  | cons a W ih => rw [sites, length_cons, length_cons, ih]

lemma sites_fst (W c : List Bool) : ∀ s ∈ sites W c, s.1.length = c.length := by
  induction W generalizing c with
  | nil => intro s hs; exact absurd hs not_mem_nil
  | cons a W ih =>
    intro s hs
    rcases mem_cons.1 hs with rfl | hs
    · rfl
    · rw [ih _ s hs, length_g]

/-- The sites of the image are the children of the sites. -/
lemma sites_E (W : List Bool) (e : Bool) (z : List Bool) : sites (E e W) z = (sites W (e :: z)).flatMap kids := by
  induction W generalizing e z with
  | nil => rfl
  | cons a W ih =>
    rw [E_cons, sites_append, ih, Bf_replicate, sites, flatMap_cons, g_cons]
    congr 1
    cases a <;> rfl

/-- The sites of the `j`-th image. -/
lemma sites_Wf (W ts y : List Bool) :
    sites (Wf W ts) y = (fun L => L.flatMap kids)^[ts.length] (sites W (ts ++ y)) := by
  induction ts generalizing W with
  | nil => rfl
  | cons t ts ih => rw [Wf_cons, ih, sites_E, length_cons, Function.iterate_succ_apply]; rfl

/-- The table of a list of sites: how often the letter `e` stands behind the column `y`. -/
def tab (L : List (List Bool × Bool)) (e : Bool) (y : List Bool) : ℤ := L.count (y, e)

/-- Counts per column, without letters. -/
def front (L : List (List Bool × Bool)) (c : List Bool) : ℤ := (L.map Prod.fst).count c

/-- Counts of the columns behind the sites. -/
def back (L : List (List Bool × Bool)) (c : List Bool) : ℤ := (L.map fun s => g s.2 s.1).count c

lemma front_eq (L : List (List Bool × Bool)) (c : List Bool) : front L c = tab L false c + tab L true c := by
  unfold front tab
  induction L with
  | nil => rfl
  | cons s L ih =>
    obtain ⟨x, a⟩ := s
    simp only [map_cons, count_cons, Nat.cast_add, ih, beq_iff_eq, Prod.mk.injEq]
    by_cases h : x = c <;> cases a <;> simp [h] <;> ring

lemma g_inj {a : Bool} {x y : List Bool} : g a x = g a y ↔ x = y :=
  ⟨fun h => by rw [← ginv_g a x, h, ginv_g], fun h => by rw [h]⟩

lemma g_eq {a : Bool} {x y : List Bool} : g a x = y ↔ x = ginv a y :=
  ⟨fun h => by rw [← h, ginv_g], fun h => by rw [h, g_ginv]⟩

lemma length_ginv (a : Bool) (y : List Bool) : (ginv a y).length = y.length := by
  rw [← length_g a, g_ginv]

/-- The table of the image. -/
def next {R : Type*} [Add R] (t : Bool → List Bool → R) (e : Bool) (y : List Bool) : R :=
  t false (e :: y) + t true (e :: y) + t true (e :: ginv e y)

lemma tab_next (L : List (List Bool × Bool)) : tab (L.flatMap kids) = next (tab L) := by
  funext e y
  unfold next tab
  induction L with
  | nil => rfl
  | cons s L ih =>
    obtain ⟨x, a⟩ := s
    rw [flatMap_cons, count_append, Nat.cast_add, ih]
    simp only [count_cons, Nat.cast_add]
    have key : ((kids (x, a)).count (y, e) : ℤ) = ((if (x, a) == (e :: y, false) then 1 else 0 : ℕ) : ℤ) +
        ((if (x, a) == (e :: y, true) then 1 else 0 : ℕ) : ℤ) +
        ((if (x, a) == (e :: ginv e y, true) then 1 else 0 : ℕ) : ℤ) := by
      cases x with
      | nil => simp [kids]
      | cons e' z =>
        by_cases he : e' = e
        · subst he
          cases a <;> simp [kids, count_cons, g_eq, add_comm]
        · cases a <;> simp [kids, he]
    rw [key]; ring

lemma back_eq (L : List (List Bool × Bool)) (e : Bool) (z : List Bool) :
    back L ((!e) :: g e z) = tab L false (e :: z) + tab L true (e :: ginv e z) := by
  unfold back tab
  induction L with
  | nil => rfl
  | cons s L ih =>
    obtain ⟨x, a⟩ := s
    simp only [map_cons, count_cons, Nat.cast_add, ih]
    have key : ((if g a x == (!e) :: g e z then 1 else 0 : ℕ) : ℤ) =
        ((if (x, a) == (e :: z, false) then 1 else 0 : ℕ) : ℤ) +
        ((if (x, a) == (e :: ginv e z, true) then 1 else 0 : ℕ) : ℤ) := by
      cases x with
      | nil => simp [g_nil]
      | cons e' z' =>
        rw [g_cons]
        by_cases he : e' = e
        · subst he
          cases a
          · simp [g_inj]
          · simp [g_eq, ginv_g]
        · cases a <;> simp [he]
    linear_combination key

/-- The table of columns behind comes from the table of columns before, with one more at the end and one less at the
start. -/
lemma back_front (W c x : List Bool) : back (sites W c) x + (if c = x then 1 else 0) =
    front (sites W c) x + (if Bf W c = x then 1 else 0) := by
  unfold back front
  induction W generalizing c with
  | nil => rw [Bf_nil_left]; rfl
  | cons a W ih =>
    have e : Bf (a :: W) c = Bf W (g a c) := by rw [← singleton_append, Bf_append]; rfl
    have := ih (g a c)
    rw [e]
    simp only [sites, map_cons, count_cons, Nat.cast_add, beq_iff_eq]
    push_cast
    linear_combination this

section Solutions

variable {R : Type*} [CommRing R]

/-- Tables `u` (letters 2 of the word) and `r` (letters of the image) that solve the counting identities, for the
data: `n` before the sites, `b` behind the sites, `m` before the sites of the image. -/
structure Sol (h : ℕ) (n b : Bool → List Bool → R) (m : List Bool → R) (u r : Bool → List Bool → R) : Prop where
  one : ∀ e z, z.length = h → u e z - u e (ginv e z) = n e z - b (!e) (g e z)
  two : ∀ e z, z.length = h → r e z = b (!e) (g e z) + u e z
  sum : ∀ z, z.length = h → r false z + r true z = m z

/-- (2.3): the sum of the two tables is known. -/
lemma Sol.known {h : ℕ} {n b : Bool → List Bool → R} {m : List Bool → R} {u r : Bool → List Bool → R}
    (S : Sol h n b m u r) {z : List Bool} (hz : z.length = h) :
    u false z + u true z = m z - b true (g false z) - b false (g true z) := by
  have h1 := S.two false z hz
  have h2 := S.two true z hz
  have h3 := S.sum z hz
  rw [Bool.not_false] at h1
  rw [Bool.not_true] at h2
  linear_combination h3 - h1 - h2

/-- A function that does not change along the crossings is constant on the strings of one length. -/
lemma const_of_step {α : Type*} {h : ℕ} {D : List Bool → α} (H : ∀ a z, z.length = h → D (g a z) = D z)
    {x y : List Bool} (hx : x.length = h) (hy : y.length = h) : D x = D y := by
  have key : ∀ x y, gConn x y → x.length = y.length ∧ (x.length = h → D x = D y) := by
    intro x y hxy
    induction hxy with
    | rel x y s => obtain ⟨a, rfl⟩ := s; exact ⟨(length_g a x).symm, fun hx => (H a x hx).symm⟩
    | refl x => exact ⟨rfl, fun _ => rfl⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hy => (ih.2 (ih.1.trans hy)).symm⟩
    | trans x y z _ _ i1 i2 => exact ⟨i1.1.trans i2.1, fun hx => (i1.2 hx).trans (i2.2 (i1.1 ▸ hx))⟩
  exact (key x y (gConn_all x y (hx.trans hy.symm))).2 hx

/-- The change of a table by one number, with the sign of the letter. -/
def sg (e : Bool) (c : R) : R := if e then c else -c

/-- **Theorem 1 (a)**, for solutions: two solutions differ by one number. -/
theorem Sol.unique {h : ℕ} {n b : Bool → List Bool → R} {m : List Bool → R} {u r u' r' : Bool → List Bool → R}
    (S : Sol h n b m u r) (S' : Sol h n b m u' r') :
    ∃ c, ∀ e z, z.length = h → u' e z = u e z + sg e c ∧ r' e z = r e z + sg e c := by
  have opp : ∀ z, z.length = h → u' false z - u false z = -(u' true z - u true z) := fun z hz => by
    linear_combination S'.known hz - S.known hz
  have st : ∀ e z, z.length = h → u' e (g e z) - u e (g e z) = u' e z - u e z := fun e z hz => by
    have h1 := S.one e (g e z) (by rw [length_g, hz])
    have h2 := S'.one e (g e z) (by rw [length_g, hz])
    rw [ginv_g] at h1 h2
    linear_combination h2 - h1
  have cst : ∀ x y : List Bool, x.length = h → y.length = h → u' true x - u true x = u' true y - u true y := by
    intro x y hx hy
    refine const_of_step (D := fun z => u' true z - u true z) (fun a z hz => ?_) hx hy
    cases a with
    | true => exact st true z hz
    | false =>
      have h1 := opp z hz
      have h2 := opp (g false z) (by rw [length_g, hz])
      have h3 := st false z hz
      linear_combination h2 - h1 - h3
  refine ⟨u' true (replicate h false) - u true (replicate h false), fun e z hz => ?_⟩
  have h1 := cst z _ hz (length_replicate (n := h) (a := false))
  have hu : u' e z = u e z + sg e (u' true (replicate h false) - u true (replicate h false)) := by
    cases e with
    | true => simp only [sg, ite_true]; linear_combination h1
    | false =>
      have := opp z hz
      simp only [sg, Bool.false_eq_true, ite_false]; linear_combination this - h1
  refine ⟨hu, ?_⟩
  rw [S.two e z hz, S'.two e z hz, hu]; ring

/-- Every number gives a solution. -/
theorem Sol.shift {h : ℕ} {n b : Bool → List Bool → R} {m : List Bool → R} {u r : Bool → List Bool → R}
    (S : Sol h n b m u r) (c : R) : Sol h n b m (fun e z => u e z + sg e c) fun e z => r e z + sg e c where
  one e z hz := by linear_combination S.one e z hz
  two e z hz := by linear_combination S.two e z hz
  sum z hz := by
    have := S.sum z hz
    simp only [sg, Bool.false_eq_true, ite_true, ite_false]; linear_combination this

/-- The tables of the later images change by powers of 3 times the number. -/
theorem next_shift {h : ℕ} {r r' : Bool → List Bool → R} {c : R}
    (H : ∀ e z, z.length = h → r' e z = r e z + sg e c) (i : ℕ) :
    ∀ e y, y.length + (i + 1) = h → next^[i + 1] r' e y = next^[i + 1] r e y + 3 ^ i * c := by
  induction i with
  | zero =>
    intro e y hy
    have h1 := H false (e :: y) (by simpa using hy)
    have h2 := H true (e :: y) (by simpa using hy)
    have h3 := H true (e :: ginv e y) (by simpa [length_ginv] using hy)
    simp only [zero_add, Function.iterate_one, next, h1, h2, h3, sg, Bool.false_eq_true, ite_true, ite_false]
    ring
  | succ i ih =>
    intro e y hy
    have h1 := ih false (e :: y) (by rw [length_cons]; omega)
    have h2 := ih true (e :: y) (by rw [length_cons]; omega)
    have h3 := ih true (e :: ginv e y) (by rw [length_cons, length_ginv]; omega)
    rw [Function.iterate_succ_apply' next (i + 1) r', Function.iterate_succ_apply' next (i + 1) r]
    simp only [next, h1, h2, h3]
    ring

end Solutions

/-! ### Words -/

/-- The data of a word read from the column `c`: its columns, the columns behind, the columns of the image. -/
def dn (W c : List Bool) (e : Bool) (z : List Bool) : ℤ := front (sites W c) (e :: z)
/-- The columns behind the sites. -/
def db (W c : List Bool) (e : Bool) (z : List Bool) : ℤ := back (sites W c) (e :: z)
/-- The table of the image of a word whose column begins with `s`. -/
def im (W c : List Bool) : List (List Bool × Bool) := (sites W c).flatMap kids
/-- The columns of the image. -/
def dm (W c : List Bool) (z : List Bool) : ℤ := front (im W c) z
/-- The letters 2 of the word, by columns. -/
def tu (W c : List Bool) (e : Bool) (z : List Bool) : ℤ := tab (sites W c) true (e :: z)
/-- The letters of the image, by columns. -/
def tr (W c : List Bool) : Bool → List Bool → ℤ := tab (im W c)

/-- `im` is the list of sites of the first image. -/
lemma im_eq (W : List Bool) (e : Bool) (z : List Bool) : im W (e :: z) = sites (E e W) z := (sites_E W e z).symm

/-- (2.1), (2.2), (2.3): the tables of a word solve the identities. -/
theorem word_sol (W c : List Bool) (h : ℕ) : Sol h (dn W c) (db W c) (dm W c) (tu W c) (tr W c) where
  one e z _ := by unfold tu dn db; rw [front_eq, back_eq]; ring
  two e z _ := by
    unfold tu tr db im
    rw [tab_next, back_eq]; unfold next; ring
  sum z _ := (front_eq _ z).symm

/-- The table of the `j + 1`-st image. -/
lemma tab_image (W c : List Bool) {j : ℕ} (hj : j + 1 ≤ c.length) :
    tab (sites (Wf W (c.take (j + 1))) (c.drop (j + 1))) = next^[j] (tr W c) := by
  rw [sites_Wf, take_append_drop, length_take, min_eq_left hj, Function.iterate_succ_apply]
  change tab ((fun L => L.flatMap kids)^[j] (im W c)) = _
  unfold tr
  generalize im W c = L
  induction j generalizing L with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (by omega), tab_next]

/-- Two words with the same data. -/
structure Same (W W' c : List Bool) : Prop where
  before : ∀ x, front (sites W' c) x = front (sites W c) x
  finish : Bf W' c = Bf W c
  image : ∀ z, dm W' c z = dm W c z

lemma Same.sol {W W' c : List Bool} (S : Same W W' c) (h : ℕ) :
    Sol h (dn W c) (db W c) (dm W c) (tu W' c) (tr W' c) := by
  have h1 : dn W' c = dn W c := funext₂ fun e z => S.before _
  have h2 : db W' c = db W c := funext₂ fun e z => by
    have a1 := back_front W c (e :: z)
    have a2 := back_front W' c (e :: z)
    rw [S.finish, S.before] at a2
    unfold db; linear_combination a2 - a1
  have h3 : dm W' c = dm W c := funext S.image
  have := word_sol W' c h
  rwa [h1, h2, h3] at this

/-- **Theorem 1 (a)** for words. -/
theorem theorem_1a {W W' c : List Bool} (S : Same W W' c) : ∃ d : ℤ, ∀ e z, z.length + 1 = c.length →
    tu W' c e z = tu W c e z + sg e d ∧ tr W' c e z = tr W c e z + sg e d := by
  obtain ⟨d, hd⟩ := (word_sol W c (c.length - 1)).unique (S.sol _)
  exact ⟨d, fun e z hz => hd e z (by omega)⟩

/-- The number of letters is the sum of the table. -/
lemma length_eq_sum {h : ℕ} (L : List (List Bool × Bool)) (hL : ∀ s ∈ L, s.1.length = h) :
    (L.length : ℤ) = ∑ y : List.Vector Bool h, (tab L false y.1 + tab L true y.1) := by
  classical
  induction L with
  | nil => simp [tab]
  | cons s L ih =>
    obtain ⟨x, a⟩ := s
    obtain ⟨v, rfl⟩ : ∃ v : List.Vector Bool h, v.1 = x := ⟨⟨x, hL _ mem_cons_self⟩, rfl⟩
    have e : ∀ y : List.Vector Bool h, tab ((v.1, a) :: L) false y.1 + tab ((v.1, a) :: L) true y.1 =
        (tab L false y.1 + tab L true y.1) + if y = v then 1 else 0 := by
      intro y
      have h1 : y = v ↔ v.1 = y.1 := ⟨fun h => by rw [h], fun h => Subtype.ext h.symm⟩
      simp only [tab, count_cons, beq_iff_eq, Prod.mk.injEq, h1]
      by_cases h2 : v.1 = y.1 <;> cases a <;> simp [h2] <;> ring
    have one : (∑ y : List.Vector Bool h, if y = v then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    rw [length_cons, Nat.cast_succ, ih fun s hs => hL s (mem_cons_of_mem _ hs), Finset.sum_congr rfl fun y _ => e y]
    refine Eq.trans ?_ (Finset.sum_add_distrib (f := fun y : List.Vector Bool h => tab L false y.1 + tab L true y.1)
      (g := fun y => if y = v then (1 : ℤ) else 0)).symm
    rw [one]

/-- **Theorem 1 (b) and (c)** for words: in the images `j = i + 2` the leads agree in every class, and the lengths
differ by `2^(k-j+1) * 3^(j-2)` times one number. -/
theorem theorem_1bc {W W' c : List Bool} (S : Same W W' c) : ∃ d : ℤ,
    (∀ e z, z.length + 1 = c.length → tu W' c e z = tu W c e z + sg e d) ∧ ∀ i, i + 2 ≤ c.length →
    (∀ e y, y.length + (i + 2) = c.length → tab (sites (Wf W' (c.take (i + 2))) (c.drop (i + 2))) e y =
      tab (sites (Wf W (c.take (i + 2))) (c.drop (i + 2))) e y + 3 ^ i * d) ∧
    ((Wf W' (c.take (i + 2))).length : ℤ) = (Wf W (c.take (i + 2))).length + 2 ^ (c.length - (i + 2) + 1) * 3 ^ i * d := by
  obtain ⟨d, hd⟩ := theorem_1a S
  refine ⟨d, fun e z hz => (hd e z hz).1, fun i hi => ?_⟩
  have key : ∀ e y, y.length + (i + 2) = c.length → tab (sites (Wf W' (c.take (i + 2))) (c.drop (i + 2))) e y =
      tab (sites (Wf W (c.take (i + 2))) (c.drop (i + 2))) e y + 3 ^ i * d := fun e y hy => by
    rw [tab_image W c hi, tab_image W' c hi]
    exact next_shift (h := c.length - 1) (fun e z hz => (hd e z (by omega)).2) i e y (by omega)
  refine ⟨key, ?_⟩
  have hl : ∀ V, ∀ s ∈ sites V (c.drop (i + 2)), s.1.length = c.length - (i + 2) := fun V s hs => by
    rw [sites_fst _ _ s hs, length_drop]
  rw [← length_sites (Wf W' _) (c.drop (i + 2)), ← length_sites (Wf W _) (c.drop (i + 2)), length_eq_sum _ (hl _),
    length_eq_sum _ (hl _)]
  have e : ∀ y : List.Vector Bool (c.length - (i + 2)),
      tab (sites (Wf W' (c.take (i + 2))) (c.drop (i + 2))) false y.1 +
        tab (sites (Wf W' (c.take (i + 2))) (c.drop (i + 2))) true y.1 =
      (tab (sites (Wf W (c.take (i + 2))) (c.drop (i + 2))) false y.1 +
        tab (sites (Wf W (c.take (i + 2))) (c.drop (i + 2))) true y.1) + 2 * (3 ^ i * d) := fun y => by
    have := y.2
    rw [key false y.1 (by omega), key true y.1 (by omega)]; ring
  rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_vector,
    Fintype.card_bool, nsmul_eq_mul]
  push_cast; ring

/-- The lead of the 2s in a class. -/
theorem lead_eq {W W' c : List Bool} (S : Same W W' c) {i : ℕ} (hi : i + 2 ≤ c.length) {y : List Bool}
    (hy : y.length + (i + 2) = c.length) :
    tab (sites (Wf W' (c.take (i + 2))) (c.drop (i + 2))) true y -
      tab (sites (Wf W' (c.take (i + 2))) (c.drop (i + 2))) false y =
    tab (sites (Wf W (c.take (i + 2))) (c.drop (i + 2))) true y -
      tab (sites (Wf W (c.take (i + 2))) (c.drop (i + 2))) false y := by
  obtain ⟨d, -, h⟩ := theorem_1bc S
  rw [(h i hi).1 _ y hy, (h i hi).1 _ y hy]; ring

/-- (2.5): the lead in the second image for columns of two digits. -/
theorem lead_two (W : List Bool) (s t : Bool) :
    ((Wf W [s, t]).count true : ℤ) - (Wf W [s, t]).count false =
      dm W [s, t] [true] - dm W [s, t] [false] + dn W [s, t] true [true] - db W [s, t] false [true] := by
  have T := word_sol W [s, t] 1
  have cnt : ∀ (e : Bool) (V : List Bool), ((V.count e : ℕ) : ℤ) = tab (sites V []) e [] := fun e V => by
    unfold tab
    induction V with
    | nil => rfl
    | cons a V ih =>
      rw [sites, count_cons, count_cons, Nat.cast_add, Nat.cast_add, ih, g_nil]
      simp
  have e : tab (sites (Wf W [s, t]) []) = next (tr W [s, t]) := tab_image W [s, t] (j := 1) le_rfl
  rw [cnt, cnt, e]
  have g1 : ∀ a b, g a [b] = [!b] := by decide
  have g2 : ∀ a b, ginv a [b] = [!b] := by decide
  have i0 : ∀ a, ginv a [] = [] := fun a => rfl
  have h1 := T.sum [true] rfl
  have h2 := T.sum [false] rfl
  have h3 := T.one true [true] rfl
  have h4 := T.two true [true] rfl
  have h5 := T.two true [false] rfl
  rw [g1, g2] at h3
  rw [g1] at h4 h5
  simp only [Bool.not_true, Bool.not_false] at h3 h4 h5
  have h6 := T.one true [false] rfl
  rw [g1, g2] at h6
  simp only [Bool.not_true, Bool.not_false] at h6
  simp only [next, i0]
  linear_combination h1 - h2 + h3 + h4 - h5

/-- The check with the first three letters of the Kolakoski word. -/
theorem check_three : seg 0 3 = [false, true, true] ∧ phs 2 0 = [false, false] ∧
    dn (seg 0 3) (phs 2 0) true [true] = 1 ∧ db (seg 0 3) (phs 2 0) false [true] = 1 ∧
    dm (seg 0 3) (phs 2 0) [true] = 2 ∧ dm (seg 0 3) (phs 2 0) [false] = 3 ∧
    Wf (seg 0 3) (phs 2 0) = [false, true, true, false, false, true, false] := by decide +kernel

end Kol.Cc

#print axioms Kol.Cc.theorem_1a
#print axioms Kol.Cc.theorem_1bc
#print axioms Kol.Cc.lead_two
#print axioms Kol.Cc.check_three
