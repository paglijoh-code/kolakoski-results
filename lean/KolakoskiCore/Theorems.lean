import KolakoskiCore.Defs

/-!
# The finite run-expansion identities

1. `B_bijective`, `Bn_bijective`, `J_involutive`: `B` is a bijection on depth-`n` types, `J` an
   involution.
2. `split_one`, `split_two`: the first split, eq. (5).
3. `length_recursion`: `2·L_{i+1} = 3·L_i + d_i`.
4. `reversal`: `W_i(J(By)) = reverse (W_i(y))`.
5. `three_parents`, `parents_iff`: every depth-`n` type is a constituent of exactly the three
   depth-`(n+1)` types `1y, 2y, 2B⁻¹y` (counted with multiplicity).
6. `last_two_lift`: `2·d_{m+2} = ε_{m+2}(3·[L_{m+1} odd] + ε_{m+1}·H(W_m))`.
-/

namespace Kol

open List

/-! ### Basic simp lemmas -/

@[simp] lemma E_nil (b : Bool) : E b [] = [] := rfl
@[simp] lemma E_cons (b x : Bool) (w : List Bool) :
    E b (x :: w) = replicate (val x) b ++ E (!b) w := rfl
@[simp] lemma Wf_nil (w : List Bool) : Wf w [] = w := rfl
@[simp] lemma Wf_cons (w : List Bool) (t : Bool) (ts : List Bool) :
    Wf w (t :: ts) = Wf (E t w) ts := rfl
@[simp] lemma Bf_nil (w : List Bool) : Bf w [] = [] := rfl
@[simp] lemma Bf_cons (w : List Bool) (t : Bool) (ts : List Bool) :
    Bf w (t :: ts) = (t ^^ w.length.bodd) :: Bf (E t w) ts := rfl
@[simp] lemma Binvf_nil (w : List Bool) : Binvf w [] = [] := rfl
@[simp] lemma Binvf_cons (w : List Bool) (t : Bool) (ts : List Bool) :
    Binvf w (t :: ts) = (t ^^ w.length.bodd) :: Binvf (E (t ^^ w.length.bodd) w) ts := rfl
@[simp] lemma val_false : val false = 1 := rfl
@[simp] lemma val_true : val true = 2 := rfl

/-- Expanding a concatenation: the second block starts with the phase shifted by `|u| mod 2`. -/
lemma E_append (b : Bool) (u v : List Bool) :
    E b (u ++ v) = E b u ++ E (b ^^ u.length.bodd) v := by
  induction u generalizing b with
  | nil => simp
  | cons x u ih => cases b <;> simp [ih, Nat.bodd_succ]

lemma Wf_snoc (w ts : List Bool) (t : Bool) : Wf w (ts ++ [t]) = E t (Wf w ts) := by
  induction ts generalizing w with
  | nil => rfl
  | cons s ts ih => simp [ih]

/-! ### 1. `B` is a bijection, `J` an involution -/

lemma Bf_length (w ts : List Bool) : (Bf w ts).length = ts.length := by
  induction ts generalizing w with
  | nil => rfl
  | cons t ts ih => simp [ih]

lemma Binvf_Bf (w ts : List Bool) : Binvf w (Bf w ts) = ts := by
  induction ts generalizing w with
  | nil => rfl
  | cons t ts ih => simp [ih]

lemma Bf_Binvf (w ts : List Bool) : Bf w (Binvf w ts) = ts := by
  induction ts generalizing w with
  | nil => rfl
  | cons t ts ih => simp [ih]

theorem B_length (c : Bool) (ts : List Bool) : (B c ts).length = ts.length := Bf_length _ _

theorem Binv_B (c : Bool) (ts : List Bool) : Binv c (B c ts) = ts := Binvf_Bf _ _

theorem B_Binv (c : Bool) (ts : List Bool) : B c (Binv c ts) = ts := Bf_Binvf _ _

/-- `B c` is a bijection of phase lists (and preserves length, `B_length`). -/
theorem B_bijective (c : Bool) : Function.Bijective (B c) :=
  Function.bijective_iff_has_inverse.2 ⟨Binv c, Binv_B c, B_Binv c⟩

/-- `B` restricted to depth-`n` types with seed `c`. -/
def Bn (n : ℕ) (c : Bool) : {ts : List Bool // ts.length = n} → {ts : List Bool // ts.length = n} :=
  fun ts => ⟨B c ts.1, (B_length c ts.1).trans ts.2⟩

/-- **Theorem 1a.** `B` is a bijection on depth-`n` types. -/
theorem Bn_bijective (n : ℕ) (c : Bool) : Function.Bijective (Bn n c) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun ts => ⟨Binv c ts.1, ?_⟩, ?_, ?_⟩
  · have h := B_length c (Binv c ts.1)
    rw [B_Binv] at h
    exact h.symm.trans ts.2
  · intro ts; ext1; exact Binv_B c ts.1
  · intro ts; ext1; exact B_Binv c ts.1

/-- `B` is triangular: the first `k` output bits depend only on the first `k` input bits. -/
theorem B_take (c : Bool) (ts : List Bool) (k : ℕ) : (B c ts).take k = B c (ts.take k) := by
  unfold B
  generalize [c] = w
  induction ts generalizing w k with
  | nil => simp
  | cons t ts ih => cases k <;> simp [ih]

/-- **Theorem 1b.** `J` is an involution. -/
theorem J_involutive : Function.Involutive J := by
  intro ts; simp [J, map_map, Function.comp_def]

theorem J_length (ts : List Bool) : (J ts).length = ts.length := by simp [J]

/-! ### 2. The first split, eq. (5) -/

lemma Wf_append (u v ts : List Bool) : Wf (u ++ v) ts = Wf u ts ++ Wf v (Bf u ts) := by
  induction ts generalizing u v with
  | nil => rfl
  | cons t ts ih => simp only [Wf_cons, Bf_cons, E_append, ih]

/-- **Theorem 2a.** `W_{n+1}(1y) = W_n(y)`. -/
theorem split_one (c : Bool) (ts : List Bool) : W false (c :: ts) = W c ts := by
  simp [W]

/-- **Theorem 2b.** `W_{n+1}(2y) = W_n(y) ++ W_n(By)`. -/
theorem split_two (c : Bool) (ts : List Bool) : W true (c :: ts) = W c ts ++ W c (B c ts) := by
  have h : E c [true] = [c] ++ [c] := by simp [replicate]
  simp only [W, B, Wf_cons, h, Wf_append]

/-! ### 3. Length recursion -/

lemma d_cons (x : Bool) (w : List Bool) : d (x :: w) = d w + (if x then 1 else -1) := by
  cases x <;> simp [d] <;> ring

lemma two_length_E (b : Bool) (w : List Bool) :
    2 * ((E b w).length : ℤ) = 3 * w.length + d w := by
  induction w generalizing b with
  | nil => simp [d]
  | cons x w ih =>
    have := ih (!b)
    cases x <;> simp [d_cons] <;> linarith

/-- **Theorem 3.** `2·L_{i+1} = 3·L_i + d_i`, for every type `y = (c; t₁,…,t_{i+1})`. Here `L_i`,
`d_i` are computed from `W_i(c; t₁,…,t_i)` and `L_{i+1}` from `W_{i+1}`. -/
theorem length_recursion (c : Bool) (ts : List Bool) (t : Bool) :
    2 * ((W c (ts ++ [t])).length : ℤ) = 3 * (W c ts).length + d (W c ts) := by
  rw [W, Wf_snoc]; exact two_length_E _ _

/-! ### 4. Reversal -/

lemma E_reverse (b : Bool) (w : List Bool) :
    (E b w).reverse = E (b ^^ !w.length.bodd) w.reverse := by
  induction w generalizing b with
  | nil => simp
  | cons x w ih =>
    simp only [E_cons, reverse_append, ih, reverse_cons, E_append, length_reverse,
      reverse_replicate, length_cons, Nat.bodd_succ]
    cases b <;> cases h : w.length.bodd <;> simp

lemma Wf_reverse (w ts : List Bool) : Wf w.reverse (J (Bf w ts)) = (Wf w ts).reverse := by
  induction ts generalizing w with
  | nil => simp [J]
  | cons t ts ih =>
    simp only [Bf_cons, J, map_cons, Wf_cons]
    rw [← ih (E t w), E_reverse]
    cases t <;> simp [J]

/-- **Theorem 4.** `W_i(J(By)) = reverse (W_i(y))`. -/
theorem reversal (c : Bool) (ts : List Bool) : W c (J (B c ts)) = (W c ts).reverse := by
  simpa [W, B] using Wf_reverse [c] ts

/-! ### 5. Three parents -/

lemma mem_allLists (n : ℕ) (x : List Bool) : x ∈ allLists n ↔ x.length = n := by
  induction n generalizing x with
  | zero => cases x <;> simp [allLists]
  | succ n ih =>
    cases x with
    | nil => simp [allLists]
    | cons b x => cases b <;> simp [allLists, ih]

lemma nodup_allLists (n : ℕ) : (allLists n).Nodup := by
  induction n with
  | zero => simp [allLists]
  | succ n ih =>
    refine Nodup.append (ih.map (fun _ _ h => (cons.inj h).2)) (ih.map (fun _ _ h => (cons.inj h).2)) ?_
    intro a ha hb
    simp only [mem_map] at ha hb
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, h⟩ := hb
    simp at h

lemma count_allLists {n : ℕ} {x : List Bool} (hx : x.length = n) : (allLists n).count x = 1 :=
  count_eq_one_of_mem (nodup_allLists n) ((mem_allLists n x).2 hx)

lemma Bty_Btyinv (x : List Bool) : Bty (Btyinv x) = x := by
  cases x <;> simp [Bty, Btyinv, B_Binv]

lemma Btyinv_Bty (x : List Bool) : Btyinv (Bty x) = x := by
  cases x <;> simp [Bty, Btyinv, Binv_B]

lemma length_Btyinv (x : List Bool) : (Btyinv x).length = x.length := by
  cases x with
  | nil => rfl
  | cons c ts =>
    simp only [Btyinv, length_cons]
    rw [← B_length c, B_Binv]

lemma Bty_injective : Function.Injective Bty :=
  Function.LeftInverse.injective Btyinv_Bty

lemma count_pairs (f : List Bool → List Bool) (x : List Bool) (L : List (List Bool)) :
    (L.flatMap fun y => [y, f y]).count x = L.count x + (L.map f).count x := by
  induction L with
  | nil => simp
  | cons y L ih => simp [count_cons, ih]; omega

lemma flatMap_constituents (n : ℕ) :
    (allLists (n + 2)).flatMap constituents
      = allLists (n + 1) ++ (allLists (n + 1)).flatMap fun y => [y, Bty y] := by
  have hne : ∀ y ∈ allLists (n + 1), ∃ a l, y = a :: l := by
    intro y hy
    rw [mem_allLists] at hy
    cases y with
    | nil => simp at hy
    | cons a l => exact ⟨a, l, rfl⟩
  rw [show allLists (n + 2) = (allLists (n + 1)).map (false :: ·) ++ (allLists (n + 1)).map (true :: ·)
    from rfl, flatMap_append, flatMap_map, flatMap_map]
  congr 1
  · conv_rhs => rw [← flatMap_singleton' (allLists (n + 1))]
    apply flatMap_congr
    intro y hy
    obtain ⟨a, l, rfl⟩ := hne y hy
    rfl
  · apply flatMap_congr
    intro y hy
    obtain ⟨a, l, rfl⟩ := hne y hy
    rfl

/-- **Theorem 5a (three parents, count form).** Among all depth-`(n+1)` types (strings of length
`n + 2`), every depth-`n` type `x` (a string of length `n + 1`) occurs as a first-split constituent
exactly three times, counted with multiplicity. -/
theorem three_parents (n : ℕ) (x : List Bool) (hx : x.length = n + 1) :
    ((allLists (n + 2)).flatMap constituents).count x = 3 := by
  rw [flatMap_constituents, count_append, count_pairs]
  have h1 : (allLists (n + 1)).count x = 1 := count_allLists hx
  have h2 : ((allLists (n + 1)).map Bty).count x = 1 := by
    conv_lhs => rw [← Bty_Btyinv x]
    rw [count_map_of_injective _ _ Bty_injective]
    exact count_allLists ((length_Btyinv x).trans hx)
  omega

/-- **Theorem 5b (the three parents).** A depth-`n` type `x` is a constituent of the depth-`(n+1)`
type `z` iff `z` is `1x`, `2x` or `2B⁻¹x`. -/
theorem parents_iff (n : ℕ) (x z : List Bool) (hx : x.length = n + 1) (hz : z.length = n + 2) :
    x ∈ constituents z ↔ z = false :: x ∨ z = true :: x ∨ z = true :: Btyinv x := by
  obtain ⟨s, y, rfl⟩ : ∃ s y, z = s :: y := by
    cases z with
    | nil => simp at hz
    | cons s y => exact ⟨s, y, rfl⟩
  obtain ⟨a, l, rfl⟩ : ∃ a l, y = a :: l := by
    cases y with
    | nil => simp at hz
    | cons a l => exact ⟨a, l, rfl⟩
  have key : x = Bty (a :: l) ↔ a :: l = Btyinv x := by
    constructor
    · rintro rfl; rw [Btyinv_Bty]
    · intro h; rw [h, Bty_Btyinv]
  cases s <;> simp [constituents, key, eq_comm]

/-- Depth `≥ 1`: the three parents are pairwise distinct (`B` flips `t₁`, so `By ≠ y`). -/
theorem parents_distinct (c t : Bool) (ts : List Bool) :
    (true :: Btyinv (c :: t :: ts)) ≠ true :: c :: t :: ts := by
  simp [Btyinv, Binv, Binvf]

/-! ### 6. Last-two-lift formula -/

/-- Alternating sum of the letter values: `w₁ − w₂ + w₃ − …`. -/
def alt : List Bool → ℤ
  | [] => 0
  | x :: w => (val x : ℤ) - alt w

lemma d_append (u v : List Bool) : d (u ++ v) = d u + d v := by
  simp [d, count_append]; ring

lemma d_replicate (k : ℕ) (b : Bool) : d (replicate k b) = eps b * k := by
  cases b <;> simp [d, eps, count_replicate]

lemma eps_not (b : Bool) : eps (!b) = - eps b := by cases b <;> simp [eps]

/-- `d(E_b w) = ε_b · (alternating sum of the letters of w)`. -/
lemma d_E (b : Bool) (w : List Bool) : d (E b w) = eps b * alt w := by
  induction w generalizing b with
  | nil => simp [d, alt]
  | cons x w ih => simp [d_append, d_replicate, ih, eps_not, alt]; ring

lemma H_nil : H [] = 0 := by simp [H]

lemma H_cons (x : Bool) (w : List Bool) :
    H (x :: w) = (if x then 0 else 1) + (if x then -1 else 1) * H w := by
  unfold H
  rw [length_cons, range_succ_eq_map]
  simp only [map_cons, sum_cons, map_map]
  congr 1
  · cases x <;> simp
  · rw [← sum_map_mul_left]
    congr 1
    apply map_congr_left
    intro a _
    simp only [Function.comp, getElem?_cons_succ, take_succ_cons, count_cons]
    cases x <;> split <;> simp [pow_succ]

lemma oddInd_add_two (n : ℕ) : oddInd (n + 2) = oddInd n := by
  simp [oddInd]

lemma oddInd_succ (n : ℕ) : oddInd (n + 1) = 1 - oddInd n := by
  cases h : n.bodd <;> simp [oddInd, Nat.bodd_succ, h]

/-- The core of eq. (3): `2·alt(E_a w) = 3·[|E_a w| odd] + ε_a·H(w)`. -/
lemma two_alt_E (a : Bool) (w : List Bool) :
    2 * alt (E a w) = 3 * oddInd (E a w).length + eps a * H w := by
  induction w generalizing a with
  | nil => simp [alt, oddInd, H_nil]
  | cons x w ih =>
    have := ih (!a)
    cases x
    · simp only [E_cons, val_false, replicate_one, singleton_append, alt, length_cons,
        H_cons, eps_not] at this ⊢
      rw [oddInd_succ]
      cases a <;> simp [val, eps] at this ⊢ <;> linarith
    · simp only [E_cons, val_true, replicate_succ, replicate_zero, cons_append, nil_append, alt,
        length_cons, H_cons, eps_not, oddInd_add_two] at this ⊢
      simp only [↓reduceIte]
      linarith

/-- **Theorem 6 (word form).** For any word `w` and phases `a, b`:
`2·d(E_b(E_a w)) = ε_b·(3·[|E_a w| odd] + ε_a·H(w))`. -/
theorem two_lift (a b : Bool) (w : List Bool) :
    2 * d (E b (E a w)) = eps b * (3 * oddInd (E a w).length + eps a * H w) := by
  rw [d_E, ← two_alt_E]; ring

/-- **Theorem 6 (the identity is stated times 2).** For a type `(c; t₁,…,t_m, a, b)`, i.e.
`t_{m+1} = a`, `t_{m+2} = b`:
`2·d_{m+2} = ε_{m+2}·(3·[L_{m+1} odd] + ε_{m+1}·H(W_m))`. -/
theorem last_two_lift (c : Bool) (ts : List Bool) (a b : Bool) :
    2 * d (W c (ts ++ [a, b]))
      = eps b * (3 * oddInd (W c (ts ++ [a])).length + eps a * H (W c ts)) := by
  have h : ts ++ [a, b] = (ts ++ [a]) ++ [b] := by simp
  rw [h, W, Wf_snoc, Wf_snoc, two_lift]
  simp only [W, Wf_snoc]

end Kol
