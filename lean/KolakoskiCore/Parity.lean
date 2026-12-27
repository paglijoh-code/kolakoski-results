import KolakoskiCore.Kseq

/-!
# Parity identities behind the ergodicity tests

Words are `List Bool` with `false = 1`, `true = 2`. `Z'` is the gap word `w` between two middle
cuts at depth `r−2`, taken at `x = t_{r−2} = 0`; flipping `x` complements it (`cx`). Lifting once
more with `y = t_{r−1}` gives `ΔP_{r−1}`, again with `z = t_r` gives `ΔP_r`, and with `z' = t_{r+1}`
gives `ΔP_{r+1}`. Positions are one-based in the note, so "odd positions" are the even
zero-based indices (`evens`).
-/

namespace Kol

open List

/-- Complement (swap `1 ↔ 2`). -/
def comp (w : List Bool) : List Bool := w.map (!·)

/-- Letters at zero-based even indices (the note's odd positions). -/
def evens : List Bool → List Bool
  | [] => []
  | [x] => [x]
  | x :: _ :: t => x :: evens t

/-- Letters at zero-based odd indices. -/
def odds (w : List Bool) : List Bool := evens w.tail

/-- Letters at one-based positions `≡ 1, 2 (mod 4)`. -/
def q01 : List Bool → List Bool
  | x :: y :: _ :: _ :: t => x :: y :: q01 t
  | [] => []
  | [x] => [x]
  | [x, y] => [x, y]
  | [x, y, _] => [x, y]

/-- Number of ones. -/
def ones (w : List Bool) : ℕ := w.count false

/-- The word at `x`: `Z'` or its complement. -/
def cx (x : Bool) (w : List Bool) : List Bool := if x then comp w else w

/-! ### Basic lemmas -/

lemma evens_cons (x : Bool) (w : List Bool) : evens (x :: w) = x :: odds w := by
  cases w <;> rfl

lemma odds_cons (x : Bool) (w : List Bool) : odds (x :: w) = evens w := rfl

lemma odds_nil : odds [] = [] := rfl

lemma ones_cons (x : Bool) (w : List Bool) : ones (x :: w) = ones w + (if x then 0 else 1) := by
  cases x <;> simp [ones]

lemma valsum_cons (x : Bool) (w : List Bool) : valsum (x :: w) = val x + valsum w := by
  simp [valsum]

lemma valsum_add_ones (w : List Bool) : valsum w + ones w = 2 * w.length := by
  induction w with
  | nil => simp [valsum, ones]
  | cons x w ih => rw [valsum_cons, ones_cons]; cases x <;> simp [val] <;> omega

lemma evens_odds_sum (w : List Bool) :
    ones (evens w) + ones (odds w) = ones w ∧ (evens w).length + (odds w).length = w.length := by
  induction w with
  | nil => simp [evens, odds_nil, ones]
  | cons x w ih =>
    rw [evens_cons, odds_cons, ones_cons, ones_cons]
    simp only [length_cons]
    omega

lemma length_evens (w : List Bool) : (evens w).length = (w.length + 1) / 2 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [evens_cons, length_cons, length_cons]
    have := (evens_odds_sum w).2
    omega

lemma ones_le_length (w : List Bool) : ones w ≤ w.length := count_le_length

lemma length_comp (w : List Bool) : (comp w).length = w.length := by simp [comp]

lemma ones_comp (w : List Bool) : ones (comp w) + ones w = w.length := by
  induction w with
  | nil => simp [comp, ones]
  | cons x w ih =>
    have : comp (x :: w) = (!x) :: comp w := rfl
    rw [this, ones_cons, ones_cons, length_cons]; cases x <;> simp <;> omega

lemma evens_comp (w : List Bool) : evens (comp w) = comp (evens w) := by
  induction w using evens.induct with
  | case1 => rfl
  | case2 x => rfl
  | case3 x y t ih => simp only [comp, map_cons, evens] at ih ⊢; rw [ih]

lemma odds_comp (w : List Bool) : odds (comp w) = comp (odds w) := by
  cases w with
  | nil => rfl
  | cons x w => rw [show comp (x :: w) = (!x) :: comp w from rfl, odds_cons, odds_cons, evens_comp]

lemma valsum_comp (w : List Bool) : valsum (comp w) + valsum w = 3 * w.length := by
  induction w with
  | nil => simp [comp, valsum]
  | cons x w ih =>
    rw [show comp (x :: w) = (!x) :: comp w from rfl, valsum_cons, valsum_cons, length_cons]
    cases x <;> simp [val] <;> omega

/-- `E_{1−b} w` is the complement of `E_b w`. -/
lemma E_not (b : Bool) (w : List Bool) : E (!b) w = comp (E b w) := by
  induction w generalizing b with
  | nil => rfl
  | cons x w ih =>
    simp only [E, comp, map_append, map_replicate] at ih ⊢
    rw [ih (!b)]

/-- Ones of a run expansion: `E_1` puts its ones on the runs at even indices, `E_2` on the odd ones. -/
lemma ones_E (b : Bool) (w : List Bool) :
    ones (E b w) = if b then valsum (odds w) else valsum (evens w) := by
  induction w generalizing b with
  | nil => cases b <;> rfl
  | cons x w ih =>
    simp only [E, ones, count_append, count_replicate] at ih ⊢
    rw [ih (!b), evens_cons, odds_cons]
    cases b <;> simp [valsum_cons]

lemma length_E_mod (b : Bool) (v : List Bool) : (E b v).length % 2 = ones v % 2 := by
  rw [length_E]; have := valsum_add_ones v; omega

/-- The lifted one-count has the parity of the ones at odd positions (either colour), when the
one-count is even. -/
lemma ones_E_mod (b : Bool) (w : List Bool) (ha : ones w % 2 = 0) :
    ones (E b w) % 2 = ones (evens w) % 2 := by
  rw [ones_E]
  have h1 := valsum_add_ones (evens w)
  have h2 := valsum_add_ones (odds w)
  have h3 := (evens_odds_sum w).1
  cases b <;> simp <;> omega

/-! ### (19) -/

/-- **(19), first identity.** `ΔP_r ≡ i ⊕ x v (mod 2)`, for either `y` and either `z`. -/
theorem dPr_mod (x y z : Bool) (w : List Bool) (hl : w.length % 2 = 0) (ha : ones w % 2 = 0) :
    (E z (E y (cx x w))).length % 2 = (ones (evens w) + if x then w.length / 2 else 0) % 2 := by
  rw [length_E_mod]
  cases x
  · simp only [cx, Bool.false_eq_true, ↓reduceIte, add_zero]; exact ones_E_mod y w ha
  · simp only [cx, ↓reduceIte]
    have hc := ones_comp w
    rw [ones_E_mod y _ (by omega), evens_comp]
    have h1 := ones_comp (evens w)
    have h2 := length_evens w
    omega

/-- **(19), second identity.** `ΔP_{r−1}/2 ≡ u ⊕ x v (mod 2)`. -/
theorem dPr1_half (x y : Bool) (w : List Bool) (hl : w.length % 2 = 0) (ha : ones w % 2 = 0) :
    (E y (cx x w)).length / 2 % 2 = (ones w / 2 + if x then w.length / 2 else 0) % 2 := by
  rw [length_E]
  have h0 := valsum_add_ones w
  have hle := ones_le_length w
  cases x
  · simp only [cx, Bool.false_eq_true, ↓reduceIte, add_zero]; omega
  · simp only [cx, ↓reduceIte]
    have h1 := valsum_comp w
    omega

/-- `ΔP_{r−1}` is even. -/
lemma dPr1_even (x y : Bool) (w : List Bool) (hl : w.length % 2 = 0) (ha : ones w % 2 = 0) :
    (E y (cx x w)).length % 2 = 0 := by
  rw [length_E_mod]
  cases x
  · exact ha
  · have := ones_comp w
    simp only [cx, ↓reduceIte]
    omega

/-! ### The `y`-flip sum and (20) -/

lemma alt_comp (u : List Bool) : alt (comp u) + alt u = if u.length % 2 = 0 then 0 else 3 := by
  induction u with
  | nil => simp [alt, comp]
  | cons x u ih =>
    rw [show comp (x :: u) = (!x) :: comp u from rfl, alt, alt, length_cons]
    have hv : (val (!x) : ℤ) + val x = 3 := by cases x <;> simp [val]
    split_ifs at ih ⊢ <;> omega

/-- **The `y`-flip sum.** The two values of `ΔP_{r+1}` under the flip of `y` add to `9ΔP_{r−1}/2`. -/
theorem yflip (x y z z' : Bool) (w : List Bool) (hl : w.length % 2 = 0) (ha : ones w % 2 = 0) :
    2 * ((E z' (E z (E y (cx x w)))).length + (E z' (E z (E (!y) (cx x w)))).length)
      = 9 * (E y (cx x w)).length := by
  set u := E y (cx x w)
  have hu := dPr1_even x y w hl ha
  rw [E_not]
  have e1 := two_length_E z' (E z u)
  have e2 := two_length_E z' (E z (comp u))
  rw [d_E] at e1 e2
  have e3 := alt_comp u
  simp only [show u.length % 2 = 0 from hu, ↓reduceIte] at e3
  have e5 : ((E z u).length : ℤ) + (E z (comp u)).length = 3 * u.length := by
    rw [length_E, length_E]; have := valsum_comp u; omega
  have : (2 * ((E z' (E z u)).length + (E z' (E z (comp u))).length) : ℤ) = 9 * u.length := by
    linear_combination e1 + e2 + 3 * e5 + eps z * e3
  exact_mod_cast this

/-- **(20)**, for a pair of cuts in one class. Suppose both choices of `y` use the second mode
of (18) with complement parities `δ y`, i.e. `ΔP_{r+1} + δ_y ΔP_r` is even. Then
`u ⊕ xv = α (i ⊕ xv)` with `α = δ₀ ⊕ δ₁`. Here `u, v, i` are the XORs of the tags of the two cuts,
read from the gap word `w`, and `β_{x,C}` cancels in the difference. -/
theorem eq20 (x z z' : Bool) (δ : Bool → Bool) (w : List Bool)
    (hl : w.length % 2 = 0) (ha : ones w % 2 = 0)
    (h : ∀ y, ((E z' (E z (E y (cx x w)))).length
        + if δ y then (E z (E y (cx x w))).length else 0) % 2 = 0) :
    (ones w / 2 + if x then w.length / 2 else 0) % 2
      = (if δ false = δ true then 0 else ones (evens w) + if x then w.length / 2 else 0) % 2 := by
  have h0 := h false
  have h1 := h true
  have sf := yflip x false z z' w hl ha
  simp only [Bool.not_false] at sf
  have p0 := dPr_mod x false z w hl ha
  have p1 := dPr_mod x true z w hl ha
  have q := dPr1_half x false w hl ha
  have ev := dPr1_even x false w hl ha
  have eqlen : (E true (cx x w)).length = (E false (cx x w)).length := by simp [length_E]
  generalize (if x then w.length / 2 else 0) = c at p0 p1 q ⊢
  cases hd0 : δ false <;> cases hd1 : δ true <;>
    simp only [hd0, hd1, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero] at h0 h1 ⊢ <;> omega

/-! ### The `d*` identity -/

/-- `sel false = evens`, `sel true = odds`: the letters at offset parity `p`. -/
def sel : Bool → List Bool → List Bool
  | false, w => evens w
  | true, w => odds w

lemma sel_nil (p : Bool) : sel p [] = [] := by cases p <;> rfl

lemma sel_cons (p x : Bool) (w : List Bool) :
    sel p (x :: w) = (if p then [] else [x]) ++ sel (!p) w := by
  cases p
  · simp [sel, evens_cons]
  · simp [sel, odds_cons]

lemma sel_append (p : Bool) (A B : List Bool) :
    sel p (A ++ B) = sel p A ++ sel (p ^^ A.length.bodd) B := by
  induction A generalizing p with
  | nil => simp [sel_nil]
  | cons x A ih =>
    rw [cons_append, sel_cons, sel_cons, ih, length_cons, Nat.bodd_succ]
    simp

lemma ones_append (A B : List Bool) : ones (A ++ B) = ones A + ones B := count_append ..

lemma ones_sel_rep_true (q : Bool) (k : ℕ) : ones (sel q (replicate k true)) = 0 := by
  induction k generalizing q with
  | zero => simp [sel_nil, ones]
  | succ k ih => rw [replicate_succ, sel_cons, ones_append, ih]; cases q <;> simp [ones]

/-- Pair sum: `Φ p w = Σ_{r even} [p + S_r odd]`, with `S_r` the letter sum before run `r`. -/
def Phi : Bool → List Bool → ℕ
  | _, [] => 0
  | p, [_] => if p then 1 else 0
  | p, x :: y :: w => (if p then 1 else 0) + Phi (p ^^ x ^^ y) w

lemma bodd_val (x : Bool) : (val x).bodd = !x := by cases x <;> rfl

/-- The ones at even offsets in `E_1 w` and in `E_1(comp w)` add to `Φ` (mod 2). -/
theorem sel_E_comp : ∀ (p : Bool) (w : List Bool),
    (ones (sel p (E false w)) + ones (sel p (E false (comp w)))) % 2 = Phi p w % 2
  | p, [] => by simp [E, comp, sel_nil, ones, Phi]
  | p, [x] => by cases p <;> cases x <;> simp [E, comp, sel, evens, odds, ones, Phi, val]
  | p, x :: y :: w => by
    have ih := sel_E_comp (p ^^ x ^^ y) w
    have hE : E false (x :: y :: w) = replicate (val x) false ++ (replicate (val y) true ++ E false w) := by
      simp [E]
    have hC : E false (comp (x :: y :: w))
        = replicate (val (!x)) false ++ (replicate (val (!y)) true ++ E false (comp w)) := by
      simp [E, comp]
    rw [hE, hC, sel_append, sel_append, sel_append, sel_append]
    simp only [ones_append, length_replicate, bodd_val, ones_sel_rep_true, Phi, Bool.not_not]
    cases p <;> cases x <;> cases y <;> simp [sel, evens, odds, ones, val] at ih ⊢ <;> omega

/-- For `4 ∣ |w|`, `Φ` counts the ones at positions `1, 2 (mod 4)` (mod 2), whatever the offset. -/
theorem Phi_q01 : ∀ (p : Bool) (w : List Bool), w.length % 4 = 0 → Phi p w % 2 = ones (q01 w) % 2
  | _, [], _ => by simp [Phi, q01, ones]
  | _, [_], h => by simp at h
  | _, [_, _], h => by simp at h
  | _, [_, _, _], h => by simp at h
  | p, x0 :: x1 :: x2 :: x3 :: rest, h => by
    have ih := Phi_q01 (p ^^ x0 ^^ x1 ^^ x2 ^^ x3) rest (by simp at h; omega)
    simp only [Phi, q01, ones_cons]
    cases p <;> cases x0 <;> cases x1 <;> simp at ih ⊢ <;> omega

/-- **The `d*` identity (§6.3).** If `4 ∣ l`, `4 ∣ a` and `i = 0`, then complementing `Z'` changes
the parity of `ΔP_{r+1}` by exactly `d*`, the parity of the ones at positions `1, 2 (mod 4)`. This
holds for every `y, z, z'`. -/
theorem dstar (y z z' : Bool) (w : List Bool) (hl : w.length % 4 = 0) (ha : ones w % 4 = 0)
    (hi : ones (evens w) % 2 = 0) :
    ((E z' (E z (E y w))).length + (E z' (E z (E y (comp w)))).length) % 2 = ones (q01 w) % 2 := by
  have hc := ones_comp w
  have hle := ones_le_length w
  have hev := length_evens w
  have hce : ones (comp (evens w)) + ones (evens w) = (evens w).length := ones_comp _
  -- the next lift: only the ones at even offsets of the first lift matter
  have step : ∀ u : List Bool, ones u % 2 = 0 →
      (E z' (E z u)).length % 2 = ones (evens u) % 2 := by
    intro u hu
    rw [length_E_mod, ones_E_mod z u hu]
  have hA : ones (E y w) % 2 = 0 := by rw [ones_E_mod y w (by omega)]; exact hi
  have hB : ones (E y (comp w)) % 2 = 0 := by
    rw [ones_E_mod y _ (by omega), evens_comp]; omega
  rw [Nat.add_mod, step _ hA, step _ hB, ← Nat.add_mod]
  -- the first lift: the colour does not matter because both lifts have length ≡ 0 (mod 4)
  have colour : ∀ v : List Bool, valsum v % 4 = 0 →
      ones (evens (E y v)) % 2 = ones (evens (E false v)) % 2 := by
    intro v hv
    cases y
    · rfl
    · have e : E true v = comp (E false v) := E_not false v
      rw [e, evens_comp]
      have := ones_comp (evens (E false v))
      have := length_evens (E false v)
      rw [length_E] at this
      omega
  have h1 : valsum w % 4 = 0 := by have := valsum_add_ones w; omega
  have h2 : valsum (comp w) % 4 = 0 := by
    have := valsum_comp w; have := valsum_add_ones w; omega
  rw [Nat.add_mod, colour w h1, colour _ h2, ← Nat.add_mod]
  have key := sel_E_comp false w
  simp only [sel] at key
  rw [key, Phi_q01 false w hl]

/-! ### (22): the pair-count identity -/

lemma inner_pair_sum (p : ℕ) (hp : 1 ≤ p) (j : ℕ) :
    ∑ i ∈ Finset.range j, (((j : ℤ) - i + 1) ^ p - 2 * ((j : ℤ) - i) ^ p + ((j : ℤ) - i - 1) ^ p)
      = ((j : ℤ) + 1) ^ p - (j : ℤ) ^ p - 1 := by
  induction j with
  | zero => simp [zero_pow (by omega : p ≠ 0)]
  | succ j ih =>
    rw [Finset.sum_range_succ']
    have : ∀ i ∈ Finset.range j,
        (((↑(j + 1) : ℤ) - ↑(i + 1) + 1) ^ p - 2 * ((↑(j + 1) : ℤ) - ↑(i + 1)) ^ p
          + ((↑(j + 1) : ℤ) - ↑(i + 1) - 1) ^ p)
        = ((j : ℤ) - i + 1) ^ p - 2 * ((j : ℤ) - i) ^ p + ((j : ℤ) - i - 1) ^ p := by
      intro i _; push_cast; ring_nf
    rw [Finset.sum_congr rfl this, ih]
    push_cast; ring

/-- **(22), integer form.** For every integer `p ≥ 1`,
`Σ_{1≤i<j≤L} ((d+1)^p − 2d^p + (d−1)^p) = L^p − L` with `d = j − i`. -/
theorem pair_sum (p : ℕ) (hp : 1 ≤ p) (L : ℕ) :
    ∑ j ∈ Finset.range L, ∑ i ∈ Finset.range j,
        (((j : ℤ) - i + 1) ^ p - 2 * ((j : ℤ) - i) ^ p + ((j : ℤ) - i - 1) ^ p)
      = (L : ℤ) ^ p - L := by
  induction L with
  | zero => simp [zero_pow (by omega : p ≠ 0)]
  | succ L ih => rw [Finset.sum_range_succ, ih, inner_pair_sum p hp]; push_cast; ring

/-- `φ₂(d) = ((d+1)² − 2d² + (d−1)²)/(2−1) = 2`. -/
def phi2 (d : ℤ) : ℤ := ((d + 1) ^ 2 - 2 * d ^ 2 + (d - 1) ^ 2) / (2 - 1)

lemma phi2_eq (d : ℤ) : phi2 d = 2 := by unfold phi2; ring_nf; rfl

/-- **(22) at `p = 2`:** `Σ_{1≤i<j≤L} φ₂(j−i) = (L² − L)/(2−1)`. -/
theorem pair_sum_two (L : ℕ) :
    ∑ j ∈ Finset.range L, ∑ i ∈ Finset.range j, phi2 ((j : ℤ) - i) = ((L : ℤ) ^ 2 - L) / (2 - 1) := by
  have := pair_sum 2 (by norm_num) L
  simp only [phi2]
  norm_num
  rw [← this]

/-! ### (24): only singleton endpoints contribute at `p = 2` -/

/-- One phase of `K₂` applied to `g`, times 9: over the offsets `i` in the first run and `j` in
the last run of `v = E_ph w`, the sum of `a' b' (9 + (−1)^{j−i})`. Here `a' = v_i`,
`b' = v_j`, and `j − i = d'`. -/
def K2part (ph : Bool) (w : List Bool) : ℤ :=
  let v := E ph w
  let a := val (w.headD false)
  let b := val (w.getLastD false)
  ∑ i ∈ Finset.range a, ∑ j' ∈ Finset.range b,
    (val (v.getD i false) * val (v.getD (v.length - b + j') false) : ℤ)
      * (9 + (-1) ^ (v.length - b + j' - i))

/-- Both phases. `81·K₂g(w) = 2·K2sum w`, since `K₂ = λ^{-2}·(1/2)Σ_phase Σ_pairs`, `φ₂` is
constant, and `g(w') = a'b'(9 + r')/9`. -/
def K2sum (w : List Bool) : ℤ := K2part false w + K2part true w

lemma getD_left {A B : List Bool} {i : ℕ} (h : i < A.length) : (A ++ B).getD i false = A.getD i false := by
  simp [getD_eq_getElem?_getD, getElem?_append_left h]

lemma getD_right {A B : List Bool} (i : ℕ) : (A ++ B).getD (A.length + i) false = B.getD i false := by
  rw [getD_eq_getElem?_getD, getD_eq_getElem?_getD, getElem?_append_right (by omega)]; simp

lemma getD_rep {k i : ℕ} (c : Bool) (h : i < k) : (replicate k c).getD i false = c := by
  simp [getD_eq_getElem?_getD, h]

lemma sum_neg_one_pow (n : ℕ) (b : ℕ) (hb : b = 1 ∨ b = 2) :
    ∑ j' ∈ Finset.range b, ((-1 : ℤ) ^ (n + j')) = if b = 1 then (-1) ^ n else 0 := by
  rcases hb with rfl | rfl <;> simp [Finset.sum_range_succ, pow_succ]

lemma K2part_eq (ph x y : Bool) (m : List Bool) :
    K2part ph (x :: (m ++ [y]))
      = (val ph * val (!ph ^^ m.length.bodd) : ℤ)
        * (9 * val x * val y + if x = false ∧ y = false then (-1) ^ (valsum (x :: m)) else 0) := by
  set col := (!ph ^^ m.length.bodd)
  have hv : E ph (x :: (m ++ [y])) = replicate (val x) ph ++ (E (!ph) m ++ replicate (val y) col) := by
    simp [E, E_append, col]
  have hlen : (E ph (x :: (m ++ [y]))).length = val x + valsum m + val y := by
    rw [length_E, valsum_cons, valsum_append]; simp [valsum]; ring
  have hlast : (x :: (m ++ [y])).getLastD false = y := by
    rw [show x :: (m ++ [y]) = (x :: m) ++ [y] from rfl, getLastD_eq_getLast?, getLast?_append]
    simp
  simp only [K2part, headD_cons, hlast]
  rw [hlen, show val x + valsum m + val y - val y = val x + valsum m by omega]
  -- the letters at the two ends
  have hi : ∀ i ∈ Finset.range (val x), (E ph (x :: (m ++ [y]))).getD i false = ph := by
    intro i hi; rw [hv, getD_left (by simpa using hi), getD_rep _ (by simpa using hi)]
  have hj : ∀ j' ∈ Finset.range (val y),
      (E ph (x :: (m ++ [y]))).getD (val x + valsum m + j') false = col := by
    intro j' hj'
    have e : val x + valsum m + j' = (replicate (val x) ph ++ E (!ph) m).length + j' := by
      simp [length_E]
    rw [hv, ← append_assoc, e, getD_right, getD_rep _ (by simpa using hj')]
  rw [Finset.sum_congr rfl fun i hi' => Finset.sum_congr rfl fun j' hj' => by
    rw [hi i hi', hj j' hj']]
  -- the sign sums
  have hx : val x = 1 ∨ val x = 2 := by cases x <;> simp [val]
  have hy : val y = 1 ∨ val y = 2 := by cases y <;> simp [val]
  cases x <;> cases y <;> simp [val, Finset.sum_range_succ, valsum_cons, pow_add] <;> ring_nf

/-- **(24), integer form.** For `w = x m y` (`d = |w| − 1 ≥ 1`, `a = x`, `b = y`,
`r = (−1)^d`, `R = (−1)^{Σ_{j<d} w_j}`):
`2·Σ_phase Σ_{i,j} a'b'(9 + r') = ab(9 + r)(9 + 1_{a=b=1} R)`. This is `81·K₂g = 81·g·(1 + 1_{a=b=1}R/9)`. -/
theorem eq24 (x y : Bool) (m : List Bool) :
    2 * K2sum (x :: (m ++ [y]))
      = (val x * val y : ℤ) * (9 + (-1) ^ (m.length + 1))
        * (9 + if x = false ∧ y = false then (-1) ^ (valsum (x :: m)) else 0) := by
  rw [K2sum, K2part_eq, K2part_eq]
  rcases Nat.even_or_odd' m.length with ⟨k, hk | hk⟩ <;> rw [hk] <;> cases x <;> cases y <;>
    simp [Nat.bodd_mul, val, pow_succ, pow_mul] <;> ring

/-- `g(w) = ab(1 + r/9)`. -/
def gQ (w : List Bool) : ℚ :=
  val (w.headD false) * val (w.getLastD false) * (1 + (-1) ^ (w.length - 1) / 9)

/-- One phase of `K₂ g`, with the factor `φ₂(d')/φ₂(d)` written out. -/
def K2partQ (ph : Bool) (w : List Bool) : ℚ :=
  let v := E ph w
  let a := val (w.headD false)
  let b := val (w.getLastD false)
  ∑ i ∈ Finset.range a, ∑ j' ∈ Finset.range b,
    ((phi2 ((v.length - b + j' - i : ℕ) : ℤ) : ℚ) / (phi2 ((w.length - 1 : ℕ) : ℤ) : ℚ))
      * (val (v.getD i false) * val (v.getD (v.length - b + j') false)
          * (1 + (-1) ^ (v.length - b + j' - i) / 9))

/-- `K₂ g(w) = λ^{−2}·E_phase Σ_{offset pairs} (φ₂(d')/φ₂(d)) g(w')`, with `λ = 3/2`. -/
def K2gQ (w : List Bool) : ℚ := (3 / 2 : ℚ)⁻¹ ^ 2 * ((K2partQ false w + K2partQ true w) / 2)

lemma K2partQ_eq (ph : Bool) (w : List Bool) : K2partQ ph w = (K2part ph w : ℚ) / 9 := by
  simp only [K2partQ, K2part, phi2_eq]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **(24).** `K₂g(w)/g(w) = 1 + (1/9)·1_{a=b=1}·R`, for every word with two distinct endpoints. -/
theorem eq24_ratio (x y : Bool) (m : List Bool) :
    K2gQ (x :: (m ++ [y])) / gQ (x :: (m ++ [y]))
      = 1 + (if x = false ∧ y = false then ((-1) ^ (valsum (x :: m)) : ℚ) else 0) / 9 := by
  have h := eq24 x y m
  have hlast : (x :: (m ++ [y])).getLastD false = y := by
    rw [show x :: (m ++ [y]) = (x :: m) ++ [y] from rfl, getLastD_eq_getLast?, getLast?_append]
    simp
  have hK : K2gQ (x :: (m ++ [y])) = 2 * (K2sum (x :: (m ++ [y])) : ℚ) / 81 := by
    simp only [K2gQ, K2partQ_eq, K2sum]; push_cast; ring
  have hlen : (x :: (m ++ [y])).length - 1 = m.length + 1 := by simp
  have hg : gQ (x :: (m ++ [y])) = val x * val y * (1 + (-1) ^ (m.length + 1) / 9) := by
    simp only [gQ, headD_cons, hlast, hlen]
  have hpos : (0 : ℚ) < 1 + (-1) ^ (m.length + 1) / 9 := by
    rcases neg_one_pow_eq_or ℚ (m.length + 1) with e | e <;> rw [e] <;> norm_num
  have hv : ∀ c : Bool, (0 : ℚ) < val c := fun c => by cases c <;> simp [val]
  have hg0 : gQ (x :: (m ++ [y])) ≠ 0 := by
    rw [hg]; exact (mul_pos (mul_pos (hv x) (hv y)) hpos).ne'
  rw [div_eq_iff hg0, hK]
  have h' : (2 * K2sum (x :: (m ++ [y])) : ℚ)
      = (val x * val y : ℚ) * (9 + (-1) ^ (m.length + 1))
        * (9 + if x = false ∧ y = false then ((-1) ^ (valsum (x :: m)) : ℚ) else 0) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at this
    rw [this]
  rw [hg]
  have e : 2 * (K2sum (x :: (m ++ [y])) : ℚ) / 81 = (2 * K2sum (x :: (m ++ [y])) : ℚ) / 81 := rfl
  rw [e, h']
  split_ifs <;> field_simp <;> ring

end Kol
