import KolakoskiCore.Parity
import KolakoskiCore.BlockDiscCert

/-!
# Published note `density/block-discrepancy`

* **Lemma 1** (complement identity), for all words.
* The exact arithmetic of §3 (Lemma 3: `Σ_{j≤14} (2/(3−4b))ʲ < 3`) and §4 (`q¹⁴ > c`, the 12-term
  dual certificate and its value `87.91027556…`).
* **Lemma 3, inequality core** (`lemma3_core`): the deduction of `|D₀| ≤ 3b L₀ + O(1)` from the
  flipped (10), (E) and the expansion identity, for any reals satisfying them.
* §5, inequality (22): `Kol.BD.one_cell` (in `BlockDiscCert`), from the 63-leaf certificate.

`b = 1/20000`, `c = 3b`, `q = 2/(3+b)`, `r = 2/(3−b)`, `r̃ = 2/(3−c)`.
-/

namespace Kol.BD

open List Finset

/-! ### Lemma 1 (complement identity) -/

/-- **Lemma 1.** Expanding `w̄` and `w` from the same first letter: `D(E w̄) = −D(E w)` when
`|w|` is even, and `−D(E w) ± 3` when it is odd. -/
theorem lemma1_d (b : Bool) (w : List Bool) :
    d (E b (comp w)) = - d (E b w) + if w.length % 2 = 0 then 0 else 3 * eps b := by
  rw [d_E, d_E]
  have := alt_comp w
  split_ifs at this ⊢ <;> linear_combination eps b * this

/-- **Lemma 1, lengths.** `|E w̄| + |E w| = 3|w|`. -/
theorem lemma1_len (b : Bool) (w : List Bool) :
    (E b (comp w)).length + (E b w).length = 3 * w.length := by
  rw [length_E, length_E]; exact valsum_comp w

/-- **Lemma 1, other first letter.** `D(E_{1−b} w) = −D(E_b w)`, same length. -/
theorem lemma1_flip (b : Bool) (w : List Bool) :
    d (E (!b) w) = - d (E b w) ∧ (E (!b) w).length = (E b w).length := by
  refine ⟨by rw [d_E, d_E, eps_not]; ring, by rw [length_E, length_E]⟩

/-! ### Exact arithmetic -/

/-- `b = 1/20000` (50 ppm). -/
def bb : ℚ := 1 / 20000

/-- **Lemma 3, the geometric sum.** `Σ_{j=0}^{14} (2/(3 − 4b))ʲ < 3`. -/
theorem lemma3_sum : (((List.range 15).map fun j => (2 / (3 - 4 * bb)) ^ j).sum) < 3 := by
  simp only [bb, List.range_succ, List.range_zero]; norm_num

/-- **§4.** `q¹⁴ > c`, with `q = 2/(3 + b)`, `c = 3b`. -/
theorem q14_gt_c : 3 * bb < (2 / (3 + bb)) ^ 14 := by norm_num [bb]

/-- The §4 dual certificate (numerators over 40; `a_j = 20/40`, `z_j = 0` for `j ≥ 12`). -/
def a40 (j : ℕ) : ℕ := if j < 12 then [40, 7, 26, 14, 16, 20, 8, 24, 16, 14, 20, 12].getD j 0 else 20
def z40 (j : ℕ) : ℕ := if j < 12 then [7, 0, 10, 4, 12, 8, 0, 10, 6, 8, 12, 0].getD j 0 else 0

/-- **§4 certificate conditions.** `a_j ≥ z_j + z_{j−1}` and `a_j + a_{j−1} + z_{j−2} ≥ 1` for every
`j` (`a_{−1} = z_{−1} = z_{−2} = 0`). -/
theorem cert4 (j : ℕ) :
    z40 j + (if j = 0 then 0 else z40 (j - 1)) ≤ a40 j ∧
      40 ≤ a40 j + (if j = 0 then 0 else a40 (j - 1)) + (if j < 2 then 0 else z40 (j - 2)) := by
  rcases Nat.lt_or_ge j 14 with h | h
  · interval_cases j <;> decide
  · have e1 : a40 j = 20 := by simp [a40, show ¬ j < 12 by omega]
    have e2 : a40 (j - 1) = 20 := by simp [a40, show ¬ j - 1 < 12 by omega]
    have e3 : z40 j = 0 := by simp [z40, show ¬ j < 12 by omega]
    have e4 : z40 (j - 1) = 0 := by simp [z40, show ¬ j - 1 < 12 by omega]
    rw [if_neg (by omega), if_neg (by omega), e1, e2, e3, e4]
    omega

/-- **§4, the value of the dual certificate.** With `r = 2/(3−b)`:
`b(Σ_{j≤11} a_j rʲ + r¹²/(2(1−r))) + c Σ_{j≤11} z_j r^{j+15}`, in ppm, lies in
`[87.91027556, 87.91027557)`, so `< 87.92`. -/
theorem value4 :
    let r : ℚ := 2 / (3 - bb)
    let V : ℚ := bb * (((List.range 12).map fun j => (a40 j : ℚ) / 40 * r ^ j).sum +
        r ^ 12 / (2 * (1 - r))) +
      3 * bb * ((List.range 12).map fun j => (z40 j : ℚ) / 40 * r ^ (j + 15)).sum
    8791027556 / 10 ^ 14 ≤ V ∧ V < 8791027557 / 10 ^ 14 := by
  simp only [bb, a40, z40, List.range_succ, List.range_zero]
  norm_num

theorem value4_lt : 8791027557 / 10 ^ 14 < (8792 : ℚ) / 10 ^ 8 := by norm_num

/-- `r = 2/(3−b) < r̃ = 2/(3−c)`, and `r̃ = 40000/59997`, `q = 40000/60001`. -/
theorem consts : 2 / (3 - bb) < rt ∧ rt = 2 / (3 - 3 * bb) ∧ qq = 2 / (3 + bb) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [bb, rt, qq]

/-- The box of §5: `3/A < 1.01`. -/
theorem box_A : 3 / AA < 101 / 100 := by
  simp only [AA, rt, List.range_succ, List.range_zero]; norm_num

/-! ### Lemma 3, the inequality core -/

/-- **Lemma 3 (every block), inequality core.** Let `Lⱼ ≥ 0`, `Dⱼ` (`j ≤ 28`) satisfy, up to an
additive constant `C`:
* the flipped (10) for every `Iⱼ`: `|Dⱼ| ≤ b Σ_{i=j}^{j+14} Lᵢ + C`;
* (E): `L_{j+1} ≤ (3/4) Lⱼ + C`;
* the expansion identity: `|2Lⱼ − 3L_{j+1} − D_{j+1}| ≤ C`.

Then `|D₀| ≤ 3b L₀ + C'` with `C'` depending on `C` only. -/
theorem lemma3_core (C : ℝ) (hC : 0 ≤ C) : ∃ C' : ℝ, ∀ L D : ℕ → ℝ, (∀ j, 0 ≤ L j) →
    (∀ j ≤ 14, |D j| ≤ (1 / 20000) * ∑ i ∈ range 15, L (j + i) + C) →
    (∀ j, L (j + 1) ≤ 3 / 4 * L j + C) →
    (∀ j, |2 * L j - 3 * L (j + 1) - D (j + 1)| ≤ C) →
    |D 0| ≤ 3 * (1 / 20000) * L 0 + C' := by
  -- geometric tail: Σ_{i<15} L (j+i) ≤ 4 L j + 60 C
  have tail : ∀ L : ℕ → ℝ, (∀ j, L (j + 1) ≤ 3 / 4 * L j + C) →
      ∀ j n, ∑ i ∈ range n, L (j + i) ≤ 4 * (1 - (3 / 4) ^ n) * L j + 4 * n * C := by
    intro L hL j n
    have step : ∀ i, L (j + i) ≤ (3 / 4) ^ i * L j + 4 * C := by
      intro i
      induction i with
      | zero => simp; linarith
      | succ i ih =>
        have := hL (j + i)
        rw [show j + (i + 1) = j + i + 1 by ring]
        have hp : (0 : ℝ) ≤ (3 / 4) ^ i := by positivity
        calc L (j + i + 1) ≤ 3 / 4 * L (j + i) + C := this
          _ ≤ 3 / 4 * ((3 / 4) ^ i * L j + 4 * C) + C := by nlinarith
          _ = (3 / 4) ^ (i + 1) * L j + 4 * C := by ring
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := step n
      calc _ ≤ 4 * (1 - (3 / 4) ^ n) * L j + 4 * n * C + ((3 / 4) ^ n * L j + 4 * C) := by
            linarith
        _ = _ := by push_cast; ring
  -- ρ = 2/(3 − 4b); one step: L (j+1) ≤ ρ L j + κ for 0 ≤ j ≤ 13
  set ρ : ℝ := 2 / (3 - 4 * (1 / 20000)) with hρ
  set κ : ℝ := (2 * C + 60 * C / 20000) / (3 - 4 * (1 / 20000)) with hκ
  -- unrolled: L j ≤ ρ^j L 0 + K j
  refine ⟨(1 / 20000) * (∑ j ∈ range 15, ∑ i ∈ range j, ρ ^ i * κ) + C, ?_⟩
  intro L D hL0 h10 hE hX
  have hρ0 : 0 ≤ ρ := by rw [hρ]; norm_num
  have one : ∀ j ≤ 13, L (j + 1) ≤ ρ * L j + κ := by
    intro j hj
    have hd := h10 (j + 1) (by omega)
    have ht := tail L hE (j + 1) 15
    have hx := hX j
    have hp : (0 : ℝ) ≤ (3 / 4) ^ 15 := by positivity
    have hL1 := hL0 (j + 1)
    have hdD : |D (j + 1)| ≤ (1 / 20000) * (4 * L (j + 1) + 60 * C) + C := by
      have : ∑ i ∈ range 15, L (j + 1 + i) ≤ 4 * L (j + 1) + 60 * C := by
        have : 4 * (1 - (3 / 4 : ℝ) ^ 15) * L (j + 1) ≤ 4 * L (j + 1) := by nlinarith
        push_cast at ht; linarith
      linarith
    have h1 := neg_abs_le (2 * L j - 3 * L (j + 1) - D (j + 1))
    have h2 := neg_abs_le (D (j + 1))
    have key : (3 - 4 * (1 / 20000)) * L (j + 1) ≤ 2 * L j + (2 * C + 60 * C / 20000) := by
      linarith
    rw [hρ, hκ, div_mul_eq_mul_div, ← add_div, le_div_iff₀ (by norm_num)]
    linarith
  have unrolled : ∀ j ≤ 14, L j ≤ ρ ^ j * L 0 + ∑ i ∈ range j, ρ ^ i * κ := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have := one j (by omega)
      have ih' := ih (by omega)
      rw [Finset.sum_range_succ', pow_succ]
      calc L (j + 1) ≤ ρ * L j + κ := this
        _ ≤ ρ * (ρ ^ j * L 0 + ∑ i ∈ range j, ρ ^ i * κ) + κ := by nlinarith
        _ = ρ ^ j * ρ * L 0 + (∑ i ∈ range j, ρ ^ (i + 1) * κ + ρ ^ 0 * κ) := by
          rw [mul_add, Finset.mul_sum]; simp only [pow_succ, pow_zero, one_mul]; ring_nf
  have hsum : ∑ j ∈ range 15, L j ≤ 3 * L 0 + ∑ j ∈ range 15, ∑ i ∈ range j, ρ ^ i * κ := by
    have hgeo : ∑ j ∈ range 15, ρ ^ j < 3 := by
      have := lemma3_sum
      simp only [bb] at this
      rw [hρ]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      simp only [List.range_succ, List.range_zero, List.map, List.sum_cons, List.sum_nil,
        List.nil_append, List.cons_append] at this
      have := (Rat.cast_lt (K := ℝ)).mpr this
      push_cast at this
      linarith
    calc ∑ j ∈ range 15, L j ≤ ∑ j ∈ range 15, (ρ ^ j * L 0 + ∑ i ∈ range j, ρ ^ i * κ) :=
          Finset.sum_le_sum (fun j hj => unrolled j (by have := Finset.mem_range.mp hj; omega))
      _ = (∑ j ∈ range 15, ρ ^ j) * L 0 + ∑ j ∈ range 15, ∑ i ∈ range j, ρ ^ i * κ := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ 3 * L 0 + _ := by nlinarith [hL0 0]
  have h0 := h10 0 (by norm_num)
  simp only [zero_add] at h0
  have hm := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 20000)
  calc |D 0| ≤ 1 / 20000 * ∑ x ∈ range 15, L x + C := h0
    _ ≤ 1 / 20000 * (3 * L 0 + ∑ j ∈ range 15, ∑ i ∈ range j, ρ ^ i * κ) + C := by
      gcongr
    _ = _ := by ring

end Kol.BD
