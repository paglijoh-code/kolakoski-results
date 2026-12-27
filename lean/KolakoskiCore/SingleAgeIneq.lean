import KolakoskiCore.RangeF4
import Mathlib

/-!
# Finite inequalities used by the tests

1. Letter-mean band: `three_both`, `mean_band`. Every factor of length `ℓ` has
   `4ℓ − 2 ≤ 3·sum ≤ 5ℓ + 2`, i.e. mean in `[4/3 − 2/(3ℓ), 5/3 + 2/(3ℓ)]`. This is sharper than
   an error `± 2/ℓ`.
2. Raw-threshold chord bound, for (3): `chord_bound`, `chord_max`, `threshold_num`.
3. Pointwise min bound: `min_bound`.
4. The `J(ν)` identity (12a), finite form: `J_identity`.
5. Signed-walk facts: `rowL1_succ_le` (monotone `R`), `rowL1_split`, `revers_pow`,
   `abs_pow_le`, `P5_sq`, `P5`, `P5_kappa`.
-/

namespace Kol

open Finset

/-! ### Item 1: letter-mean band -/

/-- Among three consecutive letters of K both letters occur. -/
lemma three_both (j : ℕ) : k j ≠ k (j + 1) ∨ k (j + 1) ≠ k (j + 2) := by
  obtain ⟨c, h1, h2⟩ := exists_run j
  have hj := k_run h1 h2
  have h3 := P_succ_le c
  have hn : k (P (c + 1)) = !c.bodd := by rw [k_P]; simp [Nat.bodd_succ]
  by_cases h : j + 1 < P (c + 1)
  · have e : P (c + 1) = j + 2 := by omega
    rw [e] at hn
    right; rw [hn, k_run (c := c) (by omega) h]; cases c.bodd <;> simp
  · have e : P (c + 1) = j + 1 := by omega
    rw [e] at hn
    left; rw [hn, hj]; cases c.bodd <;> simp

lemma no_222 (j : ℕ) : k j = false ∨ k (j + 1) = false ∨ k (j + 2) = false := by
  rcases three_both j with h | h
  · cases hj : k j <;> cases hj1 : k (j + 1) <;> simp_all
  · cases hj : k (j + 1) <;> cases hj1 : k (j + 2) <;> simp_all

/-- `t` consecutive letters of K contain at least `(t − 2)/3` ones. -/
lemma count_false_seg (a t : ℕ) : t ≤ 3 * (seg a (a + t)).count false + 2 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.lt_or_ge t 3 with h | h
    · omega
    · obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show 3 + t' = t' + 3 by omega, ← add_assoc, seg_snoc3, List.count_append]
      have := ih t' (by omega)
      have h3 : 1 ≤ [k (a + t'), k (a + t' + 1), k (a + t' + 2)].count false := by
        rcases no_222 (a + t') with e | e | e <;> simp [List.count_cons, e] <;> split_ifs <;>
          omega
      omega

#guard (List.range 300).all fun a => (List.range 25).all fun t =>
  4 * t ≤ 3 * valsum (seg a (a + t)) + 2 && 3 * valsum (seg a (a + t)) ≤ 5 * t + 2

/-- **Letter-mean band.** A factor of length `ℓ` has letter sum `s` with
`4ℓ − 2 ≤ 3s ≤ 5ℓ + 2`. -/
theorem mean_band (a ℓ : ℕ) :
    4 * ℓ ≤ 3 * valsum (seg a (a + ℓ)) + 2 ∧ 3 * valsum (seg a (a + ℓ)) ≤ 5 * ℓ + 2 := by
  have c1 := count_true_seg a ℓ
  have c2 := count_false_seg a ℓ
  have hl := length_seg a (a + ℓ)
  have hc := List.count_add_count_not (seg a (a + ℓ)) true
  have hv := valsum_eq (seg a (a + ℓ))
  simp only [Bool.not_true] at hc
  constructor <;> omega

/-- The same band for the mean, in `ℚ`. -/
theorem mean_band_q (a ℓ : ℕ) (hℓ : 0 < ℓ) :
    (4 : ℚ) / 3 - 2 / (3 * ℓ) ≤ valsum (seg a (a + ℓ)) / ℓ ∧
      (valsum (seg a (a + ℓ)) : ℚ) / ℓ ≤ 5 / 3 + 2 / (3 * ℓ) := by
  obtain ⟨h1, h2⟩ := mean_band a ℓ
  have hl : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
  have q1 : (4 : ℚ) * ℓ ≤ 3 * valsum (seg a (a + ℓ)) + 2 := by exact_mod_cast h1
  have q2 : (3 : ℚ) * valsum (seg a (a + ℓ)) ≤ 5 * ℓ + 2 := by exact_mod_cast h2
  constructor
  · rw [div_sub_div _ _ (by norm_num) (by positivity), div_le_div_iff₀ (by positivity) hl]
    nlinarith
  · rw [div_add_div _ _ (by norm_num) (by positivity), div_le_div_iff₀ hl (by positivity)]
    nlinarith

/-! ### Item 2: the chord bound -/

/-- Chord of `(λ − l)_+` on `[a, b]`. -/
lemma chord_point {a b μ l : ℝ} (hab : a < b) (hl1 : a ≤ l) (hl2 : l ≤ b) (hμ : μ ≤ b) :
    max (μ - l) 0 ≤ max (μ - a) 0 * (b - l) / (b - a) := by
  rw [le_div_iff₀ (by linarith)]
  rcases le_total μ l with h | h
  · rw [max_eq_right (by linarith), zero_mul]
    exact mul_nonneg (le_max_right _ _) (by linarith)
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    nlinarith

/-- **Chord bound, first inequality.** For weights `p ≥ 0` summing to 1, values in `[a, b]`,
and mean `λ`: `E (λ − l)_+ ≤ (λ − a)(b − λ)/(b − a)`. -/
theorem chord_bound {ι : Type} (s : Finset ι) (p l : ι → ℝ) {a b : ℝ} (hab : a < b)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) (hl : ∀ i ∈ s, a ≤ l i ∧ l i ≤ b) :
    ∑ i ∈ s, p i * max ((∑ j ∈ s, p j * l j) - l i) 0 ≤
      ((∑ j ∈ s, p j * l j) - a) * (b - (∑ j ∈ s, p j * l j)) / (b - a) := by
  set μ := ∑ j ∈ s, p j * l j
  have hμa : a ≤ μ := by
    calc a = ∑ i ∈ s, p i * a := by rw [← sum_mul, hp1, one_mul]
      _ ≤ μ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hl i hi).1 (hp i hi)
  have hμb : μ ≤ b := by
    calc μ ≤ ∑ i ∈ s, p i * b := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hl i hi).2
          (hp i hi)
      _ = b := by rw [← sum_mul, hp1, one_mul]
  calc ∑ i ∈ s, p i * max (μ - l i) 0
      ≤ ∑ i ∈ s, p i * ((μ - a) * (b - l i) / (b - a)) := by
        apply sum_le_sum; intro i hi
        apply mul_le_mul_of_nonneg_left _ (hp i hi)
        have := chord_point hab (hl i hi).1 (hl i hi).2 hμb
        simpa only [max_eq_left (sub_nonneg.2 hμa)] using this
    _ = (μ - a) / (b - a) * (b * ∑ i ∈ s, p i - μ) := by
        have e : ∀ i, p i * ((μ - a) * (b - l i) / (b - a)) =
            (μ - a) / (b - a) * (b * p i - p i * l i) := fun i => by ring
        rw [sum_congr rfl fun i _ => e i, ← mul_sum, sum_sub_distrib, ← mul_sum]
    _ = (μ - a) * (b - μ) / (b - a) := by rw [hp1]; ring

/-- **Chord bound, second inequality.** `(λ−a)(b−λ)/(λ(b−a)) ≤ (√b − √a)/(√b + √a)`. -/
theorem chord_max {a b μ : ℝ} (ha : 0 < a) (hab : a < b) (hμ : 0 < μ) :
    (μ - a) * (b - μ) / (μ * (b - a)) ≤ (√b - √a) / (√b + √a) := by
  have sa := Real.sqrt_pos.2 ha
  have sb := Real.sqrt_pos.2 (ha.trans hab)
  have ea := Real.sq_sqrt ha.le
  have eb := Real.sq_sqrt (ha.trans hab).le
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  -- (λ−a)(b−λ) ≤ λ(√b−√a)², times (√b+√a)
  have key : (μ - a) * (b - μ) ≤ μ * (√b - √a) ^ 2 := by
    nlinarith [sq_nonneg (μ - √a * √b)]
  have hba : b - a = (√b - √a) * (√b + √a) := by nlinarith
  rw [hba]
  nlinarith [mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ √b + √a)]

/-- The threshold of (3) is `√b/(√a+√b) = (1 + (√b−√a)/(√b+√a))/2`. -/
lemma threshold_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    √b / (√a + √b) = (1 + (√b - √a) / (√b + √a)) / 2 := by
  have : 0 < √a + √b := by positivity
  field_simp
  rw [add_comm (√b) (√a)]; ring

/-- **Numeric corollary.** For `[4/3, 5/3]` the threshold is `√5/(2+√5) < 0.53`. -/
theorem threshold_num :
    √(5 / 3 : ℝ) / (√(4 / 3) + √(5 / 3)) = √5 / (2 + √5) ∧ √5 / (2 + √5) < (0.53 : ℝ) := by
  have s3 : (0 : ℝ) < √3 := by positivity
  have e4 : √(4 / 3 : ℝ) = 2 / √3 := by
    rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e5 : √(5 / 3 : ℝ) = √5 / √3 := Real.sqrt_div (by norm_num) _
  refine ⟨?_, ?_⟩
  · rw [e4, e5]; field_simp
  · have h5 : √5 < 2.2361 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have : (0 : ℝ) < 2 + √5 := by positivity
    rw [div_lt_iff₀ this]; nlinarith

/-! ### Item 3: pointwise min bound -/

/-- **Pointwise min bound**, the hinge of Theorem A. -/
theorem min_bound {s s' u v : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (hs' : 0 ≤ s' ∧ s' ≤ 1)
    (huv : u ^ 2 + v ^ 2 = 1) : min s s' ≤ s * u ^ 2 + s' * v ^ 2 ∧ s + s' - 1 ≤ min s s' := by
  have hu := sq_nonneg u
  have hv := sq_nonneg v
  constructor
  · rcases le_total s s' with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  · rcases le_total s s' with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith

/-! ### Item 4: the J(ν) identity, finite form -/

/-- Weight before index `i`. -/
noncomputable def Wlt (w : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ range i, w j

/-- The part of the weight at `i` that lies in the lowest half (boundary atom split). -/
noncomputable def lowPart (w : ℕ → ℝ) (i : ℕ) : ℝ := min (w i) (max (1 / 2 - Wlt w i) 0)

/-- The previous value, with `v_{-1} = 0`. -/
noncomputable def prevV (v : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then 0 else v (i - 1)

lemma lowPart_tele (w : ℕ → ℝ) (i : ℕ) (hw : 0 ≤ w i) :
    lowPart w i = max (1 / 2 - Wlt w i) 0 - max (1 / 2 - Wlt w (i + 1)) 0 := by
  rw [lowPart, Wlt, Wlt, sum_range_succ]
  set x := 1 / 2 - ∑ j ∈ range i, w j
  rw [show 1 / 2 - (∑ j ∈ range i, w j + w i) = x - w i by simp [x]; ring]
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_right (by linarith), min_eq_right hw]; ring
  · rw [max_eq_left h]
    rcases le_total (w i) x with h2 | h2
    · rw [min_eq_left h2, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h2, max_eq_right (by linarith)]; ring

/-- Abel summation with `v_{-1} = 0`. -/
lemma abel (v a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, v i * a i =
      ∑ k ∈ range n, (v k - prevV v k) * ∑ i ∈ Ico k n, a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    have : ∀ k ∈ range n, (v k - prevV v k) * ∑ i ∈ Ico k (n + 1), a i =
        (v k - prevV v k) * ∑ i ∈ Ico k n, a i + (v k - prevV v k) * a n := by
      intro k hk
      rw [Finset.sum_Ico_succ_top (by simpa using (mem_range.1 hk).le), mul_add]
    rw [sum_congr rfl this, sum_add_distrib, ← sum_mul]
    have tele : ∀ m, ∑ k ∈ range m, (v k - prevV v k) = prevV v m := by
      intro m
      induction m with
      | zero => simp [prevV]
      | succ m ihm =>
        rw [sum_range_succ, ihm]; simp [prevV]
    rw [tele n, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
    ring

/-- Executable check of (12a) in `ℚ`: lowest half of sorted atoms vs the gap sum of
`[ν(v ≥ v_k) − ½]_+`. -/
def lowHalfQ (vw : List (ℚ × ℚ)) : ℚ :=
  (vw.foldl (fun (acc : ℚ × ℚ) (x : ℚ × ℚ) =>
    (acc.1 + x.1 * min x.2 (max (1 / 2 - acc.2) 0), acc.2 + x.2)) (0, 0)).1

def gapQ (vw : List (ℚ × ℚ)) : ℚ :=
  ((List.range vw.length).map fun k =>
    let vk := (vw[k]!).1
    let vp : ℚ := if k = 0 then 0 else (vw[k - 1]!).1
    (vk - vp) * max (((vw.drop k).map Prod.snd).sum - 1 / 2) 0).sum

/-- Integral of `[ν((t,1]) − ½]_+` over `t ∈ [0,1]` on a grid of `1/100`, for values on that
grid (the integrand is a step function constant on each grid cell). -/
def intQ (vw : List (ℚ × ℚ)) : ℚ :=
  ((List.range 100).map fun j =>
    let t : ℚ := j / 100
    (1 / 100) * max (((vw.filter (fun x => t < x.1)).map Prod.snd).sum - 1 / 2) 0).sum

#guard let vw : List (ℚ × ℚ) := [(1/10, 1/5), (3/10, 1/10), (1/2, 3/10), (7/10, 1/4), (9/10, 3/20)]
  lowHalfQ vw = gapQ vw ∧ gapQ vw = intQ vw
#guard let vw : List (ℚ × ℚ) := [(1/5, 3/5), (4/5, 2/5)]
  lowHalfQ vw = gapQ vw ∧ gapQ vw = intQ vw ∧ lowHalfQ vw = 1/10
#guard let vw : List (ℚ × ℚ) := [(1/4, 1/8), (1/2, 1/8), (3/5, 1/2), (1, 1/4)]
  lowHalfQ vw = gapQ vw ∧ gapQ vw = intQ vw

-- Executable check of the chord bound on the band `[4/3, 5/3]`.
#guard (List.range 40).all fun j =>
  let l : List ℚ := [4/3, 4/3 + j/120, 5/3, 3/2]
  let p : List ℚ := [1/4, 1/4, 1/4, 1/4]
  let μ := (List.zipWith (· * ·) p l).sum
  let lhs := (List.zipWith (fun q x => q * max (μ - x) 0) p l).sum
  lhs ≤ (μ - 4/3) * (5/3 - μ) / (1/3)

/-- **The `J(ν)` identity, finite form.** For values `v_0 ≤ … ≤ v_{n−1}` and weights
`w ≥ 0` summing to 1:
`Σ v_i · lowPart_i = Σ_k (v_k − v_{k−1}) · [ν(v ≥ v_k) − ½]_+`.

- The left side is the integral of the lowest half of `ν = Σ w_i δ_{v_i}`, splitting the boundary
  atom.
- The right side is `∫_0^1 [ν((t,1]) − ½]_+ dt`, written as a sum over the gaps of the sorted
  values; the last gap `[v_{n−1}, 1]` contributes 0.

The identity itself does not need sortedness. Sortedness is what makes the left side the
lowest half and the right side the integral. -/
theorem J_identity (v w : ℕ → ℝ) (n : ℕ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i ∈ range n, w i = 1) :
    ∑ i ∈ range n, v i * lowPart w i =
      ∑ k ∈ range n, (v k - prevV v k) * max ((∑ j ∈ Ico k n, w j) - 1 / 2) 0 := by
  rw [abel]
  apply sum_congr rfl
  intro k hk
  congr 1
  have hkn : k ≤ n := (mem_range.1 hk).le
  rw [Finset.sum_congr rfl (fun i _ => lowPart_tele w i (hw i)), Finset.sum_Ico_eq_sum_range]
  have := Finset.sum_range_sub' (fun i => max (1 / 2 - Wlt w (k + i)) 0) (n - k)
  simp only [← add_assoc, add_zero, Nat.add_sub_cancel' hkn] at this
  rw [this]
  have hn : Wlt w n = 1 := h1
  rw [hn, show max (1 / 2 - (1 : ℝ)) 0 = 0 by norm_num, sub_zero]
  have hsplit : ∑ j ∈ Ico k n, w j = 1 - Wlt w k := by
    rw [Wlt, ← h1, ← Finset.sum_range_add_sum_Ico _ hkn]; ring
  rw [hsplit]; congr 1; ring

/-! ### Item 5: signed-walk facts -/

variable {N : ℕ}

/-- `‖e_A M‖₁`. -/
noncomputable def rowL1 (M : Matrix (Fin N) (Fin N) ℝ) (A : Fin N) : ℝ := ∑ B, |M A B|

/-- **P1, monotone.** If every row of `T` has `Σ_C |T_AC| ≤ 1`, then `‖e_A T^{n+1}‖₁ ≤ ‖e_A T^n‖₁`,
so `R(n) = 1 − Σ_B |(T^n)_AB|` is nondecreasing in `n`. -/
theorem rowL1_succ_le (T : Matrix (Fin N) (Fin N) ℝ) (hT : ∀ C, rowL1 T C ≤ 1) (A : Fin N)
    (n : ℕ) : rowL1 (T ^ (n + 1)) A ≤ rowL1 (T ^ n) A := by
  unfold rowL1
  calc ∑ B, |(T ^ (n + 1)) A B| = ∑ B, |∑ C, (T ^ n) A C * T C B| := by
        simp [pow_succ, Matrix.mul_apply]
    _ ≤ ∑ B, ∑ C, |(T ^ n) A C| * |T C B| := by
        gcongr with B; exact (abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])
    _ = ∑ C, |(T ^ n) A C| * rowL1 T C := by rw [sum_comm]; simp [rowL1, mul_sum]
    _ ≤ ∑ C, |(T ^ n) A C| * 1 := by gcongr with C; exact hT C
    _ = ∑ C, |(T ^ n) A C| := by simp

/-- **P1, splitting.** `‖e_A T^n‖₁ ≤ Σ_B |T^s_AB| ‖e_B T^{n−s}‖₁`, i.e.
`r_A(n) ≥ r_A(s) + Σ_B |T^s_AB| r_B(n−s)` once `r = 1 − ‖·‖₁`. -/
theorem rowL1_split (T : Matrix (Fin N) (Fin N) ℝ) (A : Fin N) (s t : ℕ) :
    rowL1 (T ^ (s + t)) A ≤ ∑ B, |(T ^ s) A B| * rowL1 (T ^ t) B := by
  unfold rowL1
  calc ∑ C, |(T ^ (s + t)) A C| = ∑ C, |∑ B, (T ^ s) A B * (T ^ t) B C| := by
        simp [pow_add, Matrix.mul_apply]
    _ ≤ ∑ C, ∑ B, |(T ^ s) A B| * |(T ^ t) B C| := by
        gcongr with C; exact (abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])
    _ = ∑ B, |(T ^ s) A B| * ∑ C, |(T ^ t) B C| := by rw [sum_comm]; simp [mul_sum]

/-- Reversibility passes to powers: `M_A (T^n)_AB = M_B (T^n)_BA`. -/
lemma revers_pow (T : Matrix (Fin N) (Fin N) ℝ) (M : Fin N → ℝ)
    (hrev : ∀ A B, M A * T A B = M B * T B A) (n : ℕ) :
    ∀ A B, M A * (T ^ n) A B = M B * (T ^ n) B A := by
  induction n with
  | zero =>
    intro A B
    by_cases h : A = B
    · subst h; rfl
    · simp [h, Ne.symm h]
  | succ n ih =>
    intro A B
    have e1 : (T ^ (n + 1)) A B = ∑ C, (T ^ n) A C * T C B := by rw [pow_succ, Matrix.mul_apply]
    have e2 : (T ^ (n + 1)) B A = ∑ C, T B C * (T ^ n) C A := by rw [pow_succ', Matrix.mul_apply]
    rw [e1, e2, mul_sum, mul_sum]
    apply sum_congr rfl; intro C _
    calc M A * ((T ^ n) A C * T C B) = (M A * (T ^ n) A C) * T C B := by ring
      _ = (M C * (T ^ n) C A) * T C B := by rw [ih]
      _ = (T ^ n) C A * (M C * T C B) := by ring
      _ = (T ^ n) C A * (M B * T B C) := by rw [hrev]
      _ = M B * (T B C * (T ^ n) C A) := by ring

lemma pow_nonneg_entry (U : Matrix (Fin N) (Fin N) ℝ) (hU : ∀ A B, 0 ≤ U A B) (n : ℕ) :
    ∀ A B, 0 ≤ (U ^ n) A B := by
  induction n with
  | zero => intro A B; by_cases h : A = B <;> simp [h]
  | succ n ih =>
    intro A B; rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun C _ => mul_nonneg (ih A C) (hU C B)

/-- The signed walk is dominated by the unsigned walk: `|(T^n)_AB| ≤ (U^n)_AB`. -/
lemma abs_pow_le (T U : Matrix (Fin N) (Fin N) ℝ) (hTU : ∀ A B, |T A B| ≤ U A B) (n : ℕ) :
    ∀ A B, |(T ^ n) A B| ≤ (U ^ n) A B := by
  have hU : ∀ A B, 0 ≤ U A B := fun A B => (abs_nonneg _).trans (hTU A B)
  induction n with
  | zero => intro A B; by_cases h : A = B <;> simp [h]
  | succ n ih =>
    intro A B
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun C _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (ih A C) (hTU C B) (abs_nonneg _) (pow_nonneg_entry U hU n A C)

/-- `V_n(A)`: the `M`-mass of the support of row `A` of the unsigned `n`-step walk. -/
noncomputable def Vsupp (U : Matrix (Fin N) (Fin N) ℝ) (M : Fin N → ℝ) (n : ℕ) (A : Fin N) : ℝ :=
  ∑ B ∈ univ.filter (fun B => (U ^ n) A B ≠ 0), M B

/-- **P5 (squared form).** Let `T` be reversible for masses `M > 0`, dominated by the unsigned
walk `U`. Then `(1 − r_A(n))² ≤ V_n(A) (T^{2n})_AA / M_A`. -/
theorem P5_sq (T U : Matrix (Fin N) (Fin N) ℝ) (M : Fin N → ℝ) (hM : ∀ A, 0 < M A)
    (hrev : ∀ A B, M A * T A B = M B * T B A) (hTU : ∀ A B, |T A B| ≤ U A B) (n : ℕ)
    (A : Fin N) :
    rowL1 (T ^ n) A ^ 2 ≤ Vsupp U M n A * (T ^ (2 * n)) A A / M A := by
  set S := univ.filter (fun B => (U ^ n) A B ≠ 0)
  have hdom := abs_pow_le T U hTU n
  have hrow : rowL1 (T ^ n) A = ∑ B ∈ S, |(T ^ n) A B| := by
    unfold rowL1
    rw [← sum_filter_add_sum_filter_not univ (fun B => (U ^ n) A B ≠ 0)]
    have : ∑ B ∈ univ.filter (fun B => ¬ (U ^ n) A B ≠ 0), |(T ^ n) A B| = 0 := by
      apply sum_eq_zero; intro B hB
      simp only [mem_filter, not_not] at hB
      have := hdom A B; rw [hB.2] at this
      exact le_antisymm this (abs_nonneg _)
    rw [this, add_zero]
  have cs : (∑ B ∈ S, |(T ^ n) A B|) ^ 2 ≤
      (∑ B ∈ S, M B) * ∑ B ∈ S, ((T ^ n) A B) ^ 2 / M B := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun B _ => (hM B).le)
      (fun B _ => div_nonneg (sq_nonneg _) (hM B).le)
    intro B _
    rw [sq_abs, mul_div_cancel₀ _ (hM B).ne']
  have hall : ∑ B ∈ S, ((T ^ n) A B) ^ 2 / M B ≤ ∑ B, ((T ^ n) A B) ^ 2 / M B :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun B _ _ => div_nonneg (sq_nonneg _) (hM B).le)
  have hrevn := revers_pow T M hrev n
  have hloop : ∑ B, ((T ^ n) A B) ^ 2 / M B = (T ^ (2 * n)) A A / M A := by
    rw [two_mul, pow_add, Matrix.mul_apply, sum_div]
    apply sum_congr rfl; intro B _
    have h := hrevn A B
    have hb : (T ^ n) B A = M A * (T ^ n) A B / M B := by
      field_simp [(hM B).ne']; linarith
    rw [hb]; field_simp [(hM A).ne', (hM B).ne']
  rw [hrow]
  calc (∑ B ∈ S, |(T ^ n) A B|) ^ 2 ≤ (∑ B ∈ S, M B) * ∑ B ∈ S, ((T ^ n) A B) ^ 2 / M B := cs
    _ ≤ Vsupp U M n A * ((T ^ (2 * n)) A A / M A) := by
        rw [← hloop]
        exact mul_le_mul_of_nonneg_left hall (sum_nonneg fun B _ => (hM B).le)
    _ = Vsupp U M n A * (T ^ (2 * n)) A A / M A := by ring

/-- **P5.** `1 − r_A(n) ≤ √(V_n(A)/M_A · (T^{2n})_AA)`. -/
theorem P5 (T U : Matrix (Fin N) (Fin N) ℝ) (M : Fin N → ℝ) (hM : ∀ A, 0 < M A)
    (hrev : ∀ A B, M A * T A B = M B * T B A) (hTU : ∀ A B, |T A B| ≤ U A B) (n : ℕ)
    (A : Fin N) :
    rowL1 (T ^ n) A ≤ √(Vsupp U M n A / M A * (T ^ (2 * n)) A A) := by
  apply Real.le_sqrt_of_sq_le
  have := P5_sq T U M hM hrev hTU n A
  rwa [div_mul_eq_mul_div]

/-- **P5, κF form.** With `κ_A = V_n(A)(U^{2n})_AA/M_A` and
`F_A = (T^{2n})_AA/(U^{2n})_AA` (when `(U^{2n})_AA ≠ 0`):
`1 − r_A(n) ≤ √(κ_A F_A)`. -/
theorem P5_kappa (T U : Matrix (Fin N) (Fin N) ℝ) (M : Fin N → ℝ) (hM : ∀ A, 0 < M A)
    (hrev : ∀ A B, M A * T A B = M B * T B A) (hTU : ∀ A B, |T A B| ≤ U A B) (n : ℕ)
    (A : Fin N) (hU : (U ^ (2 * n)) A A ≠ 0) :
    rowL1 (T ^ n) A ≤
      √((Vsupp U M n A * (U ^ (2 * n)) A A / M A) * ((T ^ (2 * n)) A A / (U ^ (2 * n)) A A)) := by
  have h := P5 T U M hM hrev hTU n A
  have e : Vsupp U M n A / M A * (T ^ (2 * n)) A A =
      (Vsupp U M n A * (U ^ (2 * n)) A A / M A) * ((T ^ (2 * n)) A A / (U ^ (2 * n)) A A) := by
    field_simp [(hM A).ne']
  rwa [e] at h

end Kol
