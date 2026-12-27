import Mathlib

/-!
# The trace estimate (9)

An abstract finite-dimensional "ordered trace estimate".  Over a finite nonempty index type
we have masses `M > 0`, positions `x`, an unsigned reversible stochastic kernel `U`, a signed
reversible kernel `T` with `|T| ≤ U` entrywise, a one-step mean displacement bound `D`, and a
window bound `W` on the mass of `w`-neighbourhoods.  Then

`(∑ a, M a * ∑ b, |T^n a b|) / N ≤ √(W * (tr (T^(2n)) / N)) + n * D / w`.

The proof splits each row into the near part (`|x b - x a| ≤ w`, Cauchy–Schwarz against the
reversibility identity `∑ b, (T^n a b)^2 / M b = T^(2n) a a / M a`) and the far part
(Markov, using `|T^n| ≤ U^n` and the `n`-step displacement bound).

The hypothesis `[Nonempty ι]` is needed (otherwise `N = 0` and `D` is
unconstrained, so the right side can be negative).
-/

open Finset

namespace Kol.Dek

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Step 1: `|T^n| ≤ U^n` entrywise. -/
lemma abs_pow_le (T U : Matrix ι ι ℝ) (hTU : ∀ a b, |T a b| ≤ U a b) :
    ∀ n a b, |(T ^ n) a b| ≤ (U ^ n) a b := by
  intro n
  induction n with
  | zero =>
    intro a b
    by_cases h : a = b
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  | succ n ih =>
    intro a b
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    calc |∑ c, (T ^ n) a c * T c b| ≤ ∑ c, |(T ^ n) a c * T c b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c, (U ^ n) a c * U c b := by
          apply Finset.sum_le_sum
          intro c _
          rw [abs_mul]
          exact mul_le_mul (ih a c) (hTU c b) (abs_nonneg _) ((abs_nonneg _).trans (ih a c))

/-- Step 2a: nonnegativity of `U^n`. -/
lemma pow_nonneg' (U : Matrix ι ι ℝ) (hU0 : ∀ a b, 0 ≤ U a b) :
    ∀ n a b, 0 ≤ (U ^ n) a b := by
  intro n
  induction n with
  | zero =>
    intro a b
    by_cases h : a = b
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  | succ n ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun c _ => mul_nonneg (ih a c) (hU0 c b)

/-- Step 2b: row sums of `U^n` are `1`. -/
lemma pow_rowsum (U : Matrix ι ι ℝ) (hU1 : ∀ a, ∑ b, U a b = 1) :
    ∀ n a, ∑ b, (U ^ n) a b = 1 := by
  intro n
  induction n with
  | zero =>
    intro a
    simp [Matrix.one_apply]
  | succ n ih =>
    intro a
    simp_rw [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih, mul_one]
    exact hU1 a

/-- Step 2c: reversibility is preserved by powers. -/
lemma pow_rev (M : ι → ℝ) (K : Matrix ι ι ℝ) (hK : ∀ a b, M a * K a b = M b * K b a) :
    ∀ n a b, M a * (K ^ n) a b = M b * (K ^ n) b a := by
  intro n
  induction n with
  | zero =>
    intro a b
    by_cases h : a = b
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
  | succ n ih =>
    intro a b
    have e1 : (K ^ (n + 1)) b a = ∑ c, (K ^ n) b c * K c a := by
      rw [pow_succ, Matrix.mul_apply]
    have e2 : (K ^ (n + 1)) a b = ∑ c, K a c * (K ^ n) c b := by
      rw [pow_succ', Matrix.mul_apply]
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    calc M a * (K a c * (K ^ n) c b) = (M a * K a c) * (K ^ n) c b := by ring
      _ = (M c * K c a) * (K ^ n) c b := by rw [hK a c]
      _ = K c a * (M c * (K ^ n) c b) := by ring
      _ = K c a * (M b * (K ^ n) b c) := by rw [ih c b]
      _ = M b * ((K ^ n) b c * K c a) := by ring

/-- Step 3: stationarity of the mass vector. -/
lemma stationary (M : ι → ℝ) (U : Matrix ι ι ℝ) (hU1 : ∀ a, ∑ b, U a b = 1)
    (hUrev : ∀ a b, M a * U a b = M b * U b a) (n : ℕ) (b : ι) :
    ∑ a, M a * (U ^ n) a b = M b := by
  have : ∀ a, M a * (U ^ n) a b = M b * (U ^ n) b a := fun a => pow_rev M U hUrev n a b
  simp_rw [this, ← Finset.mul_sum]
  have h : ∑ a, (U ^ n) b a = 1 := pow_rowsum U hU1 n b
  rw [h, mul_one]

/-- Step 4: `n`-step displacement bound. -/
lemma displacement (M : ι → ℝ) (x : ι → ℝ) (U : Matrix ι ι ℝ) (D : ℝ)
    (hM : ∀ a, 0 < M a)
    (hU0 : ∀ a b, 0 ≤ U a b) (hU1 : ∀ a, ∑ b, U a b = 1)
    (hUrev : ∀ a b, M a * U a b = M b * U b a)
    (hD : ∑ a, M a * ∑ b, U a b * |x b - x a| ≤ (∑ a, M a) * D) (n : ℕ) :
    ∑ a, M a * ∑ b, (U ^ n) a b * |x b - x a| ≤ n * ((∑ a, M a) * D) := by
  have hUn0 := pow_nonneg' U hU0
  induction n with
  | zero =>
    simp [Matrix.one_apply]
  | succ n ih =>
    have key : ∀ a, ∑ c, (U ^ (n + 1)) a c * |x c - x a| ≤
        ∑ b, (U ^ n) a b * |x b - x a| + ∑ b, (U ^ n) a b * ∑ c, U b c * |x c - x b| := by
      intro a
      have e : ∀ c, (U ^ (n + 1)) a c = ∑ b, (U ^ n) a b * U b c := by
        intro c; rw [pow_succ, Matrix.mul_apply]
      calc ∑ c, (U ^ (n + 1)) a c * |x c - x a|
          = ∑ c, ∑ b, (U ^ n) a b * U b c * |x c - x a| := by
            apply Finset.sum_congr rfl; intro c _; rw [e, Finset.sum_mul]
        _ ≤ ∑ c, ∑ b, (U ^ n) a b * U b c * (|x b - x a| + |x c - x b|) := by
            apply Finset.sum_le_sum; intro c _
            apply Finset.sum_le_sum; intro b _
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hUn0 n a b) (hU0 b c))
            calc |x c - x a| = |(x b - x a) + (x c - x b)| := by ring_nf
              _ ≤ _ := abs_add_le _ _
        _ = ∑ b, (U ^ n) a b * |x b - x a| * (∑ c, U b c)
              + ∑ b, (U ^ n) a b * ∑ c, U b c * |x c - x b| := by
            rw [Finset.sum_comm, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro b _
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro c _
            ring
        _ = _ := by
            simp_rw [hU1, mul_one]
    have step : ∑ a, M a * ∑ c, (U ^ (n + 1)) a c * |x c - x a| ≤
        ∑ a, M a * ∑ b, (U ^ n) a b * |x b - x a|
        + ∑ a, M a * ∑ b, (U ^ n) a b * ∑ c, U b c * |x c - x b| := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro a _
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (key a) (hM a).le
    have second : ∑ a, M a * ∑ b, (U ^ n) a b * ∑ c, U b c * |x c - x b|
        = ∑ b, M b * ∑ c, U b c * |x c - x b| := by
      have h1 : ∀ a, M a * ∑ b, (U ^ n) a b * ∑ c, U b c * |x c - x b|
          = ∑ b, (M a * (U ^ n) a b) * ∑ c, U b c * |x c - x b| := by
        intro a; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [← Finset.sum_mul, stationary M U hU1 hUrev n b]
    rw [second] at step
    push_cast
    nlinarith [step, ih, hD]

/-- Step 5: far part (Markov). -/
lemma far_bound (M : ι → ℝ) (x : ι → ℝ) (U : Matrix ι ι ℝ) (D w : ℝ) (hw : 0 < w)
    (hM : ∀ a, 0 < M a)
    (hU0 : ∀ a b, 0 ≤ U a b) (hU1 : ∀ a, ∑ b, U a b = 1)
    (hUrev : ∀ a b, M a * U a b = M b * U b a)
    (hD : ∑ a, M a * ∑ b, U a b * |x b - x a| ≤ (∑ a, M a) * D) (n : ℕ) :
    ∑ a, M a * ∑ b ∈ Finset.univ.filter (fun b => ¬ |x b - x a| ≤ w), (U ^ n) a b
      ≤ n * ((∑ a, M a) * D) / w := by
  have hUn0 := pow_nonneg' U hU0
  have hdisp := displacement M x U D hM hU0 hU1 hUrev hD n
  rw [le_div_iff₀ hw]
  calc (∑ a, M a * ∑ b ∈ Finset.univ.filter (fun b => ¬ |x b - x a| ≤ w), (U ^ n) a b) * w
      = ∑ a, M a * ∑ b ∈ Finset.univ.filter (fun b => ¬ |x b - x a| ≤ w), (U ^ n) a b * w := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        rw [mul_assoc, Finset.sum_mul]
    _ ≤ ∑ a, M a * ∑ b, (U ^ n) a b * |x b - x a| := by
        apply Finset.sum_le_sum; intro a _
        apply mul_le_mul_of_nonneg_left _ (hM a).le
        calc ∑ b ∈ Finset.univ.filter (fun b => ¬ |x b - x a| ≤ w), (U ^ n) a b * w
            ≤ ∑ b ∈ Finset.univ.filter (fun b => ¬ |x b - x a| ≤ w),
                (U ^ n) a b * |x b - x a| := by
              apply Finset.sum_le_sum; intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hb
              exact mul_le_mul_of_nonneg_left hb.le (hUn0 n a b)
          _ ≤ ∑ b, (U ^ n) a b * |x b - x a| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun b _ _ => mul_nonneg (hUn0 n a b) (abs_nonneg _))
    _ ≤ _ := hdisp

/-- Step 6: reversibility identity. -/
lemma sq_sum_eq (M : ι → ℝ) (hM : ∀ a, 0 < M a) (T : Matrix ι ι ℝ)
    (hTrev : ∀ a b, M a * T a b = M b * T b a) (n : ℕ) (a : ι) :
    ∑ b, ((T ^ n) a b) ^ 2 / M b = (T ^ (2 * n)) a a / M a := by
  have hrev := pow_rev M T hTrev n
  rw [two_mul, pow_add, Matrix.mul_apply, eq_div_iff (hM a).ne', Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b _
  have h1 : (T ^ n) b a = M a * (T ^ n) a b / M b := by
    rw [eq_div_iff (hM b).ne']; linarith [hrev a b]
  rw [h1]
  field_simp [(hM b).ne']

lemma diag_nonneg (M : ι → ℝ) (hM : ∀ a, 0 < M a) (T : Matrix ι ι ℝ)
    (hTrev : ∀ a b, M a * T a b = M b * T b a) (n : ℕ) (a : ι) :
    0 ≤ (T ^ (2 * n)) a a := by
  have h := sq_sum_eq M hM T hTrev n a
  have h0 : 0 ≤ ∑ b, ((T ^ n) a b) ^ 2 / M b :=
    Finset.sum_nonneg fun b _ => div_nonneg (sq_nonneg _) (hM b).le
  rw [h] at h0
  exact (div_nonneg_iff.mp h0).elim (fun h => h.1) (fun h => by
    exact absurd h.2 (not_le.mpr (hM a)))

/-- Step 7: near part via Cauchy–Schwarz. -/
lemma near_bound (M : ι → ℝ) (hM : ∀ a, 0 < M a) (x : ι → ℝ) (w W : ℝ)
    (hW : ∀ a, ∑ b ∈ Finset.univ.filter (fun b => |x b - x a| ≤ w), M b ≤ W)
    (T : Matrix ι ι ℝ) (hTrev : ∀ a b, M a * T a b = M b * T b a) (n : ℕ) (a : ι) :
    ∑ b ∈ Finset.univ.filter (fun b => |x b - x a| ≤ w), |(T ^ n) a b|
      ≤ Real.sqrt (W * ((T ^ (2 * n)) a a / M a)) := by
  set S := Finset.univ.filter (fun b => |x b - x a| ≤ w) with hS
  have hdn := diag_nonneg M hM T hTrev n a
  have hsq := sq_sum_eq M hM T hTrev n a
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun b _ => (hM b).le).trans (hW a)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq S (fun b => Real.sqrt (M b))
    (fun b => |(T ^ n) a b| / Real.sqrt (M b))
  have e1 : ∀ b, Real.sqrt (M b) * (|(T ^ n) a b| / Real.sqrt (M b)) = |(T ^ n) a b| := by
    intro b
    have : Real.sqrt (M b) ≠ 0 := (Real.sqrt_pos.mpr (hM b)).ne'
    field_simp
  have e2 : ∀ b, Real.sqrt (M b) ^ 2 = M b := fun b => Real.sq_sqrt (hM b).le
  have e3 : ∀ b, (|(T ^ n) a b| / Real.sqrt (M b)) ^ 2 = ((T ^ n) a b) ^ 2 / M b := by
    intro b
    rw [div_pow, e2, sq_abs]
  simp only [e1, e2, e3] at cs
  have hsub : ∑ b ∈ S, ((T ^ n) a b) ^ 2 / M b ≤ (T ^ (2 * n)) a a / M a := by
    rw [← hsq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun b _ _ => div_nonneg (sq_nonneg _) (hM b).le)
  have h0 : 0 ≤ ∑ b ∈ S, |(T ^ n) a b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply Real.le_sqrt_of_sq_le
  calc (∑ b ∈ S, |(T ^ n) a b|) ^ 2
      ≤ (∑ b ∈ S, M b) * ∑ b ∈ S, ((T ^ n) a b) ^ 2 / M b := cs
    _ ≤ W * ((T ^ (2 * n)) a a / M a) := by
        apply mul_le_mul (hW a) hsub
          (Finset.sum_nonneg fun b _ => div_nonneg (sq_nonneg _) (hM b).le) hW0

omit [DecidableEq ι] in
/-- Step 8: Cauchy–Schwarz for the average of square roots. -/
lemma avg_sqrt_le (M : ι → ℝ) (hM : ∀ a, 0 < M a) [Nonempty ι] (W : ℝ) (hW0 : 0 ≤ W)
    (t : ι → ℝ) (ht : ∀ a, 0 ≤ t a) :
    ∑ a, M a * Real.sqrt (W * (t a / M a))
      ≤ (∑ a, M a) * Real.sqrt (W * ((∑ a, t a) / (∑ a, M a))) := by
  have hN : 0 < ∑ a, M a := Finset.sum_pos (fun a _ => hM a) Finset.univ_nonempty
  have hS : 0 ≤ ∑ a, t a := Finset.sum_nonneg fun a _ => ht a
  have e : ∀ a, M a * Real.sqrt (W * (t a / M a)) = Real.sqrt (M a) * Real.sqrt (W * t a) := by
    intro a
    have : W * (t a / M a) = (W * t a) / M a := by ring
    rw [this, Real.sqrt_div (mul_nonneg hW0 (ht a))]
    have hs : Real.sqrt (M a) ≠ 0 := (Real.sqrt_pos.mpr (hM a)).ne'
    calc M a * (Real.sqrt (W * t a) / Real.sqrt (M a))
        = (Real.sqrt (M a) * Real.sqrt (M a)) * (Real.sqrt (W * t a) / Real.sqrt (M a)) := by
          rw [Real.mul_self_sqrt (hM a).le]
      _ = Real.sqrt (M a) * Real.sqrt (W * t a) := by field_simp
  simp_rw [e]
  have rhs : (∑ a, M a) * Real.sqrt (W * ((∑ a, t a) / (∑ a, M a)))
      = Real.sqrt (∑ a, M a) * Real.sqrt (∑ a, W * t a) := by
    rw [← Finset.mul_sum, ← mul_div_assoc, Real.sqrt_div (mul_nonneg hW0 hS)]
    have hs : Real.sqrt (∑ a, M a) ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
    calc (∑ a, M a) * (Real.sqrt (W * ∑ a, t a) / Real.sqrt (∑ a, M a))
        = (Real.sqrt (∑ a, M a) * Real.sqrt (∑ a, M a))
            * (Real.sqrt (W * ∑ a, t a) / Real.sqrt (∑ a, M a)) := by
          rw [Real.mul_self_sqrt hN.le]
      _ = _ := by field_simp
  rw [rhs]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => Real.sqrt (M a))
    (fun a => Real.sqrt (W * t a))
  have h0 : 0 ≤ ∑ a, Real.sqrt (M a) * Real.sqrt (W * t a) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have a1 : ∀ a, Real.sqrt (M a) ^ 2 = M a := fun a => Real.sq_sqrt (hM a).le
  have a2 : ∀ a, Real.sqrt (W * t a) ^ 2 = W * t a := fun a =>
    Real.sq_sqrt (mul_nonneg hW0 (ht a))
  simp only [a1, a2] at cs
  rw [← Real.sqrt_mul hN.le]
  exact Real.le_sqrt_of_sq_le cs

/-- **Trace estimate (9).**  On K it reads
`1−R_{g,m} ≤ √((2w+L)h_{g,m}) + n(K_m+L)/w`, with `W = 2w+L`, `D = K_m+L`,
`h = tr(T^{2n})/N`, `1−R = (1/N)Σ_A M_A Σ_B |T^n_{AB}|`. -/
theorem trace_estimate [Nonempty ι] (M : ι → ℝ) (hM : ∀ a, 0 < M a) (x : ι → ℝ)
    (U T : Matrix ι ι ℝ)
    (hU0 : ∀ a b, 0 ≤ U a b) (hU1 : ∀ a, ∑ b, U a b = 1)
    (hUrev : ∀ a b, M a * U a b = M b * U b a)
    (hTU : ∀ a b, |T a b| ≤ U a b) (hTrev : ∀ a b, M a * T a b = M b * T b a)
    (D : ℝ) (hD : ∑ a, M a * ∑ b, U a b * |x b - x a| ≤ (∑ a, M a) * D)
    (w W : ℝ) (hw : 0 < w) (hW0 : 0 ≤ W)
    (hW : ∀ a, ∑ b ∈ Finset.univ.filter (fun b => |x b - x a| ≤ w), M b ≤ W)
    (n : ℕ) :
    (∑ a, M a * ∑ b, |(T ^ n) a b|) / (∑ a, M a)
      ≤ Real.sqrt (W * (Matrix.trace (T ^ (2 * n)) / (∑ a, M a))) + n * D / w := by
  have hN : 0 < ∑ a, M a := Finset.sum_pos (fun a _ => hM a) Finset.univ_nonempty
  have hUn0 := pow_nonneg' U hU0
  have far := far_bound M x U D w hw hM hU0 hU1 hUrev hD n
  have tr : Matrix.trace (T ^ (2 * n)) = ∑ a, (T ^ (2 * n)) a a := by
    simp [Matrix.trace, Matrix.diag]
  have avg := avg_sqrt_le M hM W hW0 (fun a => (T ^ (2 * n)) a a)
    (fun a => diag_nonneg M hM T hTrev n a)
  have main : ∑ a, M a * ∑ b, |(T ^ n) a b|
      ≤ (∑ a, M a) * Real.sqrt (W * (Matrix.trace (T ^ (2 * n)) / (∑ a, M a)))
        + n * ((∑ a, M a) * D) / w := by
    rw [tr]
    calc ∑ a, M a * ∑ b, |(T ^ n) a b|
        ≤ ∑ a, (M a * Real.sqrt (W * ((T ^ (2 * n)) a a / M a))
            + M a * ∑ b ∈ Finset.univ.filter (fun b => ¬ |x b - x a| ≤ w), (U ^ n) a b) := by
          apply Finset.sum_le_sum; intro a _
          rw [← mul_add]
          apply mul_le_mul_of_nonneg_left _ (hM a).le
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => |x b - x a| ≤ w)]
          apply add_le_add (near_bound M hM x w W hW T hTrev n a)
          apply Finset.sum_le_sum; intro b _
          exact abs_pow_le T U hTU n a b
      _ = ∑ a, M a * Real.sqrt (W * ((T ^ (2 * n)) a a / M a))
          + ∑ a, M a * ∑ b ∈ Finset.univ.filter (fun b => ¬ |x b - x a| ≤ w), (U ^ n) a b := by
          rw [Finset.sum_add_distrib]
      _ ≤ _ := add_le_add avg far
  rw [div_le_iff₀ hN]
  have e : (Real.sqrt (W * (Matrix.trace (T ^ (2 * n)) / (∑ a, M a))) + n * D / w) * (∑ a, M a)
      = (∑ a, M a) * Real.sqrt (W * (Matrix.trace (T ^ (2 * n)) / (∑ a, M a)))
        + n * ((∑ a, M a) * D) / w := by ring
  rw [e]; exact main

end Kol.Dek
