/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import Mathlib
import Foundations.NumberTheory.PisotOfRecurrence

/-!
# fit-error-rate §4.3: moving slopes

Let `x, y` be complex sequences annihilated by a nonzero polynomial `q` in the shift `S`. Suppose
that along lengths `m n → ∞` and slopes `u n → b`,
`(1 / m n) Σ_{j < m n} ‖y j − u n x j‖ → 0`. Then `y j − b x j → 0`.

The slope may move with `n`, and `x, y` may grow exponentially. So `u n` cannot simply be replaced
by `b`. The proof separates the roots of `q`.

* **One root of modulus `≥ 1`** (`root_level`). If `(S − z)ᵏ v = 0` with `‖z‖ ≥ 1`, then
  `(Sᵗ − zᵗ)ᵏ v = 0` for every step `t`. Expanding at index `0` gives
  `‖v 0‖ ≤ Σ_{l=1}^k C(k,l) ‖v (t l)‖`. Averaging over `1 ≤ t ≤ T` gives
  `T ‖v 0‖ ≤ 2ᵏ Σ_{j ≤ kT} ‖v j‖` (`T_mul_norm_le`). No closed form and no interpolation are
  needed.
* Applied at every level `(S − z)ⁱ F(S)`, this kills the component of `y − b x` at `z`
  (`comp_zero`).
* **Bezout** over the distinct roots of modulus `≥ 1` then kills `Q_small(S)(y − b x)`, where
  `Q_small` collects the roots of modulus `< 1`. A sequence annihilated by such a polynomial tends
  to `0` (`tendsto_zero_of_small_roots`).

The note (§4.3) argues through exponential-polynomial closed forms and polynomial interpolation.
The argument here replaces both steps.
-/

namespace Kol.FER

open Polynomial Filter Topology Finset

local notation "S" => Pisot.shift

lemma act_mul (p r : ℂ[X]) (s : ℕ → ℂ) : aeval S (p * r) s = aeval S p (aeval S r s) := by
  rw [map_mul]; rfl

lemma act_zero_of_dvd {p r : ℂ[X]} (h : p ∣ r) {s : ℕ → ℂ} (hs : aeval S p s = 0) :
    aeval S r s = 0 := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, act_mul, hs, map_zero]

lemma act_lin (F : ℂ[X]) (x y : ℕ → ℂ) (c : ℂ) :
    aeval S F (fun j => y j - c * x j) = fun j => aeval S F y j - c * aeval S F x j := by
  have : (fun j => y j - c * x j) = y - c • x := by funext j; simp
  rw [this, map_sub, map_smul]; funext j; simp

lemma act_monomial (a : ℂ) (n : ℕ) (v : ℕ → ℂ) (j : ℕ) :
    aeval S (C a * X ^ n) v j = a * v (j + n) := by
  rw [act_mul]
  simp [Module.algebraMap_end_apply, Pisot.shift_pow_apply]

/-- Expansion of `(Sᵗ − zᵗ)ᵏ v` at index `0`. -/
lemma binom_step {z : ℂ} {k : ℕ} {v : ℕ → ℂ} (hv : aeval S ((X - C z) ^ k) v = 0) (t : ℕ) :
    ∑ l ∈ range (k + 1), ((k.choose l : ℂ) * (-z ^ t) ^ (k - l)) * v (t * l) = 0 := by
  have hd : (X - C z) ^ k ∣ (X ^ t - C (z ^ t)) ^ k := by
    apply pow_dvd_pow_of_dvd
    simpa [C_pow] using sub_dvd_pow_sub_pow (X : ℂ[X]) (C z) t
  have h0 := congrFun (act_zero_of_dvd hd hv) 0
  have hexp : (X ^ t - C (z ^ t)) ^ k =
      ∑ l ∈ range (k + 1), C ((k.choose l : ℂ) * (-z ^ t) ^ (k - l)) * X ^ (t * l) := by
    rw [sub_eq_add_neg, ← C_neg, add_pow]
    refine sum_congr rfl fun l _ => ?_
    rw [C_mul, C_pow, pow_mul, ← C_eq_natCast]; ring
  rw [hexp, map_sum, LinearMap.sum_apply, Finset.sum_apply] at h0
  simpa only [act_monomial, zero_add, Pi.zero_apply] using h0

lemma norm_v0_le {z : ℂ} (hz : 1 ≤ ‖z‖) {k : ℕ} {v : ℕ → ℂ}
    (hv : aeval S ((X - C z) ^ k) v = 0) (t : ℕ) :
    ‖v 0‖ ≤ ∑ l ∈ range k, (k.choose (l + 1) : ℝ) * ‖v (t * (l + 1))‖ := by
  have h := binom_step hv t
  rw [sum_range_succ'] at h
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, mul_zero] at h
  have hc : 1 ≤ ‖-z ^ t‖ := by rw [norm_neg, norm_pow]; exact one_le_pow₀ hz
  have hpos : 0 < ‖-z ^ t‖ ^ k := pow_pos (by linarith) k
  have e : ‖-z ^ t‖ ^ k * ‖v 0‖ =
      ‖∑ l ∈ range k, ((k.choose (l + 1) : ℂ) * (-z ^ t) ^ (k - (l + 1))) * v (t * (l + 1))‖ := by
    have h' : (-z ^ t) ^ k * v 0 = -∑ l ∈ range k,
        ((k.choose (l + 1) : ℂ) * (-z ^ t) ^ (k - (l + 1))) * v (t * (l + 1)) := by
      linear_combination h
    rw [← norm_pow, ← norm_mul, h', norm_neg]
  have hb : ‖∑ l ∈ range k, ((k.choose (l + 1) : ℂ) * (-z ^ t) ^ (k - (l + 1))) *
      v (t * (l + 1))‖ ≤ ‖-z ^ t‖ ^ k * ∑ l ∈ range k, (k.choose (l + 1) : ℝ) *
        ‖v (t * (l + 1))‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun l hl => ?_
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have : ‖-z ^ t‖ ^ (k - (l + 1)) ≤ ‖-z ^ t‖ ^ k := pow_le_pow_right₀ hc (Nat.sub_le _ _)
    have h1 : (0 : ℝ) ≤ k.choose (l + 1) := Nat.cast_nonneg _
    have h2 := norm_nonneg (v (t * (l + 1)))
    nlinarith [mul_nonneg h1 h2]
  rw [← e] at hb
  exact le_of_mul_le_mul_left hb hpos

/-- **Averaging over the step.** -/
lemma T_mul_norm_le {z : ℂ} (hz : 1 ≤ ‖z‖) {k : ℕ} {v : ℕ → ℂ}
    (hv : aeval S ((X - C z) ^ k) v = 0) (T : ℕ) :
    (T : ℝ) * ‖v 0‖ ≤ 2 ^ k * ∑ j ∈ range (k * T + 1), ‖v j‖ := by
  have h1 : (T : ℝ) * ‖v 0‖ ≤ ∑ t ∈ Ico 1 (T + 1),
      ∑ l ∈ range k, (k.choose (l + 1) : ℝ) * ‖v (t * (l + 1))‖ := by
    have := sum_le_sum fun t (_ : t ∈ Ico 1 (T + 1)) => norm_v0_le hz hv t
    simpa [sum_const, Nat.card_Ico] using this
  rw [sum_comm] at h1
  refine h1.trans ?_
  have h2 : ∀ l ∈ range k, ∑ t ∈ Ico 1 (T + 1), (k.choose (l + 1) : ℝ) * ‖v (t * (l + 1))‖ ≤
      (k.choose (l + 1) : ℝ) * ∑ j ∈ range (k * T + 1), ‖v j‖ := by
    intro l hl
    have hl' := mem_range.1 hl
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hinj : Set.InjOn (fun t => t * (l + 1)) (Ico 1 (T + 1) : Set ℕ) := fun a _ b _ hab =>
      Nat.eq_of_mul_eq_mul_right (Nat.succ_pos l) hab
    rw [← sum_image (f := fun j => ‖v j‖) hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
    intro j hj
    simp only [mem_image, mem_Ico] at hj
    obtain ⟨t, ⟨-, ht⟩, rfl⟩ := hj
    rw [mem_range]
    have : t * (l + 1) ≤ T * k := Nat.mul_le_mul (by omega) (by omega : l + 1 ≤ k)
    rw [mul_comm k]; omega
  refine (sum_le_sum h2).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => norm_nonneg _)
  have h3 : ∑ l ∈ range k, (k.choose (l + 1) : ℝ) ≤ ∑ l ∈ range (k + 1), (k.choose l : ℝ) := by
    rw [sum_range_succ']; simp
  refine h3.trans (le_of_eq ?_)
  exact_mod_cast Nat.sum_range_choose k

/-- A polynomial in the shift costs at most its coefficient `ℓ¹` norm on partial sums. -/
lemma filter_l1 (F : ℂ[X]) (e : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ range n, ‖aeval S F e j‖ ≤
      (∑ i ∈ range (F.natDegree + 1), ‖F.coeff i‖) * ∑ j ∈ range (n + F.natDegree + 1), ‖e j‖ := by
  have h : ∀ j, ‖aeval S F e j‖ ≤ ∑ i ∈ range (F.natDegree + 1), ‖F.coeff i‖ * ‖e (j + i)‖ := by
    intro j
    rw [Pisot.aeval_shift_apply F (Nat.lt_succ_self _)]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  refine (sum_le_sum fun j _ => h j).trans ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [mem_range] at hi
  have hinj : Set.InjOn (fun j => j + i) (range n : Set ℕ) := fun a _ b _ hab =>
    Nat.add_right_cancel hab
  rw [← sum_image (f := fun j => ‖e j‖) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
  intro j hj
  simp only [mem_image, mem_range] at hj ⊢
  omega

section Moving

variable {x y : ℕ → ℂ} {m : ℕ → ℕ} {u : ℕ → ℂ} {b : ℂ}

/-- **One level at one root.** -/
theorem root_level {z : ℂ} (hz : 1 ≤ ‖z‖) {k : ℕ} {F : ℂ[X]}
    (hx : aeval S ((X - C z) ^ k * F) x = 0) (hy : aeval S ((X - C z) ^ k * F) y = 0)
    (hm : Tendsto m atTop atTop) (hu : Tendsto u atTop (𝓝 b))
    (havg : Tendsto (fun n => (∑ j ∈ range (m n), ‖y j - u n * x j‖) / m n) atTop (𝓝 0)) :
    aeval S F y 0 - b * aeval S F x 0 = 0 := by
  set D := F.natDegree + 1
  set A := ∑ i ∈ range D, ‖F.coeff i‖
  set K := 2 * (k + 1) * 2 ^ k * A
  -- the bound for large `n`
  have key : ∀ᶠ n in atTop, ‖aeval S F y 0 - u n * aeval S F x 0‖ ≤
      K * ((∑ j ∈ range (m n), ‖y j - u n * x j‖) / m n) := by
    filter_upwards [hm.eventually_ge_atTop (2 * (D + k + 2))] with n hn
    set e : ℕ → ℂ := fun j => y j - u n * x j
    set v := aeval S F e
    have hv : aeval S ((X - C z) ^ k) v = 0 := by
      rw [← act_mul, act_lin, hx, hy]; funext j; simp
    have hv0 : v 0 = aeval S F y 0 - u n * aeval S F x 0 := by
      simp only [v, e, act_lin]
    rw [← hv0]
    set T := (m n - D - 1) / (k + 1)
    have hT := T_mul_norm_le hz hv T
    have hf := filter_l1 F e (k * T + 1)
    have hD : D = F.natDegree + 1 := rfl
    have hTk : k * T + 1 + F.natDegree + 1 ≤ m n := by
      have h1 : T * (k + 1) ≤ m n - D - 1 := Nat.div_mul_le_self (m n - D - 1) (k + 1)
      have h2 : k * T ≤ T * (k + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hsub : ∑ j ∈ range (k * T + 1 + F.natDegree + 1), ‖e j‖ ≤ ∑ j ∈ range (m n), ‖e j‖ :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hTk) fun _ _ _ => norm_nonneg _
    have hTm : m n ≤ 2 * (k + 1) * T := by
      have h3 : m n - D - 1 < (k + 1) * (T + 1) :=
        Nat.lt_mul_div_succ (m n - D - 1) (Nat.succ_pos k)
      have h2 : (k + 1) * (T + 1) = (k + 1) * T + (k + 1) := by ring
      have h4 : 2 * (k + 1) * T = 2 * ((k + 1) * T) := by ring
      omega
    have hmpos : (0 : ℝ) < m n := by
      have : 0 < m n := by omega
      exact_mod_cast this
    have hTm' : (m n : ℝ) ≤ 2 * (k + 1) * T := by exact_mod_cast hTm
    have hA : 0 ≤ A := sum_nonneg fun _ _ => norm_nonneg _
    have hS : 0 ≤ ∑ j ∈ range (m n), ‖e j‖ := sum_nonneg fun _ _ => norm_nonneg _
    rw [mul_div_assoc', le_div_iff₀ hmpos]
    calc ‖v 0‖ * m n ≤ ‖v 0‖ * (2 * (k + 1) * T) :=
          mul_le_mul_of_nonneg_left hTm' (norm_nonneg _)
      _ = 2 * (k + 1) * (T * ‖v 0‖) := by ring
      _ ≤ 2 * (k + 1) * (2 ^ k * (A * ∑ j ∈ range (m n), ‖e j‖)) := by
          refine mul_le_mul_of_nonneg_left (hT.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hf.trans (mul_le_mul_of_nonneg_left hsub hA)
      _ = K * ∑ j ∈ range (m n), ‖e j‖ := by ring
  have hlim0 : Tendsto (fun n => aeval S F y 0 - u n * aeval S F x 0) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hK : Tendsto (fun n => K * ((∑ j ∈ range (m n), ‖y j - u n * x j‖) / m n)) atTop
        (𝓝 0) := by simpa using havg.const_mul K
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) key hK
  have hlim : Tendsto (fun n => aeval S F y 0 - u n * aeval S F x 0) atTop
      (𝓝 (aeval S F y 0 - b * aeval S F x 0)) :=
    tendsto_const_nhds.sub (hu.mul tendsto_const_nhds)
  exact tendsto_nhds_unique hlim hlim0

/-- If `(S − z)ᵏ G = 0` and `((S − z)ⁱ G) 0 = 0` for every `i < k`, then `G = 0`. -/
lemma eq_zero_of_levels {z : ℂ} {k : ℕ} {G : ℕ → ℂ} (hG : aeval S ((X - C z) ^ k) G = 0)
    (h0 : ∀ i < k, aeval S ((X - C z) ^ i) G 0 = 0) : G = 0 := by
  have key : ∀ i ≤ k, aeval S ((X - C z) ^ (k - i)) G = 0 := by
    intro i
    induction i with
    | zero => intro; simpa using hG
    | succ i ih =>
      intro hi
      set H := aeval S ((X - C z) ^ (k - (i + 1))) G
      have hH : aeval S (X - C z) H = 0 := by
        rw [← act_mul, ← pow_succ', show k - (i + 1) + 1 = k - i by omega]; exact ih (by omega)
      have hH0 : H 0 = 0 := h0 _ (by omega)
      funext n
      induction n with
      | zero => exact hH0
      | succ n ihn =>
        have := congrFun hH n
        rw [Pisot.aeval_shift_X_sub_C] at this
        simp only [Pi.zero_apply] at this ihn ⊢
        rw [ihn, mul_zero, sub_zero] at this
        exact this
  simpa using key k le_rfl

/-- **The component at one root of modulus `≥ 1` vanishes.** -/
theorem comp_zero {z : ℂ} (hz : 1 ≤ ‖z‖) {k : ℕ} {F : ℂ[X]}
    (hx : aeval S ((X - C z) ^ k * F) x = 0) (hy : aeval S ((X - C z) ^ k * F) y = 0)
    (hm : Tendsto m atTop atTop) (hu : Tendsto u atTop (𝓝 b))
    (havg : Tendsto (fun n => (∑ j ∈ range (m n), ‖y j - u n * x j‖) / m n) atTop (𝓝 0)) :
    aeval S F (fun j => y j - b * x j) = 0 := by
  refine eq_zero_of_levels (z := z) (k := k) ?_ fun i hi => ?_
  · rw [← act_mul, act_lin, hx, hy]; funext j; simp
  · have e : (X - C z) ^ (k - i) * ((X - C z) ^ i * F) = (X - C z) ^ k * F := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi.le]
    have := root_level hz (k := k - i) (F := (X - C z) ^ i * F) (e ▸ hx) (e ▸ hy) hm hu havg
    rw [← act_mul, act_lin]
    exact this

/-- **Contraction.** If `g (n+1) − r g n → 0` with `‖r‖ < 1`, then `g → 0`. -/
lemma tendsto_zero_of_contract {g : ℕ → ℂ} {r : ℂ} (hr : ‖r‖ < 1)
    (h : Tendsto (fun n => g (n + 1) - r * g n) atTop (𝓝 0)) : Tendsto g atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  have h1r : 0 < 1 - ‖r‖ := by linarith
  obtain ⟨N₀, hN₀⟩ := h (ε * (1 - ‖r‖) / 2) (by positivity)
  have bound : ∀ n, ‖g (N₀ + n)‖ ≤ ‖r‖ ^ n * ‖g N₀‖ + ε / 2 := by
    intro n
    induction n with
    | zero => simp; linarith
    | succ n ih =>
      have hh := hN₀ (N₀ + n) (by omega)
      rw [dist_zero_right] at hh
      have e : g (N₀ + (n + 1)) = (g (N₀ + n + 1) - r * g (N₀ + n)) + r * g (N₀ + n) := by
        rw [← add_assoc]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have hr0 := norm_nonneg r
      have : ‖r‖ * ‖g (N₀ + n)‖ ≤ ‖r‖ * (‖r‖ ^ n * ‖g N₀‖ + ε / 2) :=
        mul_le_mul_of_nonneg_left ih hr0
      rw [pow_succ]
      nlinarith
  have hp : Tendsto (fun n => ‖r‖ ^ n * ‖g N₀‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg r) hr).mul_const ‖g N₀‖
  obtain ⟨n₁, hn₁⟩ := (Metric.tendsto_atTop.1 hp) (ε / 2) (by positivity)
  refine ⟨N₀ + n₁, fun n hn => ?_⟩
  have := hn₁ (n - N₀) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  rw [dist_zero_right, show n = N₀ + (n - N₀) by omega]
  have := bound (n - N₀)
  linarith

/-- A sequence whose image under a product of `S − r` with all `‖r‖ < 1` tends to `0` tends
to `0`. -/
lemma tendsto_zero_of_small_roots (s : Multiset ℂ) (hs : ∀ r ∈ s, ‖r‖ < 1) :
    ∀ g : ℕ → ℂ, Tendsto (aeval S (s.map fun r => X - C r).prod g) atTop (𝓝 0) →
      Tendsto g atTop (𝓝 0) := by
  induction s using Multiset.induction_on with
  | empty => intro g hg; simpa using hg
  | cons r s ih =>
    intro g hg
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, act_mul] at hg
    have h1 := ih (fun r' hr' => hs r' (Multiset.mem_cons_of_mem hr')) _ hg
    refine tendsto_zero_of_contract (hs r (Multiset.mem_cons_self r s)) ?_
    have : aeval S (X - C r) g = fun n => g (n + 1) - r * g n :=
      funext (Pisot.aeval_shift_X_sub_C r g)
    rwa [this] at h1

/-- **Moving slopes** (fit-error-rate §4.3). -/
theorem moving_slope {q : ℂ[X]} (hq : q ≠ 0) (hx : aeval S q x = 0) (hy : aeval S q y = 0)
    (hm : Tendsto m atTop atTop) (hu : Tendsto u atTop (𝓝 b))
    (havg : Tendsto (fun n => (∑ j ∈ range (m n), ‖y j - u n * x j‖) / m n) atTop (𝓝 0)) :
    Tendsto (fun j => y j - b * x j) atTop (𝓝 0) := by
  classical
  set e : ℕ → ℂ := fun j => y j - b * x j
  have he : aeval S q e = 0 := by rw [act_lin, hx, hy]; funext j; simp
  set big := q.roots.filter (fun r => 1 ≤ ‖r‖)
  set small := q.roots.filter (fun r => ¬ 1 ≤ ‖r‖)
  set f : ℂ → ℂ[X] := fun r => X - C r
  set Qb := (big.map f).prod
  set Qs := (small.map f).prod
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq
  have hqf : q = C q.leadingCoeff * (Qb * Qs) := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C
      (splits_iff_card_roots.1 (IsAlgClosed.splits q))
    rw [← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
    exact this.symm
  -- `Qb` as a product over its distinct roots
  set t := big.toFinset
  set sp : ℂ → ℂ[X] := fun z => (X - C z) ^ big.count z
  have hQb : Qb = ∏ z ∈ t, sp z := Finset.prod_multiset_map_count big f
  have hcop : Pairwise (Function.onFun IsCoprime fun i : t => sp i) := by
    intro i j hij
    exact ((pairwise_coprime_X_sub_C (s := fun i : t => (i : ℂ)) Subtype.val_injective hij).pow)
  have hC : ∀ s : ℕ → ℂ, aeval S (C q.leadingCoeff) s = q.leadingCoeff • s := by
    intro s; simp [Module.algebraMap_end_apply]
  set w := aeval S Qs e
  -- each cofactor kills `w`
  have hR : ∀ z ∈ t, aeval S (∏ j ∈ t \ {z}, sp j) w = 0 := by
    intro z hz
    have hz1 : 1 ≤ ‖z‖ := (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hz)).2
    have hsplit : Qb = sp z * ∏ j ∈ t \ {z}, sp j := by
      rw [hQb, ← Finset.mul_prod_erase t sp hz, Finset.sdiff_singleton_eq_erase]
    have hq' : q = (X - C z) ^ big.count z *
        (C q.leadingCoeff * ((∏ j ∈ t \ {z}, sp j) * Qs)) := by
      rw [show (X - C z) ^ big.count z = sp z from rfl]
      conv_lhs => rw [hqf, hsplit]
      ring
    have := comp_zero hz1 (hq' ▸ hx) (hq' ▸ hy) hm hu havg
    rw [act_mul, act_mul] at this
    rw [hC] at this
    exact (smul_eq_zero.1 this).resolve_left hlc
  have hw : w = 0 := by
    rcases t.eq_empty_or_nonempty with he' | hne
    · have hQ1 : Qb = 1 := by rw [hQb, he', prod_empty]
      have := he
      rw [hqf, hQ1, one_mul, act_mul, hC] at this
      exact (smul_eq_zero.1 this).resolve_left hlc
    obtain ⟨μ, hμ⟩ := (exists_sum_eq_one_iff_pairwise_coprime hne).2 hcop
    have h1 : aeval S (1 : ℂ[X]) w = w := by simp
    rw [← h1, ← hμ, map_sum, LinearMap.sum_apply]
    refine sum_eq_zero fun z hz => ?_
    rw [act_mul, hR z hz, map_zero]
  refine tendsto_zero_of_small_roots small (fun r hr => ?_) e ?_
  · exact lt_of_not_ge (Multiset.mem_filter.1 hr).2
  · change Tendsto w atTop (𝓝 0)
    rw [hw]; exact tendsto_const_nhds

end Moving

end Kol.FER
