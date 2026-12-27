/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Positive eigenvectors on a compact convex base

Let `K` be a nonempty compact convex set in a real normed space, on which a continuous linear
functional `ℓ` equals `1`, and let `A` be a continuous linear map that sends `K` into the cone over
`K`: `0 < ℓ (A v)` and `(ℓ (A v))⁻¹ • A v ∈ K` for `v ∈ K`. Then `A` has an eigenvector in `K` with
a positive eigenvalue.

This is the linear case of the fixed-point theorem of Brouwer and Schauder for the projective map
`v ↦ (ℓ (A v))⁻¹ • A v` (Krein–Rutman for a cone with compact base). The proof is elementary: the
weighted averages of the orbit `Aⁿ v₀` with weights `t⁻ⁿ`, for `t` just below the growth rate of
`ℓ (Aⁿ v₀)`, are almost eigenvectors.

## Main statements

* `ContinuousLinearMap.exists_eigenvector_of_isCompact_convex`
-/

open Filter Topology Finset

public section

namespace ContinuousLinearMap

/-- If a positive sequence `b` has unbounded partial sums and the partial sums of `(1 + ε)⁻ⁿ bₙ` are
bounded, then `b_N + 1 ≤ 2 ε B_N` for some partial sum `B_N > 0`. -/
private lemma exists_small_term {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) {ε : ℝ} (hε : 0 < ε)
    (h1 : ∀ C, ∃ N, C < ∑ n ∈ range N, b n)
    (h2 : ∃ C, ∀ N, ∑ n ∈ range N, ((1 + ε)⁻¹) ^ n * b n ≤ C) :
    ∃ N, 0 < ∑ n ∈ range N, b n ∧ b N + 1 ≤ 2 * ε * ∑ n ∈ range N, b n := by
  by_contra! hcon
  set B : ℕ → ℝ := fun N => ∑ n ∈ range N, b n with hB
  have hmono : Monotone B := fun m n h =>
    sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => (hb i).le
  obtain ⟨N₀, hN₀⟩ := h1 (ε⁻¹)
  have hinv : 0 < ε⁻¹ := inv_pos.2 hε
  have hstep : ∀ N ≥ N₀, ε * B N < b N := fun N hN => by
    have h3 : ε⁻¹ < B N := hN₀.trans_le (hmono hN)
    have h4 := hcon N (hinv.trans h3)
    have h5 : 1 < ε * B N := by
      have := mul_lt_mul_of_pos_left h3 hε
      rwa [mul_inv_cancel₀ hε.ne'] at this
    change 2 * ε * B N < _ at h4
    linarith
  have hgrow : ∀ k, (1 + ε) ^ k * B N₀ ≤ B (N₀ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h3 := hstep (N₀ + k) (by omega)
      have h4 : B (N₀ + (k + 1)) = B (N₀ + k) + b (N₀ + k) := by
        rw [hB]; exact sum_range_succ _ _
      rw [h4, pow_succ]
      nlinarith
  obtain ⟨C, hC⟩ := h2
  have hB0 : 0 < B N₀ := hinv.trans hN₀
  have hq : 0 < 1 + ε := by linarith
  set c : ℝ := ((1 + ε)⁻¹) ^ N₀ * (ε * B N₀) with hc
  have hc0 : 0 < c := by positivity
  have hterm : ∀ k, c ≤ ((1 + ε)⁻¹) ^ (N₀ + k) * b (N₀ + k) := fun k => by
    have h3 := (hstep (N₀ + k) (by omega)).le
    have h4 := mul_le_mul_of_nonneg_left (hgrow k) hε.le
    have h5 : (0 : ℝ) < ((1 + ε)⁻¹) ^ (N₀ + k) := by positivity
    calc c = ((1 + ε)⁻¹) ^ (N₀ + k) * (ε * ((1 + ε) ^ k * B N₀)) := by
          rw [hc, pow_add]
          have : ((1 + ε)⁻¹) ^ k * (1 + ε) ^ k = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hq.ne', one_pow]
          linear_combination (-((1 + ε)⁻¹) ^ N₀ * ε * B N₀) * this
      _ ≤ _ := mul_le_mul_of_nonneg_left (h4.trans h3) h5.le
  obtain ⟨k, hk⟩ := exists_nat_gt (C / c)
  rw [div_lt_iff₀ hc0] at hk
  have h6 : (k : ℝ) * c ≤ ∑ n ∈ range (N₀ + k), ((1 + ε)⁻¹) ^ n * b n := by
    rw [sum_range_add]
    have h7 : (k : ℝ) * c = ∑ _n ∈ range k, c := by simp
    have h8 : 0 ≤ ∑ n ∈ range N₀, ((1 + ε)⁻¹) ^ n * b n :=
      sum_nonneg fun i _ => mul_nonneg (by positivity) (hb i).le
    rw [h7]
    linarith [sum_le_sum (s := range k) fun j _ => hterm j]
  linarith [hC (N₀ + k)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous linear map that sends a nonempty compact convex set `K ⊆ {ℓ = 1}` into the open
cone over `K` has an eigenvector in `K`, with a positive eigenvalue. -/
theorem exists_eigenvector_of_isCompact_convex {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hne : K.Nonempty) (l : E →L[ℝ] ℝ) (hl : ∀ v ∈ K, l v = 1) (A : E →L[ℝ] E)
    (hpos : ∀ v ∈ K, 0 < l (A v)) (hA : ∀ v ∈ K, (l (A v))⁻¹ • A v ∈ K) :
    ∃ v ∈ K, ∃ t : ℝ, 0 < t ∧ A v = t • v := by
  obtain ⟨v₀, hv₀⟩ := hne
  -- bounds for `ℓ ∘ A` on `K`
  have hcont : ContinuousOn (fun v => l (A v)) K := (l.continuous.comp A.continuous).continuousOn
  obtain ⟨x, hx, hxm⟩ := hK.exists_isMinOn ⟨v₀, hv₀⟩ hcont
  obtain ⟨y, hy, hyM⟩ := hK.exists_isMaxOn ⟨v₀, hv₀⟩ hcont
  set m := l (A x) with hm
  set M := l (A y) with hM
  have hm0 : 0 < m := hpos x hx
  have hmv : ∀ v ∈ K, m ≤ l (A v) := fun v hv => hxm hv
  have hMv : ∀ v ∈ K, l (A v) ≤ M := fun v hv => hyM hv
  have hM0 : 0 < M := hpos y hy
  obtain ⟨D, hD⟩ := hK.isBounded.exists_norm_le
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD v₀ hv₀)
  -- the orbit
  set w : ℕ → E := fun n => A^[n] v₀ with hw
  set a : ℕ → ℝ := fun n => l (w n) with ha
  have hws : ∀ n, w (n + 1) = A (w n) := fun n => Function.iterate_succ_apply' _ _ _
  have horb : ∀ n, 0 < a n ∧ (a n)⁻¹ • w n ∈ K := by
    intro n
    induction n with
    | zero =>
      have h0 : a 0 = 1 := hl v₀ hv₀
      rw [h0]; exact ⟨one_pos, by simpa [hw] using hv₀⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 := hpos _ h2
      have h4 := hA _ h2
      have h5 : l (A ((a n)⁻¹ • w n)) = (a n)⁻¹ * a (n + 1) := by
        rw [map_smul, map_smul, ← hws, smul_eq_mul]
      rw [h5] at h3 h4
      have h6 : 0 < a (n + 1) := by
        by_contra h; exact absurd h3 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos
          (inv_nonneg.2 h1.le) (not_lt.1 h)))
      refine ⟨h6, ?_⟩
      rw [map_smul, ← hws, smul_smul] at h4
      convert h4 using 2
      field_simp
  have hastep : ∀ n, m * a n ≤ a (n + 1) ∧ a (n + 1) ≤ M * a n := by
    intro n
    obtain ⟨h1, h2⟩ := horb n
    have h5 : l (A ((a n)⁻¹ • w n)) = (a n)⁻¹ * a (n + 1) := by
      rw [map_smul, map_smul, ← hws, smul_eq_mul]
    have h3 := hmv _ h2
    have h4 := hMv _ h2
    rw [h5, inv_mul_eq_div] at h3 h4
    exact ⟨(le_div_iff₀ h1).1 h3, (div_le_iff₀ h1).1 h4⟩
  have ha0 : a 0 = 1 := hl v₀ hv₀
  have halow : ∀ n, m ^ n ≤ a n := by
    intro n
    induction n with
    | zero => simp [ha0]
    | succ n ih =>
      rw [pow_succ']; exact (mul_le_mul_of_nonneg_left ih hm0.le).trans (hastep n).1
  have hahigh : ∀ n, a n ≤ M ^ n := by
    intro n
    induction n with
    | zero => simp [ha0]
    | succ n ih =>
      rw [pow_succ']; exact (hastep n).2.trans (mul_le_mul_of_nonneg_left ih hM0.le)
  -- the set of divergent parameters
  set S : Set ℝ := {t | m ≤ t ∧ ∀ C, ∃ N, C < ∑ n ∈ range N, (t⁻¹) ^ n * a n} with hS
  have hmS : m ∈ S := by
    refine ⟨le_rfl, fun C => ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt C
    refine ⟨N, hN.trans_le ?_⟩
    have : (N : ℝ) = ∑ _n ∈ range N, (1 : ℝ) := by simp
    rw [this]
    refine sum_le_sum fun n _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (halow n) (show (0 : ℝ) ≤ (m⁻¹) ^ n by positivity)
    rwa [← mul_pow, inv_mul_cancel₀ hm0.ne', one_pow] at h1
  have hSM : ∀ t ∈ S, t ≤ 2 * M := by
    intro t ht
    by_contra! hcon
    obtain ⟨N, hN⟩ := ht.2 2
    have ht0 : 0 < t := by linarith
    have h1 : ∑ n ∈ range N, (t⁻¹) ^ n * a n ≤ ∑ n ∈ range N, (1 / 2 : ℝ) ^ n := by
      refine sum_le_sum fun n _ => ?_
      refine (mul_le_mul_of_nonneg_left (hahigh n) (by positivity)).trans ?_
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ n
      rw [inv_mul_eq_div, div_le_div_iff₀ ht0 two_pos]; linarith
    linarith [sum_geometric_two_le N]
  have hbdd : BddAbove S := ⟨2 * M, hSM⟩
  -- approximate eigenvectors
  have key : ∀ ε : ℝ, 0 < ε → ∃ v ∈ K, ∃ t ∈ Set.Icc m (2 * M),
      ‖A v - t • v‖ ≤ 2 * M * D * (2 * ε) := by
    intro ε hε
    have hr0 : 0 < sSup S := hm0.trans_le (le_csSup hbdd hmS)
    obtain ⟨t, ht, htr⟩ := exists_lt_of_lt_csSup ⟨m, hmS⟩
      (show sSup S / (1 + ε) < sSup S from div_lt_self hr0 (by linarith))
    have ht0 : 0 < t := hm0.trans_le ht.1
    have hq : 0 < 1 + ε := by linarith
    rw [div_lt_iff₀ hq] at htr
    have hnot : t * (1 + ε) ∉ S := fun h => absurd (le_csSup hbdd h) (not_le.2 htr)
    have h2 : ∃ C, ∀ N, ∑ n ∈ range N, ((1 + ε)⁻¹) ^ n * ((t⁻¹) ^ n * a n) ≤ C := by
      by_contra! hcon
      refine hnot ⟨by nlinarith [ht.1], fun C => ?_⟩
      obtain ⟨N, hN⟩ := hcon C
      refine ⟨N, hN.trans_le (le_of_eq (sum_congr rfl fun n _ => ?_))⟩
      rw [mul_inv, mul_pow]; ring
    have hbpos : ∀ n, 0 < (t⁻¹) ^ n * a n := fun n => mul_pos (by positivity) (horb n).1
    obtain ⟨N, hB, hN⟩ := exists_small_term hbpos hε ht.2 h2
    set B := ∑ n ∈ range N, (t⁻¹) ^ n * a n with hBdef
    set s : E := ∑ n ∈ range N, (t⁻¹) ^ n • w n with hsdef
    have hsK : B⁻¹ • s ∈ K := by
      have h3 := hc.sum_mem (t := range N) (w := fun n => B⁻¹ * ((t⁻¹) ^ n * a n))
        (z := fun n => (a n)⁻¹ • w n) (fun n _ => mul_nonneg (inv_nonneg.2 hB.le) (hbpos n).le)
        (by rw [← mul_sum, inv_mul_cancel₀ hB.ne']) (fun n _ => (horb n).2)
      convert h3 using 1
      rw [hsdef, smul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [smul_smul, smul_smul]
      congr 1
      have := (horb n).1.ne'
      field_simp
    refine ⟨_, hsK, t, ⟨ht.1, hSM t ht⟩, ?_⟩
    have hAs : A s = t • (s + (t⁻¹) ^ N • w N - v₀) := by
      have h3 : s + (t⁻¹) ^ N • w N = ∑ n ∈ range (N + 1), (t⁻¹) ^ n • w n :=
        (sum_range_succ _ _).symm
      rw [h3, sum_range_succ', hsdef, map_sum]
      have h4 : (t⁻¹) ^ 0 • w 0 = v₀ := by simp [hw]
      rw [h4, add_sub_cancel_right, smul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [map_smul, ← hws, smul_smul]
      congr 1
      rw [pow_succ]; field_simp
    have h5 : A (B⁻¹ • s) - t • (B⁻¹ • s) =
        (t * B⁻¹) • (((t⁻¹) ^ N * a N) • ((a N)⁻¹ • w N) - v₀) := by
      rw [map_smul, hAs, smul_smul ((t⁻¹) ^ N * a N), mul_assoc, mul_inv_cancel₀ (horb N).1.ne',
        mul_one]
      module
    rw [h5, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h6 : ‖((t⁻¹) ^ N * a N) • ((a N)⁻¹ • w N) - v₀‖ ≤ ((t⁻¹) ^ N * a N + 1) * D := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hbpos N), add_mul, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hD _ (horb N).2) (hbpos N).le) (hD _ hv₀)
    calc t * B⁻¹ * ‖((t⁻¹) ^ N * a N) • ((a N)⁻¹ • w N) - v₀‖
        ≤ t * B⁻¹ * ((2 * ε * B) * D) := mul_le_mul_of_nonneg_left
          (h6.trans (mul_le_mul_of_nonneg_right hN hD0)) (by positivity)
      _ = t * D * (2 * ε) := by field_simp
      _ ≤ 2 * M * D * (2 * ε) := by
          have := hSM t ht
          gcongr
  -- pass to the limit
  choose v hv t ht hvt using fun n : ℕ => key (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨⟨v', t'⟩, hmem, φ, hφ, hlim⟩ := (hK.prod isCompact_Icc).tendsto_subseq
    (x := fun n => (v n, t n)) (fun n => ⟨hv n, ht n⟩)
  have hl1 : Tendsto (fun n => v (φ n)) atTop (𝓝 v') := (continuous_fst.tendsto _).comp hlim
  have hl2 : Tendsto (fun n => t (φ n)) atTop (𝓝 t') := (continuous_snd.tendsto _).comp hlim
  refine ⟨v', hmem.1, t', hm0.trans_le hmem.2.1, ?_⟩
  have h1 : Tendsto (fun n => ‖A (v (φ n)) - t (φ n) • v (φ n)‖) atTop (𝓝 ‖A v' - t' • v'‖) :=
    (((A.continuous.tendsto _).comp hl1).sub (hl2.smul hl1)).norm
  have h2 : Tendsto (fun n => 2 * M * D * (2 * (1 / (((φ n : ℕ) : ℝ) + 1)))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    simpa using (this.const_mul 2).const_mul (2 * M * D)
  have h3 := le_of_tendsto_of_tendsto' h1 h2 fun n => hvt (φ n)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)

end ContinuousLinearMap
