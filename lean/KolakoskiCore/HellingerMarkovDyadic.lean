import Foundations
import KolakoskiCore.HellingerMarkov

/-!
# hellinger-markov: the deterministic parts of (6) and of §3

* The two band bounds of §2.3, for `D ≥ 0` nonincreasing and `d_r = D_r − D_{r+1}`:
  times `s ≥ J` give `Σ_{i<M} √(Σ_s d_{s+i}) ≤ M √D_m` (so `8J√D` with `M ≤ 2J` and the factor 4
  of Doob), and a band `I ≤ i < 2I` at times `n ≤ s < J` gives `√(I J D_I)` (so `4√(IJD_I)`).
* `√(I J D_I) = 2^{−l/2} A_I` with `A_I = I √D_I` and `I = 2^l J`.
* Young's inequality for the kernel `2^{−l/2}` with constant 12 (`(2 + √2)² < 12`).
* §3: the discrete Hardy inequality `Σ c_i² ≤ 4 Σ i² (c_i − c_{i+1})²` for `c_i ↓ 0`.
-/

open Finset Filter Topology

namespace Kol.HM

/-- Telescoping over an interval. -/
lemma sum_Ico_sub (D : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Ico a b, (D i - D (i + 1)) = D a - D b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [sum_Ico_succ_top hab, ih]; ring

/-- A tail of the increments `d_r = D_r − D_{r+1}` of a nonnegative nonincreasing `D` is at most
`D` at its start. -/
lemma sum_Ico_d_le (D : ℕ → ℝ) (hD : ∀ r, 0 ≤ D r) (m N : ℕ) :
    ∑ r ∈ Ico m N, (D r - D (r + 1)) ≤ D m := by
  rcases le_or_gt m N with h | h
  · rw [sum_Ico_sub D h]; linarith [hD N]
  · rw [Ico_eq_empty (by omega), sum_empty]; exact hD m

/-- **(6), times `s ≥ J`.** `Σ_{i<M} √(Σ_{m ≤ s < N} d_{s+i}) ≤ M √D_m`. With `M ≤ 2J` and the
factor 4 from Doob this is the note's `8J√D_{max(J,n)}`. -/
theorem band_late (D : ℕ → ℝ) (hD : ∀ r, 0 ≤ D r) (hmono : Antitone D) (M m N : ℕ) :
    ∑ i ∈ range M, √(∑ s ∈ Ico m N, (D (s + i) - D (s + i + 1))) ≤ M * √(D m) := by
  have : ∀ i ∈ range M, √(∑ s ∈ Ico m N, (D (s + i) - D (s + i + 1))) ≤ √(D m) := by
    intro i _
    refine Real.sqrt_le_sqrt ?_
    have e : ∑ s ∈ Ico m N, (D (s + i) - D (s + i + 1)) =
        ∑ r ∈ Ico (m + i) (N + i), (D r - D (r + 1)) := by
      rw [← sum_Ico_add' (fun r => D r - D (r + 1)) m N i]
    rw [e]
    exact (sum_Ico_d_le D hD _ _).trans (hmono (Nat.le_add_right m i))
  calc _ ≤ ∑ _i ∈ range M, √(D m) := sum_le_sum this
    _ = M * √(D m) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **(6), a band at times `s < J`.** For a band `I ≤ i < 2I`:
`Σ_{I ≤ i < 2I} √(Σ_{n ≤ s < J} d_{s+i}) ≤ √(I J D_I)`. With the factor 4 from Doob this is the
note's `4√(IJD_I)`. -/
theorem band_early (D : ℕ → ℝ) (hD : ∀ r, 0 ≤ D r) (hmono : Antitone D) (I n J : ℕ) :
    ∑ i ∈ Ico I (2 * I), √(∑ s ∈ Ico n J, (D (s + i) - D (s + i + 1))) ≤
      √((I : ℝ) * J * D I) := by
  have hx : ∀ i, 0 ≤ ∑ s ∈ Ico n J, (D (s + i) - D (s + i + 1)) := fun i =>
    sum_nonneg fun s _ => sub_nonneg.2 (hmono (Nat.le_succ _))
  have hcs := sq_sum_le_card_mul_sum_sq (s := Ico I (2 * I))
    (f := fun i => √(∑ s ∈ Ico n J, (D (s + i) - D (s + i + 1))))
  simp only [Real.sq_sqrt (hx _), Nat.card_Ico, show 2 * I - I = I by omega] at hcs
  have hswap : ∑ i ∈ Ico I (2 * I), ∑ s ∈ Ico n J, (D (s + i) - D (s + i + 1)) ≤ J * D I := by
    rw [sum_comm]
    calc ∑ s ∈ Ico n J, ∑ i ∈ Ico I (2 * I), (D (s + i) - D (s + i + 1))
        ≤ ∑ _s ∈ Ico n J, D I := by
          refine sum_le_sum fun s _ => ?_
          have e : ∑ i ∈ Ico I (2 * I), (D (s + i) - D (s + i + 1)) =
              ∑ r ∈ Ico (I + s) (2 * I + s), (D r - D (r + 1)) := by
            rw [← sum_Ico_add' (fun r => D r - D (r + 1)) I (2 * I) s]
            exact sum_congr rfl fun i _ => by rw [Nat.add_comm s i]
          rw [e]
          exact (sum_Ico_d_le D hD _ _).trans (hmono (Nat.le_add_right I s))
      _ = #(Ico n J) * D I := by rw [sum_const, nsmul_eq_mul]
      _ ≤ J * D I := by
          gcongr
          · exact hD I
          · rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le J n
  have hsq : (∑ i ∈ Ico I (2 * I), √(∑ s ∈ Ico n J, (D (s + i) - D (s + i + 1)))) ^ 2 ≤
      (I : ℝ) * J * D I := by
    refine hcs.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hswap (Nat.cast_nonneg I)
  exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)

/-- **The change of variables in (6).** With `A_I = I √D_I` and `I = 2^l J`:
`√(I J D_I) = (1/√2)^l A_I`. -/
theorem sqrt_band_eq (D : ℕ → ℝ) (J l : ℕ) :
    √(((2 ^ l * J : ℕ) : ℝ) * J * D (2 ^ l * J)) =
      (1 / √2) ^ l * (((2 ^ l * J : ℕ) : ℝ) * √(D (2 ^ l * J))) := by
  push_cast
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hpow : √((2 : ℝ) ^ l) = √2 ^ l := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt two_pos.le]
  rw [show (2 : ℝ) ^ l * J * J * D (2 ^ l * J) = 2 ^ l * (J ^ 2 * D (2 ^ l * J)) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    hpow, div_pow, one_pow]
  have hl : √2 ^ l * √2 ^ l = (2 : ℝ) ^ l := by
    rw [← mul_pow, Real.mul_self_sqrt two_pos.le]
  field_simp
  rw [← hl]; ring

/-- `(1 − 1/√2)^{−2} < 12`. -/
lemma young_const : ((1 - 1 / √2)⁻¹) ^ 2 < 12 := by
  have h2 : (1.41 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr : 1 / √2 < 0.71 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hr0 : 0 < 1 - 1 / √2 := by linarith
  have : (1 - 1 / √2)⁻¹ < 1 / 0.29 := by
    rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  nlinarith [inv_pos.2 hr0]

/-- **Young's inequality for the kernel `2^{−l/2}`.** For any `A`,
`Σ_{k<K} (Σ_{l<L} 2^{−l/2} A_{k+l})² ≤ 12 Σ_{m<K+L} A_m²`. Indexed by dyadic exponents
(`A_k` standing for `A_{2^k}`) this is the step "the sum of the squares over dyadic `J` is at most
`C Σ_I A_I²`" of (6). -/
theorem young_dyadic (A : ℕ → ℝ) (K L : ℕ) :
    ∑ k ∈ range K, (∑ l ∈ range L, (1 / √2) ^ l * A (k + l)) ^ 2 ≤
      12 * ∑ m ∈ range (K + L), A m ^ 2 := by
  have hr0 : (0 : ℝ) ≤ 1 / √2 := by positivity
  have hr1 : 1 / √2 < (1 : ℝ) := by
    rw [div_lt_one (Real.sqrt_pos.2 two_pos)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  refine (DiscreteYoung.sum_sq_conv_geom_le hr0 hr1 A K L).trans ?_
  exact mul_le_mul_of_nonneg_right young_const.le (sum_nonneg fun m _ => sq_nonneg _)

/-- **§3, the discrete Hardy inequality.** For `c` nonincreasing with `c_i → 0`:
`Σ_{i≥1} c_i² ≤ 4 Σ_{i≥1} i² (c_i − c_{i+1})²` (both sides summable when the right side is). -/
theorem hardy (c : ℕ → ℝ) (hc : ∀ i, c (i + 1) ≤ c i) (h0 : Tendsto c atTop (𝓝 0))
    (hs : Summable fun i : ℕ => ((i : ℝ) + 1) ^ 2 * (c (i + 1) - c (i + 2)) ^ 2) :
    Summable (fun i => c (i + 1) ^ 2) ∧
      ∑' i, c (i + 1) ^ 2 ≤ 4 * ∑' i : ℕ, ((i : ℝ) + 1) ^ 2 * (c (i + 1) - c (i + 2)) ^ 2 :=
  DiscreteHardy.summable_sq_and_tsum_le c hc h0 hs

end Kol.HM
