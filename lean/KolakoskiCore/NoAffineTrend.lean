/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.Records
import KolakoskiCore.Parity
import KolakoskiCore.InformationGap

/-!
# No affine trend: the finite and arithmetic parts of Part I

Published note `results/discrepancy/no-affine-trend/NOTE.md`, Theorem 1.

* Step 1 (`slope_band`): Chvátal's upper densities put the slope in `(1.49916, 1.50084)`.
* Step 3 (`expansion_sums`, `phase_forced`): the two expansions of a word are complementary, of
  common length `ℓ = Σ w`, with letter sums `s` and `3ℓ − s`; if both are within `2C` of `βℓ` then
  `ℓ |β − 3/2| ≤ 2C`.
* Step 5 (`valsum_growth`): `P(m) ≥ m + ⌊m/3⌋` for words with no run of three.
* Step 6 (`sign_choice`, `tendsto_zero_of_choices`): if every choice of prefixes has its
  `F`-value in `[−2C, 2C]`, then `Σ |F(τ^{hj+s} U)| ≤ 4C`, so `d_{n+1} − β d_n → 0`.
* Step 7, the integrality part (`isIntegral_of_eigen`): an eigenvalue of an integer matrix is an
  algebraic integer.
* Step 8 (`no_pisot_family_in_band`): no root of `x^r(1+x−x²) = 1`, of `x^r(1+x−x²) = x²−1`
  (`r ≥ 1`) or of the sextic in `[1.499, 1.501]`, with the published margins, and the next Pisot
  number `1.501595…` lies in `(1.5015, 1.5016)`.
-/

open Kol Finset Filter Topology

namespace Kol.NAT

/-! ### Step 1 -/

/-- **Step 1.** Upper densities of 2s (`β − 1`) and of 1s (`2 − β`) below `0.50084`. -/
theorem slope_band {β : ℝ} (h2 : β - 1 < 0.50084) (h1 : 2 - β < 0.50084) :
    1.49916 < β ∧ β < 1.50084 ∧ 1.499 ≤ β ∧ β ≤ 1.501 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Step 3 -/

/-- The two expansions of `w` (starting letters `b` and `!b`) are complementary, have common
length `ℓ = Σ w`, and letter sums adding to `3ℓ`. -/
theorem expansion_sums (b : Bool) (w : List Bool) :
    E (!b) w = comp (E b w) ∧ (E b w).length = valsum w ∧ (E (!b) w).length = valsum w ∧
      valsum (E (!b) w) + valsum (E b w) = 3 * valsum w := by
  refine ⟨E_not b w, length_E b w, length_E (!b) w, ?_⟩
  rw [E_not, valsum_comp, length_E]

/-- **Step 3.** If both expansions' letter sums `s` and `3ℓ − s` were within `2C` of `βℓ`, then
`ℓ |β − 3/2| ≤ 2C`. Contrapositive: with `ℓ ≥ L` and `L |β − 3/2| > 2C`, at most one expansion
occurs, so every length-`L` word fixes the parity of its position. -/
theorem phase_forced {β C ℓ s s' : ℝ} (hs : s + s' = 3 * ℓ) (h1 : |s - β * ℓ| ≤ 2 * C)
    (h2 : |s' - β * ℓ| ≤ 2 * C) (hℓ : 0 ≤ ℓ) : ℓ * |β - 3 / 2| ≤ 2 * C := by
  rw [abs_le] at h1 h2
  rw [← abs_of_nonneg hℓ, ← abs_mul, abs_le]
  constructor <;> nlinarith

/-- **Step 3, in words.** For a word `w` and slope `β` with `valsum w · |β − 3/2| > 2C`, the two
expansions of `w` cannot both have letter sums within `2C` of `β·valsum w`. -/
theorem one_phase (b : Bool) (w : List Bool) {β C : ℝ}
    (hL : 2 * C < (valsum w : ℝ) * |β - 3 / 2|) :
    ¬ (|(valsum (E b w) : ℝ) - β * valsum w| ≤ 2 * C ∧
       |(valsum (E (!b) w) : ℝ) - β * valsum w| ≤ 2 * C) := by
  rintro ⟨h1, h2⟩
  have hs : (valsum (E b w) : ℝ) + valsum (E (!b) w) = 3 * valsum w := by
    have := (expansion_sums b w).2.2.2; exact_mod_cast (by omega : _ = _)
  exact absurd (phase_forced hs h1 h2 (by positivity)) (not_le.2 hL)

/-! ### Step 5 -/

/-- **Step 5, growth.** In a word with no run of three, `P(m) ≥ m + ⌊m/3⌋`. -/
theorem valsum_growth (w : List Bool) (h : Kol.IG.NoTriple w) :
    w.length + w.length / 3 ≤ valsum w := by
  rw [valsum_eq]; have := Kol.IG.count_ge true w h; omega

/-! ### Step 6 -/

/-- **Step 6, sign choices.** If every choice `ε` of the prefixes gives a value
`base + Σ_{j ∈ ε} a j` in `[−2C, 2C]`, then `Σ |a j| ≤ 4C` (the max minus the min over choices). -/
theorem sign_choice {ι : Type*} (s : Finset ι) (a : ι → ℝ) (base C : ℝ)
    (h : ∀ t ⊆ s, |base + ∑ j ∈ t, a j| ≤ 2 * C) : ∑ j ∈ s, |a j| ≤ 4 * C := by
  classical
  have hp := abs_le.1 (h (s.filter fun j => 0 ≤ a j) (filter_subset _ _))
  have hn := abs_le.1 (h (s.filter fun j => ¬ 0 ≤ a j) (filter_subset _ _))
  have e : ∑ j ∈ s, |a j| =
      ∑ j ∈ s.filter (fun j => 0 ≤ a j), a j - ∑ j ∈ s.filter (fun j => ¬ 0 ≤ a j), a j := by
    rw [← sum_filter_add_sum_filter_not s (fun j => 0 ≤ a j) (fun j => |a j|)]
    rw [sum_congr rfl (fun j hj => abs_of_nonneg (mem_filter.1 hj).2),
      sum_congr rfl (fun j hj => abs_of_neg (not_le.1 (mem_filter.1 hj).2)), sum_neg_distrib]
    ring
  linarith [hp.1, hp.2, hn.1, hn.2]

/-- **Step 6, conclusion.** If for each residue `s < h` and each `k` the sums
`Σ_{j<k} |e (h j + s)|` are at most `4C`, then `e n → 0` (here `e n = d_{n+1} − β d_n`). -/
theorem tendsto_zero_of_choices (e : ℕ → ℝ) {h : ℕ} (hh : 0 < h) (C : ℝ)
    (hb : ∀ s < h, ∀ k, ∑ j ∈ range k, |e (h * j + s)| ≤ 4 * C) : Tendsto e atTop (𝓝 0) := by
  have hsum : ∀ N, ∑ n ∈ range N, |e n| ≤ h * (4 * C) := by
    intro N
    have hmap : ∀ n ∈ range N, (n % h, n / h) ∈ (range h) ×ˢ (range N) := fun n hn => by
      simp only [mem_product, mem_range] at hn ⊢
      exact ⟨Nat.mod_lt _ hh, lt_of_le_of_lt (Nat.div_le_self _ _) hn⟩
    calc ∑ n ∈ range N, |e n|
        = ∑ p ∈ (range N).image (fun n => (n % h, n / h)), |e (h * p.2 + p.1)| := by
          rw [sum_image (fun x _ y _ hxy => by
              simp only [Prod.mk.injEq] at hxy
              rw [← Nat.mod_add_div x h, ← Nat.mod_add_div y h, hxy.1, hxy.2])]
          exact sum_congr rfl fun n _ => by rw [add_comm, Nat.mod_add_div]
      _ ≤ ∑ p ∈ (range h) ×ˢ (range N), |e (h * p.2 + p.1)| :=
          sum_le_sum_of_subset_of_nonneg (fun p hp => by
              obtain ⟨n, hn, rfl⟩ := mem_image.1 hp; exact hmap n hn)
            (fun _ _ _ => abs_nonneg _)
      _ = ∑ s ∈ range h, ∑ j ∈ range N, |e (h * j + s)| := sum_product _ _ _
      _ ≤ ∑ _s ∈ range h, 4 * C := sum_le_sum fun s hs => hb s (mem_range.1 hs) N
      _ = h * (4 * C) := by rw [sum_const, card_range, nsmul_eq_mul]
  have hs : Summable fun n => |e n| :=
    summable_of_sum_range_le (fun n => abs_nonneg _) hsum
  exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa using hs.tendsto_atTop_zero)

/-! ### Step 7 (integrality) -/

/-- **Step 7, first half.** An eigenvalue of an integer matrix is an algebraic integer. -/
theorem isIntegral_of_eigen {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) {β : ℂ}
    {v : n → ℂ} (hv : v ≠ 0) (h : (M.map (Int.castRingHom ℂ)).mulVec v = β • v) :
    IsIntegral ℤ β := by
  refine ⟨M.charpoly, M.charpoly_monic, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map]
  set A := M.map (Int.castRingHom ℂ)
  have h0 : (Matrix.scalar n β - A).mulVec v = 0 := by
    rw [Matrix.sub_mulVec, h, Matrix.scalar_apply]
    ext i; simp [smul_eq_mul]
  have hdet : (Matrix.scalar n β - A).det = 0 := by
    by_contra hd
    exact hv (by simpa using (Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (IsUnit.mk0 _ hd))) (a₁ := v) (a₂ := 0) (by simpa using h0))
  rw [← Matrix.eval_charpoly] at hdet
  exact hdet

/-! ### Step 8 -/

/-- The family polynomial `g_r(x) = x^r (1 + x − x²)`. -/
noncomputable def g (r : ℕ) (x : ℝ) : ℝ := x ^ r * (1 + x - x ^ 2)

lemma g_pos {r : ℕ} {x : ℝ} (ha : 1.499 ≤ x) (hb : x ≤ 1.501) : 0 < g r x := by
  unfold g; apply mul_pos (by positivity); nlinarith

/-- `g_r` increases in `r` on the band. -/
lemma g_mono {r s : ℕ} (hrs : r ≤ s) {x : ℝ} (ha : 1.499 ≤ x) (hb : x ≤ 1.501) : g r x ≤ g s x := by
  unfold g
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hrs) (by nlinarith)

/-- `r ≤ 3`: `g_r(x) ≤ g₃(x) ≤ b³(1 + a − a²) < 1` (margin `0.1478`). -/
lemma g3_lt {x : ℝ} (ha : 1.499 ≤ x) (hb : x ≤ 1.501) : g 3 x < 1 - 0.1478 := by
  unfold g
  have h1 : x ^ 3 ≤ 1.501 ^ 3 := pow_le_pow_left₀ (by linarith) hb 3
  have h2 : 1 + x - x ^ 2 ≤ 1 + 1.499 - 1.499 ^ 2 := by nlinarith
  have h3 : 0 ≤ 1 + x - x ^ 2 := by nlinarith
  calc x ^ 3 * (1 + x - x ^ 2) ≤ 1.501 ^ 3 * (1 + 1.499 - 1.499 ^ 2) :=
        mul_le_mul h1 h2 h3 (by norm_num)
    _ < 1 - 0.1478 := by norm_num

/-- `g₄(x) − (x² − 1)` is positive on the band (margin at `b`: `0.00584`). -/
lemma g4_gt {x : ℝ} (ha : 1.499 ≤ x) (hb : x ≤ 1.501) : x ^ 2 - 1 < g 4 x := by
  unfold g
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb), sq_nonneg (x - 1.5),
    mul_nonneg (mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)) (sub_nonneg.2 ha),
    mul_nonneg (mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)) (sub_nonneg.2 hb)]

/-- The published margins at the endpoints. -/
theorem margins :
    1 - (1.501 : ℝ) ^ 3 * (1 + 1.499 - 1.499 ^ 2) > 0.1478 ∧
    (1.501 : ℝ) ^ 4 * (1 + 1.501 - 1.501 ^ 2) - (1.501 ^ 2 - 1) > 0.0058 ∧
    (1.501 : ℝ) ^ 6 - 2 * 1.499 ^ 5 + 1.501 ^ 4 - 1.499 ^ 2 + 1.501 - 1 < -0.37 := by
  norm_num

/-- The sextic `x⁶ − 2x⁵ + x⁴ − x² + x − 1` is negative on the band (termwise bound `< −0.37`). -/
lemma sextic_neg {x : ℝ} (ha : 1.499 ≤ x) (hb : x ≤ 1.501) :
    x ^ 6 - 2 * x ^ 5 + x ^ 4 - x ^ 2 + x - 1 < 0 := by
  have h0 : (0 : ℝ) ≤ x := by linarith
  have e6 := pow_le_pow_left₀ h0 hb 6
  have e5 := pow_le_pow_left₀ (by norm_num) ha 5
  have e4 := pow_le_pow_left₀ h0 hb 4
  have e2 := pow_le_pow_left₀ (by norm_num) ha 2
  linarith [margins.2.2]

/-- **Step 8.** No root of any of the three families lies in `[1.499, 1.501]`. -/
theorem no_pisot_family_in_band {x : ℝ} (ha : 1.499 ≤ x) (hb : x ≤ 1.501) (r : ℕ) :
    g r x ≠ 1 ∧ g r x ≠ x ^ 2 - 1 ∧ x ^ 6 - 2 * x ^ 5 + x ^ 4 - x ^ 2 + x - 1 ≠ 0 := by
  have hx2 : 1.247 < x ^ 2 - 1 := by nlinarith
  refine ⟨?_, ?_, (sextic_neg ha hb).ne⟩
  · rcases le_or_gt r 3 with h | h
    · exact (lt_of_le_of_lt (g_mono h ha hb) (by linarith [g3_lt ha hb])).ne
    · exact (lt_of_lt_of_le (by linarith [g4_gt ha hb]) (g_mono h ha hb)).ne'
  · rcases le_or_gt r 3 with h | h
    · exact (lt_of_le_of_lt (g_mono h ha hb) (by linarith [g3_lt ha hb])).ne
    · exact (lt_of_lt_of_le (g4_gt ha hb) (g_mono h ha hb)).ne'

/-- The nearest Pisot number above the band, `1.501595…`, the root of `x⁴(1+x−x²) = x²−1`, lies in
`(1.5015, 1.5016)`: the difference changes sign there. -/
theorem next_pisot_bracket :
    0 < g 4 1.5015 - (1.5015 ^ 2 - 1) ∧ g 4 1.5016 - (1.5016 ^ 2 - 1) < 0 := by
  unfold g; norm_num

/-- `β` in the band is not an integer. -/
theorem band_not_int {β : ℝ} (ha : 1.499 ≤ β) (hb : β ≤ 1.501) (n : ℤ) : β ≠ n := by
  rintro rfl
  have h1 : (1 : ℝ) < n := by linarith
  have h2 : (n : ℝ) < 2 := by linarith
  norm_cast at h1 h2; omega

end Kol.NAT
