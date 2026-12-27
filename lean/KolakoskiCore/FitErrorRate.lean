/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.NoAffineTrend
import KolakoskiCore.EntropyBound

/-!
# Fit error rate: the finite and arithmetic parts

Published note `results/discrepancy/fit-error-rate/NOTE.md`.

* §3 exponent check (`exponent_check`): `0.58488 · (log 3 / log 1.5 + 0.00023 − 1) < 1`.
* §3 (6) (`complement_sums`, `conflict_bound`): complementary expansions have letter sums adding
  to `3m`, and then `R_N(f) ≥ t · dist(λ, I)`.
* §2 counting (`birth_count`): `(H − 2) k ≤ 2 |E_{H−1}|` from `k` births in each `E_j \ E_{j−2}`.
* §2 distinctness (`cube_of_period`): a `d`-periodic word of length `≥ 3d` begins with a cube.
* §3 sizes (`epoch_size`): `U_H ≤ 8n·2^H`.
* §4.4 (`band_CH`): the Cassaigne–Henry band `[1.49992, 1.50008]` lies inside `[1.499, 1.501]`,
  so `Kol.NAT.no_pisot_family_in_band` applies.
* §5 (`large_dist`, `refit_bound`, `thm2_const`).
* Remark in §3 (`three_halves_not_integral`): `3/2` is not a root of a monic integer polynomial.
-/

open Kol Real

namespace Kol.FER

/-! ### §3: the exponent -/

lemma log_ratio_lt : log 3 / log (3 / 2) < 1054 / 389 := by
  have hL : ((1054 : ℕ) : ℝ) / (665 : ℕ) < (1 : ℕ) * logb 2 (((3 : ℕ) : ℝ) / (1 : ℕ)) :=
    Kol.EB.lt_mul_logb_nat (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  simp only [Nat.cast_one, Nat.cast_ofNat, div_one, one_mul] at hL
  rw [logb, lt_div_iff₀ (log_pos (by norm_num))] at hL
  have h32 : 0 < log ((3 : ℝ) / 2) := log_pos (by norm_num)
  rw [div_lt_div_iff₀ h32 (by norm_num), log_div (by norm_num) (by norm_num)]
  linarith

/-- **§3, exponent check.** With `a = log 3 / log 1.5 + 0.00023`, `0.58488 (a − 1) < 1`. -/
theorem exponent_check : 0.58488 * (log 3 / log (3 / 2) + 0.00023 - 1) < 1 := by
  have := log_ratio_lt
  nlinarith

/-! ### §3: complementary expansions and (6) -/

/-- Complementary words have letter sums adding to `3m` (the content of (6)). -/
theorem complement_sums (w : List Bool) : valsum (comp w) + valsum w = 3 * w.length :=
  valsum_comp w

/-- **§3, from (6) to (2).** Write `e = P − f`. If `P(x+t) − P(x) + P(y+t) − P(y) = 3t`, all four
values of `e` lie in an interval of length `R`, and the two secant slopes of `f` lie in `I` (so
their mean `s̄` does too), then `t · |λ − s̄| ≤ R`; hence `R ≥ t · dist(λ, I)`. -/
theorem conflict_bound {t R : ℝ} (P f : ℝ → ℝ) (x y : ℝ) (ht : 0 < t)
    (h6 : P (x + t) - P x + (P (y + t) - P y) = 3 * t)
    (hR : ∀ u ∈ ({x, x + t, y, y + t} : Set ℝ), ∀ v ∈ ({x, x + t, y, y + t} : Set ℝ),
      (P u - f u) - (P v - f v) ≤ R) :
    t * |3 / 2 - ((f (x + t) - f x) / t + (f (y + t) - f y) / t) / 2| ≤ R := by
  have e1 := hR (x + t) (by simp) x (by simp)
  have e2 := hR x (by simp) (x + t) (by simp)
  have e3 := hR (y + t) (by simp) y (by simp)
  have e4 := hR y (by simp) (y + t) (by simp)
  have key : t * (3 / 2 - ((f (x + t) - f x) / t + (f (y + t) - f y) / t) / 2) =
      ((P (x + t) - f (x + t)) - (P x - f x) + ((P (y + t) - f (y + t)) - (P y - f y))) / 2 := by
    field_simp; linarith
  rw [show t * |3 / 2 - ((f (x + t) - f x) / t + (f (y + t) - f y) / t) / 2| =
      |t * (3 / 2 - ((f (x + t) - f x) / t + (f (y + t) - f y) / t) / 2)| by
    rw [abs_mul, abs_of_pos ht], key, abs_le]
  constructor <;> linarith

/-- `t · dist(λ, I) ≤ t · |λ − s̄|` for `s̄ ∈ I`: the bound above gives (2). -/
theorem dist_le {I : Set ℝ} {s : ℝ} (hs : s ∈ I) : Metric.infDist (3 / 2) I ≤ |3 / 2 - s| := by
  rw [← Real.dist_eq]; exact Metric.infDist_le_dist_of_mem hs

/-! ### §2: the birth count and distinctness -/

/-- **§2, counting.** If `E` is increasing, and for each `2 ≤ j < H` the set `E_j \ E_{j−2}` holds at
least `k` elements, then `(H − 2) k ≤ 2 |E_{H−1}|`: the differences over even `j` are pairwise
disjoint, as are those over odd `j`. -/
theorem birth_count {α : Type*} [DecidableEq α] (E : ℕ → Finset α) (hmono : Monotone E)
    (k H : ℕ) (hb : ∀ j, 2 ≤ j → j < H → k ≤ (E j \ E (j - 2)).card) :
    (H - 2) * k ≤ 2 * (E (H - 1)).card := by
  -- telescoping along each parity class: `|E_{j}| ≥ |E_{j-2}| + k`
  have step : ∀ j, 2 ≤ j → j < H → (E (j - 2)).card + k ≤ (E j).card := by
    intro j h2 hj
    have hsub : E (j - 2) ⊆ E j := hmono (by omega)
    have := Finset.card_sdiff_add_card_eq_card hsub
    linarith [hb j h2 hj]
  have chain : ∀ i, 2 * i + 1 < H + 1 → ∀ r, r < 2 → 2 * i + r < H →
      i * k ≤ (E (2 * i + r)).card := by
    intro i
    induction i with
    | zero => intros; simp
    | succ i ih =>
      intro _ r hr hlt
      have := step (2 * (i + 1) + r) (by omega) hlt
      have h' := ih (by omega) r hr (by omega)
      rw [show 2 * (i + 1) + r - 2 = 2 * i + r by omega] at this
      nlinarith
  rcases Nat.lt_or_ge H 3 with hH | hH
  · interval_cases H <;> simp
  · -- use the two parity classes ending at `H − 1` and `H − 2`
    have hA := chain ((H - 1) / 2) (by omega) ((H - 1) % 2) (Nat.mod_lt _ (by norm_num))
      (by omega)
    have hB := chain ((H - 2) / 2) (by omega) ((H - 2) % 2) (Nat.mod_lt _ (by norm_num))
      (by omega)
    rw [Nat.div_add_mod] at hA hB
    have hm : (E (H - 2)).card ≤ (E (H - 1)).card := Finset.card_le_card (hmono (by omega))
    have : H - 2 ≤ (H - 1) / 2 + (H - 2) / 2 := by omega
    calc (H - 2) * k ≤ ((H - 1) / 2 + (H - 2) / 2) * k := Nat.mul_le_mul_right _ this
      _ = (H - 1) / 2 * k + (H - 2) / 2 * k := by ring
      _ ≤ (E (H - 1)).card + (E (H - 2)).card := Nat.add_le_add hA hB
      _ ≤ 2 * (E (H - 1)).card := by omega

/-- **§2, distinctness.** A word of length `≥ 3d` (`d ≥ 1`) with period `d` begins with a cube
`u u u`, `|u| = d`; Carpi's theorem (cube-freeness of `K`) then excludes it. -/
theorem cube_of_period {α : Type*} (l : List α) {d : ℕ} (hL : 3 * d ≤ l.length)
    (hp : ∀ i (h : i + d < l.length), l[i] = l[i + d]) :
    l.take (3 * d) = l.take d ++ l.take d ++ l.take d := by
  have hper : ∀ q i (h : i + q * d < l.length), l[i + q * d] = l[i]'(by omega) := by
    intro q
    induction q with
    | zero => intros; simp
    | succ q ih =>
      intro i h
      rw [← ih i (by nlinarith)]
      have := hp (i + q * d) (by nlinarith)
      rw [this]; congr 1; ring
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_take] at h1
    rw [List.getElem_take]
    rcases Nat.lt_or_ge i d with hi | hi
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_take]
    · rcases Nat.lt_or_ge i (2 * d) with hi2 | hi2
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
          List.getElem_take]
        have := hper 1 (i - d) (by omega)
        have hd : min d l.length = d := by omega
        simp only [List.length_take, one_mul, hd] at this ⊢
        rw [← this]; congr 1; omega
      · rw [List.getElem_append_right (by simp; omega), List.getElem_take]
        have := hper 2 (i - 2 * d) (by omega)
        have hd : min d l.length = d := by omega
        simp only [List.length_append, List.length_take, hd] at this ⊢
        simp only [show i - (d + d) = i - 2 * d by omega]
        rw [← this]; congr 1; omega

/-- **§2, room for the suffix.** For `n ≥ 16` and `s ≤ ⌊n/8⌋`, the suffix length
`l = n + 1 − s` expands to at least `l + ⌊l/3⌋ ≥ n + 2` symbols. -/
theorem suffix_room {n s : ℕ} (hn : 16 ≤ n) (hs : s ≤ n / 8) :
    n + 2 ≤ (n + 1 - s) + (n + 1 - s) / 3 := by omega

/-- **§2, distinct shifts.** Shifts differing by `d ≤ n/8` give a `d`-periodic segment of length
`n + 1 + d ≥ 3d`. -/
theorem shift_period_len {n d : ℕ} (hd : d ≤ n / 8) : 3 * d ≤ n + 1 + d := by omega

/-- **§4.2, growth of the anchors.** `P(m) ≥ m + ⌊m/3⌋ ≥ 5m/4` once `m ≥ 12`. -/
theorem anchor_growth {m Pm : ℕ} (hP : m + m / 3 ≤ Pm) (hm : 12 ≤ m) : 5 * m ≤ 4 * Pm := by omega

/-! ### §3: sizes of the epochs -/

/-- `U₀ = 8n`, `U_{j+1} = P(U_j) ≤ 2 U_j` gives `U_H ≤ 8n · 2^H`. -/
theorem epoch_size (U : ℕ → ℕ) (n : ℕ) (h0 : U 0 = 8 * n) (hs : ∀ j, U (j + 1) ≤ 2 * U j) (H : ℕ) :
    U H ≤ 8 * n * 2 ^ H := by
  induction H with
  | zero => simp [h0]
  | succ H ih => rw [pow_succ]; linarith [hs H]

/-! ### §4.4 -/

/-- The Cassaigne–Henry band lies inside `[1.499, 1.501]`, so no Pisot number lies in it
(`Kol.NAT.no_pisot_family_in_band`; the band itself is excluded outright by
`Kol.HM.no_pisot_in_band`). -/
theorem band_CH {b : ℝ} (h1 : 1.49992 ≤ b) (h2 : b ≤ 1.50008) (r : ℕ) :
    Kol.NAT.g r b ≠ 1 ∧ Kol.NAT.g r b ≠ b ^ 2 - 1 ∧
      b ^ 6 - 2 * b ^ 5 + b ^ 4 - b ^ 2 + b - 1 ≠ 0 :=
  Kol.NAT.no_pisot_family_in_band (by linarith) (by linarith) r

/-! ### §5 -/

/-- **§5, large distance.** If two successive `t`-secant errors have the same sign and each is at
least `2t(d − 1/2)` in total, then `R ≥ td` when `d > 1`; precisely `2t(d − 1/2) ≥ td`. -/
theorem large_dist {t d : ℝ} (ht : 0 ≤ t) (hd : 1 ≤ d) : t * d ≤ 2 * t * (d - 1 / 2) := by
  nlinarith

/-- **§5, refitting.** `W(t)/2 ≤ R + t|b − λ|` and `t|b − λ| ≤ R` give `W(t)/4 ≤ R`. -/
theorem refit_bound {W R t b : ℝ} (h1 : W / 2 ≤ R + t * |b - 3 / 2|) (h2 : t * |b - 3 / 2| ≤ R) :
    W / 4 ≤ R := by linarith

/-- **(3) constants.** From `W(t) > log₂log₂t / 6150`: `W(t)/4 > log₂log₂t / 24600`, and the
absolute error `R/2 ≥ W(t)/8 > log₂log₂t / 49200`. -/
theorem thm2_const {W L : ℝ} (h : L / 6150 < W) : L / 24600 < W / 4 ∧ L / 49200 < W / 8 := by
  constructor <;> linarith

/-! ### §3 remark: `3/2` is not an algebraic integer -/

/-- **Remark in §3.** `3/2` is not a root of a monic integer polynomial. -/
theorem three_halves_not_integral : ¬ IsIntegral ℤ (3 / 2 : ℚ) := by
  intro h
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  have h2 : (2 * n : ℚ) = 3 := by
    rw [show (algebraMap ℤ ℚ) n = (n : ℚ) from rfl] at hn
    linarith [hn]
  have : (2 * n : ℤ) = 3 := by exact_mod_cast h2
  omega

end Kol.FER
