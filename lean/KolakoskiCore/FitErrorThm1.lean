/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FitErrorConflict

/-!
# fit-error-rate: Theorem 1

* §3, the conflict branch (`conflict_branch`): if no length `n ≥ 16` is locked, then for large `N`
  the finite lemma (5) together with [CH] Corollary 1.38 (`CHComplexity`) forces an
  opposite-parity match of length `n = 3t` below `U_H`; the complementary expansions give (6) and
  `R_N(f) ≥ t·dist(λ, I)` for every `f`.
* §5, the locked branch (`locked_branch`): from `locked_bound` (§4) when `dist(λ, I) ≤ 1`, and by
  two successive `t`-secants when `dist(λ, I) > 1`.
* `thm1`: (2), with imports [Ca], [CH] Cor 1.38 and Prop 5.1 as hypotheses; `thm1_slope`: (1).

Here `t = ⌊(log₂N)^0.58488⌋` (`tN`), and `I` (`Isec`) is the closed interval from the smallest
to the largest secant slope `(f(x+t) − f(x))/t` over integers `x ∈ [t, N − t]`.
-/

namespace Kol.FER

open Kol Kol.NAT Finset Filter Real Topology

/-! ### Definitions and imports -/

/-- `p(n)`: the number of distinct length-`n` factors of `K`. -/
noncomputable def pK (n : ℕ) : ℕ := Set.ncard {w : List Bool | ∃ x, win n x = w}

/-- [CH] Cassaigne–Henry Corollary 1.38, for the factors of `K` (every factor of `K` is smooth):
`p_K(n) = O(n^a)`, `a = log 3 / log 1.5 + 0.00023`. -/
def CHComplexity : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, (pK n : ℝ) ≤ C * (n : ℝ) ^ (log 3 / log (3 / 2) + 0.00023)

/-- `t = ⌊(log₂N)^0.58488⌋`. -/
noncomputable def tN (N : ℕ) : ℕ := ⌊logb 2 N ^ (0.58488 : ℝ)⌋₊

/-- The secant slopes `(f(x+t) − f(x))/t`, `x ∈ [t, N − t]`. -/
def secs (N t : ℕ) (f : ℕ → ℝ) : Set ℝ :=
  {s | ∃ x : ℕ, t ≤ x ∧ x + t ≤ N ∧ s = (f (x + t) - f x) / t}

/-- `I`: from the smallest to the largest secant slope. -/
noncomputable def Isec (N t : ℕ) (f : ℕ → ℝ) : Set ℝ :=
  Set.Icc (sInf (secs N t f)) (sSup (secs N t f))

lemma secs_finite (N t : ℕ) (f : ℕ → ℝ) : (secs N t f).Finite :=
  ((Set.finite_Iic N).image fun x => (f (x + t) - f x) / t).subset
    (by rintro s ⟨x, -, hx, rfl⟩; exact ⟨x, Set.mem_Iic.2 (by omega), rfl⟩)

lemma mem_Isec {N t : ℕ} {f : ℕ → ℝ} {x : ℕ} (h1 : t ≤ x) (h2 : x + t ≤ N) :
    (f (x + t) - f x) / t ∈ Isec N t f :=
  ⟨csInf_le (secs_finite N t f).bddBelow ⟨x, h1, h2, rfl⟩,
    le_csSup (secs_finite N t f).bddAbove ⟨x, h1, h2, rfl⟩⟩

lemma Ew_card_le (n B : ℕ) : (Ew n B).card ≤ pK (n + 1) := by
  have hfin : {w : List Bool | ∃ x, win (n + 1) x = w}.Finite :=
    (List.finite_length_eq Bool (n + 1)).subset (by rintro _ ⟨x, rfl⟩; simp [win, length_seg])
  rw [pK, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun w hw => ?_) hfin
  obtain ⟨x, -, h⟩ := mem_Ew.1 (Finset.mem_coe.1 hw)
  exact ⟨x, h⟩

/-! ### Asymptotics -/

lemma ev_small {ε : ℝ} (hε : ε < 1) (K : ℝ) : ∀ᶠ L in atTop, K * L ^ ε ≤ L := by
  have h := (tendsto_rpow_neg_atTop (show 0 < 1 - ε by linarith)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (|K| + 1) by positivity))
  filter_upwards [h, eventually_gt_atTop 0] with L hL hL0
  have e : L ^ ε = L ^ (-(1 - ε)) * L := by
    rw [← Real.rpow_add_one hL0.ne']; congr 1; ring
  have h2 : 0 ≤ L ^ (-(1 - ε)) := by positivity
  have h3 := (lt_div_iff₀ (by positivity)).1 hL
  calc K * L ^ ε ≤ |K| * L ^ ε := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ = (|K| * L ^ (-(1 - ε))) * L := by rw [e]; ring
    _ ≤ 1 * L := by
        apply mul_le_mul_of_nonneg_right _ hL0.le
        nlinarith [abs_nonneg K]
    _ = L := one_mul L

lemma tendsto_logN : Tendsto (fun N : ℕ => logb 2 (N : ℝ)) atTop atTop :=
  (Real.tendsto_logb_atTop (b := 2) (by norm_num)).comp tendsto_natCast_atTop_atTop

lemma log_bounds {N : ℕ} (hN : 1 ≤ N) :
    (Nat.log 2 N : ℝ) ≤ logb 2 N ∧ logb 2 N < Nat.log 2 N + 1 := by
  have h1 := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · rw [Real.le_logb_iff_rpow_le (by norm_num) hN', Real.rpow_natCast]; exact_mod_cast h1
  · rw [Real.logb_lt_iff_lt_rpow (by norm_num) hN',
      show (Nat.log 2 N : ℝ) + 1 = ((Nat.log 2 N + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    exact_mod_cast h2

lemma logb_nonneg' {N : ℕ} (hN : 1 ≤ N) : 0 ≤ logb 2 (N : ℝ) :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast hN)

lemma tN_le_log {N : ℕ} (hN : 1 ≤ N) : tN N ≤ Nat.log 2 N := by
  obtain ⟨h1, h2⟩ := log_bounds hN
  have h0 := logb_nonneg' hN
  rcases le_or_gt 1 (logb 2 (N : ℝ)) with hL | hL
  · have : logb 2 (N : ℝ) ^ (0.58488 : ℝ) ≤ logb 2 N := by
      calc logb 2 (N : ℝ) ^ (0.58488 : ℝ) ≤ logb 2 N ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
        _ = logb 2 N := Real.rpow_one _
    have := Nat.floor_le (show 0 ≤ logb 2 (N : ℝ) ^ (0.58488 : ℝ) by positivity)
    have : (tN N : ℝ) < Nat.log 2 N + 1 := by rw [tN]; linarith
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  · have : logb 2 (N : ℝ) ^ (0.58488 : ℝ) < 1 := Real.rpow_lt_one h0 hL (by norm_num)
    rw [tN, Nat.floor_eq_zero.2 this]; omega

lemma three_le_pow : ∀ l, 4 ≤ l → 3 * l ≤ 2 ^ l := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih => rw [pow_succ]; omega

lemma pow_half : ∀ m, 11 ≤ m → 51 * (2 * m + 2) ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

lemma three_tN_le {N : ℕ} (hN : 16 ≤ N) : 3 * tN N ≤ N := by
  have h1 := tN_le_log (show 1 ≤ N by omega)
  have h2 : 4 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have := three_le_pow _ h2
  have := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  omega

/-! ### (6) and the bound from one match -/

/-- **(6).** Equal `n`-windows at cuts `u`, `v` of opposite parity have complementary
expansions; with `n = 3t`, the windows of length `t` at `P(u) + t` and `P(v) + t` are
complementary, so their letter sums add to `3t`. -/
theorem six {n u v t : ℕ} (hn : n = 3 * t) (hw : win n u = win n v) (hp : u.bodd ≠ v.bodd) :
    P (P u + t + t) - P (P u + t) + (P (P v + t + t) - P (P v + t)) = 3 * t := by
  have hA : seg (P u) (P (u + n)) = E u.bodd (win n u) := (E_seg (by omega)).symm
  have hvb : v.bodd = !u.bodd := by
    cases hu : u.bodd <;> cases hv : v.bodd <;> simp_all
  have hB : seg (P v) (P (v + n)) = comp (seg (P u) (P (u + n))) := by
    rw [← E_seg (by omega), hA, hvb, E_not]
    show comp (E u.bodd (win n v)) = _
    rw [hw]
  have gu := Kol.FC.run_grow u n
  have gv := Kol.FC.run_grow v n
  have mu := P_mono (show u ≤ u + n by omega)
  have mv := P_mono (show v ≤ v + n by omega)
  have hcomp : win t (P v + t) = comp (win t (P u + t)) := by
    rw [win_in (y := P (v + n)) (by omega), win_in (y := P (u + n)) (by omega), hB]
    simp [comp, List.map_take, List.map_drop]
  have ex : valsum (win t (P u + t)) = P (P u + t + t) - P (P u + t) := by
    have := P_sub_seg (show P u + t ≤ P u + t + t by omega)
    show valsum (seg (P u + t) (P u + t + t)) = _
    omega
  have ey : valsum (win t (P v + t)) = P (P v + t + t) - P (P v + t) := by
    have := P_sub_seg (show P v + t ≤ P v + t + t by omega)
    show valsum (seg (P v + t) (P v + t + t)) = _
    omega
  have hl : (win t (P u + t)).length = t := by simp [win, length_seg]
  have := valsum_comp (win t (P u + t))
  rw [← hcomp, ex, ey, hl] at this
  omega

/-- **(6) ⇒ (2)** on `ℕ`: from `P(x+t) − P(x) + P(y+t) − P(y) = 3t` and `x + t, y + t ≤ N`,
`t · |λ − s̄| ≤ R_N(f)` for the mean `s̄` of the two secant slopes. -/
theorem conflict_bound_nat {N x y t : ℕ} (f : ℕ → ℝ) (ht : 0 < t) (hx : x + t ≤ N)
    (hy : y + t ≤ N) (h6 : P (x + t) - P x + (P (y + t) - P y) = 3 * t) :
    (t : ℝ) * |3 / 2 - ((f (x + t) - f x) / t + (f (y + t) - f y) / t) / 2| ≤ RN N f := by
  have h6' : P (x + t) + P (y + t) = P x + P y + 3 * t := by
    have := P_mono (show x ≤ x + t by omega)
    have := P_mono (show y ≤ y + t by omega)
    omega
  have h6r : (P (x + t) : ℝ) + P (y + t) = P x + P y + 3 * t := by exact_mod_cast h6'
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have e1 := abs_le_RN f (u := x) (v := x + t) (by omega) hx
  have e2 := abs_le_RN f (u := y) (v := y + t) (by omega) hy
  have key : (t : ℝ) * (3 / 2 - ((f (x + t) - f x) / t + (f (y + t) - f y) / t) / 2) =
      (((P (x + t) : ℝ) - f (x + t)) - ((P x : ℝ) - f x) +
        (((P (y + t) : ℝ) - f (y + t)) - ((P y : ℝ) - f y))) / 2 := by
    field_simp; linarith
  rw [show (t : ℝ) * |3 / 2 - ((f (x + t) - f x) / t + (f (y + t) - f y) / t) / 2| =
      |(t : ℝ) * (3 / 2 - ((f (x + t) - f x) / t + (f (y + t) - f y) / t) / 2)| by
    rw [abs_mul, abs_of_pos htr], key, abs_le]
  rw [abs_le] at e1 e2
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

/-- One opposite-parity match of length `3t` whose expansions end by `N` gives
`R_N(f) ≥ t · dist(λ, I)` (the finite observation of §5, at length `t`). -/
theorem match_bound {N u v t : ℕ} (f : ℕ → ℝ) (ht : 0 < t) (hw : win (3 * t) u = win (3 * t) v)
    (hp : u.bodd ≠ v.bodd) (hu : P u + t + t ≤ N) (hv : P v + t + t ≤ N) :
    (t : ℝ) * Metric.infDist (3 / 2) (Isec N t f) ≤ RN N f := by
  have h6 := six rfl hw hp
  have hb := conflict_bound_nat f ht hu hv h6
  have m1 := mem_Isec (f := f) (show t ≤ P u + t by omega) hu
  have m2 := mem_Isec (f := f) (show t ≤ P v + t by omega) hv
  have hm : ((f (P u + t + t) - f (P u + t)) / t + (f (P v + t + t) - f (P v + t)) / t) / 2 ∈
      Isec N t f := ⟨by linarith [m1.1, m2.1], by linarith [m1.2, m2.2]⟩
  have hd := dist_le hm
  have htr : (0 : ℝ) ≤ t := by positivity
  calc (t : ℝ) * Metric.infDist (3 / 2) (Isec N t f) ≤ t * |3 / 2 - _| :=
        mul_le_mul_of_nonneg_left hd htr
    _ ≤ RN N f := hb

/-! ### §3: the conflict branch -/

lemma a_gt_one : 1 < log 3 / log (3 / 2) + 0.00023 := by
  have h1 : log (3 / 2) < log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : 0 < log (3 / 2) := Real.log_pos (by norm_num)
  have : 1 < log 3 / log (3 / 2) := (one_lt_div h2).2 h1
  linarith

/-- **§3.** If no length `n ≥ 16` is locked, then for all large `N` and every `f`,
`R_N(f) ≥ t · dist(λ, I)`. -/
theorem conflict_branch (hcube : CubeFree) (hCx : CHComplexity)
    (hnl : ∀ n, 16 ≤ n → ¬ OnePhase n) :
    ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℝ,
      (tN N : ℝ) * Metric.infDist (3 / 2) (Isec N (tN N) f) ≤ RN N f := by
  obtain ⟨C, n₀, hC⟩ := hCx
  set a := log 3 / log (3 / 2) + 0.00023 with ha
  have ha1 : 1 < a := a_gt_one
  set C' := max C 1 with hC'
  set K := 2 * C' * (2 : ℝ) ^ a * (3 : ℝ) ^ (a - 1) with hK
  have hKpos : 0 < K := by positivity
  have hev := ev_small exponent_check (64 * K)
  have hgrow := (tendsto_rpow_atTop (show (0 : ℝ) < 0.58488 by norm_num)).eventually_ge_atTop
    ((n₀ : ℝ) + 20)
  have hL := tendsto_logN.eventually ((hev.and hgrow).and (eventually_ge_atTop 40))
  filter_upwards [hL, eventually_ge_atTop 1] with N ⟨⟨hN1, hN2⟩, hN3⟩ hN f
  set L := logb 2 (N : ℝ) with hLdef
  set l := Nat.log 2 N with hl
  obtain ⟨hl1, hl2⟩ := log_bounds hN
  set t := tN N with htdef
  have ht1 : (t : ℝ) ≤ L ^ (0.58488 : ℝ) := Nat.floor_le (by positivity)
  have ht2 : L ^ (0.58488 : ℝ) < t + 1 := Nat.lt_floor_add_one _
  have htl : t ≤ l := tN_le_log hN
  have ht20 : (n₀ : ℝ) + 19 < t := by linarith
  have ht16 : 16 ≤ 3 * t := by
    have : (6 : ℝ) ≤ t := by linarith [show (0 : ℝ) ≤ n₀ from Nat.cast_nonneg _]
    have : 6 ≤ t := by exact_mod_cast this
    omega
  have htn₀ : n₀ ≤ 3 * t + 1 := by
    have : (n₀ : ℝ) ≤ t := by linarith
    have : n₀ ≤ t := by exact_mod_cast this
    omega
  have hl39 : 39 ≤ l := by
    have : (39 : ℝ) < l + 1 := by linarith
    have : 38 < l := by exact_mod_cast (show (38 : ℝ) < l by linarith)
    omega
  set n := 3 * t with hn
  set m := l / 2 with hm
  set H := l - m with hH
  -- an opposite-parity match below `U_H`
  have hconf : ∃ u v, u < U n H ∧ v < U n H ∧ win n u = win n v ∧ u.bodd ≠ v.bodd := by
    by_contra hno
    push Not at hno
    rcases finite_lemma hcube ht16 hno with h | ⟨h1, h2⟩
    · exact hnl n ht16 h
    · have h3 := Ew_card_le n (U n H)
      have h4 := hC (n + 1) htn₀
      -- the counting inequality in `ℝ`
      have hA : ((H - 2 : ℕ) : ℝ) ≥ (l : ℝ) / 2 - 2 := by
        have e : l ≤ 2 * (H - 2) + 4 := by omega
        have : (l : ℝ) ≤ 2 * ((H - 2 : ℕ) : ℝ) + 4 := by exact_mod_cast e
        linarith
      have hB : ((n / 8 : ℕ) : ℝ) ≥ (n : ℝ) / 16 := by
        have e : n ≤ 16 * (n / 8) := by omega
        have : (n : ℝ) ≤ 16 * ((n / 8 : ℕ) : ℝ) := by exact_mod_cast e
        linarith
      have hcount : ((H - 2 : ℕ) : ℝ) * ((n / 8 : ℕ) : ℝ) ≤ 2 * C' * ((n + 1 : ℕ) : ℝ) ^ a := by
        have e1 : ((H - 2) * (n / 8) : ℕ) ≤ 2 * pK (n + 1) := by omega
        have e2 : (((H - 2) * (n / 8) : ℕ) : ℝ) ≤ 2 * (pK (n + 1) : ℝ) := by exact_mod_cast e1
        push_cast at e2
        have e3 : C * ((n + 1 : ℕ) : ℝ) ^ a ≤ C' * ((n + 1 : ℕ) : ℝ) ^ a :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        push_cast at e3 h4 ⊢
        linarith
      have hnr : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hn3 : (n : ℝ) ≤ 3 * L ^ (0.58488 : ℝ) := by
        rw [hn]; push_cast; linarith
      have hpow1 : ((n + 1 : ℕ) : ℝ) ^ a ≤ (2 : ℝ) ^ a * (n : ℝ) ^ a := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by linarith)
      have hpow2 : (n : ℝ) ^ a = n * (n : ℝ) ^ (a - 1) := by
        rw [← Real.rpow_one_add' (by positivity) (by linarith)]; congr 1; ring
      have hpow3 : (n : ℝ) ^ (a - 1) ≤ (3 : ℝ) ^ (a - 1) * L ^ (0.58488 * (a - 1)) := by
        calc (n : ℝ) ^ (a - 1) ≤ (3 * L ^ (0.58488 : ℝ)) ^ (a - 1) :=
              Real.rpow_le_rpow (by positivity) hn3 (by linarith)
          _ = (3 : ℝ) ^ (a - 1) * L ^ (0.58488 * (a - 1)) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by linarith)]
      have hLe : 0 ≤ L ^ (0.58488 * (a - 1)) := by positivity
      have hup : 2 * C' * ((n + 1 : ℕ) : ℝ) ^ a ≤ K * n * L ^ (0.58488 * (a - 1)) := by
        have hc0 : 0 ≤ 2 * C' := by positivity
        have h2a : 0 ≤ (2 : ℝ) ^ a := by positivity
        calc 2 * C' * ((n + 1 : ℕ) : ℝ) ^ a ≤ 2 * C' * ((2 : ℝ) ^ a * (n : ℝ) ^ a) :=
              mul_le_mul_of_nonneg_left hpow1 hc0
          _ = 2 * C' * (2 : ℝ) ^ a * n * (n : ℝ) ^ (a - 1) := by rw [hpow2]; ring
          _ ≤ 2 * C' * (2 : ℝ) ^ a * n * ((3 : ℝ) ^ (a - 1) * L ^ (0.58488 * (a - 1))) :=
              mul_le_mul_of_nonneg_left hpow3 (by positivity)
          _ = K * n * L ^ (0.58488 * (a - 1)) := by rw [hK]; ring
      have hlow : ((l : ℝ) / 2 - 2) * ((n : ℝ) / 16) ≤
          ((H - 2 : ℕ) : ℝ) * ((n / 8 : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ (l : ℝ) / 2 - 2 := by
          have : (39 : ℝ) ≤ l := by exact_mod_cast hl39
          linarith
        exact mul_le_mul hA hB (by positivity) (by positivity)
      have hfin : ((l : ℝ) / 2 - 2) * ((n : ℝ) / 16) ≤ K * n * L ^ (0.58488 * (a - 1)) := by
        linarith
      have hdiv : (l : ℝ) - 4 ≤ 32 * (K * L ^ (0.58488 * (a - 1))) := by
        have : ((l : ℝ) - 4) * n ≤ (32 * (K * L ^ (0.58488 * (a - 1)))) * n := by nlinarith
        exact le_of_mul_le_mul_right this (by linarith)
      have : 64 * K * L ^ (0.58488 * (a - 1)) ≤ L := by
        convert hN1 using 3
      linarith
  obtain ⟨u, v, hu, hv, hw, hp⟩ := hconf
  -- the match ends by `N`
  have hUle : U n H ≤ 8 * n * 2 ^ H :=
    epoch_size (U n) n rfl (fun j => P_le_two (U n j)) H
  have hX : 1 ≤ 2 ^ H := Nat.one_le_two_pow
  have hY : 50 * t ≤ 2 ^ m := by
    have := pow_half m (by omega)
    omega
  have hYX : 2 ^ m * 2 ^ H ≤ N := by
    rw [← pow_add, show m + H = l by omega]
    exact Nat.pow_log_le_self 2 (by omega)
  have h1 : t ≤ t * 2 ^ H := Nat.le_mul_of_pos_right t hX
  have h2 : 50 * (t * 2 ^ H) ≤ 2 ^ m * 2 ^ H := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hY
  have hUle' : U n H ≤ 24 * (t * 2 ^ H) := by rw [hn] at hUle; linarith
  have pu := P_le_two u
  have pv := P_le_two v
  rcases Nat.eq_zero_or_pos t with h0 | htpos
  · rw [h0]; simp only [Nat.cast_zero, zero_mul]; exact RN_nonneg N f
  exact match_bound f htpos hw hp (by omega) (by omega)

/-! ### §5: the locked branch -/

lemma P_inc_le {x t : ℕ} : P (x + t) - P x ≤ 2 * t ∧ t ≤ P (x + t) - P x := by
  have e := P_sub_seg (show x ≤ x + t by omega)
  have h1 := valsum_le (seg x (x + t))
  have h2 := length_le_valsum (seg x (x + t))
  rw [length_seg] at h1 h2
  omega

/-- **§5, `d > 1`.** If `dist(λ, I) > 1` and `3t ≤ N`, the secants at `t` and `2t` lie on the same
side of `λ` at distance `≥ d`, so `R_N(f) ≥ 2t(d − 1/2) ≥ td`. -/
theorem far_bound {N t : ℕ} (f : ℕ → ℝ) (ht : 0 < t) (h3 : 3 * t ≤ N)
    (hd : 1 < Metric.infDist (3 / 2) (Isec N t f)) :
    (t : ℝ) * Metric.infDist (3 / 2) (Isec N t f) ≤ RN N f := by
  set d := Metric.infDist (3 / 2) (Isec N t f) with hdd
  have m1 := mem_Isec (f := f) (show t ≤ t by omega) (show t + t ≤ N by omega)
  have m2 := mem_Isec (f := f) (show t ≤ t + t by omega) (show t + t + t ≤ N by omega)
  set s1 := (f (t + t) - f t) / t
  set s2 := (f (t + t + t) - f (t + t)) / t
  have d1 := dist_le m1
  have d2 := dist_le m2
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have f1 : f (t + t) - f t = t * s1 := by simp only [s1]; field_simp
  have f2 : f (t + t + t) - f (t + t) = t * s2 := by simp only [s2]; field_simp
  -- same side
  have side : (3 / 2 + d ≤ s1 ∧ 3 / 2 + d ≤ s2) ∨ (s1 ≤ 3 / 2 - d ∧ s2 ≤ 3 / 2 - d) := by
    have mid : ∀ a b, a ∈ Isec N t f → b ∈ Isec N t f → a ≤ 3 / 2 → 3 / 2 ≤ b → False := by
      intro a b ha hb hab hba
      have : (3 / 2 : ℝ) ∈ Isec N t f := ⟨le_trans ha.1 hab, le_trans hba hb.2⟩
      have := Metric.infDist_zero_of_mem this
      linarith
    rcases le_total s1 (3 / 2) with c1 | c1 <;> rcases le_total s2 (3 / 2) with c2 | c2
    · right; constructor
      · rw [abs_of_nonneg (by linarith)] at d1; linarith
      · rw [abs_of_nonneg (by linarith)] at d2; linarith
    · exact (mid _ _ m1 m2 c1 c2).elim
    · exact (mid _ _ m2 m1 c2 c1).elim
    · left; constructor
      · rw [abs_of_nonpos (by linarith)] at d1; linarith
      · rw [abs_of_nonpos (by linarith)] at d2; linarith
  obtain ⟨a1, b1⟩ := P_inc_le (x := t) (t := t)
  obtain ⟨a2, b2⟩ := P_inc_le (x := t + t) (t := t)
  have q1 := P_mono (show t ≤ t + t by omega)
  have q2 := P_mono (show t + t ≤ t + t + t by omega)
  have r1 : (P (t + t) : ℝ) - P t ≤ 2 * t ∧ (t : ℝ) ≤ P (t + t) - P t := by
    constructor
    · have : P (t + t) ≤ P t + 2 * t := by omega
      have : (P (t + t) : ℝ) ≤ P t + 2 * t := by exact_mod_cast this
      linarith
    · have : P t + t ≤ P (t + t) := by omega
      have : (P t : ℝ) + t ≤ P (t + t) := by exact_mod_cast this
      linarith
  have r2 : (P (t + t + t) : ℝ) - P (t + t) ≤ 2 * t ∧ (t : ℝ) ≤ P (t + t + t) - P (t + t) := by
    constructor
    · have : P (t + t + t) ≤ P (t + t) + 2 * t := by omega
      have : (P (t + t + t) : ℝ) ≤ P (t + t) + 2 * t := by exact_mod_cast this
      linarith
    · have : P (t + t) + t ≤ P (t + t + t) := by omega
      have : (P (t + t) : ℝ) + t ≤ P (t + t + t) := by exact_mod_cast this
      linarith
  have hR := abs_le_RN f (N := N) (u := t) (v := t + t + t) (by omega) (by omega)
  rw [abs_le] at hR
  have hld := large_dist htr.le hd.le
  rcases side with ⟨c1, c2⟩ | ⟨c1, c2⟩
  · have : t * s1 + t * s2 ≥ t * (3 / 2 + d) + t * (3 / 2 + d) := by
      have := mul_le_mul_of_nonneg_left c1 htr.le
      have := mul_le_mul_of_nonneg_left c2 htr.le
      linarith
    nlinarith [hR.1, r1.1, r2.1]
  · have : t * s1 + t * s2 ≤ t * (3 / 2 - d) + t * (3 / 2 - d) := by
      have := mul_le_mul_of_nonneg_left c1 htr.le
      have := mul_le_mul_of_nonneg_left c2 htr.le
      linarith
    nlinarith [hR.2, r1.2, r2.2]

/-- **§5, the locked branch.** If some length is locked, then for all large `N` and every `f`
with `V_N(f) ≤ (log₂N)^0.99`, `R_N(f) ≥ t · dist(λ, I)`. -/
theorem locked_branch {L₀ : ℕ} (hL : 0 < L₀) (h3 : OnePhase L₀) (hCH : CHDensity) :
    ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℝ, VN N f ≤ logb 2 N ^ (0.99 : ℝ) →
      (tN N : ℝ) * Metric.infDist (3 / 2) (Isec N (tN N) f) ≤ RN N f := by
  obtain ⟨c, hc, N₀, hN₀⟩ := locked_bound hL h3 hCH
  have e1 := ev_small (show (0.99 : ℝ) < 1 by norm_num) (2 / c)
  have e2 := ev_small (show (0.58488 : ℝ) < 1 by norm_num) (2 / c)
  have hL' := tendsto_logN.eventually ((e1.and e2).and (eventually_ge_atTop 1))
  filter_upwards [hL', eventually_ge_atTop N₀, eventually_ge_atTop 16] with N ⟨⟨h1, h2⟩, h0⟩
    hN hN16 f hV
  set L := logb 2 (N : ℝ)
  set t := tN N
  have hR := hN₀ N hN f
  have ht1 : (t : ℝ) ≤ L ^ (0.58488 : ℝ) := Nat.floor_le (by positivity)
  rcases Nat.eq_zero_or_pos t with h00 | htpos
  · rw [h00]; simp only [Nat.cast_zero, zero_mul]; exact RN_nonneg N f
  rcases le_or_gt (Metric.infDist (3 / 2) (Isec N t f)) 1 with hd | hd
  · -- `R ≥ cL − L^0.99 ≥ (c/2) L ≥ L^0.58488 ≥ t ≥ t d`
    have hd0 := Metric.infDist_nonneg (x := (3 / 2 : ℝ)) (s := Isec N t f)
    have a1 : L ^ (0.99 : ℝ) ≤ c / 2 * L := by
      have e : L ^ (0.99 : ℝ) = c / 2 * (2 / c * L ^ (0.99 : ℝ)) := by field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have a2 : L ^ (0.58488 : ℝ) ≤ c / 2 * L := by
      have e : L ^ (0.58488 : ℝ) = c / 2 * (2 / c * L ^ (0.58488 : ℝ)) := by field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have : (t : ℝ) * Metric.infDist (3 / 2) (Isec N t f) ≤ t := by
      have : (0 : ℝ) ≤ t := by positivity
      nlinarith
    linarith
  · exact far_bound f htpos (three_tN_le hN16) hd

/-! ### Theorem 1 -/

/-- **Theorem 1, (2).** Assuming [Ca] (`CubeFree`), [CH] Corollary 1.38 (`CHComplexity`) and
Proposition 5.1 (`CHDensity`): for all sufficiently large `N`,
every trend `f` with `V_N(f) ≤ (log₂N)^0.99` has `R_N(f) ≥ t · dist(λ, I)`,
`t = ⌊(log₂N)^0.58488⌋`. -/
theorem thm1 (hcube : CubeFree) (hCx : CHComplexity) (hCH : CHDensity) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : ℕ → ℝ, VN N f ≤ logb 2 N ^ (0.99 : ℝ) →
      (tN N : ℝ) * Metric.infDist (3 / 2) (Isec N (tN N) f) ≤ RN N f := by
  rw [← eventually_atTop]
  by_cases h : ∃ L, 0 < L ∧ OnePhase L
  · obtain ⟨L, hL, h3⟩ := h
    exact locked_branch hL h3 hCH
  · push Not at h
    filter_upwards [conflict_branch hcube hCx (fun n hn => h n (by omega))] with N hN f _
    exact hN f

lemma VN_linear (N : ℕ) (b : ℝ) : VN N (fun x => b * x) = 0 := by
  rw [VN]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_Ico] at hi
  have : ((i - 1 : ℕ) : ℝ) = i - 1 := by rw [Nat.cast_sub (by omega)]; simp
  simp only [Nat.cast_add, Nat.cast_one, this]
  rw [abs_eq_zero]; ring

lemma Isec_linear {N t : ℕ} (b : ℝ) (ht : 0 < t) (h2 : 2 * t ≤ N) :
    Isec N t (fun x => b * x) = {b} := by
  have hs : secs N t (fun x => b * x) = {b} := by
    ext s
    simp only [secs, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    have htr : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    constructor
    · rintro ⟨x, -, -, rfl⟩; push_cast; field_simp; ring
    · rintro rfl; exact ⟨t, le_rfl, by omega, by push_cast; field_simp; ring⟩
  rw [Isec, hs, csInf_singleton, csSup_singleton, Set.Icc_self]

/-- **Theorem 1, (1).** For all sufficiently large `N`, simultaneously for all real `b`,
`R_N(b) ≥ t · |b − λ|`. -/
theorem thm1_slope (hcube : CubeFree) (hCx : CHComplexity) (hCH : CHDensity) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ b : ℝ, (tN N : ℝ) * |b - 3 / 2| ≤ RN N (fun x => b * x) := by
  obtain ⟨N₀, hN₀⟩ := thm1 hcube hCx hCH
  refine ⟨max N₀ 16, fun N hN b => ?_⟩
  have h := hN₀ N (le_of_max_le_left hN) (fun x => b * x)
    (by rw [VN_linear]; exact Real.rpow_nonneg (logb_nonneg' (by omega)) _)
  rcases Nat.eq_zero_or_pos (tN N) with h0 | htpos
  · rw [h0]; simp only [Nat.cast_zero, zero_mul]; exact RN_nonneg N _
  have h3 := three_tN_le (show 16 ≤ N by omega)
  rw [Isec_linear b htpos (by omega), Metric.infDist_singleton, Real.dist_eq, abs_sub_comm] at h
  exact h

end Kol.FER
