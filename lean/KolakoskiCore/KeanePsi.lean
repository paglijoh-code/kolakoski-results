/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.SwitchRate

/-!
# Theorem B: `Ψ_r → ∞ ⇒ Keane`

A switch test with the weights `1/d`. The quantities `V_{r,d}` and `q_{r,d}` are those of the public
note `results/measures/keane-criteria`, §3.1.

The finite core ((6), the variance identity, the row ratio and the prefix bound) is
`KolakoskiCore/SwitchRate.lean`. This file does the rest, with sequences only:
no measure theory is needed.

* `EV r d = N_r V_{r,d}`, `ES r d = N_r S_{r,d}`, `qrd r d = q_{r,d}` (`0` when `V = 0`, which is
  Lean's `x / 0 = 0`), `Psi r = Ψ_r = Σ_{1 ≤ d ≤ ⌊r/4⌋} q_{r,d}/d`.
* `EV_anti`: `V_{r,d}` is nonincreasing in `d` (the variance identity).
* `sum_loss_le`: `Σ_{d ≤ ⌊r/4⌋} (V_{r,d} − V_{r,4d})/d ≤ 4`.
* `err_le`: `3^d N_{r−4d}/N_r ≤ 3 (243/256)^d`.
* `theoremB`: (5) with the rational constant `61` in place of `1 + log 4 + 3 log(256/13)`:
  `Ψ_r · (|#2(J) − #1(J)| − 2^{⌊r/4⌋})_+² ≤ 61 N_r²` for every initial part `J` of `I_r`.
* `keane_of_bound`: any `Φ_r → ∞` with `Φ_r · (|#2(J) − #1(J)| − 2^{⌊r/4⌋})_+² ≤ C N_r²` gives
  Keane (shared by the other Keane chains).
* `keane_of_psi : PsiDiverges → Keane`.

The sharper constant `1 + log 4 + 3 log(256/13) ≈ 11.33` is replaced by `61`: the harmonic
coefficient `Σ_{k/4 < d ≤ k} 1/d ≤ 1 + log 4` is bounded by `4` and the error series
`3 Σ_d (243/256)^d/d` by `3 · 243/13`. Any constant gives the implication.

`Keane` and `PsiDiverges` are stated here (`Kol.Keane.KeaneProp`, `Kol.Keane.PsiDiverges`)
and are proved equivalent to the statements of `TargetsCore.lean` in `TargetsBridge.lean`.
-/

namespace Kol
namespace Keane

open Finset Filter Topology

/-! ### Definitions -/

/-- `N_r V_{r,d}`: the energy of the `d`-tiles of the terminal row `r` (sources in `row (r−d)`). -/
def EV (r d : ℕ) : ℚ := Ent d (r - d)

/-- `N_r S_{r,d}` (4): switched energy of the hidden last phase at age `d ≥ 1`. -/
def ES (r d : ℕ) : ℚ :=
  ∑ t ∈ (row (r - d)).image (keyK (d - 1)), (sw (r - d) (d - 1) t : ℚ) * (lw t * xt t ^ 2)

/-- `q_{r,d} = S_{r,d}/V_{r,d}`, and `0` when `V_{r,d} = 0` (Lean's `x / 0 = 0`). -/
def qrd (r d : ℕ) : ℚ := ES r d / EV r d

/-- `Ψ_r = Σ_{1 ≤ d ≤ ⌊r/4⌋} q_{r,d}/d` (Theorem B). -/
def Psi (r : ℕ) : ℚ := ∑ d ∈ Icc 1 (r / 4), qrd r d / d

/-- **Keane's conjecture**: the density of `2`s in `K` is `1/2`, i.e.
`(#2 − #1)(K_1 … K_n)/n → 0`. Here `seg 0 n = K_1 … K_n` and `d = #2 − #1`. -/
def KeaneProp : Prop :=
  Tendsto (fun n : ℕ => (d (seg 0 n) : ℝ) / n) atTop (𝓝 0)

/-- **`PsiDiverges`** (hypothesis of Theorem B): `Ψ_r → ∞`. -/
def PsiDiverges : Prop := Tendsto (fun r => (Psi r : ℝ)) atTop atTop

/-! ### Executable checks (run before the proofs) -/

-- `V_{r,d}` is nonincreasing in `d`, `r ≤ 9`
#guard (List.range 10).all fun r => (List.range r).all fun d => decide (EV r (d + 1) ≤ EV r d)
-- `V_{r,1} ≤ 1`, `r ≤ 10`
#guard (List.range 10).all fun r => decide (EV (r + 1) 1 ≤ N (r + 1))
-- (6) at `m = 4d`, `r ≤ 10`
#guard (List.range 11).all fun r => (List.range (r / 4 + 1)).all fun d =>
  d == 0 || decide (ES r d ≤ EV r d - EV r (4 * d) + 3 ^ d * N (r - 4 * d))
-- (5) with constant 61, `r ≤ 10`, every initial part
#guard (List.range 11).all fun r => (List.range (N r + 1)).all fun j =>
  decide (Psi r * (max ((|d (seg (u r) (u r + j))| : ℚ) - 2 ^ (r / 4)) 0) ^ 2 ≤ 61 * N r ^ 2)
-- Ψ is nonnegative in the checked range, and not identically zero (Ψ_4..Ψ_10 recorded)
#guard (List.range 11).all fun r => decide (0 ≤ Psi r)
#guard (List.range 7).map (fun i => Psi (i + 4)) =
  [2 / 5, 5 / 8, 5 / 11, 9 / 16, 377 / 450, 177 / 190, 1657 / 1938]

/-! ### Monotonicity and size of `V_{r,d}` -/

lemma Ent_nonneg (n s : ℕ) : 0 ≤ Ent n s := Finset.sum_nonneg fun x _ => tQ_nonneg n x

lemma EV_nonneg (r d : ℕ) : 0 ≤ EV r d := Ent_nonneg _ _

lemma lossQ_nonneg (n k q : ℕ) : 0 ≤ lossQ n k q :=
  Finset.sum_nonneg fun x _ => wl_nonneg n k x

/-- One step of the variance identity: `V_{r,d+1} ≤ V_{r,d}` for `d + 1 ≤ r`. -/
lemma EV_succ_le {r d : ℕ} (h : d + 1 ≤ r) : EV r (d + 1) ≤ EV r d := by
  have := var_identity d 1 (r - (d + 1))
  have h1 : r - (d + 1) + 1 = r - d := by omega
  rw [h1] at this
  unfold EV
  linarith [lossQ_nonneg d 1 (r - (d + 1))]

/-- `V_{r,d}` is nonincreasing in `d ≤ r`. -/
theorem EV_anti {r d d' : ℕ} (h : d ≤ d') (h' : d' ≤ r) : EV r d' ≤ EV r d := by
  induction d', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (EV_succ_le h').trans (ih (by omega))

/-- `N_r V_{r,d} ≤ N_r` (each tile's energy is at most its length). -/
theorem EV_le_N {r d : ℕ} (h : d ≤ r) : EV r d ≤ N r := by
  unfold EV Ent
  have hs := sum_row_Lty d (r - d)
  rw [show r - d + d = r by omega] at hs
  calc ∑ x ∈ row (r - d), tQ d x ≤ ∑ x ∈ row (r - d), (TL d x : ℚ) :=
        Finset.sum_le_sum fun x _ => tQ_le d x
    _ = N r := by rw [← hs]; push_cast; rfl

lemma ES_nonneg (r d : ℕ) : 0 ≤ ES r d :=
  Finset.sum_nonneg fun t _ => by unfold lw xt; positivity

/-! ### (6) at `m = 4d` and the error term -/

/-- **(6)** at `m = 4d`: `N_r S_{r,d} ≤ N_r (V_{r,d} − V_{r,4d}) + 3^d N_{r−4d}`. -/
theorem six {r d : ℕ} (hd : 1 ≤ d) (hr : 4 * d ≤ r) :
    ES r d ≤ EV r d - EV r (4 * d) + 3 ^ d * N (r - 4 * d) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 4 * (n + 1) := ⟨r - 4 * (n + 1), by omega⟩
  have h := switch_cost n (3 * (n + 1)) q
  have e1 : q + 4 * (n + 1) - (n + 1) = q + 3 * (n + 1) := by omega
  have e2 : q + 4 * (n + 1) - 4 * (n + 1) = q := by omega
  have e3 : n + 1 + 3 * (n + 1) = 4 * (n + 1) := by ring
  unfold ES EV
  rw [e1, e2, Nat.add_sub_cancel]
  rw [e3] at h
  exact h

/-- The crossing error: `3^d N_{r−4d} ≤ 3 (243/256)^d N_r`. -/
theorem err_le {r d : ℕ} (hr : 4 * d ≤ r) :
    (3 : ℚ) ^ d * N (r - 4 * d) ≤ 3 * (243 / 256) ^ d * N r := by
  have h := N_ratio (r - 4 * d) (4 * d)
  rw [show r - 4 * d + 4 * d = r by omega] at h
  have hq : (4 : ℚ) ^ (4 * d) * N (r - 4 * d) ≤ 3 * 3 ^ (4 * d) * N r := by exact_mod_cast h
  have e1 : (4 : ℚ) ^ (4 * d) = 256 ^ d := by rw [pow_mul]; norm_num
  have e2 : (3 : ℚ) ^ (4 * d) = 81 ^ d := by rw [pow_mul]; norm_num
  rw [e1, e2] at hq
  have h256 : (0 : ℚ) < 256 ^ d := by positivity
  have e3 : (3 : ℚ) * (243 / 256) ^ d * N r = 3 ^ d * (3 * 81 ^ d * N r) / 256 ^ d := by
    rw [div_pow, show (243 : ℚ) ^ d = 3 ^ d * 81 ^ d by rw [← mul_pow]; norm_num]; ring
  rw [e3, le_div_iff₀ h256]
  calc (3 : ℚ) ^ d * N (r - 4 * d) * 256 ^ d = 3 ^ d * (256 ^ d * N (r - 4 * d)) := by ring
    _ ≤ 3 ^ d * (3 * 81 ^ d * N r) := by gcongr

/-- `Σ_{1 ≤ d ≤ D} 3 (243/256)^d / d ≤ 729/13`. -/
lemma err_sum (D : ℕ) : ∑ d ∈ Icc 1 D, (3 : ℚ) * (243 / 256) ^ d / d ≤ 729 / 13 := by
  calc ∑ d ∈ Icc 1 D, (3 : ℚ) * (243 / 256) ^ d / d ≤ ∑ d ∈ Ico 1 (D + 1), 3 * (243 / 256) ^ d := by
        rw [show Icc 1 D = Ico 1 (D + 1) from rfl]
        refine Finset.sum_le_sum fun d hd => ?_
        have : (1 : ℚ) ≤ d := by exact_mod_cast (Finset.mem_Ico.1 hd).1
        exact div_le_self (by positivity) this
    _ = 3 * ∑ d ∈ Ico 1 (D + 1), (243 / 256 : ℚ) ^ d := by rw [Finset.mul_sum]
    _ ≤ 3 * ((243 / 256) ^ 1 / (1 - 243 / 256)) := by
        gcongr
        exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = 729 / 13 := by norm_num

/-! ### Summing the variance losses -/

/-- Telescoping: `f d − f m = Σ_{d ≤ j < m} (f j − f (j+1))`. -/
lemma telescope (f : ℕ → ℚ) {d m : ℕ} (h : d ≤ m) :
    f d - f m = ∑ j ∈ Ico d m, (f j - f (j + 1)) := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ← ih]; ring

/-- The harmonic sum of the variance losses:
`Σ_{1 ≤ d ≤ ⌊r/4⌋} (V_{r,d} − V_{r,4d})/d ≤ 4 V_{r,1} ≤ 4` (times `N_r`). -/
theorem sum_loss_le (r : ℕ) :
    ∑ d ∈ Icc 1 (r / 4), (EV r d - EV r (4 * d)) / d ≤ 4 * N r := by
  set D := r / 4
  have hD : 4 * D ≤ r := Nat.mul_div_le r 4
  set δ : ℕ → ℚ := fun j => EV r j - EV r (j + 1)
  have hδ : ∀ j, j + 1 ≤ r → 0 ≤ δ j := fun j hj => by simp only [δ]; linarith [EV_succ_le hj]
  set g : ℕ → ℚ := fun j => 4 / (j + 1) * δ j
  have hg : ∀ j, j + 1 ≤ r → 0 ≤ g j := fun j hj => mul_nonneg (by positivity) (hδ j hj)
  calc ∑ d ∈ Icc 1 D, (EV r d - EV r (4 * d)) / d
        = ∑ d ∈ Icc 1 D, ∑ j ∈ Ico d (4 * d), δ j / d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [telescope (fun j => EV r j) (by omega), Finset.sum_div]
    _ ≤ ∑ d ∈ Icc 1 D, ∑ j ∈ Ico d (4 * D), g j := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 := (Finset.mem_Icc.1 hd)
        calc ∑ j ∈ Ico d (4 * d), δ j / d ≤ ∑ j ∈ Ico d (4 * d), g j := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj' := Finset.mem_Ico.1 hj
              have hδj := hδ j (by omega)
              have hdpos : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
              have hj4 : ((j : ℚ) + 1) ≤ 4 * d := by exact_mod_cast (show j + 1 ≤ 4 * d by omega)
              simp only [g]
              rw [div_eq_mul_inv, mul_comm]
              refine mul_le_mul_of_nonneg_right ?_ hδj
              rw [inv_eq_one_div, div_le_div_iff₀ hdpos (by positivity)]
              linarith
          _ ≤ ∑ j ∈ Ico d (4 * D), g j :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Ico_subset_Ico_right (by omega))
                (fun j hj _ => hg j (by have := Finset.mem_Ico.1 hj; omega))
    _ = ∑ j ∈ Ico 1 (4 * D), ∑ _d ∈ Icc 1 (min D j), g j := by
        apply Finset.sum_comm'
        intro d j
        simp only [Finset.mem_Icc, Finset.mem_Ico, le_min_iff]
        omega
    _ ≤ ∑ j ∈ Ico 1 (4 * D), 4 * δ j := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_Ico.1 hj
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hc : ((min D j + 1 - 1 : ℕ) : ℚ) ≤ j + 1 := by
          have : min D j + 1 - 1 ≤ j + 1 := by omega
          exact_mod_cast this
        have hδj := hδ j (by omega)
        simp only [g]
        calc ((min D j + 1 - 1 : ℕ) : ℚ) * (4 / (j + 1) * δ j)
            ≤ (j + 1) * (4 / (j + 1) * δ j) := by gcongr
          _ = 4 * δ j := by field_simp
    _ ≤ 4 * N r := by
        rw [← Finset.mul_sum]
        rcases Nat.eq_zero_or_pos D with h0 | hpos
        · simp [h0]
        · rw [← telescope (fun j => EV r j) (show 1 ≤ 4 * D by omega)]
          linarith [EV_nonneg r (4 * D), EV_le_N (r := r) (d := 1) (by omega)]

/-! ### Theorem B, inequality (5) -/

/-- **Theorem B, (5)** (rational constant `61`): for every initial part `J = [u_r, u_r + j)` of
the row `I_r`, `Ψ_r · (|#2(J) − #1(J)| − 2^{⌊r/4⌋})_+² ≤ 61 N_r²`. -/
theorem theoremB (r j : ℕ) (hj : j ≤ N r) :
    Psi r * (max ((|d (seg (u r) (u r + j))| : ℚ) - 2 ^ (r / 4)) 0) ^ 2 ≤ 61 * N r ^ 2 := by
  set D := r / 4
  have hD : 4 * D ≤ r := Nat.mul_div_le r 4
  set X := (max ((|d (seg (u r) (u r + j))| : ℚ) - 2 ^ D) 0) ^ 2
  -- prefix bound at depth `D`
  have hX : X ≤ N r * EV r D := by
    have := prefix_bound D (r - D) j (by rw [show r - D + D = r by omega]; exact hj)
    rw [show r - D + D = r by omega] at this
    exact this
  have hNpos : (0 : ℚ) < N r := by exact_mod_cast N_pos r
  -- each term: `q_{r,d} V_{r,D} ≤ S_{r,d}`
  have hterm : ∀ d ∈ Icc 1 D, qrd r d / d * EV r D ≤ ES r d / d := by
    intro d hd
    have hd' := Finset.mem_Icc.1 hd
    have hdpos : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
    rw [div_mul_eq_mul_div]
    gcongr
    unfold qrd
    rcases (EV_nonneg r d).lt_or_eq with hpos | hzero
    · calc ES r d / EV r d * EV r D ≤ ES r d / EV r d * EV r d := by
            gcongr
            · exact div_nonneg (ES_nonneg r d) hpos.le
            · exact EV_anti hd'.2 (by omega)
        _ = ES r d := by field_simp
    · rw [← hzero, div_zero, zero_mul]; exact ES_nonneg r d
  have hPsiE : Psi r * EV r D ≤ 61 * N r := by
    calc Psi r * EV r D = ∑ d ∈ Icc 1 D, qrd r d / d * EV r D := by rw [Psi, Finset.sum_mul]
      _ ≤ ∑ d ∈ Icc 1 D, ES r d / d := Finset.sum_le_sum hterm
      _ ≤ ∑ d ∈ Icc 1 D, ((EV r d - EV r (4 * d)) / d + 3 * (243 / 256) ^ d / d * N r) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd' := Finset.mem_Icc.1 hd
          have hdpos : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
          have h6 := six (r := r) (d := d) hd'.1 (by omega)
          have he := err_le (r := r) (d := d) (by omega)
          rw [div_mul_eq_mul_div, ← add_div]
          gcongr
          linarith
      _ = ∑ d ∈ Icc 1 D, (EV r d - EV r (4 * d)) / d
            + (∑ d ∈ Icc 1 D, 3 * (243 / 256 : ℚ) ^ d / d) * N r := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ 4 * N r + 729 / 13 * N r := by
          gcongr
          · exact sum_loss_le r
          · exact err_sum D
      _ ≤ 61 * N r := by linarith
  have hPsi0 : 0 ≤ Psi r := by
    unfold Psi
    refine Finset.sum_nonneg fun d _ => div_nonneg (div_nonneg (ES_nonneg r d) (EV_nonneg r d))
      (Nat.cast_nonneg d)
  calc Psi r * X ≤ Psi r * (N r * EV r D) := by gcongr
    _ = N r * (Psi r * EV r D) := by ring
    _ ≤ N r * (61 * N r) := by gcongr
    _ = 61 * N r ^ 2 := by ring

/-! ### From (5) to Keane -/

/-- The boundary term of (5) vanishes: for every `c > 0`, eventually `2^{⌊r/4⌋} ≤ c N_r`
(since `2^{1/4} < 4/3`). -/
lemma boundary_small {c : ℝ} (hc : 0 < c) : ∀ᶠ r in atTop, (2 : ℝ) ^ (r / 4) ≤ c * N r := by
  have hlim : Tendsto (fun r : ℕ => (81 : ℝ) * (81 / 128) ^ r) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 81 / 128)
      (by norm_num)).const_mul 81
  have hev := hlim.eventually (ge_mem_nhds (show (0 : ℝ) < 16 * c ^ 4 by positivity))
  filter_upwards [hev] with r hr
  have h1 : ((2 : ℝ) ^ (r / 4)) ^ 4 ≤ 2 ^ r := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self r 4)
  have hN : (2 : ℝ) * 4 ^ r ≤ 3 ^ (r + 1) * N r := by exact_mod_cast N_lower r
  have h3 : (0 : ℝ) < 3 ^ (r + 1) := by positivity
  have e1 : ((3 : ℝ) ^ (r + 1)) ^ 4 * 2 ^ r = 81 * (81 / 128) ^ r * 256 ^ r := by
    have e0 : (81 / 128 : ℝ) ^ r * 256 ^ r = 81 ^ r * 2 ^ r := by
      rw [← mul_pow, ← mul_pow]; norm_num
    rw [← pow_mul, show (r + 1) * 4 = 4 * r + 4 by ring, pow_add, pow_mul, mul_assoc 81, e0]
    norm_num
    ring
  have e2 : (16 : ℝ) * 256 ^ r = (2 * 4 ^ r) ^ 4 := by
    rw [mul_pow, ← pow_mul, mul_comm r 4, pow_mul]; norm_num
  have key : ((3 : ℝ) ^ (r + 1) * 2 ^ (r / 4)) ^ 4 ≤ ((3 : ℝ) ^ (r + 1) * (c * N r)) ^ 4 := by
    calc ((3 : ℝ) ^ (r + 1) * 2 ^ (r / 4)) ^ 4
          = ((3 : ℝ) ^ (r + 1)) ^ 4 * ((2 : ℝ) ^ (r / 4)) ^ 4 := by rw [mul_pow]
      _ ≤ ((3 : ℝ) ^ (r + 1)) ^ 4 * 2 ^ r := by gcongr
      _ = 81 * (81 / 128) ^ r * 256 ^ r := e1
      _ ≤ 16 * c ^ 4 * 256 ^ r := by gcongr
      _ = c ^ 4 * (2 * 4 ^ r) ^ 4 := by rw [← e2]; ring
      _ ≤ c ^ 4 * (3 ^ (r + 1) * N r) ^ 4 := by gcongr
      _ = ((3 : ℝ) ^ (r + 1) * (c * N r)) ^ 4 := by ring
  have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 key
  exact le_of_mul_le_mul_left this h3

/-- If `Φ_r → ∞` and `Φ_r · (|#2(J) − #1(J)| − 2^{⌊r/4⌋})_+² ≤ C N_r²` for every initial part
`J` of `I_r` (whenever `Φ_r ≥ 0`), then every initial part of every late row is balanced to
within `ε N_r`. -/
theorem row_small_of_bound (Φ : ℕ → ℝ) (C : ℝ) (hC : 0 < C) (hΦ : Tendsto Φ atTop atTop)
    (hB : ∀ r j, j ≤ N r → 0 ≤ Φ r →
      Φ r * (max ((|d (seg (u r) (u r + j))| : ℝ) - 2 ^ (r / 4)) 0) ^ 2 ≤ C * N r ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ j ≤ N r, (|d (seg (u r) (u r + j))| : ℝ) ≤ ε * N r := by
  have h1 := hΦ.eventually_ge_atTop (4 * C / ε ^ 2)
  have h2 := boundary_small (half_pos hε)
  filter_upwards [h1, h2] with r hr1 hr2 j hj
  have hε2 : 0 < ε ^ 2 := by positivity
  have hΦ0 : 0 ≤ Φ r := le_trans (by positivity) hr1
  have hB' := hB r j hj hΦ0
  set M := max ((|d (seg (u r) (u r + j))| : ℝ) - 2 ^ (r / 4)) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM2 : M ^ 2 ≤ (ε * N r / 2) ^ 2 := by
    have h : (4 * C / ε ^ 2) * M ^ 2 ≤ C * N r ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hr1 (sq_nonneg _)) hB'
    rw [div_mul_eq_mul_div, div_le_iff₀ hε2] at h
    have h' : C * (4 * M ^ 2) ≤ C * (ε ^ 2 * N r ^ 2) := by nlinarith
    have := le_of_mul_le_mul_left h' hC
    nlinarith
  have hM : M ≤ ε * N r / 2 :=
    (pow_le_pow_iff_left₀ hM0 (by positivity) (by norm_num)).1 hM2
  have : (|d (seg (u r) (u r + j))| : ℝ) - 2 ^ (r / 4) ≤ M := le_max_left _ _
  linarith

lemma u_strictMono : StrictMono u := strictMono_nat_of_lt_succ u_lt_succ

lemma u_succ_le (r : ℕ) : u (r + 1) ≤ 2 * u r := by
  rw [u_succ]; have := P_sub_le (Nat.zero_le (u r)); rw [P_zero] at this; omega

/-- **From a (5)-type bound to Keane.** If `Φ_r → ∞` and
`Φ_r · (|#2(J) − #1(J)| − 2^{⌊r/4⌋})_+² ≤ C N_r²` for every initial part `J` of every row, then
Keane holds: sum the complete rows and the last partial row. -/
theorem keane_of_boundR (Φ : ℕ → ℝ) (C : ℝ) (hC : 0 < C) (hΦ : Tendsto Φ atTop atTop)
    (hB : ∀ r j, j ≤ N r → 0 ≤ Φ r →
      Φ r * (max ((|d (seg (u r) (u r + j))| : ℝ) - 2 ^ (r / 4)) 0) ^ 2 ≤ C * N r ^ 2) :
    KeaneProp := by
  unfold KeaneProp
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := ε / 4 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨R, hR⟩ := (row_small_of_bound Φ C hC hΦ hB hη0).exists_forall_of_atTop
  -- full rows from `R` on
  have hrows : ∀ m, (|d (seg (u R) (u (R + m)))| : ℝ) ≤ η * ((u (R + m) : ℝ) - u R) := by
    intro m
    induction m with
    | zero => simp [seg_self, d]
    | succ m ih =>
      have hle : u R ≤ u (R + m) := u_strictMono.monotone (by omega)
      have hlt := u_lt_succ (R + m)
      have hrow := hR (R + m) (by omega) (N (R + m)) le_rfl
      rw [show u (R + m) + N (R + m) = u (R + m + 1) by simp only [N]; omega] at hrow
      rw [show R + (m + 1) = R + m + 1 by ring, ← seg_append hle hlt.le, d_append]
      have hNc : (N (R + m) : ℝ) = (u (R + m + 1) : ℝ) - u (R + m) := by
        simp only [N]; rw [Nat.cast_sub hlt.le]
      push_cast
      calc |(d (seg (u R) (u (R + m))) : ℝ) + d (seg (u (R + m)) (u (R + m + 1)))|
          ≤ |(d (seg (u R) (u (R + m))) : ℝ)| + |(d (seg (u (R + m)) (u (R + m + 1))) : ℝ)| :=
            abs_add_le _ _
        _ ≤ η * ((u (R + m) : ℝ) - u R) + η * N (R + m) := add_le_add ih hrow
        _ = η * ((u (R + m + 1) : ℝ) - u R) := by rw [hNc]; ring
  -- any `n ≥ u R`
  have hpart : ∀ n, u R ≤ n → (|d (seg (u R) n)| : ℝ) ≤ 2 * η * n := by
    intro n hn
    have hex : ∃ r, n < u (r + 1) := ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n)
      (u_strictMono.id_le (n + 1))⟩
    set r := Nat.find hex
    have hr1 : n < u (r + 1) := Nat.find_spec hex
    have hRr : R ≤ r := by
      by_contra hc
      have := u_strictMono.monotone (show r + 1 ≤ R by omega)
      omega
    have hr0 : u r ≤ n := by
      rcases Nat.eq_zero_or_pos r with h0 | hpos
      · have := u_strictMono.monotone (Nat.zero_le R)
        rw [h0]; omega
      · have := Nat.find_min hex (show r - 1 < r by omega)
        rw [show r - 1 + 1 = r by omega] at this
        omega
    obtain ⟨m, hm⟩ : ∃ m, r = R + m := ⟨r - R, by omega⟩
    have hle : u R ≤ u r := u_strictMono.monotone hRr
    rw [← seg_append hle hr0, d_append]
    have hj : n - u r ≤ N r := by simp only [N]; omega
    have hrow := hR r hRr (n - u r) hj
    rw [show u r + (n - u r) = n by omega] at hrow
    have hfull := hrows m
    rw [← hm] at hfull
    have h2 : (u (r + 1) : ℝ) ≤ 2 * u r := by exact_mod_cast u_succ_le r
    have hNc : (N r : ℝ) = (u (r + 1) : ℝ) - u r := by
      simp only [N]; rw [Nat.cast_sub (u_lt_succ r).le]
    have hn' : (u r : ℝ) ≤ n := by exact_mod_cast hr0
    have huR : (0 : ℝ) ≤ u R := Nat.cast_nonneg _
    push_cast
    calc |(d (seg (u R) (u r)) : ℝ) + d (seg (u r) n)|
        ≤ |(d (seg (u R) (u r)) : ℝ)| + |(d (seg (u r) n) : ℝ)| := abs_add_le _ _
      _ ≤ η * ((u r : ℝ) - u R) + η * N r := add_le_add hfull hrow
      _ ≤ 2 * η * n := by rw [hNc]; nlinarith
  -- conclusion
  obtain ⟨n0, hn0⟩ := exists_nat_gt ((u R : ℝ) / η)
  refine ⟨max n0 (u R + 1), fun n hn => ?_⟩
  have hn1 : u R + 1 ≤ n := le_of_max_le_right hn
  have hn2 : (n0 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsplit : d (seg 0 n) = d (seg 0 (u R)) + d (seg (u R) n) := by
    rw [← d_append, seg_append (Nat.zero_le _) (by omega)]
  have h0 : (|d (seg 0 (u R))| : ℝ) ≤ u R := by
    have := abs_d_le (seg 0 (u R)); rw [length_seg] at this; exact_mod_cast this
  have hp := hpart n (by omega)
  have huR : (u R : ℝ) < η * n := by
    rw [div_lt_iff₀ hη0] at hn0; nlinarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos, hsplit]
  push_cast
  calc |(d (seg 0 (u R)) : ℝ) + d (seg (u R) n)|
      ≤ |(d (seg 0 (u R)) : ℝ)| + |(d (seg (u R) n) : ℝ)| := abs_add_le _ _
    _ ≤ u R + 2 * η * n := add_le_add h0 hp
    _ < ε * n := by rw [hη] at huR ⊢; nlinarith

/-- `keane_of_boundR` for rational scores and a rational bound. -/
theorem keane_of_bound (Φ : ℕ → ℚ) (C : ℚ) (hC : 0 < C)
    (hΦ : Tendsto (fun r => (Φ r : ℝ)) atTop atTop)
    (hB : ∀ r j, j ≤ N r →
      Φ r * (max ((|d (seg (u r) (u r + j))| : ℚ) - 2 ^ (r / 4)) 0) ^ 2 ≤ C * N r ^ 2) :
    KeaneProp :=
  keane_of_boundR (fun r => (Φ r : ℝ)) C (by exact_mod_cast hC) hΦ
    (fun r j hj _ => by exact_mod_cast hB r j hj)

/-- **Theorem B**: `Ψ_r → ∞` implies Keane. -/
theorem keane_of_psi (hΨ : PsiDiverges) : KeaneProp :=
  keane_of_bound Psi 61 (by norm_num) hΨ theoremB

end Keane
end Kol
