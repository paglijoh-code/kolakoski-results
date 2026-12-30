/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import MqNum

/-!
# Windows, maxima, density of good horizons, one site law

For `results/discrepancy/mean-square`, Section 6, for every aligned tower: the forms used for
Corollary 3 and Corollary 6.
-/

namespace Kol
namespace Mq

open Finset Real

variable (T : Tow)

/-- **Windows.** Some row `j ≤ log₂ R` has a large variance at some horizon in `[X, XR]`. -/
theorem window {R : ℝ} {X : ℕ} (hR : 2 ≤ R) (hX : 16*R^((1:ℝ)/500) ≤ X) :
    ∃ Y : ℕ, X ≤ Y ∧ (Y:ℝ) ≤ X*R ∧ ∃ j : ℕ, (j:ℝ) ≤ logb 2 R ∧ LL2 R/14700 ≤ V (T.x j) Y := by
  have hR1 : (1:ℝ) < R := by linarith
  have hΛ0 : 0 < logb 2 R := logb_pos (by norm_num) hR1
  have hX17 : 17 ≤ X := by
    have : (1:ℝ) < R^((1:ℝ)/500) := one_lt_rpow hR1 (by norm_num)
    have : ((16:ℕ):ℝ) < X := by push_cast; linarith
    have : 16 < X := by exact_mod_cast this
    omega
  have hXr : (17:ℝ) ≤ X := by exact_mod_cast hX17
  rcases le_or_gt (LL2 R) 3450 with hx | hx
  · refine ⟨X, le_rfl, by nlinarith, 0, by push_cast; exact hΛ0.le, ?_⟩
    have h1 := V_ge (T.x 0) X
    have h2 : (4:ℝ)/17 ≤ V (T.x 0) X := by
      have h3 : (X:ℝ)*(4/17) ≤ X*V (T.x 0) X := by linarith
      exact le_of_mul_le_mul_left h3 (by linarith)
    refine le_trans ?_ h2
    linarith
  · set x := LL2 R with hxd
    set Λ := logb 2 R with hΛ
    have e1 : (2:ℝ)^x = Λ := rpow_logb (by norm_num) (by norm_num) hΛ0
    have e2 : (2:ℝ)^Λ = R := rpow_logb (by norm_num) (by norm_num) (by linarith)
    obtain ⟨s, u₀, hs, hu, hu5, hsx, hJ⟩ := pick (show 3000 ≤ x by linarith)
    rw [e1] at hJ
    set J := 64*(128^(s-1)*u₀) with hJd
    have hJ0 : 0 < J := by positivity
    have hM : 16*4^J ≤ X := by
      have h1 : ((4:ℝ))^J ≤ R^((1:ℝ)/500) := by
        rw [← e2, ← rpow_mul (by norm_num), show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← rpow_natCast]
        refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast; linarith
      have : ((16*4^J:ℕ):ℝ) ≤ X := by push_cast; linarith
      exact_mod_cast this
    have hf := four_mean T (K := 1000*J) hs hu le_rfl hM
    rw [← hJd] at hf
    obtain ⟨l, hl, hv⟩ : ∃ l ∈ range (1000*J+J),
        (0.1402*0.999*0.999/2048)*x ≤ V (T.x l) (T.F l X) := by
      by_contra hc
      push Not at hc
      have h1 := four T (K := 1000*J) hs hu hM
      rw [← hJd] at h1
      have h2 := sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) hc
      rw [sum_const, card_range, nsmul_eq_mul] at h2
      have h3 : (0:ℝ) < J := by exact_mod_cast hJ0
      push_cast at h1 h2
      have h4 : 0.999*(0.1402*x)*(1000*(J:ℝ))/2048 ≤ 0.999*s*(1000*(J:ℝ))/2048 := by gcongr
      have h5 : 0 < x*J := mul_pos (by linarith) h3
      nlinarith
    have hl := mem_range.1 hl
    have hlr : (l:ℝ) ≤ Λ := by
      have : (l:ℝ) ≤ 1000*J+J := by exact_mod_cast hl.le
      linarith
    refine ⟨T.F l X, ?_, ?_, l, hlr, le_trans (by linarith) hv⟩
    · have := (T.F_bounds l (Nat.zero_le X)).1; omega
    · have h1 := (T.F_bounds l (Nat.zero_le X)).2
      rw [T.F_zero, zero_add, Nat.sub_zero] at h1
      have h2 : (T.F l X:ℝ) ≤ 2^l*X := by exact_mod_cast h1
      have h3 : (2:ℝ)^l ≤ R := by
        rw [← e2, ← rpow_natCast]
        exact rpow_le_rpow_of_exponent_le (by norm_num) hlr
      calc (T.F l X:ℝ) ≤ 2^l*X := h2
        _ ≤ R*X := by gcongr
        _ = _ := mul_comm _ _

/-- **Windows of the form `[X, X 2^{(log₂ X)^δ}]`.** -/
theorem window_delta {X : ℕ} (hX : 17 ≤ X) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ Y : ℕ, X ≤ Y ∧ (Y:ℝ) ≤ X*2^((logb 2 X)^δ) ∧ ∃ j : ℕ, (j:ℝ) ≤ logb 2 X ∧
      δ*LL2 X/14700 ≤ V (T.x j) Y := by
  have hXr : (17:ℝ) ≤ X := by exact_mod_cast hX
  have h1 : 1 ≤ logb 2 (X:ℝ) := by
    rw [le_logb_iff_rpow_le (by norm_num) (by linarith)]; norm_num; linarith
  set Λ := logb 2 (X:ℝ) with hΛ
  have h2 : Λ^δ ≤ Λ := by
    calc Λ^δ ≤ Λ^(1:ℝ) := rpow_le_rpow_of_exponent_le h1 hδ1
      _ = Λ := rpow_one _
  have h3 : 1 ≤ Λ^δ := one_le_rpow h1 hδ.le
  have h4 : (2:ℝ)^(Λ^δ) ≤ X := by
    calc (2:ℝ)^(Λ^δ) ≤ 2^Λ := rpow_le_rpow_of_exponent_le (by norm_num) h2
      _ = X := rpow_logb (by norm_num) (by norm_num) (by linarith)
  have hR : (2:ℝ) ≤ 2^(Λ^δ) := by
    calc (2:ℝ) = 2^(1:ℝ) := (rpow_one _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) h3
  have h5 : 16*(X:ℝ)^((1:ℝ)/500) ≤ X := by
    refine le_of_pow_le_pow_left₀ (n := 500) (by norm_num) (by linarith) ?_
    rw [mul_pow, ← rpow_natCast ((X:ℝ)^((1:ℝ)/500)), ← rpow_mul (by linarith)]
    norm_num only [one_div, Nat.cast_ofNat, inv_mul_cancel₀, rpow_one]
    calc _ ≤ (17:ℝ)^499*X := by
          gcongr
          have : (16:ℕ)^500 ≤ 17^499 := by decide +kernel
          exact_mod_cast this
      _ ≤ (X:ℝ)^499*X := by gcongr
      _ = _ := by ring
  obtain ⟨Y, a1, a2, j, a3, a4⟩ := window T hR (X := X) (by
    refine le_trans ?_ h5
    gcongr)
  have e : logb 2 ((2:ℝ)^(Λ^δ)) = Λ^δ := logb_rpow (by norm_num) (by norm_num)
  refine ⟨Y, a1, a2, j, ?_, ?_⟩
  · rw [e] at a3; exact a3.trans h2
  · rw [LL2, e, logb_rpow_eq_mul_logb_of_pos (by linarith)] at a4
    exact a4

/-- The variance over the first two places is `1/4`. -/
lemma V_two (w : ℕ → Bool) : V w 2 = 1/4 := by
  have h0 : hr w 0 = 0 := by simp [hr, RG.ht]
  have h := hr_succ w 0
  rw [h0] at h
  simp only [V, Vr, mn, sum_range_succ, range_zero, sum_empty, h0]
  norm_num at h ⊢
  rcases h with h | h <;> rw [h] <;> norm_num

/-- **Maximum.** -/
theorem maximum {N : ℕ} (hN : 2 ≤ N) : ∃ Y, 1 ≤ Y ∧ Y ≤ N ∧ ∃ j : ℕ, (j:ℝ) ≤ logb 2 N ∧
    LL2 N/15000 ≤ V (T.x j) Y := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hΛ0 : 0 < logb 2 (N:ℝ) := logb_pos (by norm_num) (by linarith)
  rcases le_or_gt (LL2 N) 3750 with hx | hx
  · refine ⟨2, by norm_num, hN, 0, by push_cast; exact hΛ0.le, ?_⟩
    rw [V_two]; linarith
  set x := LL2 N with hxd
  set Λ := logb 2 (N:ℝ) with hΛ
  have e1 : (2:ℝ)^x = Λ := rpow_logb (by norm_num) (by norm_num) hΛ0
  have e2 : (2:ℝ)^Λ = N := rpow_logb (by norm_num) (by norm_num) (by linarith)
  have hbig : (1000:ℝ) ≤ Λ := by
    rw [← e1]
    calc (1000:ℝ) ≤ 2^(10:ℝ) := by norm_num
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  set R : ℝ := 2^(Λ/2) with hR
  have hRR : R*R = N := by rw [hR, ← rpow_add (by norm_num), add_halves, e2]
  have hR2 : 2 ≤ R := by
    calc (2:ℝ) = 2^(1:ℝ) := (rpow_one _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hR0 : 0 < R := by linarith
  set ρ := R^((1:ℝ)/500) with hρ
  have hρ1 : 1 ≤ ρ := one_le_rpow (by linarith) (by norm_num)
  have h17 : 17*ρ ≤ R := by
    have h1 : (17:ℝ) ≤ 2^(5:ℝ) := by norm_num
    calc 17*ρ ≤ 2^(5:ℝ)*2^(Λ/2*(1/500)) := by
          rw [hρ, hR, ← rpow_mul (by norm_num)]; gcongr
      _ = 2^(5+Λ/2*(1/500)) := by rw [← rpow_add (by norm_num)]
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 16*ρ by positivity)
  obtain ⟨Y, a1, a2, j, a3, a4⟩ := window T hR2 (X := ⌈16*ρ⌉₊) (Nat.le_ceil _)
  have hX0 : 0 < ⌈16*ρ⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hle : (Y:ℝ) ≤ N := by
    calc (Y:ℝ) ≤ _ := a2
      _ ≤ R*R := by gcongr; linarith
      _ = N := hRR
  have e : logb 2 R = Λ/2 := logb_rpow (by norm_num) (by norm_num)
  refine ⟨Y, by omega, by exact_mod_cast hle, j, by rw [e] at a3; linarith, le_trans ?_ a4⟩
  have : LL2 R = x - 1 := by
    rw [LL2, e, logb_div hΛ0.ne' (by norm_num), logb_self_eq_one (by norm_num)]
    rfl
  rw [this]; linarith

open Classical in
/-- The weight `Σ 1/Y` of the horizons `Y ≤ N` at which some row has variance at least `B`. -/
noncomputable def good (B : ℝ) (N : ℕ) : ℝ :=
  ∑ Y ∈ (Icc 1 N).filter (fun Y => ∃ j, B ≤ V (T.x j) Y), 1/(Y:ℝ)

/-- **Density of good horizons**: positive lower logarithmic density. -/
theorem log_density (B : ℝ) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, c*Hn N ≤ good T B N := by
  classical
  set B' := max B 1 with hB'
  have hB1 : 1 ≤ B' := le_max_right _ _
  set R : ℝ := 2^((2:ℝ)^(29400*B')) with hR
  have hLL : LL2 R = 29400*B' := by
    rw [LL2, hR, logb_rpow (by norm_num) (by norm_num), logb_rpow (by norm_num) (by norm_num)]
  have hR2 : 2 ≤ R := by
    calc (2:ℝ) = 2^(1:ℝ) := (rpow_one _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num)
        (one_le_rpow (by norm_num) (by positivity))
  set X₀ := ⌈16*R^((1:ℝ)/500)⌉₊ with hX0
  have hX00 : 0 < X₀ := Nat.ceil_pos.2 (by positivity)
  set g := ⌈3*R⌉₊ with hg
  have hg3 : 3*R ≤ g := Nat.le_ceil _
  have hg6 : (6:ℝ) ≤ g := by linarith
  have hg1 : 1 < g := by have : (1:ℝ) < g := by linarith
                         exact_mod_cast this
  let X : ℕ → ℕ := fun i => X₀*g^i
  have hXs : ∀ i, X (i+1) = X i*g := fun i => by simp only [X]; ring
  have hXm : Monotone X := monotone_nat_of_le_succ fun i => by
    rw [hXs]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hXp : ∀ i, 0 < X i := fun i => by positivity
  set P : ℕ → Prop := fun Y => ∃ j, B ≤ V (T.x j) Y with hP
  -- one interval
  have one : ∀ i, 1/2 ≤ ∑ Y ∈ (Ico (X i) (X (i+1))).filter P, 1/(Y:ℝ) := fun i => by
    obtain ⟨Y, a1, a2, j, -, a4⟩ := window T hR2 (X := X i) (by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast hXm (Nat.zero_le i) |>.trans' (by simp [X, hX0]))
    rw [hLL] at a4
    have hY : 0 < Y := (hXp i).trans_le a1
    have hY' : (0:ℝ) < Y := by exact_mod_cast hY
    have hsub : Icc Y (2*Y) ⊆ (Ico (X i) (X (i+1))).filter P := fun Z hZ => by
      have hZ := mem_Icc.1 hZ
      refine mem_filter.2 ⟨mem_Ico.2 ⟨a1.trans hZ.1, ?_⟩, j, ?_⟩
      · have hXi : (0:ℝ) < X i := by exact_mod_cast hXp i
        have : ((2*Y:ℕ):ℝ) < X (i+1) := by
          rw [hXs]; push_cast
          nlinarith
        have : 2*Y < X (i+1) := by exact_mod_cast this
        omega
      · have h1 := mul_Vr_mono (hr (T.x j)) hZ.1
        have hZr : (Z:ℝ) ≤ 2*Y := by exact_mod_cast hZ.2
        have hZ0 : (0:ℝ) < Z := by exact_mod_cast hY.trans_le hZ.1
        have h2 : (Z:ℝ)*B' ≤ Z*V (T.x j) Z := by
          refine le_trans ?_ h1
          have h3 : 2*B' ≤ Vr Y (hr (T.x j)) := by
            have : V (T.x j) Y = Vr Y (hr (T.x j)) := rfl
            linarith
          calc (Z:ℝ)*B' ≤ 2*Y*B' := by gcongr
            _ = Y*(2*B') := by ring
            _ ≤ _ := by gcongr
        exact (le_max_left _ _).trans (le_of_mul_le_mul_left h2 hZ0)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    calc (1:ℝ)/2 ≤ ∑ _Z ∈ Icc Y (2*Y), 1/((2*Y:ℕ):ℝ) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.cast_sub (by omega)]
          push_cast
          rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      _ ≤ _ := sum_le_sum fun Z hZ => by
          have hZ := mem_Icc.1 hZ
          have hZ0 : (0:ℝ) < Z := by exact_mod_cast hY.trans_le hZ.1
          have : (Z:ℝ) ≤ ((2*Y:ℕ):ℝ) := by exact_mod_cast hZ.2
          gcongr
  have many : ∀ n : ℕ, (n:ℝ)/2 ≤ ∑ Y ∈ (Ico (X 0) (X n)).filter P, 1/(Y:ℝ) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := one n
      rw [sum_filter] at this ih ⊢
      rw [← sum_Ico_consecutive _ (hXm (Nat.zero_le n)) (hXm (Nat.le_succ n))]
      push_cast; linarith
  set C := 1 + log X₀ + 2*log g with hC
  have l0 : 0 ≤ log (X₀:ℝ) := log_natCast_nonneg _
  have l1 : 0 ≤ log (g:ℝ) := log_natCast_nonneg _
  have hC0 : 0 < C := by linarith
  refine ⟨1/(2*C), by positivity, X 1, fun N hN => ?_⟩
  obtain ⟨n, n1, n2⟩ : ∃ n, X n ≤ N ∧ N < X (n+1) := by
    have hex : ∃ n, N < X n := ⟨N, by
      have : N < g^N := Nat.lt_pow_self hg1
      exact this.trans_le (Nat.le_mul_of_pos_left _ hX00)⟩
    have hs := Nat.find_spec hex
    obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n+1 := Nat.exists_eq_succ_of_ne_zero fun h => by
      rw [h] at hs; have := hXm (Nat.zero_le 1); omega
    rw [hn] at hs
    exact ⟨n, not_lt.1 (Nat.find_min hex (by omega)), hs⟩
  have hn1 : 1 ≤ n := by
    by_contra h
    have : n+1 = 1 := by omega
    rw [this] at n2; omega
  have hn1r : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hN0 : 0 < N := (hXp n).trans_le n1
  have h1 : (n:ℝ)/2 ≤ good T B N := (many n).trans
    (sum_le_sum_of_subset_of_nonneg (fun Y hY => by
      obtain ⟨h, h'⟩ := mem_filter.1 hY
      have h := mem_Ico.1 h
      have := hXp 0
      exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, h'⟩) fun _ _ _ => by positivity)
  have h2 : Hn N ≤ n*C := by
    refine (Hn_le N).trans ?_
    have : log (N:ℝ) ≤ log X₀ + (n+1)*log g := by
      calc log (N:ℝ) ≤ log ((X (n+1):ℕ):ℝ) :=
            log_le_log (by exact_mod_cast hN0) (by exact_mod_cast n2.le)
        _ = _ := by
            simp only [X]; push_cast
            rw [log_mul (by positivity) (by positivity), log_pow]; push_cast; ring
    rw [hC]; nlinarith
  refine le_trans ?_ h1
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

/-! ### One site law -/

/-- The variance of `h` when `y < N` has probability `1/((y+1) H_N)`. -/
noncomputable def Vsite (w : ℕ → Bool) (N : ℕ) : ℝ :=
  (∑ y ∈ range N, (hr w y - (∑ z ∈ range N, hr w z/((z:ℝ)+1))/Hn N)^2/((y:ℝ)+1))/Hn N

/-- The weights are those of a probability. -/
lemma site_total (N : ℕ) : ∑ y ∈ range N, 1/((y:ℝ)+1) = Hn N := by
  induction N with
  | zero => simp [Hn]
  | succ N ih => rw [sum_range_succ, ih, Hn, Hn, sum_Icc_succ_top (by omega)]; push_cast; rfl

lemma tail_sq (y n : ℕ) :
    ∑ Y ∈ Ico (y+1) (y+2+n), 1/(Y:ℝ)^2 ≤ 1/((y:ℝ)+1)^2 + 1/((y:ℝ)+1) - 1/((y:ℝ)+1+n) := by
  have hy : (0:ℝ) ≤ y := Nat.cast_nonneg _
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    rw [← add_assoc, sum_Ico_succ_top (by omega)]
    have : 1/((y+2+n:ℕ):ℝ)^2 ≤ 1/((y:ℝ)+1+n) - 1/((y:ℝ)+1+((n+1:ℕ):ℝ)) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma tail_le (y N : ℕ) : ∑ Y ∈ (Icc 1 N).filter (fun Y => y < Y), 1/(Y:ℝ)^2 ≤ 2/((y:ℝ)+1) := by
  have hy : (0:ℝ) ≤ y := Nat.cast_nonneg _
  refine (sum_le_sum_of_subset_of_nonneg (t := Ico (y+1) (y+2+N)) (fun Y hY => ?_)
    fun _ _ _ => by positivity).trans ((tail_sq y N).trans ?_)
  · obtain ⟨h, h'⟩ := mem_filter.1 hY
    have h := mem_Icc.1 h
    exact mem_Ico.2 ⟨h', by omega⟩
  · have h1 : 1/((y:ℝ)+1)^2 ≤ 1/((y:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h2 : (0:ℝ) ≤ 1/((y:ℝ)+1+N) := by positivity
    have : 2/((y:ℝ)+1) = 1/((y:ℝ)+1)+1/((y:ℝ)+1) := by ring
    linarith

/-- The change of law of Corollary 3(d), for every constant. -/
lemma site_ge (w : ℕ → Bool) (c : ℝ) (N : ℕ) :
    ∑ Y ∈ Icc 1 N, V w Y/Y ≤ 2*∑ y ∈ range N, (hr w y - c)^2/((y:ℝ)+1) := by
  have h1 : ∀ Y ∈ Icc 1 N, V w Y/Y ≤
      ∑ y ∈ range N, if y < Y then (hr w y - c)^2*(1/(Y:ℝ)^2) else 0 := fun Y hY => by
    have hY := mem_Icc.1 hY
    have hY0 : (0:ℝ) < Y := by exact_mod_cast hY.1
    have := mul_Vr_le Y (hr w) c
    rw [← sum_filter]
    have e : (range N).filter (fun y => y < Y) = range Y := by ext y; simp; omega
    rw [e, ← sum_mul, mul_one_div, div_le_div_iff₀ hY0 (by positivity)]
    calc V w Y*(Y:ℝ)^2 = Y*Vr Y (hr w)*Y := by rw [V]; ring
      _ ≤ _ := by gcongr
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_filter, ← mul_sum]
  calc _ ≤ (hr w y - c)^2*(2/((y:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (tail_le y N) (sq_nonneg _)
    _ = _ := by ring

lemma Vsite_ge (w : ℕ → Bool) (N : ℕ) : (∑ Y ∈ Icc 1 N, V w Y/Y)/Hn N ≤ 2*Vsite w N := by
  have : 0 ≤ Hn N := sum_nonneg fun _ _ => by positivity
  rw [Vsite, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (site_ge w _ N) this

/-! ### The Kolakoski sequence -/

/-- **Theorem 1.** -/
theorem theorem_one {N : ℕ} (hN : 2 ≤ N) :
    LL2 N/30000 ≤ (1/Hn N)*∑ Y ∈ Icc 1 N, V k Y/Y := by
  have h := average kTow hN (G := V k) fun Y _ _ j _ => le_rfl
  have hH := Hn_pos (show 1 ≤ N by omega)
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hH]; linarith

/-- **Theorem 2.** The assumption `K ≥ 1000 J` of the note is not needed for the first bound. -/
theorem theorem_two {s u₀ K M₀ : ℕ} (hs : 1 ≤ s) (hu : 700*s ≤ 4^u₀)
    (hM : 16*4^(64*(128^(s-1)*u₀)) ≤ M₀) :
    0.999*s*K/2048 ≤ ∑ l ∈ range (K+64*(128^(s-1)*u₀)), V k (P^[l] M₀) ∧
      (1000*(64*(128^(s-1)*u₀)) ≤ K →
        (s:ℝ)/2053 ≤ mn (K+64*(128^(s-1)*u₀)) fun l => V k (P^[l] M₀)) := by
  have h1 := four kTow (K := K) hs hu hM
  have h2 := fun hK => four_mean kTow (K := K) hs hu hK hM
  simp only [kTow_F] at h1 h2
  exact ⟨h1, h2⟩

/-- **Corollary 3(a).** -/
theorem corollary_a {N : ℕ} (hN : 2 ≤ N) : ∃ Y, 1 ≤ Y ∧ Y ≤ N ∧ LL2 N/15000 ≤ V k Y := by
  obtain ⟨Y, h1, h2, _, -, h3⟩ := maximum kTow hN
  exact ⟨Y, h1, h2, h3⟩

/-- **Corollary 3(b).** -/
theorem corollary_b {R : ℝ} {X : ℕ} (hR : 2 ≤ R) (hX : 16*R^((1:ℝ)/500) ≤ X) :
    ∃ Y : ℕ, X ≤ Y ∧ (Y:ℝ) ≤ X*R ∧ LL2 R/14700 ≤ V k Y := by
  obtain ⟨Y, h1, h2, _, -, h3⟩ := window kTow hR hX
  exact ⟨Y, h1, h2, h3⟩

/-- **Corollary 3(b)**, second sentence. -/
theorem corollary_b' {X : ℕ} (hX : 17 ≤ X) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ Y : ℕ, X ≤ Y ∧ (Y:ℝ) ≤ X*2^((logb 2 X)^δ) ∧ δ*LL2 X/14700 ≤ V k Y := by
  obtain ⟨Y, h1, h2, _, -, h3⟩ := window_delta kTow hX hδ hδ1
  exact ⟨Y, h1, h2, h3⟩

open Classical in
/-- **Corollary 3(c).** -/
theorem corollary_c (B : ℝ) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c*Hn N ≤ ∑ Y ∈ (Icc 1 N).filter (fun Y => B ≤ V k Y), 1/(Y:ℝ) := by
  obtain ⟨c, h0, N₀, h⟩ := log_density kTow B
  refine ⟨c, h0, N₀, fun N hN => (h N hN).trans_eq ?_⟩
  rw [good]
  exact sum_congr (filter_congr fun Y _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩) fun _ _ => rfl

/-- **Corollary 3(d).** -/
theorem corollary_d {N : ℕ} (hN : 2 ≤ N) : LL2 N/60000 ≤ Vsite k N := by
  have h1 := theorem_one hN
  have h2 := Vsite_ge k N
  rw [one_div, ← div_eq_inv_mul] at h1
  linarith

/-! ### Periodic towers -/

section per
variable {p : ℕ} [NeZero p] {x : ZMod p → ℕ → Bool}

/-- The largest variance of a row. -/
noncomputable def W (x : ZMod p → ℕ → Bool) (Y : ℕ) : ℝ :=
  univ.sup' univ_nonempty fun a => V (x a) Y

lemma le_W (a : ZMod p) (Y : ℕ) : V (x a) Y ≤ W x Y := le_sup' (fun a => V (x a) Y) (mem_univ a)

lemma W_eq (Y : ℕ) : ∃ a, W x Y = V (x a) Y := by
  obtain ⟨a, -, h⟩ := exists_mem_eq_sup' (s := (univ : Finset (ZMod p))) univ_nonempty
    fun a => V (x a) Y
  exact ⟨a, h⟩

lemma W_le_sum (Y : ℕ) : W x Y ≤ ∑ a, V (x a) Y := by
  obtain ⟨a, h⟩ := W_eq (x := x) Y
  rw [h]; exact single_le_sum (f := fun a => V (x a) Y) (fun _ _ => V_nonneg _ _) (mem_univ a)

/-- **Corollary 6(a).** -/
theorem per_a (h : Per p x) {N : ℕ} (hN : 2 ≤ N) :
    LL2 N/30000 ≤ (1/Hn N)*∑ Y ∈ Icc 1 N, W x Y/Y := by
  have h := average h.tow hN (G := W x) fun Y _ _ j _ => le_W _ _
  have hH := Hn_pos (show 1 ≤ N by omega)
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hH]; linarith

/-- The same with the average of the rows: at least `1/p` times the bound. -/
theorem per_mean (h : Per p x) {N : ℕ} (hN : 2 ≤ N) :
    (1/(p:ℝ))*(LL2 N/30000) ≤
      (1/Hn N)*∑ Y ∈ Icc 1 N, ((1/(p:ℝ))*∑ a, V (x a) Y)/Y := by
  have hH := Hn_pos (show 1 ≤ N by omega)
  have h1 := (per_a h hN).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun Y (_ : Y ∈ Icc 1 N) =>
    div_le_div_of_nonneg_right (W_le_sum (x := x) Y) (Nat.cast_nonneg Y)) (by positivity))
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1/(p:ℝ) by positivity)
  refine h2.trans_eq ?_
  simp only [mul_div_assoc]
  rw [← mul_sum]; ring

/-- **Corollary 6(b)**, maximum. -/
theorem per_b_max (h : Per p x) {N : ℕ} (hN : 2 ≤ N) :
    ∃ Y, 1 ≤ Y ∧ Y ≤ N ∧ LL2 N/15000 ≤ W x Y := by
  obtain ⟨Y, h1, h2, j, -, h3⟩ := maximum h.tow hN
  exact ⟨Y, h1, h2, h3.trans (le_W _ _)⟩

/-- **Corollary 6(b)**, windows. -/
theorem per_b_window (h : Per p x) {R : ℝ} {X : ℕ} (hR : 2 ≤ R) (hX : 16*R^((1:ℝ)/500) ≤ X) :
    ∃ Y : ℕ, X ≤ Y ∧ (Y:ℝ) ≤ X*R ∧ LL2 R/14700 ≤ W x Y := by
  obtain ⟨Y, h1, h2, j, -, h3⟩ := window h.tow hR hX
  exact ⟨Y, h1, h2, h3.trans (le_W _ _)⟩

/-- **Corollary 6(b)**, windows `[X, X 2^{(log₂ X)^δ}]`. -/
theorem per_b_window' (h : Per p x) {X : ℕ} (hX : 17 ≤ X) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ Y : ℕ, X ≤ Y ∧ (Y:ℝ) ≤ X*2^((logb 2 X)^δ) ∧ δ*LL2 X/14700 ≤ W x Y := by
  obtain ⟨Y, h1, h2, j, -, h3⟩ := window_delta h.tow hX hδ hδ1
  exact ⟨Y, h1, h2, h3.trans (le_W _ _)⟩

open Classical in
/-- **Corollary 6(b)**, density of good horizons. -/
theorem per_b_density (h : Per p x) (B : ℝ) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c*Hn N ≤ ∑ Y ∈ (Icc 1 N).filter (fun Y => B ≤ W x Y), 1/(Y:ℝ) := by
  obtain ⟨c, h0, N₀, h'⟩ := log_density h.tow B
  refine ⟨c, h0, N₀, fun N hN => (h' N hN).trans ?_⟩
  rw [good]
  refine sum_le_sum_of_subset_of_nonneg (fun Y hY => ?_) fun _ _ _ => by positivity
  obtain ⟨h1, j, h2⟩ := mem_filter.1 hY
  exact mem_filter.2 ⟨h1, h2.trans (le_W _ _)⟩

/-- **Corollary 6(c).** -/
theorem per_c (h : Per p x) {N : ℕ} (hN : 2 ≤ N) : LL2 N/60000 ≤ ∑ a, Vsite (x a) N := by
  have hH := Hn_pos (show 1 ≤ N by omega)
  have h1 := average h.tow hN (G := fun Y => ∑ a, V (x a) Y) fun Y _ _ j _ =>
    (le_W _ _).trans (W_le_sum _)
  have h2 := sum_le_sum fun a (_ : a ∈ (univ : Finset (ZMod p))) => Vsite_ge (x a) N
  rw [← sum_div, ← mul_sum, div_le_iff₀ hH, sum_comm] at h2
  simp only [← sum_div] at h2
  have h3 : Hn N*(LL2 N/60000) ≤ Hn N*∑ a, Vsite (x a) N := by linarith
  exact le_of_mul_le_mul_left h3 hH

end per

/-- **Remark at the end of Section 7**: all rows `j ≤ 2.5 log₂ N` of a tower that is not
periodic. -/
theorem all_rows {N : ℕ} (hN : 2 ≤ N) :
    LL2 N/30000 ≤ (1/Hn N)*∑ Y ∈ Icc 1 N,
      ((range (⌊2.5*logb 2 N⌋₊+1)).sup' nonempty_range_add_one fun j => V (T.x j) Y)/Y := by
  have h := average T hN (G := fun Y =>
    (range (⌊2.5*logb 2 N⌋₊+1)).sup' nonempty_range_add_one fun j => V (T.x j) Y)
    fun Y _ _ j hj => le_sup' (fun j => V (T.x j) Y)
      (mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hj)))
  have hH := Hn_pos (show 1 ≤ N by omega)
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hH]; linarith

end Mq
end Kol
