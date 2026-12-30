import TowSix
import CpMean
import EsFin
import MhThm

/-! # One ray of the Kolakoski recursion: U_∞ and the ergodic components

`results/measures/one-ray`, Theorem 6(b), second part: U_∞ is the mean of (2b(ξ)-3)² over the ergodic components ξ of
the law ν on two-sided words. Here `freq ξ` is the frequency of the letter 2, so 2b(ξ)-3 = 2·freq ξ-1. -/
namespace Kol.Tow
open Kol.TT Kol.TZ Kol.FG Kol.FL Filter Topology MeasureTheory
open Kol.DZ.Ray (Sg ES Sg_add)
variable {η : Law}

lemma sum_KS_Sg (n : ℕ) (f : List Bool → ℝ) :
    ∑ y ∈ KS n, f y = Sg n (fun ts => f (true :: ts)) + Sg n (fun ts => f (false :: ts)) := by
  induction n generalizing f with
  | zero =>
    have : KS 0 = {[true], [false]} := by decide
    rw [this, Finset.sum_pair (by decide)]; rfl
  | succ n ih =>
    rw [Es.sum_KS_cons, ih, Sg_add, Sg_add, Sg, Sg]; ring

/-- The mean square bias of the tile of age n around 0. -/
noncomputable def Tq (n : ℕ) (η : Law) : ℝ := ∑ y ∈ KS n, eK y ^ 2 * η.real {x | kz n x = y}

theorem Tq_nu (n : ℕ) : Tq n nu = Um n := by
  have e : Tq n nu = ∑ y ∈ KS n, sqb (Wty y) / (2 * 3 ^ n) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [nu_kz hy, HH, sqb_eq, bias, eK, Lty]; ring
  rw [e, ← Finset.sum_div, sum_KS_Sg, Um]; rfl

lemma Tq_int (g : Gd η) (n : ℕ) : Tq n η = ∫ x, eK (kz n x) ^ 2 ∂η := by
  have := MX.prob g.1
  have h : (fun x => eK (kz n x) ^ 2) =
      fun x => ∑ y ∈ KS n, {x | kz n x = y}.indicator (fun _ => eK y ^ 2) x := by
    funext x
    rw [Finset.sum_eq_single_of_mem (kz n x) (kz_mem_KS n x)]
    · rw [Set.indicator_of_mem]; rfl
    · intro y _ hy; exact Set.indicator_of_notMem (fun h : kz n x = y => hy h.symm) _
  rw [h, integral_finsetSum _ fun y _ => (integrable_const _).indicator (measurableSet_kz_eq n y), Tq]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_indicator_const _ (measurableSet_kz_eq n y), smul_eq_mul, mul_comm]

/-- The letter 2 at the origin. -/
def tw (x : ℤ → Bool) : ℝ := if x 0 then 1 else 0

lemma measurable_tw : Measurable tw :=
  (measurable_of_countable fun c : Bool => if c then (1 : ℝ) else 0).comp (measurable_pi_apply 0)

lemma int_tw (g : Gd η) : ∫ x, tw x ∂η = freq η := by
  have := MX.prob g.1
  have h : tw = {x : ℤ → Bool | x 0 = true}.indicator fun _ => 1 := by
    funext x; by_cases h : x 0 = true <;> simp [tw, h]
  rw [h, integral_indicator_const _ (measurableSet_letter true), smul_eq_mul, mul_one, freq]

lemma avg_tw (m : ℕ) {x : ℤ → Bool} (hx : x ∈ Xs) : eK (kz m x) = 2 * tileAvg m tw x - 1 := by
  have hL := (ln_pos m hx).ne'
  have e : ∀ y, sl y = 2 * tw y - 1 := fun y => by unfold sl tw; split_ifs <;> norm_num
  rw [eK_kz m hx, tileAvg, tileAvg]
  simp only [e]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_tile m hx, ← Finset.mul_sum]
  field_simp

/-- **The bias of the tile around 0 converges in mean** under an ergodic law ξ to 2b(ξ)-3. -/
theorem bias_comp (g : Gd η) : Tendsto (fun m => ∫ x, |eK (kz m x) - (2 * freq η - 1)| ∂η) atTop (𝓝 0) := by
  have h := (tendsto_tavg g.1 g.2 measurable_tw fun x => by unfold tw; split_ifs <;> norm_num).const_mul 2
  rw [mul_zero] at h
  refine h.congr fun m => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_Xs g.1] with x hx
  rw [avg_tw m hx, int_tw g, show 2 * tileAvg m tw x - 1 - (2 * freq η - 1) = 2 * (tileAvg m tw x - freq η) by ring,
    abs_mul, abs_two]

lemma freq_bd (g : Gd η) : |2 * freq η - 1| ≤ 1 := by
  have := MX.prob g.1
  have h0 : 0 ≤ freq η := measureReal_nonneg
  have h1 : freq η ≤ 1 := measureReal_le_one
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem Tq_lim (g : Gd η) : Tendsto (fun n => Tq n η) atTop (𝓝 ((2 * freq η - 1) ^ 2)) := by
  have := MX.prob g.1
  have hb := freq_bd g
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (bias_comp g).const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  have i1 : Integrable (fun x => eK (kz n x) ^ 2) η := Integrable.of_bound
    ((measurable_eK n).pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact eK_sq_le _)
  have i2 : Integrable (fun x => |eK (kz n x) - (2 * freq η - 1)|) η := Integrable.of_bound
    ((measurable_eK n).sub_const _).abs.aestronglyMeasurable 2 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by linarith [abs_eK (kz n x)]))
  have e : Tq n η - (2 * freq η - 1) ^ 2 = ∫ x, (eK (kz n x) ^ 2 - (2 * freq η - 1) ^ 2) ∂η := by
    rw [integral_sub i1 (integrable_const _), Tq_int g, integral_const, probReal_univ, one_smul]
  rw [e, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact integral_mono (i1.sub (integrable_const _)).norm (i2.const_mul 2) fun x =>
    sq_sub_sq_abs_le (abs_eK _) hb

theorem Tq_ex (n : ℕ) : Tq n nu = Ex (Tq n) := by
  have h := (Cp.nice_sum (KS n) (f := fun y η => eK y ^ 2 * η.real {x | kz n x = y}) fun y =>
    ⟨(Cp.nice_real (measurableSet_kz_eq n y)).1.const_mul _, 1, fun η g => by
      have := MX.prob g.1
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul (eK_sq_le y) measureReal_le_one measureReal_nonneg zero_le_one).trans (one_mul _).le⟩).2
  change _ = Ex fun η => ∑ y ∈ KS n, eK y ^ 2 * η.real {x | kz n x = y}
  rw [h, Tq]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Cp.nu_ex (measurableSet_kz_eq n y)]
  exact (integral_const_mul _ _).symm

/-- **Theorem 6(b), last part**: U_∞ is the mean of (2b(ξ)-3)² over the ergodic components ξ of ν. -/
theorem Ui_components : Ui = Ex fun η => (2 * freq η - 1) ^ 2 := by
  refine tendsto_nhds_unique Um_lim ?_
  have h := Cp.ex_lim (f := Tq) (g := fun η => (2 * freq η - 1) ^ 2) (C := 1)
    (fun n => Finset.measurable_fun_sum _ fun y _ => (Cp.nice_real (measurableSet_kz_eq n y)).1.const_mul _)
    (fun n η g => ?_) (kp_good.mono fun ω g => Tq_lim g)
  · exact h.congr fun n => by rw [← Tq_ex, Tq_nu]
  · have := MX.prob g.1
    rw [Tq_int g, abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
    calc _ ≤ ∫ _x, (1 : ℝ) ∂η := integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
          (integrable_const _) (ae_of_all _ fun x => eK_sq_le _)
      _ = 1 := by simp

/-- **Theorem 6(b)**: U_∞ = 0 if ν is ergodic. -/
theorem Ui_of_ergodic (h : Ergodic (zsh 1) nu) : Ui = 0 := by
  rw [Ui_components, Ex, ← integral_zero (ℤ → Bool) ℝ (μ := nu)]
  refine integral_congr_ae ?_
  filter_upwards [cmp_of_ergodic nu_mem h] with ω a
  have e : Kp ω = nu := a
  rw [e, freq, Mh.letter_half]; norm_num

end Kol.Tow
