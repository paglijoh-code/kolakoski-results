import TdTest
import RunsThm

/-!
# `structure/two-decays`, Section 7: the constants with the computer-assisted density bound, and the comparison

`run` and `test_run` use `native_decide` through the density bound, `test_hand` through one run; `below` is a_t ≤ h_t.
-/
namespace Kol.Td
open Kol Filter Topology
variable {ε : ℝ}

/-- limsup P(N)/N ≤ 1.50005. -/
theorem run : sp^2 ≤ (1.50005:ℝ)^2 := by
  refine pow_le_pow_left₀ (zero_le_one.trans sp_one) (limsup_le_of_le (down fun n => (P_ratio n).1) ?_) 2
  filter_upwards [DS.density_bound (ε := 1/10^6) (by norm_num),eventually_gt_atTop 0] with N hq h
  have hN : (0:ℝ) < N := Nat.cast_pos.2 h
  rw [div_le_iff₀ hN,Hf.P_q h]
  nlinarith [hq.2]

lemma run_star : (0.370:ℝ) < 0.7*(3.44-1.50005^2)/1.50005^2 := by norm_num

/-- a = 0.370-ε gives r ≥ 0.934ε. -/
theorem run_rate (e0 : 0 ≤ ε) (e1 : ε ≤ 0.370) : 0.934*ε ≤ rt (1.50005^2) (0.370-ε) := by
  have p : (0:ℝ) < 1+(0.370-ε)/0.7 := by
    have : 0 ≤ (0.370-ε)/0.7 := div_nonneg (by linarith) (by norm_num)
    linarith
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 3.44/(1.50005^2*(1+(0.370-ε)/0.7)) by positivity)
  rw [inv_div] at h
  refine le_trans ?_ h
  have : (1.50005^2*(1+(0.370-ε)/0.7):ℝ)/3.44 = 1.50005^2*(1.07-ε)/2.408 := by ring
  rw [this,le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ (by norm_num)]
  nlinarith

/-- a_t ≤ h_t. -/
theorem below (t : ℕ) : zn t/en t ≤ Runs.h t := by
  rw [div_le_iff₀ (en_pos t)]
  have h0 : 0 ≤ Runs.h t := le_ls (fun N => (Runs.Q_bdd t N).2) (Frequently.of_forall fun N =>
    div_nonneg (Int.cast_nonneg (by rw [Runs.imbalance]; exact Finset.sum_nonneg fun u _ => sq_nonneg _))
      (Nat.cast_nonneg _))
  have main : ∀ δ : ℝ, 0 < δ → zn t ≤ (Runs.h t+δ)*(en t+δ) := by
    intro δ d0
    refine limsup_le_of_le (down (Q_nn t)) ?_
    filter_upwards [ls_ev (fun N => (Runs.Q_bdd t N).2) (show Runs.h t < Runs.h t+δ by linarith),
      ls_ev (E_one t) (show en t < en t+δ by linarith),eventually_gt_atTop 0] with N h1 h2 hN
    have p : (0:ℝ) < (Runs.Et t N).card := by exact_mod_cast Runs.Et_pos t hN
    rw [div_lt_iff₀ p] at h1
    calc (Runs.Qt t N:ℝ)/(N:ℝ)^2 ≤ (Runs.h t+δ)*(Runs.Et t N).card/(N:ℝ)^2 :=
          div_le_div_of_nonneg_right h1.le (by positivity)
      _ = (Runs.h t+δ)*((Runs.Et t N).card/(N:ℝ)^2) := mul_div_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h2.le (by linarith)
  have lim : Tendsto (fun δ : ℝ => (Runs.h t+δ)*(en t+δ)) (𝓝[>] 0) (𝓝 (Runs.h t*en t)) := by
    have : ContinuousAt (fun δ : ℝ => (Runs.h t+δ)*(en t+δ)) 0 := by fun_prop
    have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall main)

lemma of_en (h : Tendsto en atTop (𝓝 0)) : Tendsto pt atTop (𝓝 0) :=
  squeeze_zero (fun t => le_trans (by positivity) (pt_low t)) (fun t => (seven_one t).2) h

/-- The threshold of `structure/column-match-runs` for h_t gives p_t → 0. -/
theorem test_run (H : liminf Runs.h atTop < 0.43253) : Tendsto pt atTop (𝓝 0) := of_en (Runs.threshold' H)

/-- The smaller threshold, without the density bound (one `native_decide` run in `RunsThm`). -/
theorem test_hand (H : liminf Runs.h atTop < 0.34996) : Tendsto pt atTop (𝓝 0) := of_en (Runs.threshold H)

end Kol.Td
