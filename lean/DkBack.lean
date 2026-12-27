import DkGamma
import FLCor
import KolakoskiCore.DZFair

/-! dekking-law, Corollary 7.5: the information h_back, the balanced mass and the growth constant. -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool} {η : Law}

open Classical in
/-- Φ(ξ) = log(3/(1+ξ[2])) for an unbalanced component, 0 for a balanced one. -/
noncomputable def Phi (η : Law) : ℝ := if η.map cpl = η then 0 else Real.log (3/mb η)

/-- h_back, the mean of Φ over the component of the derived point. -/
noncomputable def hb : ℝ := ∫ y, Phi (Kp y) ∂np

/-- The indicator of the unbalanced laws, in a form that is measurable on all laws. -/
noncomputable def ub : Law → ℝ := {η : Law | Palm η ∈ Cs neg}.indicator fun _ => 1
lemma nice_ub : Nice ub := nice_ind (measurable_Palm (meas_Cs measurable_neg))

lemma bal_iff (g : Gd η) : η.map cpl = η ↔ ¬ Palm η ∈ Cs neg := by
  rw [mem_Cs measurable_neg g.palm,← locked_iff]
  exact lemma1_3 g.1 g.2
open Classical in
lemma ub_val (g : Gd η) : ub η = if η.map cpl = η then 0 else 1 := by
  by_cases c : η.map cpl = η
  · rw [ite_eq_left c]; exact indicator_of_notMem (s := {η : Law | Palm η ∈ Cs neg}) ((bal_iff g).1 c) fun _ => (1:ℝ)
  · rw [ite_eq_right c]
    exact indicator_of_mem (s := {η : Law | Palm η ∈ Cs neg})
      (not_not.1 fun h => c ((bal_iff g).2 h)) fun _ => (1:ℝ)

lemma ub_cpl (g : Gd η) : ub (η.map cpl) = ub η := by
  classical
  rw [ub_val g,ub_val g.cpl]
  have : (η.map cpl).map cpl = η.map cpl ↔ η.map cpl = η := by
    rw [Measure.map_map measurable_cpl' measurable_cpl']
    have : cpl ∘ cpl = (id : (ℤ → Bool) → ℤ → Bool) := by funext x; exact Kol.OM.cpl_cpl x
    rw [this,Measure.map_id]
    exact eq_comm
  by_cases c : η.map cpl = η <;> simp [this,c]

theorem ex_ub : Ex ub = 1-bal := by
  classical
  let T : Set (ℤ → Bool) := {ω | ¬ Palm (Kp ω) ∈ Cs neg}
  have m : MeasurableSet T :=
    (measurable_Kp (measurable_Palm (meas_Cs measurable_neg))).compl
  have e : ({ω | (Kp ω).map cpl = Kp ω} : Set (ℤ → Bool)) =ᵐ[nu] T := by
    filter_upwards [kp_good] with ω g using bal_iff g
  have : bal = Ex fun η => 1-ub η := by
    unfold bal
    rw [measureReal_congr e,← integral_indicator_one m]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    by_cases c : Palm (Kp ω) ∈ Cs neg
    · have a : ω ∉ T := fun k => k c
      have b : ub (Kp ω) = 1 := indicator_of_mem (show Kp ω ∈ {η : Law | Palm η ∈ Cs neg} from c) _
      simp [a,b]
    · have a : ω ∈ T := c
      have b : ub (Kp ω) = 0 := indicator_of_notMem (show Kp ω ∉ {η : Law | Palm η ∈ Cs neg} from c) _
      simp [a,b]
  rw [this,ex_sub (.con 1) nice_ub,ex_con]; ring

lemma bal_mean (g : Gd η) (c : η.map cpl = η) : mb η = 3/2 := by
  have := mb_cpl g.1
  rw [c] at this; linarith

/-- A tame version of Φ. -/
noncomputable def Ph (η : Law) : ℝ := ub η*(Real.log 3-Real.log (mb η))
lemma nice_Ph : Nice Ph := nice_ub.mul ((Nice.con _).sub nice_log)
lemma phi_eq (g : Gd η) : Phi η = Ph η := by
  classical
  have := mb_bounds g.1
  unfold Phi Ph
  rw [ub_val g]
  by_cases c : η.map cpl = η
  · simp [c]
  · simp only [c,ite_false,one_mul]
    exact Real.log_div (by norm_num) (by linarith)

lemma np_ac : np ≪ nu := by
  rw [np_eq]
  exact Measure.AbsolutelyContinuous.add_left
    (Measure.smul_absolutelyContinuous) (Measure.smul_absolutelyContinuous.trans
      Measure.restrict_le_self.absolutelyContinuous)
lemma kp_good' : ∀ᵐ y ∂np, Gd (Kp y) := np_ac.ae_le kp_good

theorem hb_eq : hb = 2/3*Ex fun η => Ph η*mb η := by
  rw [← np_comp nice_Ph]
  exact integral_congr_ae (kp_good'.mono fun y g => phi_eq g)

lemma ex_mulc' {Φ : Law → ℝ} (c : ℝ) : Ex (fun η => c*Φ η) = c*Ex Φ := integral_const_mul _ _

/-- **Corollary 7.5, (7.2)**: log 3 − γ = h_back + 𝔟 log 2. -/
theorem dimension_identity : Real.log 3-gam = hb+bal*Real.log 2 := by
  classical
  have e : Ex (fun η => Ph η*mb η+Real.log (mb η)*mb η) =
      Ex fun η => (Real.log 3*mb η-3/2*Real.log 2)+3/2*Real.log 2*ub η := ex_congr fun η g => by
    unfold Ph
    rw [ub_val g]
    by_cases c : η.map cpl = η
    · rw [bal_mean g c,log_ratio]; simp only [c]; norm_num; ring
    · simp only [c]; norm_num; ring
  rw [ex_add (nice_Ph.mul nice_mb) (nice_log.mul nice_mb),
    ex_add (((Nice.con _).mul nice_mb).sub (.con _)) ((Nice.con _).mul nice_ub),
    ex_sub ((Nice.con _).mul nice_mb) (.con _),ex_mulc',ex_mulc' (Φ := ub),ex_con,ex_mb,ex_ub] at e
  rw [hb_eq,gam_eq]
  linarith

/-- The exponent of a window inside its component (Theorem 7.2). -/
noncomputable def kap : ℝ := (Real.log 3-hb)/gam
theorem kap_eq : kap = 1+bal*Real.log 2/gam := by
  have := dimension_identity
  have p := gam_pos
  unfold kap
  rw [show Real.log 3-hb = gam+bal*Real.log 2 by linarith,add_div,div_self p.ne']

lemma bal_nonneg : 0 ≤ bal := measureReal_nonneg

/-- **Corollary 7.5(a)**. -/
theorem kap_one : (kap = 1 ↔ bal = 0) ∧ (bal = 0 ↔ hb = Real.log 3-gam) := by
  have d := dimension_identity
  have p := gam_pos
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [kap_eq,add_eq_left,div_eq_zero_iff,mul_eq_zero]
    simp [p.ne',l.ne']
  · constructor
    · intro h; rw [h] at d; linarith
    · intro h
      have : bal*Real.log 2 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right l.ne'

/-- **Corollary 7.5(b)**, with the constant of the public note. -/
theorem kap_le (hn : ¬ Ergodic (zsh 1) nu) : bal ≤ 27/67 ∧
    kap ≤ 1+27/67*Real.log 2/Real.log (3/2) ∧ 1+27/67*Real.log 2/Real.log (3/2) < 1.6890 := by
  have b : bal ≤ 27/67 := (theorem_b hn).trans (by norm_num)
  have g := gam_ge
  have p : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have a1 := Real.log_two_lt_d9
  have a2 := Real.log_three_gt_d9
  have q := log_ratio
  refine ⟨b,?_,?_⟩
  · rw [kap_eq]
    have : bal*Real.log 2/gam ≤ 27/67*Real.log 2/Real.log (3/2) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right b l.le) p g
    linarith
  · have : 27/67*Real.log 2/Real.log (3/2) < 0.6890 := by rw [div_lt_iff₀ p]; linarith
    linarith

theorem ergodic_of_bal (h : 27/67 < bal) : Ergodic (zsh 1) nu := by
  by_contra n; exact absurd (kap_le n).1 (not_le.2 h)

/-- **Corollary 7.5(c)**, the value of δ. -/
theorem delta_eq : Real.log 2-(Real.log 3-gam) = (1-bal)*Real.log 2-hb := by
  have := dimension_identity; linarith

/-- **Corollary 7.5(c)**: the mean of (2ξ[2]−1)² is at most 18δ. -/
theorem freq_variance : Ex (fun η => (2*freq η-1)^2) ≤ 18*(Real.log 2-(Real.log 3-gam)) := by
  let ps : Law → ℝ := fun η => (1+uu η)*Real.log (1+uu η)
  have bd : ∀ η, Gd η → |uu η| ≤ 1/9 := fun η g => by
    have := mb_bounds g.1
    unfold uu; rw [abs_le]; constructor <;> linarith
  have np : Nice ps := by
    refine ⟨(measurable_const.add nice_uu.1).mul (measurable_const.add nice_uu.1).log,2,fun η g => ?_⟩
    have a := abs_le.1 (bd η g)
    change |(1+uu η)*Real.log (1+uu η)| ≤ 2
    rw [abs_mul]
    have c := Real.log_le_sub_one_of_pos (show 0 < 1+uu η by linarith)
    have d := Real.one_sub_inv_le_log_of_pos (show 0 < 1+uu η by linarith)
    have e : (1+uu η)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by linarith) (by linarith)
    have f : |Real.log (1+uu η)| ≤ 1 := abs_le.2 ⟨by linarith,by linarith⟩
    have g : |1+uu η| ≤ 2 := abs_le.2 ⟨by linarith,by linarith⟩
    nlinarith [abs_nonneg (Real.log (1+uu η)),abs_nonneg (1+uu η)]
  have sw : Ex (fun η => (1-uu η)*Real.log (1-uu η)) = Ex ps := by
    rw [← ex_cpl np.1]
    refine ex_congr fun η g => ?_
    have : uu (η.map cpl) = -uu η := by unfold uu; rw [mb_cpl g.1]; ring
    simp only [ps]
    rw [this,← sub_eq_add_neg]
  have nq : Nice fun η => 2*(uu η*uu η)-ps η := ((Nice.con 2).mul (nice_uu.mul nice_uu)).sub np
  have k : Ex (fun η => uu η*uu η-ps η) ≤ Ex fun η => (1-uu η)*Real.log (1-uu η) := by
    have n2 : Nice fun η => (1-uu η)*Real.log (1-uu η) := by
      obtain ⟨m,C,hC⟩ := np
      refine ⟨((measurable_const.sub nice_uu.1).mul (measurable_const.sub nice_uu.1).log),C,fun η g => ?_⟩
      have := hC _ g.cpl
      have e : uu (η.map cpl) = -uu η := by unfold uu; rw [mb_cpl g.1]; ring
      simp only [ps] at this
      rwa [e,← sub_eq_add_neg] at this
    refine integral_mono_ae ((nice_uu.mul nice_uu).sub np).int n2.int (kp_good.mono fun ω g => ?_)
    have := DZ.Ray.entropy_ineq (s := uu (Kp ω)) (lt_of_le_of_lt (bd _ g) (by norm_num))
    change uu (Kp ω)*uu (Kp ω)-(1+uu (Kp ω))*Real.log (1+uu (Kp ω)) ≤ _
    nlinarith
  rw [ex_sub (nice_uu.mul nice_uu) np,sw] at k
  have e : Ex (fun η => (2*freq η-1)^2) = 9*Ex fun η => uu η*uu η := by
    rw [← ex_mulc']
    exact ex_congr fun η _ => by unfold uu mb; ring
  have g := gam_excess
  have q := log_ratio
  change _ = Ex ps at g
  rw [e]; linarith

/-- The same mean, with the bound for γ from the frequency certificate. -/
theorem delta_small : 0 ≤ Real.log 2-(Real.log 3-gam) ∧
    Real.log 2-(Real.log 3-gam) ≤ 32/10^8 := by
  have a := gam_le
  have b := gam_ge
  have c := log_ratio
  constructor <;> linarith

/-- The ergodic case of Corollary 7.5. -/
theorem ergodic_case (h : Ergodic (zsh 1) nu) : bal = 1 ∧ hb = 0 ∧ Real.log 3-gam = Real.log 2 ∧
    kap = Real.log 3/Real.log (3/2) := by
  classical
  have b := bal_one h
  have d := dimension_identity
  have c : hb = 0 := by
    unfold hb
    have : (fun y => Phi (Kp y)) =ᵐ[np] fun _ => 0 := np_ac.ae_le (by
      filter_upwards [cmp_of_ergodic nu_mem h] with ω a
      have e : Kp ω = nu := a
      change Phi (Kp ω) = 0
      rw [e,Phi,ite_eq_left nu_cpl])
    rw [integral_congr_ae this]; simp
  rw [b,c,one_mul,zero_add] at d
  refine ⟨b,c,d,?_⟩
  unfold kap
  rw [c,sub_zero,log_ratio]; congr 1; linarith

/-- h_back is the mean of the entropy of the choice between two complementary components. -/
theorem hb_entropy : hb = Ex fun η => ub η*Real.binEntropy (mb η/3) := by
  have n1 := nice_Ph.mul nice_mb
  have a : Ex (fun η => Ph (η.map cpl)*mb (η.map cpl)) = Ex fun η => Ph η*mb η := ex_cpl n1.1
  have m2 : Nice fun η => Ph (η.map cpl)*mb (η.map cpl) := by
    obtain ⟨m,C,hC⟩ := n1
    exact ⟨m.comp measurable_mapcpl,C,fun η g => hC _ g.cpl⟩
  have e : Ex (fun η => ub η*Real.binEntropy (mb η/3)) =
      Ex fun η => (Ph η*mb η+Ph (η.map cpl)*mb (η.map cpl))*3⁻¹ := ex_congr fun η g => by
    have b := mb_bounds g.1
    unfold Ph
    rw [ub_cpl g,mb_cpl g.1,Real.binEntropy,Real.log_inv,Real.log_inv,
      show 1-mb η/3 = (3-mb η)/3 by ring,Real.log_div (by linarith) (by norm_num),
      Real.log_div (by linarith) (by norm_num)]
    ring
  have o (Φ : Law → ℝ) (c : ℝ) : Ex (fun η => Φ η*c) = Ex Φ*c := integral_mul_const _ _
  rw [e,o (fun η => Ph η*mb η+Ph (η.map cpl)*mb (η.map cpl)),ex_add n1 m2,a,hb_eq]; ring

/-- **Corollary 7.4(c)**: the lower bound for h_back in the non-ergodic case. -/
theorem hb_ge (hn : ¬ Ergodic (zsh 1) nu) : 40/67*Real.binEntropy (13/27) ≤ hb := by
  have h0 : 0 ≤ Real.binEntropy (13/27) := Real.binEntropy_nonneg (by norm_num) (by norm_num)
  have k : ∀ t : ℝ, 13/27 ≤ t → t ≤ 1/2 → Real.binEntropy (13/27) ≤ Real.binEntropy t := fun t a b =>
    Real.binEntropy_strictMonoOn.monotoneOn (by norm_num) ⟨by linarith,by norm_num at b ⊢; exact b⟩ a
  have a : Ex (fun η => ub η*Real.binEntropy (13/27)) ≤ hb := by
    rw [hb_entropy]
    have nE : Nice fun η => Real.binEntropy (mb η/3) :=
      ⟨Real.binEntropy_continuous.measurable.comp (measurable_mb.div_const _),Real.log 2,fun η g => by
        have b := mb_bounds g.1
        rw [abs_of_nonneg (Real.binEntropy_nonneg (by linarith) (by linarith))]
        exact Real.binEntropy_le_log_two⟩
    refine integral_mono_ae (nice_ub.mul (.con _)).int (nice_ub.mul nE).int (kp_good.mono fun ω g => ?_)
    classical
    have b := band_all g.1
    have m : mb (Kp ω) = 1+freq (Kp ω) := rfl
    have u : 0 ≤ ub (Kp ω) := by rw [ub_val g]; split_ifs <;> norm_num
    refine mul_le_mul_of_nonneg_left ?_ u
    by_cases c : mb (Kp ω)/3 ≤ 1/2
    · exact k _ (by linarith) c
    · rw [← Real.binEntropy_one_sub (mb (Kp ω)/3)]; exact k _ (by linarith) (by linarith)
  have o (Φ : Law → ℝ) (c : ℝ) : Ex (fun η => Φ η*c) = Ex Φ*c := integral_mul_const _ _
  rw [o ub,ex_ub] at a
  have b := (kap_le hn).1
  nlinarith

theorem hb_number : 0.41340 < 40/67*Real.binEntropy (13/27) := by
  have a := abs_le.1 (Real.abs_log_sub_add_sum_range_le (x := 1/27) (by norm_num [abs_of_pos]) 3)
  have b := abs_le.1 (Real.abs_log_sub_add_sum_range_le (x := -1/27) (by norm_num [abs_of_pos]) 3)
  have l := Real.log_two_gt_d9
  norm_num [Finset.sum_range_succ,abs_of_pos] at a b
  have L {t : ℝ} (ht : t ≠ 0) : Real.log (t/2) = Real.log t-Real.log 2 :=
    Real.log_div ht (by norm_num)
  have c : Real.binEntropy (13/27) = Real.log 2-
      (13/27*Real.log (26/27)+14/27*Real.log (28/27)) := by
    rw [Real.binEntropy,Real.log_inv,Real.log_inv,
      show (13/27:ℝ) = 26/27/2 by norm_num,show (1:ℝ)-26/27/2 = 28/27/2 by norm_num,
      L (t := 26/27) (by norm_num),L (t := 28/27) (by norm_num)]
    ring
  rw [c]
  linarith [a.2,b.2]

end Kol.Dk
#print axioms Kol.Dk.dimension_identity
#print axioms Kol.Dk.kap_one
#print axioms Kol.Dk.kap_le
#print axioms Kol.Dk.freq_variance
#print axioms Kol.Dk.ergodic_case
#print axioms Kol.Dk.hb_ge
#print axioms Kol.Dk.hb_number
