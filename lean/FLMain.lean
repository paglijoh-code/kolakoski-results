import FLBal

/-! free-levels: identity (6b) and Theorem A(b), the bound 81/202. -/
namespace Kol.FL
open Kol.TT Kol.TZ Kol.FG Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
open Kol.DZ.Ray (cpl_MX palm_cpl)
variable {ξ η : Law}

/-- J²1 and J³1 as products of inverse mean letters. -/
noncomputable def j2 (η : Law) : ℝ := j (Palm η)*j η
noncomputable def j3 (η : Law) : ℝ := j2 (Palm η)*j η
/-- The right side of Lemma 4. -/
noncomputable def Bd (η : Law) : ℝ := 1/2*j η-j3 η

lemma nice_j2 : Nice j2 := nice_j.palm.mul nice_j
lemma nice_j3 : Nice j3 := nice_j2.palm.mul nice_j
lemma j2_cpl (g : Gd η) : j2 (η.map cpl) = j2 η := by
  unfold j2; rw [j_cpl g,palm_cpl g.1]
lemma j3_cpl (g : Gd η) : j3 (η.map cpl) = j3 η := by
  unfold j3; rw [j_cpl g,palm_cpl g.1]

lemma Bd_eq (η : Law) : Bd η = 1/(2*mb (Palm η))-
    1/(mb (Palm η)*mb (Palm (Palm η))*mb (Palm (Palm (Palm η)))) := by
  unfold Bd j3 j2 j
  simp only [one_div,mul_inv]; ring

lemma band_Bd (g : Gd η) : |2*mb η-3| ≤ Bd η := by rw [Bd_eq]; exact band_ineq g

/-- The correction from two consecutive types T. -/
noncomputable def Wc : ℝ := 2/3*Ex (fun η => fU η*j2 η)-4/9*Ex (fun η => fU η*j η)

/-- The average of B over the free laws of type A1. -/
theorem average_B (hn : ¬ Ergodic (zsh 1) nu) :
    Ex (fun η => fA false η*Bd η) = bal/54+Wc/2 := by
  have q := eqs hn
  obtain ⟨mP,_,m1,_⟩ := masses hn
  have s1 := ex_A_symm nice_j (fun η g => j_cpl g)
  have s3 := ex_A_symm nice_j3 (fun η g => j3_cpl g)
  -- averages over both free types
  have f1 : Ex (fun η => fA false η*j η)+Ex (fun η => fA true η*j η) = 2/3*bal := by
    rw [← ex_add ((nice_A _).mul nice_j) ((nice_A _).mul nice_j),← mP,← ex_J nice_P.1]
    exact ex_congr' (q.mono fun ω a => by rw [a.2.1]; ring)
  have f3 : Ex (fun η => fA false η*j3 η)+Ex (fun η => fA true η*j3 η) =
      2/3*Ex (fun η => fP η*j2 η) := by
    rw [← ex_add ((nice_A _).mul nice_j3) ((nice_A _).mul nice_j3),
      ← ex_J (nice_P.mul nice_j2).1]
    exact ex_congr' (q.mono fun ω a => by rw [a.2.1]; unfold j3; ring)
  have p2 : Ex (fun η => fP η*j2 η)+Ex (fun η => fU η*j2 η) =
      2/3*(Ex (fun η => fA true η*j η)+Ex (fun η => fT η*j η)) := by
    rw [← ex_add (nice_P.mul nice_j2) (nice_U.mul nice_j2),
      ← ex_add ((nice_A _).mul nice_j) (nice_T.mul nice_j),
      ← ex_J (((nice_A _).mul nice_j).add (nice_T.mul nice_j)).1]
    refine ex_congr' (q.mono fun ω a => ?_)
    have b := a.2.2.1
    unfold j2
    linear_combination (-(j (Palm (Kp ω))*j (Kp ω)))*b
  have t1 : Ex (fun η => fT η*j η) = 2/3*Ex (fA false)+Ex (fun η => fU η*j η) := by
    rw [← ex_J (nice_A false).1,← ex_add ((nice_A _).palm.mul nice_j) (nice_U.mul nice_j)]
    refine ex_congr' (q.mono fun ω a => ?_)
    rw [a.2.2.2]; ring
  have e : Ex (fun η => fA false η*Bd η) =
      1/2*Ex (fun η => fA false η*j η)-Ex (fun η => fA false η*j3 η) := by
    rw [← ex_mulc,← ex_sub ((Nice.con _).mul ((nice_A _).mul nice_j)) ((nice_A _).mul nice_j3)]
    exact ex_congr fun η _ => by unfold Bd; ring
  unfold Wc
  linarith

/-- The correction is at most two thirds of the mass of U. -/
lemma Wc_le : Wc ≤ 2/3*Ex fU := by
  have a : Ex (fun η => fU η*j2 η) ≤ Ex fU := ex_mono (nice_U.mul nice_j2) nice_U
    (kp_good.mono fun ω g => by
      have b := j_bounds g
      have c := j_bounds g.palm
      exact mul_le_of_le_one_right (nonneg_U g) ((mul_le_of_le_one_left b.1.le c.2).trans b.2))
  have b : 0 ≤ Ex (fun η => fU η*j η) := integral_nonneg_of_ae
    (kp_good.mono fun _ g => mul_nonneg (nonneg_U g) (j_bounds g).1.le)
  unfold Wc; linarith

/-- (6b). -/
theorem six_b (hn : ¬ Ergodic (zsh 1) nu) : 1 = 202/81*bal+
    1/3*Ex (fun η => fA false η*(Bd η+(2*mb η-3)))+(Ex fU-Wc/6) := by
  have a := five hn
  have b := average_B hn
  have m := (masses hn).2.2.1
  have nB : Nice Bd := ((Nice.con (1/2)).mul nice_j).sub nice_j3
  have c : Ex (fun η => fA false η*(Bd η+(2*mb η-3))) =
      Ex (fun η => fA false η*Bd η)+(2*Ex (fun η => fA false η*mb η)-3*Ex (fA false)) := by
    rw [← ex_mulc,← ex_mulc,← ex_sub ((Nice.con _).mul ((nice_A _).mul nice_mb))
      ((Nice.con _).mul (nice_A _)),← ex_add ((nice_A _).mul nB)
      (((Nice.con _).mul ((nice_A _).mul nice_mb)).sub ((Nice.con _).mul (nice_A _)))]
    exact ex_congr fun η _ => by ring
  linarith

/-- **Theorem A(b).** If Dekking's law is not ergodic, its balanced components have mass at most
81/202. -/
theorem theorem_b (hn : ¬ Ergodic (zsh 1) nu) : bal ≤ 81/202 := by
  have a := six_b hn
  have b := Wc_le
  have c := tau_nonneg
  have d : 0 ≤ Ex (fun η => fA false η*(Bd η+(2*mb η-3))) := integral_nonneg_of_ae
    (kp_good.mono fun _ g => mul_nonneg (nonneg_A g _) (by
      have := (abs_le.1 (band_Bd g)).1; linarith))
  linarith

/-- Corollary 1(a): the locked components have mass at least 121/202. -/
theorem locked_mass (hn : ¬ Ergodic (zsh 1) nu) : 121/202 ≤ Ex fP+Ex fT := by
  have a := masses hn
  have b := theorem_b hn
  linarith

/-- If Dekking's law is ergodic, the balanced mass is one. -/
theorem bal_one (h : Ergodic (zsh 1) nu) : bal = 1 := by
  unfold bal
  have : ∀ᵐ ω ∂nu, (Kp ω).map cpl = Kp ω := by
    filter_upwards [cmp_of_ergodic nu_mem h] with ω a
    have e : Kp ω = nu := a
    rw [e,nu_cpl]
  have s : nu {ω | (Kp ω).map cpl = Kp ω} = nu univ := measure_congr (eventuallyEqSet_univ.2 this)
  rw [measureReal_def,s,measure_univ]; rfl

/-- A balanced mass above 81/202 makes Dekking's law ergodic. -/
theorem ergodic_of (h : 81/202 < bal) : Ergodic (zsh 1) nu := by
  by_contra n; exact absurd (theorem_b n) (not_le.2 h)

#print axioms average_B
#print axioms six_b
#print axioms theorem_b
#print axioms locked_mass
#print axioms bal_one
end Kol.FL
