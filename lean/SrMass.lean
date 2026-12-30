import SrTwos

/-! short-returns, Section 3: the components of Dekking's law and Lemma C. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl Dz_cpl)
variable {ξ θ : Law} {φ : (ℤ → Bool) → Bool}

/-- The indicator of the laws on which φ has no transfer. -/
noncomputable def nt (φ : (ℤ → Bool) → Bool) : Law → ℝ := (Cs φ)ᶜ.indicator fun _ => 1

lemma nice_nt (h : Measurable φ) : Nice (nt φ) := nice_ind (meas_Cs h).compl
open Classical in
lemma nt_val (h : Measurable φ) (g : Gd ξ) : nt φ ξ = if Cob ξ φ then 0 else 1 := by
  unfold nt
  by_cases c : Cob ξ φ
  · rw [ite_eq_left c,indicator_of_notMem (s := (Cs φ)ᶜ) fun k => absurd ((mem_Cs h g).2 c) k]
  · rw [ite_eq_right c,indicator_of_mem (s := (Cs φ)ᶜ) fun k => c ((mem_Cs h g).1 k)]

/-- The mass of the components on which φ has no transfer. -/
lemma ex_nt (h : Measurable φ) : Ex (nt φ) = nu.real {ω | ¬ Cob (Kp ω) φ} := by
  classical
  have m : MeasurableSet {ω | Kp ω ∈ (Cs φ)ᶜ} := measurable_Kp (meas_Cs h).compl
  have e : ({ω | ¬ Cob (Kp ω) φ} : Set (ℤ → Bool)) =ᵐ[nu] {ω | Kp ω ∈ (Cs φ)ᶜ} := by
    filter_upwards [kp_good] with ω g
    change ¬ Cob (Kp ω) φ ↔ ¬ Kp ω ∈ Cs φ
    rw [mem_Cs h g]
  rw [measureReal_congr e,← integral_indicator_one m]
  rfl

/-- (C2): 𝔟 is the mass of the components whose derivative is free. -/
theorem bal_eq : bal = Ex fun η => nt neg (Palm η) := by
  classical
  have b := ex_sub (Nice.con 1) Dk.nice_ub
  rw [ex_con,Dk.ex_ub] at b
  rw [show bal = 1-(1-bal) by ring,← b]
  refine ex_congr fun η g => ?_
  rw [Dk.ub_val g,nt_val measurable_neg g.palm,← locked_iff]
  by_cases c : η.map cpl = η
  · rw [ite_eq_left c,ite_eq_right ((lemma1_3 g.1 g.2).1 c),sub_zero]
  · rw [ite_eq_right c,ite_eq_left (not_not.1 fun k => c ((lemma1_3 g.1 g.2).2 k)),sub_self]

/-- (C2): 𝔟 is the mean of e(θ)/q over the free components. -/
theorem c_two : bal = 2/3*Ex fun η => nt neg η*mb η := by
  rw [bal_eq,ex_weight (nice_nt measurable_neg).1]

/-- 𝔟 is also the mass of the free components. -/
theorem bal_free_mass : bal = nu.real {ω | ¬ Locked (Kp ω)} := by
  classical
  simp only [locked_iff]
  rw [← ex_nt measurable_neg,bal_eq]
  refine ex_symN (nice_nt measurable_neg) fun η g => ?_
  rw [nt_val measurable_neg g,nt_val measurable_neg g.cpl]
  simp only [cpl_neg]

/-- (3.1): a function of the components, averaged over the lifts of θ. `Ψ θ` is the mean of `Φ`
over the lift or the two lifts of θ. -/
theorem three_one {Φ Ψ : Law → ℝ} (h : Nice Φ) (k : Measurable Ψ)
    (e : ∀ η, Gd η → Ψ (Palm η) = (Φ η+Φ (η.map cpl))/2) :
    Ex Φ = 2/3*Ex fun θ => Ψ θ*mb θ := by
  have n : Nice fun η => Φ (η.map cpl) := ⟨h.1.comp measurable_mapcpl,by
    obtain ⟨C,hC⟩ := h.2
    exact ⟨C,fun η g => hC _ g.cpl⟩⟩
  have a : Ex (fun η => Ψ (Palm η)) = Ex fun η => 1/2*(Φ η+Φ (η.map cpl)) :=
    ex_congr fun η g => by rw [e η g]; ring
  rw [← ex_weight k,a,ex_mulc,ex_add h n,ex_cpl h.1]
  ring

/-- (C1): the mean over the derivatives has the density e(θ)/q. -/
theorem c_one {Φ : Law → ℝ} (h : Measurable Φ) :
    Ex (fun η => Φ (Palm η)) = Ex fun θ => mb θ/(3/2)*Φ θ := by
  rw [ex_weight h,← ex_mulc]
  exact ex_congr fun η _ => by ring

/-- If 𝔟 = 0, almost every component has only locked repeated lifts. -/
theorem low_ae (h : bal = 0) : ∀ᵐ ω ∂nu, Low (Kp ω) := by
  have l : ∀ᵐ ω ∂nu, Locked (Kp ω) := by
    rw [bal_free_mass] at h
    exact ae_iff.2 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h)
  have m := measurableSet_Dc measurable_neg
  have z : nu (Dc neg)ᶜ = 0 := by
    have a : nu.bind (cK nu) (Dc neg)ᶜ = nu (Dc neg)ᶜ := by rw [bind_cK]
    rw [← a,Measure.bind_apply m.compl (cK nu).aemeasurable,
      lintegral_eq_zero_iff ((cK nu).measurable_coe m.compl)]
    filter_upwards [l,kp_good] with ω a g
    have := MX.prob g.1
    exact dc_one g.2 (locked_iff.1 a)
  filter_upwards [lift_null m.compl z] with ω a k η g e
  have := MX.prob g.1
  have b := a k η g.1 e
  rw [compl_compl] at b
  exact locked_iff.2 ((dc_iff measurable_neg g.2).2 b)

/-- **Lemma C**, first part. -/
theorem lemma_C_a (h : bal = 0) : ∀ᵐ ω ∂nu, Cob (Kp ω) dd := by
  filter_upwards [kp_palm (p := fun η => Low (Palm η)) (kp_palm (low_ae h)),kp_good] with ω a g
    using lemma_B g a

/-- **Lemma C**, second part. -/
theorem lemma_C_b : bal/2 ≤ nu.real {ω | ¬ Cob (Kp ω) dd} := by
  classical
  have n := nice_nt measurable_dd
  have n' : Nice fun η => nt dd (η.map cpl) := ⟨n.1.comp measurable_mapcpl,by
    obtain ⟨C,hC⟩ := n.2
    exact ⟨C,fun η g => hC _ g.cpl⟩⟩
  have a : bal = Ex (nt neg) := by
    rw [ex_nt measurable_neg,bal_free_mass]; simp only [locked_iff]
  have b : Ex (nt neg) ≤ Ex fun η => nt dd η+nt dd (η.map cpl) := by
    refine ex_mono (nice_nt measurable_neg) (n.add n') ?_
    filter_upwards [kp_good] with ω g
    rw [nt_val measurable_neg g,nt_val measurable_dd g,nt_val measurable_dd g.cpl]
    by_cases c : Cob (Kp ω) neg
    · rw [ite_eq_left c]; split_ifs <;> norm_num
    · rw [ite_eq_right c]
      rcases free_dd (fun k => c (locked_iff.1 k)) with d | d
      · rw [ite_eq_right d]; split_ifs <;> norm_num
      · rw [ite_eq_right d]; split_ifs <;> norm_num
  rw [ex_add n n',ex_cpl n.1,← a,ex_nt measurable_dd] at b
  linarith

#print axioms three_one
#print axioms lemma_C_a
#print axioms lemma_C_b
end Kol.Sr
