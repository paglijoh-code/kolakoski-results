import EbFive
import SrFive

/-! equal-types-phases: Theorem 1 and Corollary 2. -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
open Kol.OM (cpl)
variable {x : ℤ → Bool} {η ξ : Law} {q j m n H : ℕ}

/-- The share φ_n(λ) for tiles of every height: the supremum over H ≥ n, which is also the limit. -/
noncomputable def ps (q n : ℕ) (η : Law) : ℝ := ⨆ H, phi q n (n+H) η

/-- The mass B_j(λ) of the ergodic components ξ of λ whose derived law does not have the
eigenvalue e^{2πi/2^j}. -/
noncomputable def BE (j : ℕ) (η : Law) [IsFiniteMeasure η] : ℝ :=
  η.real {ω | ¬ Ev (Palm (cK η ω)) (om j)}

/-- The number β_q(λ) = Σ_{j=2}^q 2^{-(q+1-j)} B_j(λ). -/
noncomputable def beta (q : ℕ) (η : Law) [IsFiniteMeasure η] : ℝ :=
  ∑ j ∈ Finset.Icc 2 q, (1/2:ℝ)^(q+1-j)*BE j η

lemma phi_bounds (h : η ∈ MX) (q : ℕ) (k : n ≤ H) : 0 ≤ phi q n H η ∧ phi q n H η ≤ 1 := by
  have := MX.prob h
  rw [phi_eq h q k]
  have a := integral_nonneg (μ := η) fun x => Dn_nonneg q n H x
  have b := (integral_mono (μ := η) (Dn_int q n H) (integrable_const 1) fun x => Dn_le q n H x).trans_eq
    (by rw [integral_const,probReal_univ,one_smul])
  constructor <;> linarith

lemma ps_bdd (h : η ∈ MX) (q n : ℕ) : BddAbove (range fun H => phi q n (n+H) η) :=
  ⟨1,by rintro _ ⟨H,rfl⟩; exact (phi_bounds h q (by omega)).2⟩

lemma ps_ge (h : η ∈ MX) (q : ℕ) (k : n ≤ H) : phi q n H η ≤ ps q n η := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le k
  exact le_ciSup (ps_bdd h q n) d

/-- **Theorem 1(a)**, the first limit: φ_{n,H} increases to φ_n. -/
theorem ps_lim (h : η ∈ MX) (q n : ℕ) : Tendsto (fun H => phi q n H η) atTop (𝓝 (ps q n η)) := by
  have m : Monotone fun H => phi q n (n+H) η := fun a b l => lemma_M_two h q (by omega) (by omega)
  have := tendsto_atTop_ciSup m (ps_bdd h q n)
  refine (tendsto_add_atTop_iff_nat n).1 (this.congr fun H => ?_)
  rw [add_comm]

/-- **Theorem 1(a)**: φ_n does not increase. -/
theorem ps_anti (h : η ∈ MX) (q : ℕ) (k : n ≤ m) : ps q m η ≤ ps q n η := by
  refine le_of_tendsto_of_tendsto (ps_lim h q m) (ps_lim h q n) ?_
  filter_upwards [eventually_ge_atTop m] with H hH using lemma_M_one h q k hH

lemma ps_bounds (h : η ∈ MX) (q n : ℕ) : 0 ≤ ps q n η ∧ ps q n η ≤ 1 :=
  ⟨(phi_bounds h q le_rfl).1.trans (ps_ge h q le_rfl),
    ciSup_le fun H => (phi_bounds h q (by omega)).2⟩

open Classical in
/-- The value of β_q on an ergodic law. -/
noncomputable def be (q : ℕ) (η : Law) : ℝ :=
  ∑ j ∈ Finset.Icc 2 q, (1/2:ℝ)^(q+1-j)*(if Tf η j then 0 else 1)

open Classical in
lemma be_succ (hq : 1 ≤ q) (η : Law) : be (q+1) η = be q η/2+(if Tf η (q+1) then 0 else 1)/2 := by
  rw [be,Finset.sum_Icc_succ_top (by omega),be,Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have := (Finset.mem_Icc.1 hj).2
    rw [show q+1+1-j = q+1-j+1 by omega,pow_succ]; ring
  · rw [show q+1+1-(q+1) = 1 by omega,pow_one]; ring

lemma be_low (t : Tf η m) : be m η = 0 :=
  Finset.sum_eq_zero fun j hj => by
    rw [ite_eq_left (Tf.down (Finset.mem_Icc.1 hj).2 t),mul_zero]

lemma be_high (hm : 1 ≤ m) (t : Tf η m) (s : ¬ Tf η (m+1)) (d : ℕ) :
    be (m+d) η = 1-(2:ℝ)^m/2^(m+d) := by
  induction d with
  | zero => rw [add_zero,be_low t,div_self (by positivity),sub_self]
  | succ d ih =>
    rw [← add_assoc,be_succ (by omega),ih,ite_eq_right fun a => s (Tf.down (by omega) a),pow_succ]
    ring

/-- The largest transfer. -/
lemma top_tf (hq : 1 ≤ q) (η : Law) : ∃ m, 1 ≤ m ∧ m ≤ q ∧ Tf η m ∧ (m = q ∨ ¬ Tf η (m+1)) := by
  classical
  have a : Tf η (Nat.findGreatest (Tf η) q) := Nat.findGreatest_spec hq (Tf_one η)
  refine ⟨_,Nat.le_findGreatest hq (Tf_one η),Nat.findGreatest_le q,a,?_⟩
  by_contra c
  push Not at c
  have l := Nat.findGreatest_le (P := Tf η) q
  have := Nat.le_findGreatest (P := Tf η) (n := q) (by omega) c.2
  omega

/-- **Section 3**: for an ergodic law φ_n tends to β_q. -/
theorem ergodic_limit (k : Gd η) (hq : 1 ≤ q) : Tendsto (fun n => ps q n η) atTop (𝓝 (be q η)) := by
  obtain ⟨m,m1,mq,t,s⟩ := top_tf hq η
  obtain ⟨g,mg,e⟩ := t.lift mq
  have E : be q η = 1-(2:ℝ)^m/2^q := by
    rcases s with rfl | s
    · rw [be_low t,div_self (by positivity),sub_self]
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le mq
      exact be_high m1 t s d
  rw [E]
  refine (phl_limit k.1 mq mg).congr fun n => ?_
  exact tendsto_nhds_unique (lemma_four k s mg e n) (ps_lim k.1 q n)

section general
variable [IsFiniteMeasure η]

lemma meas_phi (q n H : ℕ) (k : n ≤ H) (h : η ∈ MX) :
    AEStronglyMeasurable (fun ω => phi q n H (cK η ω)) η := by
  have a : StronglyMeasurable fun ω => ∫ x, Dn q n H x ∂cK η ω :=
    (measurable_Dn q n H).stronglyMeasurable.integral_kernel (κ := cK η)
  refine (stronglyMeasurable_const (β := ℝ) (b := 1) |>.sub a).aestronglyMeasurable.congr ?_
  filter_upwards [Sr.good_cK h] with ω g using (phi_eq g.1 q k).symm

lemma phi_mean (h : η ∈ MX) (q : ℕ) (k : n ≤ H) : phi q n H η = ∫ ω, phi q n H (cK η ω) ∂η := by
  have := MX.prob h
  have a : StronglyMeasurable fun ω => ∫ x, Dn q n H x ∂cK η ω :=
    (measurable_Dn q n H).stronglyMeasurable.integral_kernel (κ := cK η)
  have i : Integrable (fun ω => ∫ x, Dn q n H x ∂cK η ω) η := by
    refine .of_bound a.aestronglyMeasurable 1 ?_
    filter_upwards [Sr.good_cK h] with ω g
    have b := phi_bounds g.1 q k
    rw [phi_eq g.1 q k] at b
    rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith
  rw [phi_eq h q k,Sr.mean_comp (Dn_int q n H),integral_congr_ae (g := fun ω => 1-∫ x, Dn q n H x ∂cK η ω)
    ((Sr.good_cK h).mono fun ω g => phi_eq g.1 q k),integral_sub (integrable_const _) i,integral_const,
    probReal_univ,one_smul]

lemma meas_ps (q n : ℕ) (h : η ∈ MX) : AEStronglyMeasurable (fun ω => ps q n (cK η ω)) η := by
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun H ω => phi q n (n+H) (cK η ω))
    (fun H => meas_phi q n (n+H) (by omega) h) ?_
  filter_upwards [Sr.good_cK h] with ω g
  exact ((tendsto_add_atTop_iff_nat n).2 (ps_lim g.1 q n)).congr fun H => by rw [add_comm]

lemma ps_mean (h : η ∈ MX) (q n : ℕ) : ps q n η = ∫ ω, ps q n (cK η ω) ∂η := by
  have := MX.prob h
  have c := (tendsto_add_atTop_iff_nat n).2 (ps_lim h q n)
  refine tendsto_nhds_unique c ?_
  refine (tendsto_integral_of_dominated_convergence (F := fun H ω => phi q n (H+n) (cK η ω)) (fun _ => (1:ℝ))
    (fun H => meas_phi q n (H+n) (by omega) h) (integrable_const _) (fun H => ?_) ?_).congr fun H =>
      (phi_mean h q (by omega)).symm
  · filter_upwards [Sr.good_cK h] with ω g
    have b := phi_bounds g.1 q (show n ≤ H+n by omega)
    rw [Real.norm_eq_abs,abs_of_nonneg b.1]; exact b.2
  · filter_upwards [Sr.good_cK h] with ω g
    exact (tendsto_add_atTop_iff_nat n).2 (ps_lim g.1 q n)

lemma meas_be (hq : 1 ≤ q) (h : η ∈ MX) : AEStronglyMeasurable (fun ω => be q (cK η ω)) η :=
  aestronglyMeasurable_of_tendsto_ae atTop (fun n => meas_ps q n h)
    ((Sr.good_cK h).mono fun _ g => ergodic_limit g hq)

lemma limit_mean (h : η ∈ MX) (hq : 1 ≤ q) :
    Tendsto (fun n => ps q n η) atTop (𝓝 (∫ ω, be q (cK η ω) ∂η)) := by
  have := MX.prob h
  refine (tendsto_integral_of_dominated_convergence (F := fun n ω => ps q n (cK η ω)) (fun _ => (1:ℝ))
    (fun n => meas_ps q n h) (integrable_const _) (fun n => ?_) ?_).congr fun n => (ps_mean h q n).symm
  · filter_upwards [Sr.good_cK h] with ω g
    have b := ps_bounds g.1 q n
    rw [Real.norm_eq_abs,abs_of_nonneg b.1]; exact b.2
  · exact (Sr.good_cK h).mono fun _ g => ergodic_limit g hq

open Classical in
/-- The components without the eigenvalue form a measurable set up to a null set, with mass B_j. -/
lemma BE_int (h : η ∈ MX) (hj : 2 ≤ j) :
    Integrable (fun ω => if Tf (cK η ω) j then (0:ℝ) else 1) η ∧
      ∫ ω, (if Tf (cK η ω) j then (0:ℝ) else 1) ∂η = BE j η := by
  have := MX.prob h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
  have m : AEStronglyMeasurable (fun ω => if Tf (cK η ω) (i+1) then (0:ℝ) else 1) η := by
    refine (((meas_be (q := i+1) (by omega) h).const_mul 2).sub (meas_be (q := i) (by omega) h)).congr
      (.of_forall fun ω => ?_)
    change 2*be (i+1) (cK η ω)-be i (cK η ω) = _
    rw [be_succ (by omega)]; ring
  have I : Integrable (fun ω => if Tf (cK η ω) (i+1) then (0:ℝ) else 1) η :=
    .of_bound m 1 (.of_forall fun ω => by split_ifs <;> norm_num)
  refine ⟨I,?_⟩
  have n : NullMeasurableSet {ω | ¬ Tf (cK η ω) (i+1)} η := by
    have := m.aemeasurable.nullMeasurable (measurableSet_singleton (1:ℝ))
    refine this.congr (.of_forall fun ω => ?_)
    change ((if Tf (cK η ω) (i+1) then (0:ℝ) else 1) = 1) ↔ ¬ Tf (cK η ω) (i+1)
    by_cases c : Tf (cK η ω) (i+1) <;> simp [c]
  rw [BE,measureReal_congr (t := {ω | ¬ Tf (cK η ω) (i+1)}) (by
    filter_upwards [Sr.good_cK h] with ω g
    exact not_congr (lemma_five g hj).symm)]
  rw [← setIntegral_one_eq_measureReal,← integral_indicator₀ n]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  rw [indicator_apply]
  change _ = if ¬ Tf (cK η ω) (i+1) then (1:ℝ) else 0
  by_cases c : Tf (cK η ω) (i+1) <;> simp [c]

/-- **Theorem 1(a)**: φ_n(λ) → β_q(λ), for every law λ. -/
theorem theorem_one_a (h : η ∈ MX) (hq : 1 ≤ q) : Tendsto (fun n => ps q n η) atTop (𝓝 (beta q η)) := by
  classical
  have e : ∫ ω, be q (cK η ω) ∂η = beta q η := by
    unfold be
    rw [integral_finsetSum _ fun j hj => (BE_int h (Finset.mem_Icc.1 hj).1).1.const_mul _]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_const_mul,(BE_int h (Finset.mem_Icc.1 hj).1).2]
  rw [← e]; exact limit_mean h hq

/-- φ_n(λ) ≥ β_q(λ) for every n. -/
theorem ps_ge_beta (h : η ∈ MX) (hq : 1 ≤ q) (n : ℕ) : beta q η ≤ ps q n η :=
  le_of_tendsto (theorem_one_a h hq) ((eventually_ge_atTop n).mono fun _ k => ps_anti h q k)

end general

/-- The derived law of a balanced ergodic law has none of the eigenvalues e^{2πi/2^j}, j ≥ 1. -/
theorem balanced_no_ev (k : Gd ξ) (b : ξ.map cpl = ξ) (hj : 1 ≤ j) : ¬ Ev (Palm ξ) (om j) :=
  free_no_ev k.palm ((lemma1_3 k.1 k.2).1 b) hj

lemma weights (hq : 1 ≤ q) : ∑ j ∈ Finset.Icc 2 q, (1/2:ℝ)^(q+1-j) = 1-2/2^q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    rw [Finset.sum_Icc_succ_top (by omega),show q+1+1-(q+1) = 1 by omega]
    have : ∑ j ∈ Finset.Icc 2 q, (1/2:ℝ)^(q+1+1-j) = (∑ j ∈ Finset.Icc 2 q, (1/2:ℝ)^(q+1-j))/2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := (Finset.mem_Icc.1 hj).2
      rw [show q+1+1-j = q+1-j+1 by omega,pow_succ]; ring
    rw [this,ih,pow_succ]; ring

lemma BE_ge (hj : 2 ≤ j) : bal ≤ BE j nu := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [kp_good] with ω g b using balanced_no_ev g b (by omega)

/-- **Theorem 1(b)**, first part: β_q(ν) ≥ (1 - 2^{1-q})𝔟. -/
theorem theorem_one_b (hq : 1 ≤ q) : (1-2/2^q)*bal ≤ beta q nu := by
  rw [← weights hq,Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (BE_ge (Finset.mem_Icc.1 hj).1) (by positivity)

/-- **Theorem 1(b)**, second part: β_q(ν) = 0 if 𝔟 = 0. -/
theorem theorem_one_b_zero (h : bal = 0) (q : ℕ) : beta q nu = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  have : BE j nu = 0 := by
    refine (measureReal_eq_zero_iff (measure_ne_top _ _)).2 ?_
    have a : ∀ᵐ ω ∂nu, Ev (Palm (Kp ω)) (om j) := by
      filter_upwards [kp_palm (p := fun η => Sr.Low (Palm η)) (kp_palm (Sr.low_ae h)),kp_good] with ω a g
      have := MX.prob g.palm.1
      obtain ⟨u,mu,e⟩ := Sr.lemma_A g.palm.palm a j
      exact (ev_iff g.palm.2 j).2 (Kol.Od.tower g.palm.1 mu e)
    exact a
  rw [this,mul_zero]

/-- **Corollary 2**: the three conditions are equivalent. -/
theorem corollary_two_one : 0 < bal ↔ ∀ q, 2 ≤ q → ∃ δ > 0, ∀ n, δ ≤ ps q n nu := by
  constructor
  · intro h q hq
    have p : (4:ℝ) ≤ 2^q := by
      calc (4:ℝ) = 2^2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hq
    refine ⟨(1-2/2^q)*bal,mul_pos ?_ h,fun n =>
      (theorem_one_b (by omega)).trans (ps_ge_beta nu_mem (by omega) n)⟩
    have : (2:ℝ)/2^q ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  · intro h
    obtain ⟨δ,d,a⟩ := h 2 le_rfl
    refine lt_of_le_of_ne Dk.bal_nonneg fun z => ?_
    have := ge_of_tendsto' (theorem_one_a (η := nu) nu_mem (q := 2) (by norm_num)) a
    rw [theorem_one_b_zero z.symm] at this
    exact absurd this (not_le.2 d)

theorem corollary_two_three : 0 < bal ↔ ∃ q, 2 ≤ q ∧ ∃ δ > 0, ∃ᶠ n in atTop, ∃ H, n ≤ H ∧ δ ≤ phi q n H nu := by
  constructor
  · intro h
    obtain ⟨δ,d,a⟩ := corollary_two_one.1 h 2 le_rfl
    refine ⟨2,le_rfl,δ/2,half_pos d,Eventually.frequently (.of_forall fun n => ?_)⟩
    have := (ps_lim (η := nu) nu_mem 2 n).eventually_const_lt (show δ/2 < ps 2 n nu by linarith [a n])
    obtain ⟨H,a,b⟩ := (this.and (eventually_ge_atTop n)).exists
    exact ⟨H,b,a.le⟩
  · rintro ⟨q,hq,δ,d,f⟩
    refine lt_of_le_of_ne Dk.bal_nonneg fun z => ?_
    have := ge_of_tendsto_of_frequently (theorem_one_a (η := nu) nu_mem (q := q) (by omega))
      (f.mono fun n ⟨H,a,b⟩ => b.trans (ps_ge nu_mem q a))
    rw [theorem_one_b_zero z.symm] at this
    exact absurd this (not_le.2 d)

/-- **Corollary 2**, last sentence. -/
theorem corollary_two_zero (h : bal = 0) (hq : 1 ≤ q) : Tendsto (fun n => ps q n nu) atTop (𝓝 0) := by
  have := theorem_one_a (η := nu) nu_mem hq
  rwa [theorem_one_b_zero h] at this

/-- **Remark 2**: β_q of a balanced ergodic law. -/
theorem balanced_beta (k : Gd ξ) (b : ξ.map cpl = ξ) (hq : 1 ≤ q) :
    Tendsto (fun n => ps q n ξ) atTop (𝓝 (1-2/2^q)) := by
  classical
  have : be q ξ = 1-2/2^q := by
    rw [← weights hq]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := (Finset.mem_Icc.1 hj).1
    rw [ite_eq_right fun t => balanced_no_ev k b (by omega) ((lemma_five k h).1 t),mul_one]
  rw [← this]; exact ergodic_limit k hq

#print axioms theorem_one_a
#print axioms theorem_one_b
#print axioms theorem_one_b_zero
#print axioms corollary_two_three
#print axioms balanced_beta
end Kol.Eb
