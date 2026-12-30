import SrLate

/-! short-returns, Corollary R: almost sure forms. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool} {η : Law}

lemma aa_zero (hη : η ∈ MX) : aa η 0 = 1 := by
  have := MX.prob hη
  have e : {x : ℤ → Bool | tl 0 x = 0} = univ := eq_univ_of_forall fun x => rfl
  rw [aa,e,probReal_univ]

/-- a_n(Ξ) = Π 1/e(Ξ_i). -/
lemma log_aa (n : ℕ) : ∀ {x : ℤ → Bool}, Good x →
    Real.log (aa (Kp x) n) = -∑ i ∈ Finset.range n, Real.log (mk (DD^[i] (DD x))) := by
  induction n with
  | zero =>
    intro x g
    rw [aa_zero (η := Kp x) (g 0).2.1.1,Real.log_one,Finset.sum_range_zero,neg_zero]
  | succ n ih =>
    intro x g
    have p : Kp (DD x) = Palm (Kp x) := (g 0).2.2.1
    have G := g.next
    have m : 0 < mb (Kp (DD x)) := by have := mb_bounds (μ := Kp (DD x)) (G 0).2.1.1; linarith [this.1]
    rw [aa_succ (η := Kp x) (g 0).2.1.1,← p,Real.log_div (aa_pos (η := Kp (DD x)) n (G 0).2.1.1).ne' m.ne',ih G,Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply,Function.iterate_zero,id]
    change _-Real.log (mk (DD x)) = _
    ring

lemma log_mk_mean : ∀ᵐ ω ∂nu, ∀ᵐ x ∂Kp ω, Tendsto (fun n : ℕ =>
    (∑ i ∈ Finset.range n, Real.log (mk (DD^[i] (DD x))))/n) atTop (𝓝 gam) := by
  have B : ∀ᵐ y ∂np, |Real.log (mk y)| ≤ Real.log 2 := np_ac.ae_le (mk_bounds.mono fun y b => by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact Real.log_le_log (by linarith) (by linarith))
  exact to_comp (ae_of_ae_map measurable_DD.aemeasurable
    (maker np_ergodic (g := fun _ y => Real.log (mk y)) (g0 := fun y => Real.log (mk y))
      (G := fun _ => Real.log 2) (fun _ => measurable_mk.log) measurable_mk.log (integrable_const _)
      (B.mono fun _ b _ => b) (.of_forall fun _ => tendsto_const_nhds)))

/-- **Corollary R(a)**: −(1/n)log f_n(T_n;Ξ) → 𝔟·log 2 almost surely. -/
theorem corollary_R_a : ∀ᵐ x ∂nu, Tendsto (fun n : ℕ => ph n x/n) atTop (𝓝 (bal*Real.log 2)) := by
  refine ae_comp (measurableSet_tendsto_fun (fun n => (measurable_ph n).div_const _) measurable_const) ?_
  filter_upwards [to_comp theorem_71,log_mk_mean,good_ae,kp_good,kp_self] with ω a b c g s
  filter_upwards [a,b,c,s,ae_all_iff.2 (qq_eq g.1)] with x a b c s q
  have e (n : ℕ) : ph n x = Dk.QQ n x-∑ i ∈ Finset.range n, Real.log (mk (DD^[i] (DD x))) := by
    have p := (c 0).2.2.2 n
    have q := q n
    rw [← s] at q
    change 0 < qq (Kp x) n x at p
    have A := aa_pos n (c 0).2.1.1
    change 0 < aa (Kp x) n at A
    rw [q] at p
    have F : 0 < fq (Kp x) n (kz n x) := pos_of_mul_pos_right p A.le
    rw [Dk.QQ,q,Real.log_mul A.ne' F.ne',log_aa n c,ph]; ring
  have t := a.sub b
  rw [show Real.log 3-Dk.hb-gam = bal*Real.log 2 by linarith [dimension_identity]] at t
  exact t.congr fun n => by rw [e,sub_div]

/-- Markov's inequality for (5.11). -/
lemma tau_tail (σ : ℤ) {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) :
    nu.real {x | (n:ℝ)^2*j ≤ tau σ n j x*gf n x} ≤ 1/(n:ℝ)^2 := by
  have n0 : (0:ℝ) < n := Nat.cast_pos.2 hn
  have j0 : (0:ℝ) < j := Nat.cast_pos.2 hj
  have m := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => mul_nonneg (Nat.cast_nonneg _)
    (gf_nonneg n x)) (tau_mean σ n j).1 ((n:ℝ)^2*j)).trans (tau_mean σ n j).2
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ j0
  rw [one_mul]; refine le_trans (le_of_eq ?_) m; ring

/-- The Borel–Cantelli step: log τ_{n,j} ≤ −log f_n + 2 log n + log j for all large n. -/
theorem tau_upper (σ : ℤ) {j : ℕ} (hj : 1 ≤ j) : ∀ᵐ x ∂nu, ∀ᶠ n : ℕ in atTop,
    Real.log (tau σ n j x) ≤ ph n x+2*Real.log n+Real.log j := by
  have s : Summable fun n : ℕ => nu.real {x | (n:ℝ)^2*j ≤ tau σ n j x*gf n x} := by
    refine .of_norm_bounded_eventually_nat (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)) ?_
    filter_upwards [eventually_ge_atTop 1] with n h
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact tau_tail σ h hj
  have t : ∑' n : ℕ, nu {x | (n:ℝ)^2*j ≤ tau σ n j x*gf n x} ≠ ⊤ := by
    have := s.tsum_ofReal_ne_top
    simpa only [ofReal_measureReal (measure_ne_top nu _)] using this
  have j0 : (0:ℝ) < j := Nat.cast_pos.2 hj
  filter_upwards [ae_eventually_notMem t,ae_all_iff.2 gf_pos,ae_all_iff.2 fun n => copies_ae σ n j] with x a g c
  filter_upwards [a,eventually_ge_atTop 1] with n b h
  have n0 : (0:ℝ) < n := Nat.cast_pos.2 h
  have T : (0:ℝ) < tau σ n j x := Nat.cast_pos.2 (hj.trans (tau_ge (c n)))
  have l := Real.log_le_log (mul_pos T (g n)) (not_le.1 b).le
  rw [Real.log_mul T.ne' (g n).ne',Real.log_mul (by positivity) j0.ne',Real.log_pow] at l
  rw [ph_gf]; push_cast at l; linarith

/-- **Corollary R(b)**: for every ε > 0, almost surely (1/n)log τ_{n,j} < 𝔟·log 2 + ε for all large n. -/
theorem corollary_R_b (σ : ℤ) {j : ℕ} (hj : 1 ≤ j) : ∀ᵐ x ∂nu, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    Real.log (tau σ n j x)/n < bal*Real.log 2+ε := by
  filter_upwards [tau_upper σ hj,corollary_R_a] with x a b ε e
  have t := (b.add logdiv).add (tendsto_const_div_atTop_nhds_zero_nat (Real.log j))
  rw [add_zero,add_zero] at t
  filter_upwards [a,t.eventually_lt_const (lt_add_of_pos_right _ e)] with n p q
  refine lt_of_le_of_lt ?_ q
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right p (Nat.cast_nonneg n)

/-- **Corollary R(b)**, with the upper limit. -/
theorem corollary_R_b_limsup (σ : ℤ) {j : ℕ} (hj : 1 ≤ j) : ∀ᵐ x ∂nu,
    limsup (fun n : ℕ => Real.log (tau σ n j x)/n) atTop ≤ bal*Real.log 2 := by
  filter_upwards [corollary_R_b σ hj] with x a
  refine le_of_forall_pos_le_add fun ε e => limsup_le_of_le ?_ ((a ε e).mono fun n h => h.le)
  exact isCoboundedUnder_le_of_le atTop (x := 0) fun n =>
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg n)

/-- Events that almost surely stop have probabilities tending to 0. -/
lemma stop_zero {E : ℕ → Set (ℤ → Bool)} (m : ∀ n, MeasurableSet (E n))
    (h : ∀ᵐ x ∂nu, ∀ᶠ n in atTop, x ∉ E n) : Tendsto (fun n => nu.real (E n)) atTop (𝓝 0) := by
  have t := tendsto_integral_of_dominated_convergence (μ := nu)
    (F := fun n => (E n).indicator fun _ : ℤ → Bool => (1:ℝ)) (f := fun _ => 0) (fun _ => 1)
    (fun n => (measurable_const.indicator (m n)).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall fun x => by unfold indicator; split_ifs <;> simp)
    (h.mono fun x a => tendsto_const_nhds.congr' (a.mono fun n b => (indicator_of_notMem b _).symm))
  rw [integral_zero] at t
  exact t.congr fun n => by rw [integral_indicator_const _ (m n),smul_eq_mul,mul_one]

/-- **Corollary R(c)**: late returns bound 𝔟, whatever their probability. -/
theorem corollary_R_c (σ : ℤ) {γ c : ℝ} (hc : 0 < c)
    (h : ∃ᶠ n : ℕ in atTop, c ≤ nu.real {x | Real.exp (γ*n) ≤ tau σ n 1 x}) :
    γ/Real.log 2 ≤ bal := by
  have l : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_le_iff₀ l]
  by_contra k
  have m (n : ℕ) : MeasurableSet {x | Real.exp (γ*n) ≤ tau σ n 1 x} :=
    measurableSet_le measurable_const (measurable_from_nat.comp (measurable_tau σ n 1))
  have z := stop_zero m (by
    filter_upwards [corollary_R_b σ le_rfl] with x a
    filter_upwards [a (γ-bal*Real.log 2) (by linarith),eventually_gt_atTop 0] with n b n0 q
    have q : Real.exp (γ*n) ≤ tau σ n 1 x := q
    have := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le q)).2 q
    rw [div_lt_iff₀ (Nat.cast_pos.2 n0)] at b
    linarith)
  obtain ⟨n,a,b⟩ := (h.and_eventually (z.eventually_lt_const hc)).exists
  exact absurd a (not_le.2 b)

/-- **Corollary R(d)**: if U(n,⌈θn⌉) does not tend to 0, then 𝔟 ≥ αθ. -/
theorem corollary_R_d {θ : ℝ} (h : ¬ Tendsto (fun n : ℕ => UU n ⌈θ*n⌉₊) atTop (𝓝 0)) :
    gam*θ ≤ bal*Real.log 2 := by
  have l : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨c,c0,f⟩ : ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop, c ≤ UU n ⌈θ*n⌉₊ := by
    by_contra k
    push Not at k
    refine h (Metric.tendsto_nhds.2 fun c c0 => ?_)
    refine (k c c0).mono fun n b => ?_
    rwa [Real.dist_eq,sub_zero,abs_of_nonneg (UU_bounds _ _).1]
  refine le_of_forall_pos_le_add fun ε e => ?_
  have := corollary_R_c 1 (γ := gam*θ-ε) (half_pos c0)
    ((f.and_eventually (theorem_R_c_prob (Or.inl rfl) (θ := θ) e (half_pos c0))).mono fun n b => by linarith [b.1,b.2])
  rw [div_le_iff₀ l] at this; linarith

/-- **Corollary R(d)**, the consequence: for one θ ≥ 0.689 the law ν is ergodic and frequencies are 1/2. -/
theorem corollary_R_d_ergodic {θ : ℝ} (hθ : 0.689 ≤ θ)
    (h : ¬ Tendsto (fun n : ℕ => UU n ⌈θ*n⌉₊) atTop (𝓝 0)) : 27/67 < bal := by
  have l : 0 < Real.log 2 := Real.log_pos one_lt_two
  have a := corollary_R_d h
  have b := mul_le_mul_of_nonneg_left hθ gam_pos.le
  have c := gam_dec
  refine lt_of_mul_lt_mul_right (lt_of_lt_of_le ?_ (b.trans a)) l.le
  nlinarith

/-- U(n,⌈θn⌉) → 0 for every θ > 𝔟/α, without any hypothesis. -/
theorem UU_zero {θ : ℝ} (h : bal*Real.log 2 < gam*θ) : Tendsto (fun n : ℕ => UU n ⌈θ*n⌉₊) atTop (𝓝 0) :=
  by_contra fun k => absurd (corollary_R_d k) (not_le.2 h)

end Kol.Sr
#print axioms Kol.Sr.corollary_R_b_limsup
#print axioms Kol.Sr.corollary_R_d_ergodic
