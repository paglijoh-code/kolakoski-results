import SrSkew

/-! short-returns, Proposition 5 for every law, and Theorem 1(b). -/
namespace Kol.Sr
open Kol.FG hiding sg
open Kol.TT Kol.TZ Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
variable {x y : ℤ → Bool} {ξ : Law} {n H : ℕ}

/-- `b_d(λ)`: the mass of the ergodic components on which d has no transfer. -/
noncomputable def bd (ξ : Law) [IsFiniteMeasure ξ] : ℝ := ξ.real {ω | ¬ Cob (cK ξ ω) dd}

lemma mean_comp [IsFiniteMeasure ξ] {f : (ℤ → Bool) → ℝ} (hf : Integrable f ξ) :
    ∫ x, f x ∂ξ = ∫ ω, ∫ x, f x ∂cK ξ ω ∂ξ := by
  have hm : MeasurableSpace.invariants (zsh 1) ≤ MeasurableSpace.pi := MeasurableSpace.invariants_le _
  rw [← integral_condExp hm]
  exact integral_congr_ae (condExp_ae_eq_integral_condExpKernel hm hf)

lemma good_cK (h : ξ ∈ MX) [IsFiniteMeasure ξ] : ∀ᵐ ω ∂ξ, Gd (cK ξ ω) := by
  filter_upwards [cK_mem h,cK_ergodic h] with ω a b using ⟨a,b⟩

/-- The mean of `M_n(T_H)` over the component of ω. -/
noncomputable def mc (ξ : Law) [IsFiniteMeasure ξ] (n H : ℕ) (ω : ℤ → Bool) : ℝ := ∫ x, Mn n H x ∂cK ξ ω

lemma measurable_mc (ξ : Law) [IsFiniteMeasure ξ] (n H : ℕ) : Measurable (mc ξ n H) :=
  ((measurable_Mn n H).stronglyMeasurable.integral_kernel (κ := cK ξ)).measurable

lemma mean_bounds {η : Law} (h : η ∈ MX) (n H : ℕ) :
    0 ≤ ∫ x, Mn n H x ∂η ∧ ∫ x, Mn n H x ∂η ≤ 1/2 := by
  have := MX.prob h
  refine ⟨integral_nonneg_of_ae ((ae_Xs h).mono fun x hx => Mn_nonneg n H hx),?_⟩
  refine (integral_mono_ae (Mn_int h n H) (integrable_const (1/2)) ((ae_Xs h).mono fun x hx =>
    Mn_le n H hx)).trans_eq ?_
  simp

/-- The free components, as a Borel set. -/
noncomputable def Fre (ξ : Law) [IsFiniteMeasure ξ] : Set (ℤ → Bool) := (cK ξ) ⁻¹' (Cs dd)ᶜ
lemma meas_Fre (ξ : Law) [IsFiniteMeasure ξ] : MeasurableSet (Fre ξ) :=
  (cK ξ).measurable (meas_Cs measurable_dd).compl
lemma mem_Fre [IsFiniteMeasure ξ] {ω : ℤ → Bool} (g : Gd (cK ξ ω)) : ω ∈ Fre ξ ↔ ¬ Cob (cK ξ ω) dd :=
  not_congr (mem_Cs measurable_dd g)
lemma bd_eq (h : ξ ∈ MX) [IsFiniteMeasure ξ] : bd ξ = ξ.real (Fre ξ) := by
  refine measureReal_congr ?_
  filter_upwards [good_cK h] with ω g
  exact (mem_Fre g).symm

/-- `G_n` on the component of ω. -/
noncomputable def Gn (ξ : Law) [IsFiniteMeasure ξ] (n : ℕ) (ω : ℤ → Bool) : ℝ := ⨆ r : ℕ, mc ξ n (n+r) ω

lemma mc_bdd [IsFiniteMeasure ξ] {ω : ℤ → Bool} (g : Gd (cK ξ ω)) (n : ℕ) :
    BddAbove (range fun r : ℕ => mc ξ n (n+r) ω) :=
  ⟨1/2,by rintro _ ⟨r,rfl⟩; exact (mean_bounds g.1 n (n+r)).2⟩

lemma Gn_lim [IsFiniteMeasure ξ] {ω : ℤ → Bool} (g : Gd (cK ξ ω)) :
    Tendsto (fun n => Gn ξ n ω) atTop (𝓝 ((Fre ξ).indicator (fun _ => 1/2) ω)) := by
  by_cases c : Cob (cK ξ ω) dd
  · rw [indicator_of_notMem fun q => (mem_Fre g).1 q c,Metric.tendsto_atTop]
    intro ε e
    obtain ⟨N,hN⟩ := case_one g.1 c (half_pos e)
    refine ⟨N,fun n hn => ?_⟩
    have a : Gn ξ n ω ≤ ε/2 := ciSup_le fun r => hN n hn (n+r) (Nat.le_add_right _ _)
    have b : 0 ≤ Gn ξ n ω := (mean_bounds g.1 n (n+0)).1.trans (le_ciSup (mc_bdd g n) 0)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg b]; linarith
  · rw [indicator_of_mem ((mem_Fre g).2 c)]
    refine tendsto_const_nhds.congr fun n => le_antisymm ?_ (ciSup_le fun r => (mean_bounds g.1 n (n+r)).2)
    refine le_of_tendsto ((case_two_mean g c n).comp (tendsto_add_atTop_nat n)) (.of_forall fun r => ?_)
    have := le_ciSup (mc_bdd g n) r
    rwa [add_comm n r] at this

lemma int_half (h : ξ ∈ MX) [IsFiniteMeasure ξ] :
    ∫ ω, (Fre ξ).indicator (fun _ => (1/2:ℝ)) ω ∂ξ = 1/2*bd ξ := by
  rw [integral_indicator_const _ (meas_Fre ξ),bd_eq h,smul_eq_mul,mul_comm]

/-- Proposition 5, the upper half: uniformly in H ≥ n. -/
theorem five_upper (h : ξ ∈ MX) [IsFiniteMeasure ξ] {ε : ℝ} (e : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → ∀ H, n ≤ H → ∫ x, Mn n H x ∂ξ ≤ 1/2*bd ξ+ε := by
  have good := good_cK h
  have mG : ∀ n, Measurable (Gn ξ n) := fun n => Measurable.iSup fun r => measurable_mc ξ n (n+r)
  have b : ∀ n, ∀ᵐ ω ∂ξ, ‖Gn ξ n ω‖ ≤ 1/2 := fun n => by
    filter_upwards [good] with ω g
    have p : 0 ≤ Gn ξ n ω := (mean_bounds g.1 n (n+0)).1.trans (le_ciSup (mc_bdd g n) 0)
    rw [Real.norm_of_nonneg p]
    exact ciSup_le fun r => (mean_bounds g.1 n (n+r)).2
  have t := tendsto_integral_of_dominated_convergence (μ := ξ) (F := Gn ξ) (fun _ => 1/2)
    (fun n => (mG n).aestronglyMeasurable) (integrable_const _) b (good.mono fun ω g => Gn_lim g)
  rw [int_half h] at t
  obtain ⟨N,hN⟩ := eventually_atTop.1 (t.eventually_lt_const (lt_add_of_pos_right _ e))
  refine ⟨N,fun n hn H nH => ?_⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le nH
  rw [mean_comp (Mn_int h n _)]
  refine le_trans (integral_mono_ae ?_ (.of_bound (mG n).aestronglyMeasurable (1/2) (b n)) ?_) (hN n hn).le
  · refine .of_bound (measurable_mc ξ n (n+r)).aestronglyMeasurable (1/2) ?_
    filter_upwards [good] with ω g
    have m := mean_bounds g.1 n (n+r)
    exact (Real.norm_of_nonneg m.1).trans_le m.2
  · filter_upwards [good] with ω g using le_ciSup (mc_bdd g n) r

/-- Proposition 5, the lower half: for each n, as H → ∞. -/
theorem five_lower (h : ξ ∈ MX) [IsFiniteMeasure ξ] (n : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ H in atTop, 1/2*bd ξ-ε ≤ ∫ x, Mn n H x ∂ξ := by
  have good := good_cK h
  have mF := meas_Fre ξ
  have i : ∀ H, Integrable (mc ξ n H) ξ := fun H => by
    refine .of_bound (measurable_mc ξ n H).aestronglyMeasurable (1/2) ?_
    filter_upwards [good] with ω g
    have m := mean_bounds g.1 n H
    exact (Real.norm_of_nonneg m.1).trans_le m.2
  have t := tendsto_integral_of_dominated_convergence (μ := ξ) (F := fun H => (Fre ξ).indicator (mc ξ n H))
    (f := (Fre ξ).indicator fun _ => 1/2) (fun _ => 1/2)
    (fun H => ((measurable_mc ξ n H).indicator mF).aestronglyMeasurable) (integrable_const _) (fun H => by
      filter_upwards [good] with ω g
      have m := mean_bounds g.1 n H
      exact (norm_indicator_le_norm_self _ _).trans ((Real.norm_of_nonneg m.1).trans_le m.2)) (by
      filter_upwards [good] with ω g
      by_cases c : ω ∈ Fre ξ
      · simp only [indicator_of_mem c]
        exact case_two_mean g ((mem_Fre g).1 c) n
      · simp only [indicator_of_notMem c]
        exact tendsto_const_nhds)
  rw [int_half h] at t
  filter_upwards [t.eventually_const_lt (sub_lt_self _ e)] with H a
  rw [mean_comp (Mn_int h n H)]
  refine a.le.trans (integral_mono_ae ((i H).indicator mF) (i H) ?_)
  filter_upwards [good] with ω g
  exact indicator_le_self' (fun _ _ => (mean_bounds g.1 n H).1) _

/-- **Proposition 5.** -/
theorem proposition_five (h : ξ ∈ MX) [IsFiniteMeasure ξ] :
    Tendsto (fun n => ⨆ r : ℕ, ∫ x, Mn n (n+r) x ∂ξ) atTop (𝓝 (1/2*bd ξ)) := by
  rw [Metric.tendsto_atTop]
  intro ε e
  obtain ⟨N,hN⟩ := five_upper h (half_pos e)
  refine ⟨N,fun n hn => ?_⟩
  have a : ⨆ r : ℕ, ∫ x, Mn n (n+r) x ∂ξ ≤ 1/2*bd ξ+ε/2 := ciSup_le fun r => hN n hn _ (Nat.le_add_right _ _)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (five_lower h n (half_pos e))
  have b := (hM (n+M) (Nat.le_add_left _ _)).trans (le_ciSup (f := fun r : ℕ => ∫ x, Mn n (n+r) x ∂ξ)
    ⟨1/2,by rintro _ ⟨r,rfl⟩; exact (mean_bounds h n (n+r)).2⟩ M)
  rw [Real.dist_eq,abs_lt]; constructor <;> linarith

/-- The consequence for balanced laws. -/
theorem five_balanced (h : ξ ∈ MX) [IsFiniteMeasure ξ] {c : ℝ} (c0 : 0 < c) {T : ℕ → ℕ} (hT : ∀ n, n ≤ T n)
    (f : ∃ᶠ n in atTop, c ≤ ∫ x, Mn n (T n) x ∂ξ) : 0 < bd ξ ∧ ∃ μ, Gd μ ∧ μ.map Kol.OM.cpl = μ := by
  have p : 0 < bd ξ := by
    obtain ⟨N,hN⟩ := five_upper h (half_pos c0)
    obtain ⟨n,a,b⟩ := (f.and_eventually (eventually_ge_atTop N)).exists
    have := hN n b _ (hT n)
    linarith
  refine ⟨p,proposition_four.2 ?_⟩
  by_contra q
  have : bd ξ = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).2
    ((good_cK h).mono fun ω g => by_contra fun k => q ⟨_,g,k⟩)
  exact p.ne' this

/-! ### Theorem 1(b) -/
/-- `M_n(t)` is a function of the type of the tile. -/
lemma Mn_const (hx : x ∈ Xs) (hy : y ∈ Xs) (nH : n ≤ H) (k : kz H x = kz H y) : Mn n H x = Mn n H y := by
  have st : ∀ u ∈ Xs, zsh (tl H u) u ∈ Xs ∧ tl H (zsh (tl H u) u) = 0 ∧
      kz H (zsh (tl H u) u) = kz H u ∧ Mn n H (zsh (tl H u) u) = Mn n H u := fun u hu => by
    have q := tl_nonpos_th_pos H hu
    have q' : tl H u ≤ tl H u ∧ tl H u < th H u := by omega
    exact ⟨zsh_mem_Xs hu _,by rw [(tile_zsh H hu q').1,sub_self],kz_zsh H hu q',
      Finset.sum_congr rfl fun v _ => congrArg₂ min (avg_zsh H _ hu q') (avg_zsh H _ hu q')⟩
  obtain ⟨a1,a2,a3,a4⟩ := st x hx
  obtain ⟨b1,b2,b3,b4⟩ := st y hy
  rw [← a4,← b4]
  generalize zsh (tl H x) x = u at *
  generalize zsh (tl H y) y = w at *
  have k' : kz H u = kz H w := by rw [a3,b3,k]
  have lx := ln_int H a1
  have ly := ln_int H b1
  have t : th H w = th H u := by rw [k'] at lx; omega
  have ps_eq : ∀ v s, ps n H v s u = ps n H v s w := fun v s => by
    unfold ps tileAvg
    rw [ln_eq H a1,ln_eq H b1,k',a2,b2,t]; congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.mem_Ico] at hz
    have zu : tl H u ≤ z ∧ z < th H u := by omega
    have zw : tl H w ≤ z ∧ z < th H w := by omega
    have d := key_down nH (zsh_mem_Xs a1 z) (zsh_mem_Xs b1 z)
      (by rw [kz_zsh H a1 zu,kz_zsh H b1 zw,k']) (by rw [(tile_zsh H a1 zu).1,(tile_zsh H b1 zw).1,a2,b2])
    refine ind_congr (and_congr (by rw [d.1]) ?_)
    rw [sgn_zsh a1 zu,sgn_zsh b1 zw,d.2,a2,b2]
    have e : par 0 (tl n (zsh z w)+z) u = par 0 (tl n (zsh z w)+z) w := by
      unfold par
      refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
      rw [Finset.mem_Ico] at hi
      have := (tl_nonpos_th_pos n (zsh_mem_Xs b1 z)).1
      have p := same_tile H a1 b1 k' (a2.trans b2.symm) (z := i) (by omega) (by omega)
      have q := same_tile H a1 b1 k' (a2.trans b2.symm) (z := i+1) (by omega) (by omega)
      unfold dd zsh
      rw [zero_add,add_comm (1:ℤ),p,q]
    rw [e]
  unfold Mn
  simp only [ps_eq]

open Classical in
/-- `M_n(t)` for a type t of height H. -/
noncomputable def Mt (n H : ℕ) (t : List Bool) : ℝ :=
  if h : ∃ x ∈ Xs, kz H x = t then Mn n H h.choose else 0
lemma Mt_eq (nH : n ≤ H) (hx : x ∈ Xs) : Mt n H (kz H x) = Mn n H x := by
  have h : ∃ y ∈ Xs, kz H y = kz H x := ⟨x,hx,rfl⟩
  unfold Mt
  rw [dite_eq_left h]
  exact Mn_const h.choose_spec.1 hx nH h.choose_spec.2
/-- Under ν the tile `T_H` has the law `P_H`. -/
lemma Mt_mean (nH : n ≤ H) : ∑ t ∈ KS H, Lty t/(2*3^H)*Mt n H t = ∫ x, Mn n H x ∂nu := by
  rw [← tile_law]
  exact integral_congr_ae ((ae_Xs nu_mem).mono fun x hx => Mt_eq nH hx)

lemma bd_nu (h : bal = 0) : bd nu = 0 :=
  (measureReal_eq_zero_iff (measure_ne_top _ _)).2 (lemma_C_a h)

theorem theorem_one_b' (h : bal = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → ∀ H, n ≤ H → ∫ x, Mn n H x ∂nu ≤ ε := by
  obtain ⟨N,hN⟩ := five_upper nu_mem e
  refine ⟨N,fun n a H b => (hN n a H b).trans_eq ?_⟩
  rw [bd_nu h,mul_zero,zero_add]

/-- **Theorem 1(b)**: if 𝔟 = 0, the mean of `M_n(t)` over the tiles t of height H tends to 0,
uniformly in H ≥ n. -/
theorem theorem_one_b (h : bal = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → ∀ H, n ≤ H → ∑ t ∈ KS H, Lty t/(2*3^H)*Mt n H t ≤ ε := by
  obtain ⟨N,hN⟩ := theorem_one_b' h e
  exact ⟨N,fun n a H b => (Mt_mean b).trans_le (hN n a H b)⟩

#print axioms proposition_five
#print axioms five_balanced
#print axioms theorem_one_b
end Kol.Sr
