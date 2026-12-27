import DkComp

/-! dekking-law, Theorem 7.1 and Theorem A(ii) for address cells: −log Ξ[A_h(x)]/h → log 3 − h_back. -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology ProbabilityTheory Finset
open Kol.OM (cpl)
variable {x y : ℤ → Bool} {η ξ μ : Law}

/-- The two-level form of an almost sure statement. -/
lemma to_comp {p : (ℤ → Bool) → Prop} (h : ∀ᵐ x ∂nu, p x) : ∀ᵐ ω ∂nu, ∀ᵐ x ∂Kp ω, p x := by
  rw [← bind_cK (μ := nu)] at h
  exact Measure.ae_ae_of_ae_comp h

/-- The limit loss: log 2 in a balanced component and 0 in the others. -/
noncomputable def l0 (x : ℤ → Bool) : ℝ := (1-ub (Kp x))*Real.log 2
lemma measurable_l0 : Measurable l0 := ((nice_ub.1.comp measurable_Kp).const_sub 1).mul_const _

theorem ls_tendsto : ∀ᵐ x ∂nu, Tendsto (fun j => ls j x) atTop (𝓝 (l0 x)) := by
  refine ae_comp (measurableSet_tendsto_fun measurable_ls measurable_l0) ?_
  filter_upwards [kp_good,kp_self] with ω g s
  classical
  by_cases c : (Kp ω).map cpl = Kp ω
  · filter_upwards [s,sh_half g c] with x a b
    have : l0 x = Real.log 2 := by rw [l0,a,ub_val g,ite_eq_left c]; ring
    rw [this]
    refine tendsto_const_nhds.congr fun j => ?_
    rw [ls,a,b,one_div,Real.log_inv,neg_neg]
  · filter_upwards [s,sh_one g c] with x a b
    have : l0 x = -Real.log 1 := by rw [l0,a,ub_val g,ite_eq_right c]; simp
    rw [this]
    refine (((tendsto_add_atTop_iff_nat 1).2 b).log one_ne_zero).neg.congr fun j => ?_
    rw [ls,a]

/-- A bound for every component is a bound for μ. -/
lemma nu_le {E : Set (ℤ → Bool)} (hE : MeasurableSet E) {c : ℝ} (h : ∀ᵐ ω ∂nu, (Kp ω).real E ≤ c) :
    nu.real E ≤ c := by
  have c0 : 0 ≤ c := by
    obtain ⟨ω,a⟩ := h.exists
    exact measureReal_nonneg.trans a
  have e : nu E = ∫⁻ ω, Kp ω E ∂nu := by
    conv_lhs => rw [← bind_cK (μ := nu)]
    exact Measure.bind_apply hE (cK nu).aemeasurable
  refine ENNReal.toReal_le_of_le_ofReal c0 ?_
  rw [e]
  calc ∫⁻ ω, Kp ω E ∂nu ≤ ∫⁻ _, ENNReal.ofReal c ∂nu := by
        refine lintegral_mono_ae ?_
        filter_upwards [h,kp_good] with ω a g
        have := MX.prob g.1
        rw [← ofReal_measureReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal a
    _ = ENNReal.ofReal c := by rw [lintegral_const,measure_univ,mul_one]

lemma ls_tail (k : ℕ) : nu.real {x | ∃ n, (k:ℝ) < ls n x} ≤ 2*Real.exp (-k) := by
  have m : MeasurableSet {x | ∃ n, (k:ℝ) < ls n x} := by
    have : {x | ∃ n, (k:ℝ) < ls n x} = ⋃ n, {x | (k:ℝ) < ls n x} := by ext x; simp
    rw [this]; exact .iUnion fun n => measurableSet_lt measurable_const (measurable_ls n)
  refine nu_le m ?_
  filter_upwards [kp_good,kp_self] with ω g s
  have := MX.prob g.1
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) (sh_small (η := Kp ω) (Real.exp_pos (-(k:ℝ))).le)
  filter_upwards [s] with x a
  rintro ⟨n,h⟩
  refine ⟨n+1,?_⟩
  rw [ls,a] at h
  have p : 0 < sh (Kp ω) (n+1) x := by
    refine (sh_nonneg _ _).lt_of_ne fun z => ?_
    rw [← z,Real.log_zero,neg_zero] at h
    exact absurd h (not_lt.2 (Nat.cast_nonneg k))
  rw [← Real.exp_log p]
  exact Real.exp_lt_exp.2 (by linarith)

lemma ls_nonneg (j : ℕ) (g : Gd (Kp x)) : 0 ≤ ls j x := by
  have := MX.prob g.1
  exact neg_nonneg.2 (Real.log_nonpos (sh_nonneg _ _) (sh_le _ _))

lemma np_int {f : (ℤ → Bool) → ℝ} (h : Integrable f nu) : Integrable f np := by
  rw [np_eq]
  exact (h.smul_measure_nnreal).add_measure (h.restrict.smul_measure_nnreal)

/-- The mean of the limit loss. -/
theorem int_l0 : ∫ x, l0 x ∂np = bal*Real.log 2 := by
  have n1 : Nice fun η => (1-ub η)*Real.log 2 := ((Nice.con _).sub nice_ub).mul (.con _)
  have e := np_comp n1
  have o (Φ : Law → ℝ) (c : ℝ) : Ex (fun η => Φ η*c) = Ex Φ*c := integral_mul_const _ _
  have f : Ex (fun η => (1-ub η)*Real.log 2*mb η) = Ex fun η => (1-ub η)*(3/2*Real.log 2) :=
    ex_congr fun η g => by
      classical
      rw [ub_val g]
      split_ifs with c
      · rw [mb_symm g.1 c]; ring
      · ring
  have u : Ex (fun η => 1-ub η) = bal := by
    have := ex_sub (Nice.con 1) nice_ub
    rw [this,ex_con,ex_ub]; ring
  change ∫ x, (1-ub (Kp x))*Real.log 2 ∂np = _
  rw [e,f,o (fun η => 1-ub η),u]; ring

/-- −log of the mass that the component of `x` gives to the address cell of `x`. -/
noncomputable def QQ (h : ℕ) (x : ℤ → Bool) : ℝ := -Real.log (qq (Kp x) h x)
lemma measurable_QQ (h : ℕ) : Measurable (QQ h) := (measurable_qq h).log.neg

/-- **Theorem 7.1**, almost surely. -/
theorem theorem_71 : ∀ᵐ x ∂nu, Tendsto (fun h : ℕ => QQ h x/h) atTop (𝓝 (Real.log 3-hb)) := by
  obtain ⟨G,hG,bG⟩ := dom_tail (η := nu) (f := ls) measurable_ls (by norm_num) ls_tail (p := 1) one_pos
  have M := maker np_ergodic (g := ls) (g0 := l0) (G := G) measurable_ls measurable_l0 (np_int hG)
    (np_ac.ae_le (by
      filter_upwards [bG,kp_good] with x a g j
      have := a j (ls_nonneg j g)
      rwa [Real.rpow_one,← abs_of_nonneg (ls_nonneg j g)] at this))
    (np_ac.ae_le ls_tendsto)
  have B : ∀ᵐ y ∂np, |Real.log (mk y)| ≤ Real.log 2 := np_ac.ae_le (mk_bounds.mono fun y b => by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact Real.log_le_log (by linarith) (by linarith))
  have N := maker np_ergodic (g := fun _ y => Real.log (mk y)) (g0 := fun y => Real.log (mk y))
    (G := fun _ => Real.log 2) (fun _ => measurable_mk.log) measurable_mk.log (integrable_const _)
    (B.mono fun _ b _ => b) (.of_forall fun _ => tendsto_const_nhds)
  rw [int_l0] at M
  have mM : MeasurableSet {x | Tendsto (fun h : ℕ => (∑ i ∈ range h, ls (h-1-i) (DD^[i] x))/h) atTop
      (𝓝 (bal*Real.log 2))} :=
    measurableSet_tendsto_fun (fun h => (Finset.measurable_sum _ fun i _ =>
      (measurable_ls _).comp (measurable_DD.iterate i)).div_const _) measurable_const
  have M' := (np_ae mM).1 M
  have N' := ae_of_ae_map measurable_DD.aemeasurable N
  refine ae_comp (measurableSet_tendsto_fun (fun h => (measurable_QQ h).div_const _) measurable_const) ?_
  filter_upwards [to_comp M',to_comp N',good_ae] with ω m n g
  filter_upwards [m,n,g] with x m n g
  have z : Tendsto (fun h : ℕ => -Real.log (qq (Kp (DD^[h] x)) 0 (DD^[h] x))/h) atTop (𝓝 0) := by
    refine squeeze_zero (fun h => ?_) (fun h => ?_) (tendsto_const_div_atTop_nhds_zero_nat (Real.log 3))
    · have := MX.prob (g h).2.1.1
      exact div_nonneg (neg_nonneg.2 (Real.log_nonpos measureReal_nonneg measureReal_le_one)) (Nat.cast_nonneg h)
    · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg h)
      have a := Real.log_le_log (by norm_num) (qq_zero (g h).2.1 (DD^[h] x))
      rw [one_div,Real.log_inv] at a; linarith
  have t := (m.add n).add z
  have e : bal*Real.log 2+∫ y, Real.log (mk y) ∂np+0 = Real.log 3-hb := by
    have := dimension_identity
    change bal*Real.log 2+gam+0 = _
    linarith
  rw [e] at t
  refine t.congr fun h => ?_
  rw [QQ,qq_sum h g,sub_eq_add_neg,add_div,add_div]

/-! ### Convergence in L^p -/
/-- Under ξ the mass of the cell of a point is rarely much smaller under ξ than under μ. -/
theorem ratio_tail {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [IsProbabilityMeasure ξ] [IsProbabilityMeasure μ] {c : (ℤ → Bool) → ι} (hc : Measurable c) {s : ℝ} (hs : 0 ≤ s) :
    ξ.real {x | ξ.real {y | c y = c x} < s*μ.real {y | c y = c x}} ≤ s := by
  have t (ζ : Law) [IsProbabilityMeasure ζ] (F : Set (ℤ → Bool)) :
      ζ.real F = ∑ i, ζ.real (F ∩ {y | c y = i}) := by
    have h := sum_measureReal_preimage_singleton (μ := ζ.restrict F) Finset.univ (f := c)
      fun d _ => hc (measurableSet_singleton d)
    rw [Finset.coe_univ,preimage_univ,measureReal_restrict_apply MeasurableSet.univ,univ_inter] at h
    rw [← h]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [measureReal_restrict_apply (hc (measurableSet_singleton d)),inter_comm]
    rfl
  have one : ∑ i, μ.real {y | c y = i} = 1 := by
    have := t μ univ
    simp only [univ_inter,probReal_univ] at this
    exact this.symm
  rw [t ξ]
  refine (Finset.sum_le_sum (g := fun i => s*μ.real {y | c y = i}) fun i _ => ?_).trans
    (by rw [← Finset.mul_sum,one,mul_one])
  by_cases e : ({x | ξ.real {y | c y = c x} < s*μ.real {y | c y = c x}} ∩ {y | c y = i}).Nonempty
  · obtain ⟨x,h1,h2⟩ := e
    have h2 : c x = i := h2
    have h1 : ξ.real {y | c y = c x} < s*μ.real {y | c y = c x} := h1
    rw [h2] at h1
    exact (measureReal_mono inter_subset_right (measure_ne_top _ _)).trans h1.le
  · rw [not_nonempty_iff_eq_empty.1 e,measureReal_empty]
    exact mul_nonneg hs measureReal_nonneg

lemma QQ_tail (h : ℕ) (t : ℝ) : nu.real {x | h*Real.log 3+Real.log 2+t < QQ h x} ≤ Real.exp (-t) := by
  refine nu_le (measurableSet_lt measurable_const (measurable_QQ h)) ?_
  filter_upwards [kp_good,kp_self] with ω g s
  have := MX.prob g.1
  have r := ratio_tail (ξ := Kp ω) (μ := nu) (c := fun x : ℤ → Bool => (x 0,addr h x))
    ((measurable_pi_apply (0:ℤ)).prodMk (measurable_addr h)) (Real.exp_pos (-t)).le
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) r
  filter_upwards [s] with x a b
  have b : h*Real.log 3+Real.log 2+t < QQ h x := b
  have e : {y : ℤ → Bool | (y 0,addr h y) = (x 0,addr h x)} = cell h (x 0) (addr h x) := by
    ext y; exact Prod.mk_inj
  change (Kp ω).real {y : ℤ → Bool | (y 0,addr h y) = (x 0,addr h x)} <
    Real.exp (-t)*nu.real {y : ℤ → Bool | (y 0,addr h y) = (x 0,addr h x)}
  rw [e,cell_mass]
  rw [QQ,a] at b
  change (Kp ω).real (at0 (x 0) ∩ Ac h x) < _
  change _ < -Real.log ((Kp ω).real (at0 (x 0) ∩ Ac h x)) at b
  rcases (measureReal_nonneg (μ := Kp ω) (s := at0 (x 0) ∩ Ac h x)).eq_or_lt with z | z
  · rw [← z]; positivity
  · rw [← Real.exp_log z]
    have : Real.exp (-t)*(1/(2*3^h)) = Real.exp (-t-(h*Real.log 3+Real.log 2)) := by
      rw [Real.exp_sub,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num),Real.exp_log (by norm_num)]
      field_simp
    rw [this]
    exact Real.exp_lt_exp.2 (by linarith)

/-- The averages have a common majorant in every power. -/
theorem QQ_dom {p : ℝ} (hp : 0 < p) : ∃ G : (ℤ → Bool) → ℝ, Integrable G nu ∧
    ∀ᵐ x ∂nu, ∀ h : ℕ, 0 ≤ QQ (h+1) x/((h:ℝ)+1)-Real.log 6 → (QQ (h+1) x/((h:ℝ)+1)-Real.log 6)^p ≤ G x := by
  refine dom_tail (η := nu) (f := fun h x => QQ (h+1) x/((h:ℝ)+1)-Real.log 6)
    (fun h => ((measurable_QQ _).div_const _).sub_const _) (C := 3) (by norm_num) (fun k => ?_) hp
  rcases k.eq_zero_or_pos with rfl | hk
  · refine measureReal_le_one.trans ?_
    norm_num
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  let E : ℕ → Set (ℤ → Bool) := fun h => {x | ((h+1:ℕ):ℝ)*Real.log 3+Real.log 2+k*((h:ℝ)+1) < QQ (h+1) x}
  have sub : {x | ∃ h : ℕ, (k:ℝ) < QQ (h+1) x/((h:ℝ)+1)-Real.log 6} ⊆ ⋃ h, E h := by
    rintro x ⟨h,a⟩
    refine Set.mem_iUnion.2 ⟨h,?_⟩
    have p : (0:ℝ) < h+1 := by positivity
    have l6 : Real.log 6 = Real.log 2+Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have b := (lt_div_iff₀ p).1 (lt_sub_iff_add_lt.1 a)
    change ((h+1:ℕ):ℝ)*Real.log 3+Real.log 2+k*((h:ℝ)+1) < QQ (h+1) x
    rw [l6] at b
    have l2 : 0 ≤ Real.log 2*h := mul_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg h)
    push_cast
    linarith
  have r0 : 0 < Real.exp (-(k:ℝ)) := Real.exp_pos _
  have r1 : Real.exp (-(k:ℝ)) ≤ 1/2 := by
    have a : Real.exp (-(k:ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have b := Real.exp_neg_one_lt_d9
    linarith
  have gs := (hasSum_geometric_of_lt_one r0.le (by linarith)).mul_left (Real.exp (-(k:ℝ)))
  have le : ∀ h : ℕ, nu.real (E h) ≤ Real.exp (-(k:ℝ))*Real.exp (-(k:ℝ))^h := fun h => by
    refine (QQ_tail (h+1) (k*((h:ℝ)+1))).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; ring
  have s1 : Summable fun h => nu.real (E h) := .of_nonneg_of_le (fun _ => measureReal_nonneg) le gs.summable
  have u : nu.real (⋃ h, E h) ≤ ∑' h, nu.real (E h) := by
    have a := measure_iUnion_le (μ := nu) E
    have f : ∑' h, nu (E h) = ENNReal.ofReal (∑' h, nu.real (E h)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) s1]
      exact tsum_congr fun h => (ofReal_measureReal (measure_ne_top _ _)).symm
    rw [f] at a
    exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun _ => measureReal_nonneg) a
  have v := s1.tsum_le_tsum le gs.summable
  rw [gs.tsum_eq] at v
  have w : Real.exp (-(k:ℝ))*(1-Real.exp (-(k:ℝ)))⁻¹ ≤ 3*Real.exp (-(k:ℝ)) := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ r0.le
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  exact ((measureReal_mono sub (measure_ne_top _ _)).trans (u.trans v)).trans w

/-- **Theorem 7.1**, in L^p for every p < ∞. -/
theorem theorem_71_Lp {p : ℝ} (hp : 0 < p) :
    Tendsto (fun h : ℕ => ∫ x, |QQ h x/h-(Real.log 3-hb)|^p ∂nu) atTop (𝓝 0) := by
  obtain ⟨G,hG,bG⟩ := QQ_dom hp
  rw [← tendsto_add_atTop_iff_nat 1]
  set K := Real.log 6+|Real.log 3-hb| with hK
  have l6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have K0 : 0 ≤ K := add_nonneg l6 (abs_nonneg _)
  have lim := tendsto_integral_of_dominated_convergence (μ := nu)
    (F := fun (h : ℕ) x => |QQ (h+1) x/((h+1:ℕ):ℝ)-(Real.log 3-hb)|^p) (f := fun _ => 0)
    (fun x => 2^p*(|G x|+K^p))
    (fun h => ((continuous_abs.measurable.comp (((measurable_QQ (h+1)).div_const _).sub_const _)).pow_const p).aestronglyMeasurable)
    ((hG.abs.add (integrable_const _)).const_mul _)
    (fun h => by
      filter_upwards [bG,kp_good] with x a g
      have := MX.prob g.1
      have q0 : 0 ≤ QQ (h+1) x/((h:ℝ)+1) :=
        div_nonneg (neg_nonneg.2 (Real.log_nonpos measureReal_nonneg measureReal_le_one)) (by positivity)
      rw [Real.norm_of_nonneg (by positivity)]
      push_cast
      set d := QQ (h+1) x/((h:ℝ)+1)-Real.log 6 with hd
      have t : |QQ (h+1) x/((h:ℝ)+1)-(Real.log 3-hb)| ≤ 2*max (max d 0) K := by
        have e : QQ (h+1) x/((h:ℝ)+1) ≤ max d 0+Real.log 6 := by linarith [le_max_left d 0]
        have b := abs_sub (QQ (h+1) x/((h:ℝ)+1)) (Real.log 3-hb)
        rw [abs_of_nonneg q0] at b
        linarith [le_max_left (max d 0) K,le_max_right (max d 0) K]
      refine (Real.rpow_le_rpow (abs_nonneg _) t hp.le).trans ?_
      rw [Real.mul_rpow (by norm_num) (le_max_of_le_right K0)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases max_cases (max d 0) K with ⟨m,_⟩ | ⟨m,_⟩
      · rw [m]
        have k0 := Real.rpow_nonneg K0 p
        rcases le_total 0 d with n | n
        · rw [max_eq_left n]; linarith [a h n,le_abs_self (G x)]
        · rw [max_eq_right n,Real.zero_rpow hp.ne']; linarith [abs_nonneg (G x)]
      · rw [m]; linarith [abs_nonneg (G x)])
    (by
      filter_upwards [theorem_71] with x a
      have b := ((tendsto_add_atTop_iff_nat 1).2 a).sub_const (Real.log 3-hb)
      rw [sub_self] at b
      have := b.abs.rpow_const (p := p) (.inr hp.le)
      rwa [abs_zero,Real.zero_rpow hp.ne'] at this)
  rwa [integral_zero] at lim

end Kol.Dk
#print axioms Kol.Dk.theorem_71
#print axioms Kol.Dk.theorem_71_Lp
