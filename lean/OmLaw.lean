import OmWin
import LlRow
import KolakoskiCore.FGNote
import KolakoskiCore.DZTransfer
import Foundations.Dynamics.Ergodic.Birkhoff

/-! structure/one-mean, Section 6 and Theorem 3: laws on the set X of smooth two-sided sequences.

* `An N x`: the bias A_N of the letters at 0, …, N−1.
* `inv_win`: under every invariant law on X, A_N is as close to c in mean square as any A_{N′}.
* `erg_win`: under an ergodic law, with c its mean bias.
* `comp_of`: if A_N is close to one constant in mean square, almost all components have one mean.
* `theorem_three`. -/
namespace Kol.Om
open List hiding range
open Kol.Lc Kol.Lc.Schr Kol.Lc.Cut Kol.Rm MeasureTheory Filter Topology
open Finset (range)
open Kol.TT (zsh wd MX Xs freq)
open Kol.TZ (mb)
open Kol.FG (cK)
variable {k n i j N N' L H : ℕ} {x : ℤ → Bool} {μ ξ : Measure (ℤ → Bool)} {c m : ℝ}

/-- The signs of x to the right of 0. -/
def fx (x : ℤ → Bool) (i : ℕ) : ℝ := sg (x i)
lemma fx_abs (x : ℤ → Bool) (i : ℕ) : |fx x i| ≤ 1 := (sg_abs _).le

/-- A_N, the bias of the first N letters. -/
noncomputable def An (N : ℕ) (x : ℤ → Bool) : ℝ := av (fx x) N 0

lemma An_abs (N : ℕ) (x : ℤ → Bool) : |An N x| ≤ 1 := av_abs (fx_abs x) N 0
lemma An_zsh (N s : ℕ) (x : ℤ → Bool) : An N (zsh s x) = av (fx x) N s := by
  unfold An av fx
  refine congrArg (·/(N:ℝ)) (Finset.sum_congr rfl fun t _ => ?_)
  rw [TT.zsh_apply]; congr 2; push_cast; ring

lemma cont_sg (z : ℤ) : Continuous fun x : ℤ → Bool => sg (x z) :=
  (continuous_of_discreteTopology (f := sg)).comp (continuous_apply z)
lemma An_cont (N : ℕ) : Continuous (An N) := by
  unfold An av fx
  exact (continuous_finsetSum _ fun t _ => cont_sg _).div_const _

/-- The square distance to c. -/
noncomputable def Sq (N : ℕ) (c : ℝ) (x : ℤ → Bool) : ℝ := (An N x-c)^2
lemma Sq_nonneg (N : ℕ) (c : ℝ) (x : ℤ → Bool) : 0 ≤ Sq N c x := sq_nonneg _
lemma Sq_cont (N : ℕ) (c : ℝ) : Continuous (Sq N c) := ((An_cont N).sub continuous_const).pow 2
lemma Sq_le (hc : |c| ≤ 1) (N : ℕ) (x : ℤ → Bool) : Sq N c x ≤ 4 := four (An_abs N x) hc

lemma int_cont [IsFiniteMeasure μ] {g : (ℤ → Bool) → ℝ} (hg : Continuous g) : Integrable g μ :=
  (BoundedContinuousFunction.mkOfCompact ⟨g,hg⟩).integrable μ

lemma iadd [IsFiniteMeasure μ] {f g : (ℤ → Bool) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x, (f x+g x) ∂μ = ∫ x, f x ∂μ+∫ x, g x ∂μ := integral_add (int_cont hf) (int_cont hg)

lemma int_shift (hξ : ξ ∈ MX) (g : (ℤ → Bool) → ℝ) (s : ℕ) :
    ∫ x, g (zsh s x) ∂ξ = ∫ x, g x ∂ξ :=
  (TZ.mp_zsh hξ s).integral_comp' (f := ⟨⟨zsh s,zsh (-(s:ℤ)),fun x => by rw [TT.zsh_zsh]; simp,
    fun x => by rw [TT.zsh_zsh]; simp⟩,TT.measurable_zsh _,TT.measurable_zsh _⟩) g

lemma int_sg (hξ : ξ ∈ MX) : ∫ x, sg (x 0) ∂ξ = 2*mb ξ-3 := by
  have := TT.MX.prob hξ
  have e : mb ξ = ∫ z, (val (z 0):ℝ) ∂ξ := DZ.bb_eq
  have c : Continuous fun z : ℤ → Bool => (val (z 0):ℝ) :=
    (continuous_of_discreteTopology (f := fun b => (val b:ℝ))).comp (continuous_apply 0)
  simp only [sg_val]
  rw [integral_sub ((int_cont c).const_mul 2) (integrable_const _),integral_const_mul,← e]
  simp

lemma int_An (hξ : ξ ∈ MX) (h : 0 < N) : ∫ x, An N x ∂ξ = 2*mb ξ-3 := by
  have := TT.MX.prob hξ
  have h' : (0:ℝ) < N := Nat.cast_pos.2 h
  unfold An av fx
  rw [integral_div,integral_finsetSum _ fun t _ => int_cont (cont_sg _)]
  have a (t : ℕ) : ∫ x : ℤ → Bool, sg (x ((0+t:ℕ):ℤ)) ∂ξ = 2*mb ξ-3 := by
    rw [← int_sg hξ,← int_shift hξ (fun x => sg (x 0)) t]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change sg _ = sg (x (0+(t:ℤ)))
    congr 2
  rw [Finset.sum_congr rfl fun t _ => a t,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp

lemma Sp_wd (x : ℤ → Bool) (L : ℕ) : Sp (fx x) (wd x 0 L) := fun i hi => by
  rw [TT.length_wd] at hi
  rw [getD_eq_getElem _ _ (by rw [TT.length_wd]; exact hi)]
  simp [fx,wd]

/-- **Every invariant law on X.** -/
theorem inv_win (hS : SS) (h8 : 8 ≤ k) (h : 0 < N) (h' : 0 < N') (hξ : ξ ∈ MX) (hc : |c| ≤ 1) :
    ∫ x, Sq N c x ∂ξ ≤ 2*Bw k N+4*∫ x, Sq N' c x ∂ξ := by
  have := TT.MX.prob hξ
  obtain ⟨a,a0,ha⟩ := len_geo
  have sm (M L : ℕ) : ∫ x, ∑ s ∈ range L, (av (fx x) M s-c)^2 ∂ξ = L*∫ x, Sq M c x ∂ξ := by
    have e (x : ℤ → Bool) : ∑ s ∈ range L, (av (fx x) M s-c)^2 = ∑ s ∈ range L, Sq M c (zsh s x) :=
      Finset.sum_congr rfl fun s _ => by rw [Sq,An_zsh]
    simp only [e]
    have q := integral_finsetSum (μ := ξ) (range L) (f := fun s x => Sq M c (zsh s x))
      fun s _ => int_cont ((Sq_cont M c).comp (OM.continuous_zsh s))
    rw [q,Finset.sum_congr rfl fun s _ => int_shift hξ (Sq M c) s,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul]
  have ct (M L : ℕ) : Continuous fun x : ℤ → Bool => ∑ s ∈ range L, (av (fx x) M s-c)^2 := by
    have e : (fun x : ℤ → Bool => ∑ s ∈ range L, (av (fx x) M s-c)^2) =
        fun x => ∑ s ∈ range L, Sq M c (zsh s x) :=
      funext fun x => Finset.sum_congr rfl fun s _ => by rw [Sq,An_zsh]
    rw [e]
    exact continuous_finsetSum _ fun s _ => (Sq_cont M c).comp (OM.continuous_zsh s)
  have one (n L : ℕ) : L*∫ x, Sq N c x ∂ξ ≤ (2*Bw k N+3*Er1 k N N'/(a*(71/50)^n))*L+
      4*(L*∫ x, Sq N' c x ∂ξ)+(2*Er1 k N N'+8*2^n) := by
    rw [← sm N L,← sm N' L,← integral_const_mul]
    have r : (2*Bw k N+3*Er1 k N N'/(a*(71/50)^n))*L+
        ∫ x, 4*∑ s ∈ range L, (av (fx x) N' s-c)^2 ∂ξ+(2*Er1 k N N'+8*2^n) =
        ∫ x, ((2*Bw k N+3*Er1 k N N'/(a*(71/50)^n))*L+
        4*∑ s ∈ range L, (av (fx x) N' s-c)^2+(2*Er1 k N N'+8*2^n)) ∂ξ := by
      have c1 := (ct N' L).const_mul 4
      rw [iadd (by fun_prop) (by fun_prop),iadd (by fun_prop) (by fun_prop)]
      simp
    rw [r]
    refine integral_mono_ae (int_cont (ct N L)) (((integrable_const _).add
      ((int_cont (ct N' L)).const_mul 4)).add (integrable_const _)) ?_
    filter_upwards [TZ.ae_Xs hξ] with x hx
    have w := word_win hS h8 h h' n (by positivity) (ha n) hc (hx 0 L) (Sp_wd x L) (fx_abs x)
    rw [TT.length_wd] at w
    exact w
  have two (n : ℕ) : ∫ x, Sq N c x ∂ξ ≤ 2*Bw k N+3*Er1 k N N'/(a*(71/50)^n)+4*∫ x, Sq N' c x ∂ξ := by
    have t : Tendsto (fun L : ℕ => 2*Bw k N+3*Er1 k N N'/(a*(71/50)^n)+4*∫ x, Sq N' c x ∂ξ+
        (2*Er1 k N N'+8*2^n)/(L:ℝ)) atTop (𝓝 (2*Bw k N+3*Er1 k N N'/(a*(71/50)^n)+4*∫ x, Sq N' c x ∂ξ+0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [add_zero] at t
    refine ge_of_tendsto t ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have l0 : (0:ℝ) < L := Nat.cast_pos.2 hL
    have o := one n L
    rw [← sub_le_iff_le_add',le_div_iff₀ l0]
    linarith
  have t : Tendsto (fun n : ℕ => 2*Bw k N+3*Er1 k N N'/a*(50/71:ℝ)^n+4*∫ x, Sq N' c x ∂ξ) atTop
      (𝓝 (2*Bw k N+3*Er1 k N N'/a*0+4*∫ x, Sq N' c x ∂ξ)) :=
    (tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _)).add
      tendsto_const_nhds
  rw [mul_zero,add_zero] at t
  refine ge_of_tendsto' t fun n => (two n).trans (le_of_eq ?_)
  have : (50/71:ℝ)^n = ((71/50:ℝ)^n)⁻¹ := by rw [← inv_pow]; norm_num
  rw [this]; field_simp

/-- The mean ergodic theorem for A_N. -/
lemma erg_lim (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) :
    Tendsto (fun N => ∫ x, Sq N (2*mb ξ-3) x ∂ξ) atTop (𝓝 0) := by
  have := TT.MX.prob hξ
  have b := he.ae_tendsto_birkhoffAverage (int_cont (μ := ξ) (cont_sg 0))
  rw [int_sg hξ] at b
  have e (N : ℕ) (x : ℤ → Bool) : birkhoffAverage ℝ (zsh 1) (fun x : ℤ → Bool => sg (x 0)) N x = An N x := by
    unfold birkhoffAverage birkhoffSum An av fx
    rw [smul_eq_mul,div_eq_inv_mul]
    refine congrArg ((N:ℝ)⁻¹*·) (Finset.sum_congr rfl fun t _ => ?_)
    rw [TT.zsh_one_iterate,zero_add]
    change sg (x (0+(t:ℤ))) = _
    rw [zero_add]
  have m1 := TT.freq_mem_Icc (μ := ξ)
  have hc : |2*mb ξ-3| ≤ 1 := abs_le.2 ⟨by unfold mb; linarith [m1.1],by unfold mb; linarith [m1.2]⟩
  have t := tendsto_integral_of_dominated_convergence (μ := ξ) (F := fun N x => Sq N (2*mb ξ-3) x)
    (f := fun _ => (0:ℝ)) (fun _ => (4:ℝ)) (fun N => (Sq_cont N _).aestronglyMeasurable)
    (integrable_const _) (fun N => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Sq_nonneg _ _ _)]; exact Sq_le hc N x) (by
      filter_upwards [b] with x hx
      simp only [e] at hx
      have := (hx.sub_const (2*mb ξ-3)).pow 2
      simpa [Sq] using this)
  simpa using t

/-- The mean bias lies in [−1,1]. -/
lemma mb_abs [IsProbabilityMeasure ξ] : |2*mb ξ-3| ≤ 1 := by
  have m1 := TT.freq_mem_Icc (μ := ξ)
  exact abs_le.2 ⟨by unfold mb; linarith [m1.1],by unfold mb; linarith [m1.2]⟩

/-- **One ergodic law** ((6.1), for A_N in place of M_k). -/
theorem erg_win (hS : SS) (h8 : 8 ≤ k) (h : 0 < N) (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) :
    ∫ x, Sq N (2*mb ξ-3) x ∂ξ ≤ 2*Bw k N := by
  have := TT.MX.prob hξ
  have t := ((erg_lim hξ he).const_mul 4).const_add (2*Bw k N)
  rw [mul_zero,add_zero] at t
  refine ge_of_tendsto t ?_
  filter_upwards [eventually_gt_atTop 0] with N' h'
  exact inv_win hS h8 h h' hξ mb_abs

/-- The bounds are small for suitable k and N. -/
lemma Bw_small {ε : ℝ} (e0 : 0 < ε) : ∃ k ≥ 8, ∃ N > 0, Bw k N ≤ ε := by
  obtain ⟨k,hk,k8⟩ := ((De_lim |>.eventually_le_const (show (0:ℝ) < ε/4 by linarith)).and
    (eventually_ge_atTop 8)).exists
  have t : Tendsto (fun N : ℕ => 32*4^k/(N:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN,N0⟩ := ((t.eventually_le_const (show (0:ℝ) < ε/2 by linarith)).and
    (eventually_gt_atTop 0)).exists
  exact ⟨k,k8,N,N0,by unfold Bw; linarith⟩

/-- **Jensen.** If A_N is close to one constant, almost all components have the same mean. -/
theorem comp_of (hμ : μ ∈ MX) [IsFiniteMeasure μ] (h : ∀ ε > 0, ∃ N > 0, ∫ x, Sq N m x ∂μ ≤ ε) :
    ∀ᵐ ω ∂μ, mb (cK μ ω) = (3+m)/2 := by
  have := TT.MX.prob hμ
  have mm : Measurable fun ω => ENNReal.ofReal ((2*mb (cK μ ω)-3-m)^2) := by
    have : Measurable fun ω => (cK μ ω).real {x | x 0 = true} :=
      ((cK μ).measurable_coe DZ.measurableSet_TwA).ennreal_toReal
    unfold mb freq
    fun_prop
  have z : ∫⁻ ω, ENNReal.ofReal ((2*mb (cK μ ω)-3-m)^2) ∂μ = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε e0 _ => ?_) zero_le
    obtain ⟨N,N0,hN⟩ := h ε (NNReal.coe_pos.2 e0)
    rw [zero_add]
    have a : ∀ᵐ ω ∂μ, ENNReal.ofReal ((2*mb (cK μ ω)-3-m)^2) ≤ ∫⁻ x, ENNReal.ofReal (Sq N m x) ∂cK μ ω := by
      filter_upwards [FG.cK_mem hμ] with ω hω
      have := TT.MX.prob hω
      rw [← ofReal_integral_eq_lintegral_ofReal (int_cont (Sq_cont N m))
        (Eventually.of_forall fun x => Sq_nonneg N m x)]
      refine ENNReal.ofReal_le_ofReal ?_
      generalize cK μ ω = ζ at *
      have e : ∫ x, Sq N m x ∂ζ = ∫ x, (An N x-(2*mb ζ-3))^2 ∂ζ+(2*mb ζ-3-m)^2 := by
        have i1 := int_An hω N0
        have s (x : ℤ → Bool) : Sq N m x = (An N x-(2*mb ζ-3))^2+(2*(2*mb ζ-3-m)*An N x+
          ((2*mb ζ-3-m)^2-2*(2*mb ζ-3-m)*(2*mb ζ-3))) := by unfold Sq; ring
        simp only [s]
        have c1 := An_cont N
        rw [iadd (by fun_prop) (by fun_prop),iadd (by fun_prop) (by fun_prop),integral_const_mul,i1]
        simp
      rw [e]
      have : 0 ≤ ∫ x, (An N x-(2*mb ζ-3))^2 ∂ζ := integral_nonneg fun x => sq_nonneg _
      linarith
    refine (lintegral_mono_ae a).trans ?_
    have b := Measure.lintegral_bind (m := μ) (μ := fun ω => cK μ ω) (f := fun x => ENNReal.ofReal (Sq N m x))
      (cK μ).aemeasurable ((Sq_cont N m).measurable.ennreal_ofReal.aemeasurable)
    rw [← b]
    change ∫⁻ x, _ ∂(μ.bind (cK μ)) ≤ _
    rw [FG.bind_cK,← ofReal_integral_eq_lintegral_ofReal (int_cont (Sq_cont N m))
        (Eventually.of_forall fun x => Sq_nonneg N m x)]
    exact (ENNReal.ofReal_le_ofReal hN).trans (ENNReal.ofReal_coe_nnreal).le
  rw [lintegral_eq_zero_iff mm] at z
  filter_upwards [z] with ω hω
  have a : (2*mb (cK μ ω)-3-m)^2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hω
  have : 2*mb (cK μ ω)-3-m = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm a (sq_nonneg _))
  linarith

/-- The mean of μ, when almost all components have the mean b. -/
lemma mean_of_comp (hμ : μ ∈ MX) [IsFiniteMeasure μ] {b : ℝ} (h : ∀ᵐ ω ∂μ, mb (cK μ ω) = b) : mb μ = b := by
  have := TT.MX.prob hμ
  have e : ∀ᵐ ω ∂μ, cK μ ω {x | x 0 = true} = ENNReal.ofReal (b-1) := by
    filter_upwards [h,FG.cK_mem hμ] with ω hω hm
    have := TT.MX.prob hm
    rw [← hω,mb,add_sub_cancel_left,freq,ofReal_measureReal]
  have a : μ {x | x 0 = true} = ENNReal.ofReal (b-1) := by
    conv_lhs => rw [← FG.bind_cK (μ := μ)]
    rw [Measure.bind_apply (show MeasurableSet {x : ℤ → Bool | x 0 = true} from DZ.measurableSet_TwA) (cK μ).aemeasurable]
    change ∫⁻ ω, cK μ ω {x | x 0 = true} ∂μ = _
    rw [lintegral_congr_ae e]; simp
  obtain ⟨ω,hω,hm⟩ := (h.and (FG.cK_mem hμ)).exists
  have := TT.MX.prob hm
  have b1 : 0 ≤ b-1 := by rw [← hω,mb,add_sub_cancel_left]; exact measureReal_nonneg
  rw [mb,freq,measureReal_def,a,ENNReal.toReal_ofReal b1]; ring

/-- Mean squares pass to weak limits, with moving constants. -/
lemma weak_lim {ι : Type*} {l : Filter ι} [NeBot l] {ν : ι → ProbabilityMeasure (ℤ → Bool)}
    {ζ : ProbabilityMeasure (ℤ → Bool)} (t : Tendsto ν l (𝓝 ζ)) {c : ι → ℝ} (hc : ∀ i, |c i| ≤ 1)
    (tc : Tendsto c l (𝓝 m)) (hm : |m| ≤ 1) {b : ℝ}
    (h : ∀ ε > 0, ∀ᶠ i in l, ∫ x, Sq N (c i) x ∂(ν i : Measure (ℤ → Bool)) ≤ b+ε) :
    ∫ x, Sq N m x ∂(ζ : Measure (ℤ → Bool)) ≤ b := by
  have a := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 t
    (BoundedContinuousFunction.mkOfCompact ⟨Sq N m,Sq_cont N m⟩)
  refine le_of_forall_pos_le_add fun ε e0 => le_of_tendsto a ?_
  have tc := (tc.sub_const m).abs
  rw [sub_self,abs_zero] at tc
  filter_upwards [h (ε/2) (by linarith),tc.eventually_le_const (show (0:ℝ) < ε/8 by linarith)] with i h1 h2
  change ∫ x, Sq N m x ∂(ν i : Measure (ℤ → Bool)) ≤ _
  have p (x : ℤ → Bool) : Sq N m x ≤ Sq N (c i) x+ε/2 := by
    unfold Sq
    have a1 := abs_le.1 (An_abs N x)
    have a2 := abs_le.1 (hc i)
    have a3 := abs_le.1 hm
    have a4 : |(c i-m)*(2*An N x-c i-m)| ≤ ε/8*4 := by
      rw [abs_mul]
      exact mul_le_mul h2 (abs_le.2 ⟨by linarith [a1.1,a2.2,a3.2],by linarith [a1.2,a2.1,a3.1]⟩)
        (abs_nonneg _) (by linarith)
    have a5 := (abs_le.1 a4).2
    nlinarith
  refine (integral_mono (int_cont (Sq_cont N m)) ((int_cont (Sq_cont N (c i))).add (integrable_const _)) p).trans ?_
  change ∫ x, (Sq N (c i) x+ε/2) ∂(ν i : Measure (ℤ → Bool)) ≤ _
  rw [iadd (Sq_cont N (c i)) continuous_const]
  simp only [integral_const,probReal_univ,one_smul]
  linarith

/-- **Theorem 3.** Weak limits of ergodic laws on X have one mean, under (S). -/
theorem theorem_three (hS : SS) {ι : Type*} {l : Filter ι} [NeBot l]
    {ν : ι → ProbabilityMeasure (ℤ → Bool)} {ζ : ProbabilityMeasure (ℤ → Bool)} (t : Tendsto ν l (𝓝 ζ))
    (hν : ∀ i, (ν i : Measure (ℤ → Bool)) ∈ MX) (he : ∀ i, Ergodic (zsh 1) (ν i : Measure (ℤ → Bool))) :
    ∀ᵐ ω ∂(ζ : Measure (ℤ → Bool)), mb (cK (ζ : Measure (ℤ → Bool)) ω) = mb (ζ : Measure (ℤ → Bool)) := by
  have hζ := FG.MX_of_tendsto t hν
  have tb : Tendsto (fun i => 2*mb (ν i : Measure (ℤ → Bool))-3) l (𝓝 (2*mb (ζ : Measure (ℤ → Bool))-3)) := by
    have cl : IsClopen {x : ℤ → Bool | x 0 = true} := (isClopen_discrete {true}).preimage (continuous_apply 0)
    exact (((BD.tendsto_real t cl).const_add 1).const_mul 2).sub_const 3
  have h := comp_of (m := 2*mb (ζ : Measure (ℤ → Bool))-3) hζ fun ε e0 => by
    obtain ⟨k,k8,N,N0,hB⟩ := Bw_small (show 0 < ε/2 by linarith)
    refine ⟨N,N0,(weak_lim (b := 2*Bw k N) t (fun i => mb_abs) tb mb_abs fun δ d0 =>
      Eventually.of_forall fun i => ?_).trans (by linarith)⟩
    have := erg_win hS k8 N0 (hν i) (he i)
    linarith
  filter_upwards [h] with ω hω
  rw [hω]; ring

end Kol.Om
