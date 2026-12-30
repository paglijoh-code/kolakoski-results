import Foundations.Dynamics.Ergodic.Birkhoff
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# structure/unique-or-repeated, §2: the superadditive ergodic theorem

Kingman's theorem for functions a_n with 0 ≤ a_n ≤ Cn and a_{h+l} ≥ a_h + a_l∘T^h, for an ergodic T:
a_n/n converges almost surely to a constant (`super_ergodic`), which is at least every mean E a_h/h.
-/

namespace Kol.Uq
open MeasureTheory Filter Topology Finset

variable {Ω : Type*}

/-- Blocks: away from a bad set, every point starts a block of length at most N with a_n ≥ cn. -/
lemma blocks {T : Ω → Ω} {a : ℕ → Ω → ℝ} (nn : ∀ n w, 0 ≤ a n w) {x : Ω}
    (o : ∀ k h l, a h (T^[k] x)+a l (T^[k+h] x) ≤ a (h+l) (T^[k] x)) {B : Set Ω} {c : ℝ} (hc : 0 ≤ c)
    {N : ℕ} (hB : ∀ y ∉ B, ∃ n, 1 ≤ n ∧ n ≤ N ∧ c*n ≤ a n y) :
    ∀ L k, c*(L-N-∑ i ∈ range L, B.indicator (fun _ => (1:ℝ)) (T^[k+i] x)) ≤ a L (T^[k] x) := by
  have b0 (y) : 0 ≤ B.indicator (fun _ => (1:ℝ)) y := Set.indicator_nonneg (fun _ _ => zero_le_one) y
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro k
    have s0 (m j : ℕ) : 0 ≤ ∑ i ∈ range m, B.indicator (fun _ => (1:ℝ)) (T^[j+i] x) :=
      sum_nonneg fun _ _ => b0 _
    by_cases hL : L ≤ N
    · have : (L:ℝ) ≤ N := by exact_mod_cast hL
      refine le_trans (mul_nonpos_of_nonneg_of_nonpos hc ?_) (nn _ _)
      linarith [s0 L k]
    by_cases h : T^[k] x ∈ B
    · obtain ⟨m,rfl⟩ : ∃ m, L = 1+m := ⟨L-1,by omega⟩
      have i := ih m (by omega) (k+1)
      have j := o k 1 m
      have e : B.indicator (fun _ => (1:ℝ)) (T^[k+0] x) = 1 := Set.indicator_of_mem h _
      rw [sum_range_add,sum_range_one,e]
      simp only [← add_assoc] at i ⊢
      refine le_trans (le_of_eq ?_) (i.trans (by linarith [nn 1 (T^[k] x)]))
      push_cast; ring
    · obtain ⟨n,n1,n2,hn⟩ := hB _ h
      obtain ⟨m,rfl⟩ : ∃ m, L = n+m := ⟨L-n,by omega⟩
      have i := ih m (by omega) (k+n)
      have j := o k n m
      rw [sum_range_add]
      simp only [← add_assoc] at i ⊢
      refine le_trans ?_ ((add_le_add hn i).trans j)
      push_cast
      nlinarith [mul_nonneg hc (s0 n k)]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}

/-- **The superadditive ergodic theorem.** -/
theorem super_ergodic (hT : Ergodic T μ) {a : ℕ → Ω → ℝ} {C : ℝ} (ma : ∀ n, Measurable (a n))
    (nn : ∀ n w, 0 ≤ a n w) (ub : ∀ n w, a n w ≤ C*n)
    (su : ∀ᵐ w ∂μ, ∀ h l, a h w+a l (T^[h] w) ≤ a (h+l) w) :
    ∃ U : ℝ, (∀ᵐ w ∂μ, Tendsto (fun n : ℕ => a n w/n) atTop (𝓝 U)) ∧
      (∀ h : ℕ, 0 < h → (∫ w, a h w ∂μ)/h ≤ U) ∧ 0 ≤ U := by
  have mT := hT.1
  have orb : ∀ᵐ w ∂μ, ∀ k h l, a h (T^[k] w)+a l (T^[k+h] w) ≤ a (h+l) (T^[k] w) :=
    ae_all_iff.2 fun k => by
      filter_upwards [(mT.iterate k).quasiMeasurePreserving.ae su] with w h i l
      have := h i l
      rwa [← Function.iterate_add_apply,add_comm i k] at this
  have v0 (n : ℕ) (w) : 0 ≤ a n w/n := div_nonneg (nn _ _) (Nat.cast_nonneg _)
  have C0 : 0 ≤ C := by
    obtain ⟨w,_⟩ := su.exists
    have := (nn 1 w).trans (ub 1 w); simpa using this
  have v1 (n : ℕ) (w) : a n w/n ≤ C := div_le_of_le_mul₀ (Nat.cast_nonneg _) C0 (ub n w)
  have bu (w) : IsBoundedUnder (· ≤ ·) atTop fun n : ℕ => a n w/n := isBoundedUnder_of ⟨C,fun n => v1 n w⟩
  have bl (w) : IsBoundedUnder (· ≥ ·) atTop fun n : ℕ => a n w/n := isBoundedUnder_of ⟨0,fun n => v0 n w⟩
  let u : Ω → ℝ := fun w => limsup (fun n : ℕ => a n w/n) atTop
  have mu : Measurable u := Measurable.limsup fun n => (ma n).div_const _
  have u0 (w) : 0 ≤ u w := le_limsup_of_frequently_le (Frequently.of_forall fun n => v0 n w) (bu w)
  have u1 (w) : u w ≤ C := limsup_le_of_le (bl w).isCoboundedUnder_le (Eventually.of_forall fun n => v1 n w)
  have iu : Integrable u μ := .of_bound mu.aestronglyMeasurable C (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (u0 w)]; exact u1 w)
  have dec : ∀ᵐ w ∂μ, u (T w) ≤ u w := by
    filter_upwards [su] with w h
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine limsup_le_of_le (bl _).isCoboundedUnder_le ?_
    have e1 := (tendsto_add_atTop_nat 1).eventually
      (eventually_lt_of_limsup_lt (show u w < u w+ε/2 by linarith) (bu w))
    have e2 := (tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const (show 0 < ε/2 by linarith)
    filter_upwards [e1,e2,eventually_gt_atTop 0] with n h1 h2 h3
    have p : (0:ℝ) < n := by exact_mod_cast h3
    have q := h 1 n
    rw [Function.iterate_one,add_comm 1 n] at q
    have r := ub (n+1) w
    push_cast at h1 r
    rw [div_lt_iff₀ (by linarith)] at h1
    rw [div_lt_iff₀ p] at h2
    rw [div_le_iff₀ p]
    have : a (n+1) w ≤ (u w+ε/2)*n+C := by
      rw [← div_le_iff₀ (by linarith)] at r
      have g : a (n+1) w = a (n+1) w/((n:ℝ)+1)*n+a (n+1) w/((n:ℝ)+1) := by field_simp
      have g2 : a (n+1) w/((n:ℝ)+1) ≤ u w+ε/2 := by rw [div_le_iff₀ (by linarith)]; exact h1.le
      rw [g]; nlinarith
    nlinarith [nn 1 w]
  have inv : u ∘ T =ᵐ[μ] u := by
    have i2 : Integrable (u ∘ T) μ := mT.integrable_comp_of_integrable iu
    have z : ∫ w, (u w-(u ∘ T) w) ∂μ = 0 := by
      rw [integral_sub iu i2]
      have : ∫ w, (u ∘ T) w ∂μ = ∫ w, u w ∂μ := by
        conv_rhs => rw [← mT.map_eq]
        exact (integral_map mT.measurable.aemeasurable mu.aestronglyMeasurable).symm
      rw [this,sub_self]
    have := (integral_eq_zero_iff_of_nonneg_ae (dec.mono fun w h => sub_nonneg.2 h) (iu.sub i2)).1 z
    filter_upwards [this] with w h
    exact (sub_eq_zero.1 h).symm
  obtain ⟨U,hU⟩ := hT.ae_eq_const_of_ae_eq_comp_ae mu.aestronglyMeasurable inv
  have U0 : 0 ≤ U := by
    obtain ⟨w,h⟩ := hU.exists
    have h : u w = U := h
    rw [← h]; exact u0 w
  -- the lower bound
  have low (c : ℝ) (hc : c < U) : ∀ᵐ w ∂μ, ∀ᶠ n : ℕ in atTop, c < a n w/n := by
    by_cases cn : c < 0
    · exact ae_of_all _ fun w => Eventually.of_forall fun n => cn.trans_le (v0 n w)
    push Not at cn
    obtain ⟨d,cd,dU⟩ := exists_between hc
    have d0 : 0 < d := cn.trans_lt cd
    let B : ℕ → Set Ω := fun N => ⋂ n ∈ Finset.Icc 1 N, {w | a n w < d*n}
    have mB (N) : MeasurableSet (B N) :=
      Finset.measurableSet_biInter _ fun n _ => measurableSet_lt (ma n) measurable_const
    have anti : Antitone B := fun N M h => Set.biInter_mono (Finset.Icc_subset_Icc_right h) fun _ _ => subset_rfl
    have nul : μ (⋂ N, B N) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hU)
      intro w hw e
      have e : u w = U := e
      have f := frequently_lt_of_lt_limsup (bl w).isCoboundedUnder_le (show d < u w by rw [e]; exact dU)
      obtain ⟨n,h1,h2⟩ := (f.and_eventually (eventually_gt_atTop 0)).exists
      have h3 : a n w < d*n := Set.mem_iInter₂.1 (Set.mem_iInter.1 hw n) n (Finset.mem_Icc.2 ⟨h2,le_rfl⟩)
      rw [lt_div_iff₀ (by exact_mod_cast h2)] at h1
      exact lt_asymm h1 h3
    have lim : Tendsto (fun N => μ.real (B N)) atTop (𝓝 0) := by
      have := tendsto_measure_iInter_atTop (μ := μ) (fun N => (mB N).nullMeasurableSet) anti ⟨0,measure_ne_top _ _⟩
      rw [nul] at this
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
    have gap : 0 < 1-c/d := by rw [sub_pos,div_lt_one d0]; exact cd
    obtain ⟨N,hN⟩ := (lim.eventually_lt_const gap).exists
    have ii : Integrable ((B N).indicator fun _ => (1:ℝ)) μ := (integrable_const 1).indicator (mB N)
    filter_upwards [orb,hT.ae_tendsto_birkhoffAverage ii] with w o b
    have e1 : ∫ y, (B N).indicator (fun _ => (1:ℝ)) y ∂μ = μ.real (B N) := integral_indicator_one (mB N)
    rw [e1] at b
    have hB : ∀ y ∉ B N, ∃ n, 1 ≤ n ∧ n ≤ N ∧ d*n ≤ a n y := by
      intro y hy
      by_contra g
      push Not at g
      exact hy (Set.mem_iInter₂.2 fun n hn => g n (Finset.mem_Icc.1 hn).1 (Finset.mem_Icc.1 hn).2)
    have key := blocks nn o d0.le hB
    have t : Tendsto (fun n : ℕ => d*(1-(N:ℝ)/n-birkhoffAverage ℝ T ((B N).indicator fun _ => (1:ℝ)) n w))
        atTop (𝓝 (d*(1-0-μ.real (B N)))) :=
      ((tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)).sub b).const_mul d
    have big : c < d*(1-0-μ.real (B N)) := by
      have : c/d < 1-0-μ.real (B N) := by linarith
      rw [div_lt_iff₀ d0] at this; linarith
    filter_upwards [t.eventually_const_lt big,eventually_gt_atTop 0] with n h1 h2
    have p : (0:ℝ) < n := by exact_mod_cast h2
    refine h1.trans_le ?_
    rw [le_div_iff₀ p]
    refine le_trans (le_of_eq ?_) (key n 0)
    rw [birkhoffAverage,birkhoffSum,smul_eq_mul]
    simp only [Nat.zero_add]
    field_simp
  have conv : ∀ᵐ w ∂μ, Tendsto (fun n : ℕ => a n w/n) atTop (𝓝 U) := by
    have : ∀ᵐ w ∂μ, ∀ q : ℚ, (q:ℝ) < U → ∀ᶠ n : ℕ in atTop, (q:ℝ) < a n w/n :=
      ae_all_iff.2 fun q => by
        by_cases h : (q:ℝ) < U
        · filter_upwards [low q h] with w hw _ using hw
        · exact ae_of_all _ fun _ g => absurd g h
    filter_upwards [this,hU] with w h e
    have e : u w = U := e
    refine tendsto_order.2 ⟨fun c hc => ?_,fun c hc => ?_⟩
    · obtain ⟨q,h1,h2⟩ := exists_rat_btwn hc
      exact (h q h2).mono fun n hn => h1.trans hn
    · exact eventually_lt_of_limsup_lt (show u w < c by rw [e]; exact hc) (bu w)
  refine ⟨U,conv,fun h hh => ?_,U0⟩
  have ia (n) : Integrable (a n) μ := .of_bound (ma n).aestronglyMeasurable (C*n) (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (nn n w)]; exact ub n w)
  have grow (k : ℕ) : k*∫ w, a h w ∂μ ≤ ∫ w, a (k*h) w ∂μ := by
    induction k with
    | zero => simpa using integral_nonneg (nn _)
    | succ k ih =>
      have m := mT.iterate (k*h)
      have e : ∫ w, a h (T^[k*h] w) ∂μ = ∫ w, a h w ∂μ := by
        conv_rhs => rw [← m.map_eq]
        exact (integral_map m.measurable.aemeasurable (ma h).aestronglyMeasurable).symm
      have := integral_mono_ae ((ia (k*h)).add (m.integrable_comp_of_integrable (ia h))) (ia (k*h+h))
        (su.mono fun w g => g (k*h) h)
      have s : ∫ w, (a (k*h)+a h ∘ T^[k*h]) w ∂μ = ∫ w, a (k*h) w ∂μ+∫ w, a h (T^[k*h] w) ∂μ :=
        integral_add (ia _) (m.integrable_comp_of_integrable (ia h))
      rw [s,e] at this
      rw [Nat.succ_mul]; push_cast; linarith
  have dom : Tendsto (fun n : ℕ => ∫ w, a n w/n ∂μ) atTop (𝓝 U) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun (n : ℕ) w => a n w/n)
      (f := fun _ => U) (fun _ => C) (fun n => ((ma n).div_const _).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun w => by
        rw [Real.norm_eq_abs,abs_of_nonneg (v0 n w)]; exact v1 n w) conv
    simpa using this
  have sub := dom.comp (tendsto_id.atTop_mul_const' hh)
  refine ge_of_tendsto sub ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have p : (0:ℝ) < k := by exact_mod_cast hk
  have q : (0:ℝ) < h := by exact_mod_cast hh
  show _ ≤ ∫ w, a (k*h) w/((k*h:ℕ):ℝ) ∂μ
  rw [integral_div,div_le_div_iff₀ q (by positivity)]
  push_cast
  nlinarith [grow k]

end Kol.Uq
