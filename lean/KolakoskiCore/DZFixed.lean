import KolakoskiCore.DZPalm
import KolakoskiCore.DZReturn
import Foundations.Dynamics.Ergodic.EmpiricalLimit

/-!
# dekking-zero-one §10.6: Palm-fixed laws with the extreme means (Theorem 11(a))

The rows of an extremal expansion, weighted by `λ^{-i}` over a suitable window of levels, converge
to a law `ν` with `λΛν = ν`.  The window comes from the two-sided subexponential control of
`λ^{-i}L_i`, so no ergodic theory on the space of laws is needed.

* `exists_fixed`: a Palm-fixed law of mean `λ`, from good windows.
* `theorem11a`: `λ₋` and `λ₊` are the least and the largest means of Palm-fixed laws.
* `ratio_le`: `ℓ₋(n)/ℓ₊(n) ≤ 3(λ₋/λ₊)ⁿ`.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-- The site sum `ξ_i(g)` over a row. -/
noncomputable def xi (x : ℤ → Bool) (L : ℕ) (g : (ℤ → Bool) → ℝ) : ℝ :=
  ∑ m ∈ Finset.range L, g (zsh (m : ℤ) x)

/-- `1_{Bs} · g ∘ Δ`. -/
noncomputable def FF (g : (ℤ → Bool) → ℝ) : (ℤ → Bool) → ℝ := Bs.indicator (g ∘ Dz)

lemma xi_FF {x : ℤ → Bool} (hN : NoTri x) (h0 : IsRS x 0) (g : (ℤ → Bool) → ℝ) (L : ℕ) :
    xi x (rs x L).toNat (FF g) = xi (Dz x) L g := by
  induction L with
  | zero => simp [xi]
  | succ L ih =>
    have h1 := rs_nonneg hN h0 L
    have h2 : rs x ((L : ℤ) + 1) = rs x L + val (Dz x L) := rs_succ_eq hN h0 L
    have h3 : FF g (zsh (rs x L) x) = g (zsh L (Dz x)) := by
      rw [FF, Set.indicator_of_mem, Function.comp_apply, Dz_shift hN h0]
      exact mem_Bs_iff.2 (isRS_zsh.2 (by simpa using isRS_rs hN h0 L))
    have h9 : xi (Dz x) (L + 1) g = xi (Dz x) L g + g (zsh L (Dz x)) := Finset.sum_range_succ _ _
    rw [h9, ← ih, xi, xi]
    push_cast
    rw [h2]
    have e : (((rs x L).toNat : ℕ) : ℤ) = rs x L := by omega
    cases h4 : Dz x L with
    | false =>
      rw [show (rs x L + (val false : ℕ)).toNat = (rs x L).toNat + 1 by simp [val]; omega,
        Finset.sum_range_succ, e, h3]
    | true =>
      rw [show (rs x L + (val true : ℕ)).toNat = (rs x L).toNat + 1 + 1 by simp [val]; omega,
        Finset.sum_range_succ, Finset.sum_range_succ, e, h3]
      have h5 : FF g (zsh (((rs x L).toNat + 1 : ℕ) : ℤ) x) = 0 := by
        rw [FF, Set.indicator_of_notMem]
        intro h
        have h6 := mem_Bs_iff.1 h
        rw [isRS_zsh, zero_add] at h6
        have h7 : Dz x L = decide (x (rs x L) = x (rs x L + 1)) := rfl
        rw [h4] at h7
        have h8 : x (rs x L) = x (rs x L + 1) := by simpa using h7.symm
        push_cast at h6
        rw [e, IsRS, add_sub_cancel_right] at h6
        exact h6 h8
      rw [h5, add_zero]

lemma xi_shift (x : ℤ → Bool) (L : ℕ) (g : (ℤ → Bool) → ℝ) :
    xi x L (g ∘ zsh 1) - xi x L g = g (zsh L x) - g x := by
  rw [xi, xi, ← Finset.sum_sub_distrib]
  have : ∀ m : ℕ, (g ∘ zsh 1) (zsh (m : ℤ) x) - g (zsh (m : ℤ) x) =
      g (zsh ((m + 1 : ℕ) : ℤ) x) - g (zsh (m : ℤ) x) := fun m => by
    rw [Function.comp_apply, zsh_zsh]; congr 3; push_cast; ring
  rw [Finset.sum_congr rfl fun m _ => this m, Finset.sum_range_sub (fun m : ℕ => g (zsh (m : ℤ) x))]
  simp [zsh_zero]

lemma xi_le {g : (ℤ → Bool) → ℝ} {M : ℝ} (hM : ∀ x, |g x| ≤ M) (x : ℤ → Bool) (L : ℕ) :
    |xi x L g| ≤ L * M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ => hM _).trans ?_)
  simp

lemma Em.xi_step {t : ℕ → Bool} {x : ℕ → ℤ → Bool} (h : Em t x) (i : ℕ) (g : (ℤ → Bool) → ℝ) :
    xi (x (i + 1)) (Wt t (i + 1)).length (FF g) = xi (x i) (Wt t i).length g := by
  have := xi_FF (h.noTri i) (h.rs0 i) g (Wt t i).length
  rwa [Ray.Em.rs_len h i, Int.toNat_natCast, h.der] at this

lemma continuous_FF {g : (ℤ → Bool) → ℝ} (hg : Continuous g) : Continuous (FF g) :=
  isClopen_Bs.continuous_indicator (hg.comp continuous_Dz)

/-- The weighted length `λ^{-i}L_i`. -/
noncomputable def ww (l : ℝ) (t : ℕ → Bool) (i : ℕ) : ℝ := l⁻¹ ^ i * (Wt t i).length

lemma one_le_Wt (t : ℕ → Bool) (i : ℕ) : 1 ≤ (Wt t i).length := by
  rw [Wt_eq_W]; exact (one_le_lm _).trans (lm_le _)

lemma ww_pos {l : ℝ} (hl : 0 < l) (t : ℕ → Bool) (i : ℕ) : 0 < ww l t i := by
  have : (1 : ℝ) ≤ (Wt t i).length := by exact_mod_cast one_le_Wt t i
  unfold ww; positivity

/-- One stage: a probability on `X`, nearly invariant and nearly fixed by `λΛ`. -/
lemma stage {l : ℝ} (hl : 0 < l) (t : ℕ → Bool) {a N J : ℕ} (hN : 1 ≤ N) (hJ : 1 ≤ J) {δ : ℝ}
    (h1 : ww l t a + ww l t (a + N) ≤ δ * ∑ k ∈ Finset.range N, ww l t (a + 1 + k))
    (h2 : ∀ k < N, J ≤ (Wt t (a + 1 + k)).length) :
    ∃ ν : ProbabilityMeasure (ℤ → Bool), (∀ᵐ x ∂(ν : Measure (ℤ → Bool)), x ∈ Xs) ∧
      ∀ (g : (ℤ → Bool) → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) →
        |∫ x, (g ∘ zsh 1) x ∂(ν : Measure (ℤ → Bool)) - ∫ x, g x ∂(ν : Measure (ℤ → Bool))| ≤ 2 * M / J ∧
        |l * ∫ x, FF g x ∂(ν : Measure (ℤ → Bool)) - ∫ x, g x ∂(ν : Measure (ℤ → Bool))| ≤ δ * M := by
  obtain ⟨x, hx⟩ := exists_em' t
  set Z := ∑ k ∈ Finset.range N, ww l t (a + 1 + k) with hZ
  have hZ0 : 0 < Z := Finset.sum_pos (fun k _ => ww_pos hl t _) ⟨0, Finset.mem_range.2 hN⟩
  let c : ℕ → ℝ := fun k => l⁻¹ ^ (a + 1 + k) / Z
  have hc : ∀ k, 0 < c k := fun k => by positivity
  let ν : Measure (ℤ → Bool) := ∑ k ∈ Finset.range N, ENNReal.ofReal (c k) •
    ∑ m ∈ Finset.range (Wt t (a + 1 + k)).length, Measure.dirac (zsh (m : ℤ) (x (a + 1 + k)))
  have hint : ∀ g : (ℤ → Bool) → ℝ, Continuous g → ∫ y, g y ∂ν =
      ∑ k ∈ Finset.range N, c k * xi (x (a + 1 + k)) (Wt t (a + 1 + k)).length g := fun g hg => by
    have hd : ∀ y : ℤ → Bool, Integrable g (Measure.dirac y) := fun y =>
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    have hs : ∀ k, Integrable g (∑ m ∈ Finset.range (Wt t (a + 1 + k)).length,
        Measure.dirac (zsh (m : ℤ) (x (a + 1 + k)))) := fun k =>
      integrable_finsetSum_measure.2 fun m _ => hd _
    rw [integral_finsetSum_measure fun k _ => (hs k).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_smul_measure, integral_finsetSum_measure fun m _ => hd _,
      ENNReal.toReal_ofReal (hc k).le, smul_eq_mul, xi]
    congr 1
    exact Finset.sum_congr rfl fun m _ => integral_dirac' _ _ hg.stronglyMeasurable
  have hP : IsProbabilityMeasure ν := by
    have hfin : IsFiniteMeasure ν := by
      refine ⟨?_⟩
      simp only [ν, FunLike.coe_sum, Finset.sum_apply, smul_apply]
      refine ENNReal.sum_lt_top.2 fun k _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      exact ENNReal.sum_lt_top.2 fun m _ => measure_lt_top _ _
    have := hint (fun _ => 1) continuous_const
    rw [integral_const, smul_eq_mul, mul_one] at this
    refine ⟨?_⟩
    have h3 : ν.real univ = 1 := by
      refine this.trans (Eq.trans ?_ (div_self hZ0.ne'))
      nth_rw 1 [hZ]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [c, xi, ww, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [measureReal_def] at h3
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν univ), h3, ENNReal.ofReal_one]
  refine ⟨⟨ν, hP⟩, ?_, fun g M hg hM => ⟨?_, ?_⟩⟩
  · change ∀ᵐ y ∂ν, y ∈ Xs
    rw [ae_iff]
    change ν (Xsᶜ) = 0
    simp only [ν, FunLike.coe_sum, Finset.sum_apply, smul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.sum_eq_zero, smul_zero]
    intro m _
    rw [Measure.dirac_apply' _ measurableSet_Xs.compl, Set.indicator_of_notMem]
    exact fun h => h (zsh_mem_Xs (hx.mem_Xs _) _)
  · change |∫ y, (g ∘ zsh 1) y ∂ν - ∫ y, g y ∂ν| ≤ _
    rw [hint _ (hg.comp (continuous_zsh 1)), hint g hg, ← Finset.sum_sub_distrib]
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (x 0))
    have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
    calc _ ≤ ∑ k ∈ Finset.range N, (2 * M / J) * (ww l t (a + 1 + k) / Z) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          rw [← mul_sub, xi_shift, abs_mul, abs_of_pos (hc k)]
          have h3 : |g (zsh (Wt t (a + 1 + k)).length (x (a + 1 + k))) - g (x (a + 1 + k))| ≤ 2 * M := by
            refine (abs_sub _ _).trans ?_
            linarith [hM (zsh (Wt t (a + 1 + k)).length (x (a + 1 + k))), hM (x (a + 1 + k))]
          have h4 : (J : ℝ) ≤ (Wt t (a + 1 + k)).length := by exact_mod_cast h2 k (Finset.mem_range.1 hk)
          calc _ ≤ c k * (2 * M) := mul_le_mul_of_nonneg_left h3 (hc k).le
            _ = (2 * M / J) * (c k * J) := by field_simp
            _ ≤ (2 * M / J) * (c k * (Wt t (a + 1 + k)).length) := by gcongr
            _ = _ := by simp only [c, ww]; ring
      _ = 2 * M / J := by rw [← Finset.mul_sum, ← Finset.sum_div, ← hZ, div_self hZ0.ne', mul_one]
  · change |l * ∫ y, FF g y ∂ν - ∫ y, g y ∂ν| ≤ _
    rw [hint _ (continuous_FF hg), hint g hg]
    let f : ℕ → ℝ := fun k => l⁻¹ ^ (a + k) / Z * xi (x (a + k)) (Wt t (a + k)).length g
    have e1 : l * ∑ k ∈ Finset.range N, c k * xi (x (a + 1 + k)) (Wt t (a + 1 + k)).length (FF g) =
        ∑ k ∈ Finset.range N, f k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [c, f]
      rw [show a + 1 + k = a + k + 1 by ring, Ray.Em.xi_step hx, pow_succ]
      field_simp
    have e2 : ∑ k ∈ Finset.range N, c k * xi (x (a + 1 + k)) (Wt t (a + 1 + k)).length g =
        ∑ k ∈ Finset.range N, f (k + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [c, f]
      rw [show a + 1 + k = a + (k + 1) by ring]
    have hf : ∀ k, |f k| ≤ ww l t (a + k) / Z * M := fun k => by
      simp only [f]
      rw [abs_mul, abs_of_pos (by positivity)]
      refine (mul_le_mul_of_nonneg_left (xi_le hM _ _) (by positivity)).trans (le_of_eq ?_)
      rw [ww]; ring
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (x 0))
    rw [e1, e2, ← neg_sub, abs_neg, ← Finset.sum_sub_distrib, Finset.sum_range_sub f]
    have h3 := abs_sub (f N) (f 0)
    have h4 := hf N
    have h5 := hf 0
    rw [add_zero] at h5
    have h6 : (ww l t a + ww l t (a + N)) / Z ≤ δ := (div_le_iff₀ hZ0).2 h1
    calc _ ≤ (ww l t a + ww l t (a + N)) / Z * M := by rw [add_div, add_mul]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 hM0

/-- A good window. -/
def Good11 (l : ℝ) : Prop := ∀ (δ : ℝ) (J : ℕ), 0 < δ → 1 ≤ J → ∃ (t : ℕ → Bool) (a N : ℕ), 1 ≤ N ∧
  ww l t a + ww l t (a + N) ≤ δ * ∑ k ∈ Finset.range N, ww l t (a + 1 + k) ∧
  ∀ k < N, J ≤ (Wt t (a + 1 + k)).length

/-- From good windows, a Palm-fixed law of mean `λ`. -/
theorem exists_fixed {l : ℝ} (hl : 0 < l) (H : Good11 l) :
    ∃ μ ∈ MX, Palm μ = μ ∧ mb μ = l := by
  have hst : ∀ n : ℕ, ∃ ν : ProbabilityMeasure (ℤ → Bool),
      (∀ᵐ x ∂(ν : Measure (ℤ → Bool)), x ∈ Xs) ∧
      ∀ (g : (ℤ → Bool) → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) →
        |∫ x, (g ∘ zsh 1) x ∂(ν : Measure (ℤ → Bool)) - ∫ x, g x ∂(ν : Measure (ℤ → Bool))| ≤
          2 * M * (1 / ((n : ℝ) + 1)) ∧
        |l * ∫ x, FF g x ∂(ν : Measure (ℤ → Bool)) - ∫ x, g x ∂(ν : Measure (ℤ → Bool))| ≤
          M * (1 / ((n : ℝ) + 1)) := fun n => by
    obtain ⟨t, a, N, h1, h2, h3⟩ := H (1 / ((n : ℝ) + 1)) (n + 1) (by positivity) (by omega)
    obtain ⟨ν, h4, h5⟩ := stage hl t h1 (by omega) h2 h3
    refine ⟨ν, h4, fun g M hg hM => ?_⟩
    have := h5 g M hg hM
    push_cast at this
    rw [mul_one_div, mul_comm M]; exact this
  choose ν hν1 hν2 using hst
  obtain ⟨μ, U, hU, hμ⟩ := exists_weakLimit ν
  have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  have hb : ∀ g : (ℤ → Bool) → ℝ, Continuous g → ∃ M, ∀ x, |g x| ≤ M := fun g hg => by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    exact ⟨M, fun x => hM x (mem_univ x)⟩
  have h1 : ∀ g : (ℤ → Bool) → ℝ, Continuous g →
      ∫ x, (g ∘ zsh 1) x ∂(μ : Measure (ℤ → Bool)) = ∫ x, g x ∂(μ : Measure (ℤ → Bool)) := fun g hg => by
    obtain ⟨M, hM⟩ := hb g hg
    have a1 := (hμ _ (hg.comp (continuous_zsh 1))).sub (hμ g hg)
    refine sub_eq_zero.1 (tendsto_nhds_unique a1 (squeeze_zero_norm
      (a := fun n : ℕ => 2 * M * (1 / ((n : ℝ) + 1))) (fun n => (hν2 n g M hg hM).1)
      (by simpa only [mul_zero] using hz.const_mul (2 * M))))
  have h2 : ∀ g : (ℤ → Bool) → ℝ, Continuous g →
      l * ∫ x, FF g x ∂(μ : Measure (ℤ → Bool)) = ∫ x, g x ∂(μ : Measure (ℤ → Bool)) := fun g hg => by
    obtain ⟨M, hM⟩ := hb g hg
    have a1 := ((hμ _ (continuous_FF hg)).const_mul l).sub (hμ g hg)
    refine sub_eq_zero.1 (tendsto_nhds_unique a1 (squeeze_zero_norm
      (a := fun n : ℕ => M * (1 / ((n : ℝ) + 1))) (fun n => (hν2 n g M hg hM).2)
      (by simpa only [mul_zero] using hz.const_mul (M))))
  have hS : MeasurePreserving (zsh 1) (μ : Measure (ℤ → Bool)) μ := by
    refine ⟨measurable_zsh 1, ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_⟩
    rw [integral_map (measurable_zsh 1).aemeasurable g.continuous.aestronglyMeasurable]
    exact h1 g g.continuous
  have hX : (μ : Measure (ℤ → Bool)) Xsᶜ = 0 := by
    let _ := TopologicalSpace.metrizableSpaceMetric (ℤ → Bool)
    have hc : Continuous fun x : ℤ → Bool => Metric.infDist x Xs := Metric.continuous_infDist_pt _
    have a1 := hμ _ hc
    have a2 : ∀ n, ∫ x, Metric.infDist x Xs ∂(ν n : Measure (ℤ → Bool)) = 0 := fun n => by
      rw [integral_eq_zero_of_ae]
      filter_upwards [hν1 n] with x hx
      exact Metric.infDist_zero_of_mem hx
    simp only [a2] at a1
    have a3 := tendsto_nhds_unique a1 tendsto_const_nhds
    rw [integral_eq_zero_iff_of_nonneg (fun x => Metric.infDist_nonneg)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at a3
    refine measure_mono_null (t := {x | ¬ Metric.infDist x Xs = 0}) (fun x hx h => hx ?_) a3
    exact (isClosed_Xs.mem_iff_infDist_zero nonempty_Xs).2 h
  have hMX : (μ : Measure (ℤ → Bool)) ∈ MX := ⟨inferInstance, hS, hX⟩
  have hL : ENNReal.ofReal l • ((μ : Measure (ℤ → Bool)).restrict Bs).map Dz = μ := by
    have : IsFiniteMeasure (ENNReal.ofReal l • ((μ : Measure (ℤ → Bool)).restrict Bs).map Dz) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_smul_measure, integral_map measurable_Dz.aemeasurable
      g.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hl.le, smul_eq_mul,
      ← h2 g g.continuous, FF, integral_indicator isClopen_Bs.isOpen.measurableSet]
    rfl
  have hB : ENNReal.ofReal l * (μ : Measure (ℤ → Bool)) Bs = 1 := by
    have := congrArg (fun m : Measure (ℤ → Bool) => m univ) hL
    simpa [Measure.map_apply measurable_Dz MeasurableSet.univ] using this
  have hP : Palm (μ : Measure (ℤ → Bool)) = μ := by
    rw [Palm, ← ENNReal.eq_inv_of_mul_eq_one_left hB]; exact hL
  refine ⟨μ, hMX, hP, ?_⟩
  have h3 := Bs_real hMX
  rw [hP] at h3
  have h4 : l * (μ : Measure (ℤ → Bool)).real Bs = 1 := by
    have := congrArg ENNReal.toReal hB
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hl.le, ENNReal.toReal_one] at this
  rw [h3] at h4
  have h5 : mb (μ : Measure (ℤ → Bool)) ≠ 0 := by intro h; simp [h] at h4
  field_simp at h4
  exact h4.symm

/-! ### Windows -/

lemma window {δ : ℝ} (hδ : 0 < δ) : ∃ η : ℝ, 1 < η ∧ ∀ᶠ m : ℕ in atTop, ∀ w : ℕ → ℝ,
    (∀ i, m ≤ i → i ≤ 3 * m → (25 * η ^ (4 * m))⁻¹ ≤ w i ∧ w i ≤ 25 * η ^ (4 * m)) →
    ∃ k < m, w (2 * m - k - 1) + w (2 * m + k + 1) ≤
      δ * ∑ j ∈ Finset.range (2 * k + 1), w (2 * m - k + j) := by
  set η : ℝ := (1 + δ) ^ ((16 : ℕ) : ℝ)⁻¹ with hη
  have h1 : 1 < η := Real.one_lt_rpow (by linarith) (by positivity)
  have h2 : η ^ 16 = 1 + δ := Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  refine ⟨η, h1, ?_⟩
  have h3 : 1 < η ^ 8 := one_lt_pow₀ h1 (by norm_num)
  have h4 := (tendsto_pow_const_div_const_pow_of_one_lt 1 h3)
  filter_upwards [h4.eventually_lt_const (show (0 : ℝ) < 1 / 1875 by norm_num), eventually_ge_atTop 1]
    with m hm hm1 w hw
  by_contra! hcon
  set S : ℕ → ℝ := fun k => ∑ j ∈ Finset.range (2 * k + 1), w (2 * m - k + j) with hS
  have hstep : ∀ k < m, (1 + δ) * S k ≤ S (k + 1) := fun k hk => by
    have e : S (k + 1) = w (2 * m - k - 1) + S k + w (2 * m + k + 1) := by
      simp only [hS]
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ', add_comm (∑ _ ∈ _, _) (w _)]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; omega
      · congr 1; omega
    rw [e]; linarith [hcon k hk]
  have hK : 0 < η ^ (4 * m) := by positivity
  have hS0 : (25 * η ^ (4 * m))⁻¹ ≤ S 0 := by
    simp only [hS]; simpa using (hw (2 * m) (by omega) (by omega)).1
  have hind : ∀ k ≤ m, (1 + δ) ^ k * S 0 ≤ S k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      refine le_trans ?_ (hstep k hk)
      rw [pow_succ, mul_comm ((1 + δ) ^ k), mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
  have hSm : S m ≤ (2 * m + 1) * (25 * η ^ (4 * m)) := by
    refine (Finset.sum_le_sum fun j hj => (hw _ ?_ ?_).2).trans (le_of_eq ?_)
    · omega
    · have := Finset.mem_range.1 hj; omega
    · simp
  have h5 := hind m le_rfl
  have h6 : (1 + δ) ^ m = η ^ (8 * m) * (η ^ (4 * m) * η ^ (4 * m)) := by
    rw [← h2, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have h7 : (1 + δ) ^ m * (25 * η ^ (4 * m))⁻¹ ≤ (2 * m + 1) * (25 * η ^ (4 * m)) :=
    (mul_le_mul_of_nonneg_left hS0 (by positivity)).trans (h5.trans hSm)
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), h6] at h7
  have h8 : η ^ (8 * m) ≤ 625 * (2 * m + 1) := by
    have : 0 < η ^ (4 * m) * η ^ (4 * m) := by positivity
    refine le_of_mul_le_mul_right ?_ this
    linarith
  rw [pow_one, div_lt_iff₀ (by positivity), ← pow_mul] at hm
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  linarith

/-- Two-sided subexponential control of `λ^{-i}L_i` along some chain gives good windows. -/
lemma good_of {l : ℝ} (hl : 0 < l) (hl2 : l ≤ 2)
    (H : ∀ η : ℝ, 1 < η → ∀ᶠ m : ℕ in atTop, ∃ t : ℕ → Bool, ∀ i, m ≤ i → i ≤ 3 * m →
      (25 * η ^ (4 * m))⁻¹ ≤ ww l t i ∧ ww l t i ≤ 25 * η ^ (4 * m)) : Good11 l := by
  intro δ J hδ hJ
  obtain ⟨η, h1, h2⟩ := window (δ := δ / 3) (by positivity)
  obtain ⟨m, h3, ⟨t, h4⟩, h5⟩ := (h2.and ((H η h1).and (eventually_ge_atTop (J + 3)))).exists
  obtain ⟨k, hk, h6⟩ := h3 (ww l t) h4
  refine ⟨t, 2 * m - k - 1, 2 * k + 1, by omega, ?_, fun j hj => ?_⟩
  · have e : ∀ j, 2 * m - k - 1 + 1 + j = 2 * m - k + j := fun j => by omega
    simp only [e]
    rw [show 2 * m - k - 1 + (2 * k + 1) = 2 * m + k by omega]
    set Z := ∑ j ∈ Finset.range (2 * k + 1), ww l t (2 * m - k + j)
    have h7 : ww l t (2 * m + k) ≤ 2 * ww l t (2 * m + k + 1) := by
      have h8 : ((Wt t (2 * m + k)).length : ℝ) ≤ (Wt t (2 * m + k + 1)).length := by
        rw [Wt]; exact_mod_cast (length_E_le _ _).1
      have h9 : ww l t (2 * m + k) ≤ l * ww l t (2 * m + k + 1) := by
        rw [ww, ww, pow_succ]
        calc _ ≤ l⁻¹ ^ (2 * m + k) * ((Wt t (2 * m + k + 1)).length : ℝ) := by gcongr
          _ = _ := by field_simp
      exact h9.trans (mul_le_mul_of_nonneg_right hl2 (ww_pos hl t _).le)
    have h8 := ww_pos hl t (2 * m - k - 1)
    have h9 := ww_pos hl t (2 * m + k + 1)
    linarith
  · have := tile_ge_self (List.ofFn fun i : Fin (2 * m - k - 1 + 1 + j) => t i) (by simp; omega)
    rw [← Wt_eq_W, List.length_ofFn] at this
    omega

lemma Wt_split (t : ℕ → Bool) (i j : ℕ) :
    (Wt t i).count true * lm j ≤ (Wt t (i + j)).length ∧
      (Wt t (i + j)).length ≤ (Wt t i).length * lp j := by
  have e : Wt t (i + j) = Wf (Wt t i) (List.ofFn fun k : Fin j => t (i + k)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, Wt, ih, List.ofFn_succ_last, Wf_snoc]; rfl
  have := Wf_bounds (Wt t i) (List.ofFn fun k : Fin j => t (i + k))
  rw [List.length_ofFn, ← e] at this
  exact this

lemma exists_Wt {n k : ℕ} (h : k ∈ Lset n) : ∃ t : ℕ → Bool, (Wt t n).length = k := by
  obtain ⟨ts, rfl, rfl⟩ := h
  refine ⟨fun i => ts.getD i true, ?_⟩
  rw [Wt_eq_W]
  congr 2
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

lemma Wt_mem (t : ℕ → Bool) (n : ℕ) : lm n ≤ (Wt t n).length ∧ (Wt t n).length ≤ lp n := by
  rw [Wt_eq_W]
  have h1 := lm_le (List.ofFn fun i : Fin n => t i)
  have h2 := le_lp (List.ofFn fun i : Fin n => t i)
  rw [List.length_ofFn] at h1 h2; exact ⟨h1, h2⟩

lemma ww_bounds {l A : ℝ} (hl : 0 < l) (hA : 0 < A) {t : ℕ → Bool} {i : ℕ}
    (h1 : l ^ i ≤ A * (Wt t i).length) (h2 : ((Wt t i).length : ℝ) ≤ A * l ^ i) :
    A⁻¹ ≤ ww l t i ∧ ww l t i ≤ A := by
  have hp : 0 < l ^ i := by positivity
  rw [ww, inv_pow, inv_mul_eq_div]
  constructor
  · rw [le_div_iff₀ hp, inv_mul_le_iff₀ hA]; exact h1
  · rw [div_le_iff₀ hp]; exact h2

lemma good_lamP : Good11 lamP := by
  have hb := rate_bounds
  have h0 : 0 < lamP := by linarith [hb.2.2.1]
  refine good_of h0 (by linarith [hb.2.2.2]) fun η hη => ?_
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ev_lp (l := lamP * η) (by nlinarith))
  filter_upwards [eventually_ge_atTop M] with m hm
  obtain ⟨t, ht⟩ := exists_Wt (lp_mem (4 * m))
  refine ⟨t, fun i h1 h2 => ww_bounds h0 (by positivity) ?_ ?_⟩
  · have a1 := (Wt_split t i (4 * m - i)).2
    rw [show i + (4 * m - i) = 4 * m by omega, ht] at a1
    have a1' : (lp (4 * m) : ℝ) ≤ (Wt t i).length * lp (4 * m - i) := by exact_mod_cast a1
    have a2 := hM (4 * m - i) (by omega)
    have a3 := lamP_pow_le (4 * m)
    have a4 : lamP ^ (4 * m) = lamP ^ i * lamP ^ (4 * m - i) := by rw [← pow_add]; congr 1; omega
    have a5 : η ^ (4 * m - i) ≤ η ^ (4 * m) := pow_le_pow_right₀ hη.le (by omega)
    have hL : (0 : ℝ) ≤ (Wt t i).length := Nat.cast_nonneg _
    have hp : 0 < lamP ^ (4 * m - i) := by positivity
    refine le_of_mul_le_mul_right ?_ hp
    rw [← a4]
    calc lamP ^ (4 * m) ≤ (Wt t i).length * (lamP * η) ^ (4 * m - i) :=
          a3.trans (a1'.trans (mul_le_mul_of_nonneg_left a2 hL))
      _ = η ^ (4 * m - i) * (Wt t i).length * lamP ^ (4 * m - i) := by rw [mul_pow]; ring
      _ ≤ (25 * η ^ (4 * m)) * (Wt t i).length * lamP ^ (4 * m - i) := by
          gcongr
          have : 0 < η ^ (4 * m) := by positivity
          linarith
  · have a1 : ((Wt t i).length : ℝ) ≤ lp i := by exact_mod_cast (Wt_mem t i).2
    have a2 := hM i (by omega)
    have a5 : η ^ i ≤ η ^ (4 * m) := pow_le_pow_right₀ hη.le (by omega)
    calc ((Wt t i).length : ℝ) ≤ η ^ i * lamP ^ i := by rw [mul_pow] at a2; linarith
      _ ≤ (25 * η ^ (4 * m)) * lamP ^ i := by
          gcongr
          have : 0 < η ^ (4 * m) := by positivity
          linarith

lemma good_lamM : Good11 lamM := by
  have hb := rate_bounds
  have h0 : 0 < lamM := by linarith [hb.1]
  refine good_of h0 (by linarith [hb.2.1]) fun η hη => ?_
  have hη0 : 0 < η := by linarith
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ev_lm (l := lamM / η) (by positivity) (div_lt_self h0 hη))
  filter_upwards [eventually_ge_atTop (M + 3)] with m hm
  obtain ⟨t, ht⟩ := exists_Wt (lm_mem (4 * m))
  refine ⟨t, fun i h1 h2 => ww_bounds h0 (by positivity) ?_ ?_⟩
  · have a1 : (lm i : ℝ) ≤ (Wt t i).length := by exact_mod_cast (Wt_mem t i).1
    have a2 := hM i (by omega)
    have a5 : η ^ i ≤ η ^ (4 * m) := pow_le_pow_right₀ hη.le (by omega)
    rw [div_pow, div_le_iff₀ (by positivity)] at a2
    calc lamM ^ i ≤ lm i * η ^ i := a2
      _ ≤ (Wt t i).length * η ^ (4 * m) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ η ^ (4 * m) * (Wt t i).length := by positivity
        linarith
  · have a1 := (Wt_split t i (4 * m - i)).1
    rw [show i + (4 * m - i) = 4 * m by omega, ht] at a1
    have a6 : 3 ≤ (Wt t i).length := by
      have := tile_ge_self (List.ofFn fun k : Fin i => t k) (by simp; omega)
      rw [← Wt_eq_W, List.length_ofFn] at this; omega
    have a7 : (Wt t i).length ≤ 5 * (Wt t i).count true := by
      have := count_ge (w := Wt t i) (by rw [Wt_eq_W]; exact smooth_W _ _); omega
    have a8 : (Wt t i).length * lm (4 * m - i) ≤ 5 * lm (4 * m) :=
      (Nat.mul_le_mul_right _ a7).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ a1)
    have a8' : ((Wt t i).length * lm (4 * m - i) : ℝ) ≤ 5 * lm (4 * m) := by exact_mod_cast a8
    have a2 := hM (4 * m - i) (by omega)
    have a3 := le_lamM_pow (4 * m)
    have a4 : lamM ^ (4 * m) = lamM ^ i * lamM ^ (4 * m - i) := by rw [← pow_add]; congr 1; omega
    have a5 : η ^ (4 * m - i) ≤ η ^ (4 * m) := pow_le_pow_right₀ hη.le (by omega)
    rw [div_pow, div_le_iff₀ (by positivity)] at a2
    have hL : (0 : ℝ) ≤ (Wt t i).length := Nat.cast_nonneg _
    have hp : 0 < lamM ^ (4 * m - i) := by positivity
    refine le_of_mul_le_mul_right ?_ hp
    calc (Wt t i).length * lamM ^ (4 * m - i)
        ≤ (Wt t i).length * (lm (4 * m - i) * η ^ (4 * m - i)) := mul_le_mul_of_nonneg_left a2 hL
      _ = ((Wt t i).length * lm (4 * m - i)) * η ^ (4 * m - i) := by ring
      _ ≤ (25 * lamM ^ (4 * m)) * η ^ (4 * m) := by
          refine mul_le_mul (by linarith) a5 (by positivity) (by positivity)
      _ = _ := by rw [a4]; ring

/-- **Theorem 11(a).** `λ₋` and `λ₊` are the least and the largest means of Palm-fixed laws. -/
theorem theorem11a : IsLeast {b | ∃ μ ∈ MX, Palm μ = μ ∧ mb μ = b} lamM ∧
    IsGreatest {b | ∃ μ ∈ MX, Palm μ = μ ∧ mb μ = b} lamP := by
  have hb := rate_bounds
  refine ⟨⟨exists_fixed (by linarith [hb.1]) good_lamM, ?_⟩,
    exists_fixed (by linarith [hb.2.2.1]) good_lamP, ?_⟩
  · rintro _ ⟨μ, hμ, hf, rfl⟩; exact (fixed_mem hμ hf).1
  · rintro _ ⟨μ, hμ, hf, rfl⟩; exact (fixed_mem hμ hf).2

/-- `ℓ₋(n) ≤ 3 λ₋ⁿ`. -/
lemma lm_le_pow (n : ℕ) : (lm n : ℝ) ≤ 3 * lamM ^ n := by
  obtain ⟨μ, hμ, hf, hm⟩ := theorem11a.1.1
  have := (eq102 hμ n).1
  rw [Finset.prod_congr rfl fun j _ => by rw [Function.iterate_fixed hf], Finset.prod_const,
    Finset.card_range, hm] at this
  linarith

/-- **Theorem 11(a), last clause.** -/
theorem ratio_le (n : ℕ) : (lm n : ℝ) / lp n ≤ 3 * (lamM / lamP) ^ n := by
  have hb := rate_bounds
  have h0 : 0 < lamP := by linarith [hb.2.2.1]
  have h1 : 0 < lamM := by linarith [hb.1]
  rw [div_pow, ← mul_div_assoc]
  exact div_le_div₀ (by positivity) (lm_le_pow n) (by positivity) (lamP_pow_le n)

end Ray
end DZ
end Kol
