import KolakoskiCore.HellingerMarkovMax
import Mathlib.Probability.CondVar

/-!
# hellinger-markov, §§2.1, 2.2 and 2.4: the masked reverse martingale argument

`RatioChain μ 𝓕 h D N` collects what the argument uses about
`h s j = √(p_{s+j}(X_s) / p_s(X_s))`, `s ≤ N`, on the path space: positivity, measurability in the
decreasing filtration, the backward identity `E[h(s,j)² G] = E[h(s+1,j)² G]` for `G` in the future
of `s + 1` (`step`), and `E (h(s,i+1) − h(s,i))² = D_{s+i}`.

The result is `mask_bound`: up to the terminal event at time `N`, the probability that some
`|log h(n,j)|`, `j ≤ k`, exceeds `ε/4` is at most `3·10⁶ ε⁻² E_n`.
-/

open Finset MeasureTheory MeasureTheory.ReverseMaximal ProbabilityTheory
open scoped ENNReal

namespace Kol.HM

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

structure RatioChain (μ : Measure Ω) (𝓕 : ℕ → MeasurableSpace Ω) (h : ℕ → ℕ → Ω → ℝ) (D : ℕ → ℝ)
    (N : ℕ) : Prop where
  anti : Antitone 𝓕
  le : ∀ s, 𝓕 s ≤ m0
  meas : ∀ s ≤ N, ∀ j, Measurable[𝓕 s] (h s j)
  pos : ∀ s j ω, 0 < h s j ω
  zero : ∀ s ω, h s 0 ω = 1
  step : ∀ s < N, ∀ j, ∀ G : Ω → ℝ≥0∞, Measurable[𝓕 (s + 1)] G →
    ∫⁻ ω, ENNReal.ofReal (h s j ω ^ 2) * G ω ∂μ =
      ∫⁻ ω, ENNReal.ofReal (h (s + 1) j ω ^ 2) * G ω ∂μ
  one : ∀ j, ∫⁻ ω, ENNReal.ofReal (h N j ω ^ 2) ∂μ = 1
  incr : ∀ s ≤ N, ∀ i, ∫ ω, (h s (i + 1) ω - h s i ω) ^ 2 ∂μ = D (s + i)

lemma int5 {μ : Measure Ω} {a b c d e : Ω → ℝ} (ia : Integrable a μ) (ib : Integrable b μ)
    (ic : Integrable c μ) (id : Integrable d μ) (ie : Integrable e μ) :
    Integrable (fun ω => a ω - b ω + c ω - d ω + e ω) μ ∧
      ∫ ω, (a ω - b ω + c ω - d ω + e ω) ∂μ =
        ∫ ω, a ω ∂μ - ∫ ω, b ω ∂μ + ∫ ω, c ω ∂μ - ∫ ω, d ω ∂μ + ∫ ω, e ω ∂μ := by
  have i1 : Integrable (fun ω => a ω - b ω) μ := ia.sub ib
  have i2 : Integrable (fun ω => a ω - b ω + c ω) μ := i1.add ic
  have i3 : Integrable (fun ω => a ω - b ω + c ω - d ω) μ := i2.sub id
  exact ⟨i3.add ie, by
    rw [integral_add i3 ie, integral_sub i2 id, integral_add i1 ic, integral_sub ia ib]⟩

namespace RatioChain

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {𝓕 : ℕ → MeasurableSpace Ω}
  {h : ℕ → ℕ → Ω → ℝ} {D : ℕ → ℝ} {N : ℕ}

/-- `v_{s,j} = h_{s,j} / h_{s+1,j}`. -/
noncomputable def v (h : ℕ → ℕ → Ω → ℝ) (s j : ℕ) (ω : Ω) : ℝ := h s j ω / h (s + 1) j ω

section basic
variable (H : RatioChain μ 𝓕 h D N)
include H

omit [IsProbabilityMeasure μ] in
lemma lint_sq {s : ℕ} (hs : s ≤ N) (j : ℕ) : ∫⁻ ω, ENNReal.ofReal (h s j ω ^ 2) ∂μ = 1 := by
  induction hs using Nat.decreasingInduction with
  | self => exact H.one j
  | of_succ a ha ih =>
      have := H.step a ha j (fun _ => 1) measurable_const
      simp only [mul_one] at this
      rw [this, ih]

omit [IsProbabilityMeasure μ] in
lemma memLp_h {s : ℕ} (hs : s ≤ N) (j : ℕ) : MemLp (h s j) 2 μ := by
  have hm : AEStronglyMeasurable (h s j) μ :=
    ((H.meas s hs j).mono (H.le s) le_rfl).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).2 ⟨hm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _), H.lint_sq hs]
  exact ENNReal.one_lt_top

omit [IsProbabilityMeasure μ] in
lemma int_sq {s : ℕ} (hs : s ≤ N) (j : ℕ) : ∫ ω, h s j ω ^ 2 ∂μ = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
    (H.memLp_h hs j).integrable_sq.1, H.lint_sq hs]
  rfl

omit [IsProbabilityMeasure μ] in
lemma meas_v {s : ℕ} (hs : s < N) (j : ℕ) : Measurable[𝓕 s] (v h s j) :=
  (H.meas s hs.le j).div ((H.meas (s + 1) hs j).mono (H.anti s.le_succ) le_rfl)

omit [IsProbabilityMeasure μ] in
/-- `E[v² G] = E[G]` for `G ≥ 0` measurable in the future. -/
lemma lint_v {s : ℕ} (hs : s < N) (j : ℕ) {G : Ω → ℝ≥0∞} (hG : Measurable[𝓕 (s + 1)] G) :
    ∫⁻ ω, ENNReal.ofReal (v h s j ω ^ 2) * G ω ∂μ = ∫⁻ ω, G ω ∂μ := by
  have hm := H.meas (s + 1) hs j
  have := H.step s hs j (fun ω => ENNReal.ofReal ((h (s + 1) j ω ^ 2)⁻¹) * G ω)
    ((ENNReal.measurable_ofReal.comp (hm.pow_const 2).inv).mul hG)
  have e1 : ∀ ω, ENNReal.ofReal (h s j ω ^ 2) *
      (ENNReal.ofReal ((h (s + 1) j ω ^ 2)⁻¹) * G ω) = ENNReal.ofReal (v h s j ω ^ 2) * G ω := by
    intro ω
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), v, div_pow, div_eq_mul_inv]
  have e2 : ∀ ω, ENNReal.ofReal (h (s + 1) j ω ^ 2) *
      (ENNReal.ofReal ((h (s + 1) j ω ^ 2)⁻¹) * G ω) = G ω := by
    intro ω
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
      mul_inv_cancel₀ (pow_ne_zero 2 (H.pos _ _ _).ne'), ENNReal.ofReal_one, one_mul]
  simpa only [e1, e2] using this

omit [IsProbabilityMeasure μ] in
/-- The same for real integrable `g ≥ 0`. -/
lemma int_v {s : ℕ} (hs : s < N) (j : ℕ) {g : Ω → ℝ} (hg : Measurable[𝓕 (s + 1)] g)
    (h0 : ∀ ω, 0 ≤ g ω) (hi : Integrable g μ) :
    Integrable (fun ω => v h s j ω ^ 2 * g ω) μ ∧
      ∫ ω, v h s j ω ^ 2 * g ω ∂μ = ∫ ω, g ω ∂μ := by
  have hv : Measurable (v h s j) := (H.meas_v hs j).mono (H.le s) le_rfl
  have hg' : Measurable g := hg.mono (H.le _) le_rfl
  have hl : ∫⁻ ω, ENNReal.ofReal (v h s j ω ^ 2 * g ω) ∂μ = ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ := by
    refine Eq.trans ?_ (H.lint_v hs j (ENNReal.measurable_ofReal.comp hg))
    exact lintegral_congr fun ω => ENNReal.ofReal_mul (sq_nonneg _)
  have hm : AEStronglyMeasurable (fun ω => v h s j ω ^ 2 * g ω) μ :=
    ((hv.pow_const 2).mul hg').aestronglyMeasurable
  have hn : ∀ ω, 0 ≤ v h s j ω ^ 2 * g ω := fun ω => mul_nonneg (sq_nonneg _) (h0 ω)
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hn), hl]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).1 hi.2
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm, hl,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hi.1]

lemma memLp_v {s : ℕ} (hs : s < N) (j : ℕ) : MemLp (v h s j) 2 μ := by
  refine (memLp_two_iff_integrable_sq
    ((H.meas_v hs j).mono (H.le s) le_rfl).aestronglyMeasurable).2 ?_
  simpa using (H.int_v hs j (g := fun _ => 1) measurable_const (fun _ => zero_le_one)
    (integrable_const _)).1

/-- `E[v² | F_{s+1}] = 1`. -/
lemma condExp_v {s : ℕ} (hs : s < N) (j : ℕ) :
    μ[fun ω => v h s j ω ^ 2 | 𝓕 (s + 1)] =ᵐ[μ] fun _ => 1 := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (H.le _) (H.memLp_v hs j).integrable_sq
    (fun _ _ _ => (integrable_const _).integrableOn) (fun A hA _ => ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  have := (H.int_v hs j (g := A.indicator fun _ => 1) (measurable_const.indicator hA)
    (fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    ((integrable_const _).indicator (H.le _ _ hA))).2
  rw [← integral_indicator (H.le _ _ hA), ← integral_indicator (H.le _ _ hA), ← this]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ A <;> simp [hω]

end basic

/-- The mask: `1/2 ≤ h_{s+1,j} ≤ 2` for all `j ≤ k`. -/
def Mask (h : ℕ → ℕ → Ω → ℝ) (k s : ℕ) : Set Ω :=
  {ω | ∀ j ∈ Finset.range (k + 1), 1 / 2 ≤ h (s + 1) j ω ∧ h (s + 1) j ω ≤ 2}

open Classical in
/-- `U_{s,j} = I_s (v_{s,j} − 1)`, frozen at `j = k`. -/
noncomputable def U (h : ℕ → ℕ → Ω → ℝ) (k s j : ℕ) (ω : Ω) : ℝ :=
  (Mask h k s).indicator (fun ω => v h s (min j k) ω - 1) ω

/-- `U_{s,i+1} − U_{s,i}`. -/
noncomputable def δ (h : ℕ → ℕ → Ω → ℝ) (k s i : ℕ) (ω : Ω) : ℝ := U h k s (i + 1) ω - U h k s i ω

section masked
variable (H : RatioChain μ 𝓕 h D N)
include H

omit [IsProbabilityMeasure μ] in
lemma meas_Mask (k : ℕ) {s : ℕ} (hs : s < N) : MeasurableSet[𝓕 (s + 1)] (Mask h k s) := by
  have : Mask h k s = ⋂ j ∈ Finset.range (k + 1),
      {ω | 1 / 2 ≤ h (s + 1) j ω ∧ h (s + 1) j ω ≤ 2} := by ext; simp [Mask]
  rw [this]
  refine Finset.measurableSet_biInter _ fun j _ => ?_
  exact (H.meas (s + 1) hs j) measurableSet_Icc

omit [IsProbabilityMeasure μ] in
lemma meas_U (k : ℕ) {s : ℕ} (hs : s < N) (j : ℕ) : Measurable[𝓕 s] (U h k s j) :=
  Measurable.indicator ((H.meas_v hs _).sub measurable_const)
    (H.anti s.le_succ _ (H.meas_Mask k hs))

lemma memLp_U (k : ℕ) {s : ℕ} (hs : s < N) (j : ℕ) : MemLp (U h k s j) 2 μ :=
  ((H.memLp_v hs _).sub (memLp_const 1)).indicator
    (H.le _ _ (H.meas_Mask k hs)).nullMeasurableSet

lemma memLp_δ (k : ℕ) {s : ℕ} (hs : s < N) (i : ℕ) : MemLp (δ h k s i) 2 μ :=
  (H.memLp_U k hs _).sub (H.memLp_U k hs _)

omit [IsProbabilityMeasure μ] in
/-- The defect identity (2) on the path space. -/
lemma defect {s : ℕ} (hs : s < N) (i : ℕ) :
    Integrable (fun ω => h (s + 1) i ω * h (s + 1) (i + 1) ω *
      (v h s (i + 1) ω - v h s i ω) ^ 2) μ ∧
    ∫ ω, h (s + 1) i ω * h (s + 1) (i + 1) ω * (v h s (i + 1) ω - v h s i ω) ^ 2 ∂μ =
      D (s + i) - D (s + i + 1) := by
  have mH := fun j => H.meas (s + 1) hs j
  have L := fun j => H.memLp_h (s := s + 1) hs j
  have P := fun j ω => H.pos (s + 1) j ω
  have iHH : Integrable (fun ω => h (s + 1) i ω * h (s + 1) (i + 1) ω) μ :=
    (L i).integrable_mul (L (i + 1))
  have c : ∀ j, Integrable (fun ω => v h s j ω ^ 2 *
      (h (s + 1) i ω * h (s + 1) (i + 1) ω)) μ ∧ ∫ ω, v h s j ω ^ 2 *
      (h (s + 1) i ω * h (s + 1) (i + 1) ω) ∂μ = ∫ ω, h (s + 1) i ω * h (s + 1) (i + 1) ω ∂μ :=
    fun j => H.int_v hs j ((mH i).mul (mH (i + 1)))
    (fun ω => (mul_pos (P i ω) (P (i + 1) ω)).le) iHH
  have b := fun j => H.int_v hs j ((mH j).pow_const 2) (fun ω => sq_nonneg _)
    (L j).integrable_sq
  have hs2 := fun j => H.memLp_h (s := s) hs.le j
  have iD : Integrable (fun ω => (h s (i + 1) ω - h s i ω) ^ 2) μ :=
    ((hs2 (i + 1)).sub (hs2 i)).integrable_sq
  have hvh : ∀ j ω, v h s j ω * h (s + 1) j ω = h s j ω := fun j ω =>
    div_mul_cancel₀ _ (P j ω).ne'
  have e : ∀ ω, h (s + 1) i ω * h (s + 1) (i + 1) ω * (v h s (i + 1) ω - v h s i ω) ^ 2 =
      (h s (i + 1) ω - h s i ω) ^ 2 - v h s (i + 1) ω ^ 2 * h (s + 1) (i + 1) ω ^ 2 +
        v h s (i + 1) ω ^ 2 * (h (s + 1) i ω * h (s + 1) (i + 1) ω) -
        v h s i ω ^ 2 * h (s + 1) i ω ^ 2 +
        v h s i ω ^ 2 * (h (s + 1) i ω * h (s + 1) (i + 1) ω) := by
    intro ω; rw [← hvh, ← hvh]; ring
  simp_rw [e]
  obtain ⟨hI, hE⟩ := int5 iD (b (i + 1)).1 (c (i + 1)).1 (b i).1 (c i).1
  refine ⟨hI, ?_⟩
  rw [hE, (b i).2, (b (i + 1)).2, (c i).2, (c (i + 1)).2, H.int_sq hs, H.int_sq hs,
    H.incr s hs.le i]
  have hD := H.incr (s + 1) hs i
  have e2 : ∀ ω, (h (s + 1) (i + 1) ω - h (s + 1) i ω) ^ 2 =
      h (s + 1) (i + 1) ω ^ 2 + h (s + 1) i ω ^ 2 - 2 * (h (s + 1) i ω * h (s + 1) (i + 1) ω) :=
    fun ω => by ring
  simp_rw [e2] at hD
  have := integral_sub ((L (i + 1)).integrable_sq.add (L i).integrable_sq) (iHH.const_mul 2)
  simp only [Pi.add_apply] at this
  rw [this, integral_add (L (i + 1)).integrable_sq (L i).integrable_sq, H.int_sq hs, H.int_sq hs,
    integral_const_mul, show s + 1 + i = s + i + 1 by ring] at hD
  rw [← hD]; ring

omit [IsProbabilityMeasure μ] in
lemma d_nonneg {s : ℕ} (hs : s < N) (i : ℕ) : 0 ≤ D (s + i) - D (s + i + 1) := by
  rw [← (H.defect hs i).2]
  exact integral_nonneg fun ω =>
    mul_nonneg (mul_pos (H.pos _ _ _) (H.pos _ _ _)).le (sq_nonneg _)

/-- (4) before centring. -/
lemma int_δ_sq_le (k : ℕ) {s : ℕ} (hs : s < N) (i : ℕ) :
    ∫ ω, δ h k s i ω ^ 2 ∂μ ≤ 4 * (D (s + i) - D (s + i + 1)) := by
  rcases lt_or_ge i k with hik | hik
  · rw [← (H.defect hs i).2, ← integral_const_mul]
    refine integral_mono (H.memLp_δ k hs i).integrable_sq ((H.defect hs i).1.const_mul 4) ?_
    intro ω
    have p1 := H.pos (s + 1) i ω
    have p2 := H.pos (s + 1) (i + 1) ω
    have h0 : 0 ≤ (v h s (i + 1) ω - v h s i ω) ^ 2 := sq_nonneg _
    simp only [δ, U, min_eq_left hik.le, min_eq_left (Nat.succ_le_of_lt hik)]
    by_cases hω : ω ∈ Mask h k s
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      have m1 := (hω i (mem_range.2 (by omega))).1
      have m2 := (hω (i + 1) (mem_range.2 (by omega))).1
      have : 1 / 4 ≤ h (s + 1) i ω * h (s + 1) (i + 1) ω := by nlinarith
      nlinarith
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
      have := mul_nonneg (mul_pos p1 p2).le h0
      simp only [sub_self]; nlinarith
  · have : ∀ ω, δ h k s i ω = 0 := fun ω => by
      simp only [δ, U, min_eq_right hik, min_eq_right (hik.trans i.le_succ), sub_self]
    simp only [this]
    have := H.d_nonneg hs i
    simp; linarith

omit [IsProbabilityMeasure μ] in
lemma U_zero (k s : ℕ) (ω : Ω) : U h k s 0 ω = 0 := by
  have : v h s 0 ω = 1 := by rw [v, H.zero, H.zero, div_one]
  simp [U, this]

omit [IsProbabilityMeasure μ] in
lemma sum_δ (k s j : ℕ) (ω : Ω) : ∑ i ∈ range j, δ h k s i ω = U h k s j ω := by
  simp only [δ]
  rw [sum_range_sub (fun i => U h k s i ω), H.U_zero, sub_zero]

/-- The centred increments. -/
lemma isReverseDiff (k i : ℕ) :
    IsReverseDiff μ 𝓕 (fun s ω => δ h k s i ω - (μ[δ h k s i | 𝓕 (s + 1)]) ω) N where
  anti := H.anti
  le := H.le
  meas t ht := by
    have : Measurable[𝓕 t] (δ h k t i) := (H.meas_U k ht _).sub (H.meas_U k ht _)
    exact this.stronglyMeasurable.sub (stronglyMeasurable_condExp.mono (H.anti t.le_succ))
  memLp t ht := (H.memLp_δ k ht i).sub ((H.memLp_δ k ht i).condExp one_le_two)
  condExp_eq t ht := by
    have h1 := (H.memLp_δ k ht i).integrable one_le_two
    refine (condExp_sub h1 integrable_condExp _).trans ?_
    have h2 : μ[μ[δ h k t i | 𝓕 (t + 1)] | 𝓕 (t + 1)] = μ[δ h k t i | 𝓕 (t + 1)] :=
      condExp_of_stronglyMeasurable (H.le _) stronglyMeasurable_condExp integrable_condExp
    rw [h2, sub_self]

lemma int_ζ_sq_le (k : ℕ) {s : ℕ} (hs : s < N) (i : ℕ) :
    ∫ ω, (δ h k s i ω - (μ[δ h k s i | 𝓕 (s + 1)]) ω) ^ 2 ∂μ ≤
      4 * (D (s + i) - D (s + i + 1)) := by
  refine le_trans ?_ (H.int_δ_sq_le k hs i)
  have h1 := integral_mono_ae integrable_condVar integrable_condExp
    (condVar_ae_le_condExp_sq (H.le (s + 1)) (H.memLp_δ k hs i))
  rw [condVar, integral_condExp (H.le _), integral_condExp (H.le _)] at h1
  exact h1

/-- The drift (3): `|E[U_{s,j} | F_{s+1}]| ≤ ½ E[V² | F_{s+1}]` when `|U_{s,j}| ≤ V`. -/
lemma drift (k : ℕ) {s : ℕ} (hs : s < N) (j : ℕ) {V : Ω → ℝ} (hV : MemLp V 2 μ)
    (hUV : ∀ ω, |U h k s j ω| ≤ V ω) :
    ∀ᵐ ω ∂μ, |(μ[U h k s j | 𝓕 (s + 1)]) ω| ≤ (μ[fun ω => V ω ^ 2 | 𝓕 (s + 1)]) ω / 2 := by
  have LU := H.memLp_U k hs j
  have Lv := H.memLp_v hs (min j k)
  have hM := H.meas_Mask k hs
  set I : Ω → ℝ := (Mask h k s).indicator fun _ => 1 with hI
  have mI : StronglyMeasurable[𝓕 (s + 1)] I := stronglyMeasurable_const.indicator hM
  set q : Ω → ℝ := fun ω => v h s (min j k) ω ^ 2 - 1 with hq
  have iq : Integrable q μ := Lv.integrable_sq.sub (integrable_const _)
  have iIq : Integrable (I * q) μ := by
    have : I * q = (Mask h k s).indicator q := by
      ext ω; by_cases hω : ω ∈ Mask h k s <;> simp [hI, hω]
    rw [this]; exact iq.indicator (H.le _ _ hM)
  have e : U h k s j = (1 / 2 : ℝ) • (I * q) - (1 / 2 : ℝ) • (fun ω => U h k s j ω ^ 2) := by
    ext ω
    by_cases hω : ω ∈ Mask h k s
    · simp [U, hI, hq, hω]; ring
    · simp [U, hI, hω]
  have c1 : μ[q | 𝓕 (s + 1)] =ᵐ[μ] 0 := by
    have := condExp_sub Lv.integrable_sq (integrable_const (1 : ℝ)) (𝓕 (s + 1))
    refine Filter.EventuallyEq.trans (f := μ[q | 𝓕 (s + 1)]) this ?_
    filter_upwards [H.condExp_v hs (min j k)] with ω h1
    rw [Pi.sub_apply, h1, condExp_const (H.le _)]; simp
  have c2 := condExp_mul_of_stronglyMeasurable_left mI iIq iq
  have iU2 := LU.integrable_sq
  have c3 := condExp_sub (iIq.smul (1 / 2 : ℝ)) (iU2.smul (1 / 2 : ℝ)) (𝓕 (s + 1))
  have c4 := condExp_smul (μ := μ) (1 / 2 : ℝ) (I * q) (𝓕 (s + 1))
  have c5 := condExp_smul (μ := μ) (1 / 2 : ℝ) (fun ω => U h k s j ω ^ 2) (𝓕 (s + 1))
  have c6 := condExp_mono (m := 𝓕 (s + 1)) iU2 hV.integrable_sq (ae_of_all _ fun ω => by
    have := pow_le_pow_left₀ (abs_nonneg _) (hUV ω) 2
    rwa [sq_abs] at this)
  have c7 := condExp_nonneg (μ := μ) (m := 𝓕 (s + 1)) (f := fun ω => U h k s j ω ^ 2)
    (ae_of_all _ fun ω => sq_nonneg _)
  rw [← e] at c3
  filter_upwards [c1, c2, c3, c4, c5, c6, c7] with ω h1 h2 h3 h4 h5 h6 h7
  rw [h3, Pi.sub_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h2, Pi.mul_apply, h1]
  simp only [Pi.zero_apply, mul_zero, smul_eq_mul, zero_sub, abs_neg] at h7 ⊢
  rw [abs_of_nonneg (by linarith)]
  linarith

omit [IsProbabilityMeasure μ] in
/-- **§2.4, one path.** On the good event no mask is active, and `|log h_{n,j}| ≤ ε/4`. -/
lemma unmask (k : ℕ) {n : ℕ} (hn : n ≤ N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (ω : Ω)
    {Z : ℕ → ℕ → ℝ} {q V : ℕ → ℝ} (hq : ∀ s, 0 ≤ q s)
    (hZ : ∀ s ∈ Ico n N, ∀ j ≤ k, |U h k s j ω - Z s j| ≤ q s / 2)
    (hV : ∀ s ∈ Ico n N, ∀ j ≤ k, |U h k s j ω| ≤ V s)
    (a1 : ∀ a, n ≤ a → ∀ j ≤ k, |∑ s ∈ Ico a N, Z s j| ≤ ε / 16)
    (a2 : ∑ s ∈ Ico n N, q s / 2 ≤ ε / 16) (a3 : ∑ s ∈ Ico n N, V s ^ 2 ≤ ε / 32)
    (a4 : ∀ j ≤ k, |Real.log (h N j ω)| ≤ ε / 16) :
    ∀ j ≤ k, |Real.log (h n j ω)| ≤ ε / 4 := by
  obtain ⟨m1, m2, m3, m4⟩ := mask_arith hε hε2
  have main : ∀ a, a ≤ N → n ≤ a → (∀ s ∈ Ico a N, ω ∈ Mask h k s) ∧
      ∀ j ≤ k, |Real.log (h a j ω)| ≤ ε / 4 := by
    intro a haN
    induction haN using Nat.decreasingInduction with
    | self => exact fun _ => ⟨by simp, fun j hj => (a4 j hj).trans (by linarith)⟩
    | of_succ a ha ih =>
        intro hna
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        have hmask : ∀ s ∈ Ico a N, ω ∈ Mask h k s := by
          intro s hs
          rw [mem_Ico] at hs
          rcases hs.1.eq_or_lt with rfl | hlt
          · intro j hj
            exact m4 _ (H.pos _ _ _) (ih2 j (by rw [mem_range] at hj; omega))
          · exact ih1 s (mem_Ico.2 ⟨hlt, hs.2⟩)
        refine ⟨hmask, fun j hj => ?_⟩
        have hsub : Ico a N ⊆ Ico n N := Ico_subset_Ico_left hna
        have hterm : ∀ s ∈ Ico a N, |(Real.log (h s j ω) - Real.log (h (s + 1) j ω)) - Z s j| ≤
            q s / 2 + 2 * V s ^ 2 := by
          intro s hs
          have hU : U h k s j ω = v h s j ω - 1 := by
            simp only [U, min_eq_left hj]; rw [Set.indicator_of_mem (hmask s hs)]
          have h1 := hZ s (hsub hs) j hj
          have h2 := hV s (hsub hs) j hj
          have h3 : V s ^ 2 ≤ ε / 32 := (single_le_sum (f := fun s => V s ^ 2)
            (fun _ _ => sq_nonneg _) (hsub hs)).trans a3
          have h4 : U h k s j ω ^ 2 ≤ V s ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
          have h5 : |U h k s j ω| ≤ 1 / 2 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
          have h6 := log_one_add_near h5
          have h7 : Real.log (1 + U h k s j ω) =
              Real.log (h s j ω) - Real.log (h (s + 1) j ω) := by
            rw [hU, add_sub_cancel, v, Real.log_div (H.pos _ _ _).ne' (H.pos _ _ _).ne']
          rw [h7] at h6
          rw [abs_le] at *
          constructor <;> linarith [h1.1, h1.2, h6.1, h6.2]
        have hsum := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
        have t := sum_Ico_sub (fun s => Real.log (h s j ω)) ha.le
        rw [sum_sub_distrib, t, sum_add_distrib, ← mul_sum] at hsum
        have b1 := a1 a hna j hj
        have b2 : ∑ s ∈ Ico a N, q s / 2 ≤ ε / 16 := (sum_le_sum_of_subset_of_nonneg hsub
          fun s _ _ => div_nonneg (hq s) zero_le_two).trans a2
        have b3 : ∑ s ∈ Ico a N, V s ^ 2 ≤ ε / 32 := (sum_le_sum_of_subset_of_nonneg hsub
          fun s _ _ => sq_nonneg _).trans a3
        have b4 := a4 j hj
        rw [abs_le] at *
        constructor <;> linarith [hsum.1, hsum.2, b1.1, b1.2, b4.1, b4.2]
  exact (main n hn le_rfl).2

/-- The centred sums differ from `U` by at most the drift. -/
lemma centre (k : ℕ) {s : ℕ} (hs : s < N) (j : ℕ) {V : Ω → ℝ} (hV : MemLp V 2 μ)
    (hUV : ∀ ω, |U h k s j ω| ≤ V ω) :
    ∀ᵐ ω ∂μ, |U h k s j ω - ∑ i ∈ range j, (δ h k s i ω - (μ[δ h k s i | 𝓕 (s + 1)]) ω)| ≤
      (μ[fun ω => V ω ^ 2 | 𝓕 (s + 1)]) ω / 2 := by
  have e : U h k s j = ∑ i ∈ range j, δ h k s i := by
    ext ω; rw [Finset.sum_apply, H.sum_δ]
  have c := condExp_finsetSum (μ := μ) (s := range j) (f := fun i => δ h k s i)
    (fun i _ => (H.memLp_δ k hs i).integrable one_le_two) (𝓕 (s + 1))
  rw [← e] at c
  filter_upwards [c, H.drift k hs j hV hUV] with ω h1 h2
  have h3 : ∑ i ∈ range j, (δ h k s i ω - (μ[δ h k s i | 𝓕 (s + 1)]) ω) =
      U h k s j ω - (μ[U h k s j | 𝓕 (s + 1)]) ω := by
    rw [sum_sub_distrib, H.sum_δ, h1, Finset.sum_apply]
  rw [h3, sub_sub_cancel]
  exact h2

set_option maxHeartbeats 400000 in
/-- **§§2.2–2.4.** Up to the terminal event, `|log h_{n,j}| ≤ ε/4` for all `j ≤ k`, outside
probability `3·10⁶ ε⁻² E_n`. The constant does not depend on `k` or `N`. -/
theorem mask_bound (hD : ∀ r, 0 ≤ D r) (hmono : Antitone D)
    (hs : Summable fun r : ℕ => (r : ℝ) * D r) (k : ℕ) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    μ.real {ω | ∃ j ≤ k, ε / 4 < |Real.log (h n j ω)|} ≤
      3000000 / ε ^ 2 * En D n + μ.real {ω | ∃ j ≤ k, ε / 16 < |Real.log (h N j ω)|} := by
  have hE0 : 0 ≤ En D n := tsum_nonneg fun r => by
    split_ifs
    exacts [mul_nonneg r.cast_nonneg (hD r), le_rfl]
  obtain ⟨W, iW, W0, Wb, Wi⟩ := exists_W (μ := μ) (𝓕 := 𝓕) D hD hmono hs
    (ζ := fun s i ω => δ h k s i ω - (μ[δ h k s i | 𝓕 (s + 1)]) ω) (N := N)
    (H.isReverseDiff k) (fun i s hs => H.int_ζ_sq_le k hs i) n k hn1
  set V : ℕ → Ω → ℝ := fun s ω => ∑ i ∈ range k, |δ h k s i ω| with hV
  have LV : ∀ s < N, MemLp (V s) 2 μ := fun s hs =>
    memLp_finsetSum _ fun i _ => (H.memLp_δ k hs i).abs
  have hUV : ∀ s, ∀ j ≤ k, ∀ ω, |U h k s j ω| ≤ V s ω := by
    intro s j hj ω
    rw [← H.sum_δ]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono hj) fun _ _ _ => abs_nonneg _)
  have Vi : ∑ s ∈ Ico n N, ∫ ω, V s ω ^ 2 ∂μ ≤ 144 * En D n := by
    have h1 := sum_sq_sqrt_le D hD hmono hs n N k hn1
    have h2 : ∑ s ∈ Ico n N, ∫ ω, V s ω ^ 2 ∂μ ≤
        ∑ s ∈ Ico n N, 4 * (∑ i ∈ range k, √(D (s + i) - D (s + i + 1))) ^ 2 := by
      refine sum_le_sum fun s hs => ?_
      have hsN := (mem_Ico.1 hs).2
      have := integral_sum_sq_le (μ := μ) (range k) (f := fun i ω => |δ h k s i ω|)
        (b := fun i => 2 * √(D (s + i) - D (s + i + 1)))
        (fun i _ => (H.memLp_δ k hsN i).abs) (fun i _ => by positivity) (fun i _ => by
          rw [mul_pow, Real.sq_sqrt (H.d_nonneg hsN i)]
          simp only [sq_abs]; linarith [H.int_δ_sq_le k hsN i])
      rw [← mul_sum, mul_pow] at this
      linarith
    rw [← mul_sum] at h2
    linarith
  set q : ℕ → Ω → ℝ := fun s => μ[fun ω => V s ω ^ 2 | 𝓕 (s + 1)] with hq
  have iV : Integrable (fun ω => ∑ s ∈ Ico n N, V s ω ^ 2) μ :=
    integrable_finsetSum _ fun s hs => (LV s (mem_Ico.1 hs).2).integrable_sq
  have iq : Integrable (fun ω => ∑ s ∈ Ico n N, q s ω / 2) μ :=
    integrable_finsetSum _ fun s _ => Integrable.div_const (f := q s) integrable_condExp 2
  have hq0 : ∀ᵐ ω ∂μ, ∀ s, 0 ≤ q s ω := ae_all_iff.2 fun s =>
    condExp_nonneg (ae_of_all _ fun ω => sq_nonneg _)
  have eV : ∫ ω, ∑ s ∈ Ico n N, V s ω ^ 2 ∂μ ≤ 144 * En D n := by
    rwa [integral_finsetSum _ fun s hs => (LV s (mem_Ico.1 hs).2).integrable_sq]
  have eq : ∫ ω, ∑ s ∈ Ico n N, q s ω / 2 ∂μ ≤ 72 * En D n := by
    have h1 : ∀ s, ∫ ω, q s ω ∂μ = ∫ ω, V s ω ^ 2 ∂μ := fun s => integral_condExp (H.le (s + 1))
    have h2 : ∀ s ∈ Ico n N, Integrable (fun ω => q s ω / 2) μ :=
      fun s _ => Integrable.div_const (f := q s) integrable_condExp 2
    rw [integral_finsetSum _ h2]
    simp only [integral_div, h1]
    rw [← sum_div]
    linarith
  -- the centred sums differ from `U` by the drift
  have hZ : ∀ᵐ ω ∂μ, ∀ s ∈ Ico n N, ∀ j ∈ range (k + 1), |U h k s j ω -
      ∑ i ∈ range j, (δ h k s i ω - (μ[δ h k s i | 𝓕 (s + 1)]) ω)| ≤ q s ω / 2 := by
    refine (ae_ball_iff (Ico n N).countable_toSet).2 fun s hs => ?_
    refine (ae_ball_iff (range (k + 1)).countable_toSet).2 fun j hj => ?_
    exact H.centre k (mem_Ico.1 hs).2 j (LV s (mem_Ico.1 hs).2)
      (hUV s j (Nat.lt_succ_iff.1 (mem_range.1 hj)))
  -- the three bad events
  set A := {ω | (ε / 16) ^ 2 ≤ W ω}
  set B := {ω | ε / 16 ≤ ∑ s ∈ Ico n N, q s ω / 2}
  set C := {ω | ε / 32 ≤ ∑ s ∈ Ico n N, V s ω ^ 2}
  set T := {ω | ∃ j ≤ k, ε / 16 < |Real.log (h N j ω)|}
  have hA := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ W0) iW ((ε / 16) ^ 2)
  have hB := mul_meas_ge_le_integral_of_nonneg (hq0.mono fun ω h0 =>
    sum_nonneg fun s _ => div_nonneg (h0 s) zero_le_two) iq (ε / 16)
  have hC := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω =>
    sum_nonneg fun s (_ : s ∈ Ico n N) => sq_nonneg (V s ω)) iV (ε / 32)
  have hsub : μ.real {ω | ∃ j ≤ k, ε / 4 < |Real.log (h n j ω)|} ≤
      μ.real (A ∪ B ∪ C ∪ T) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hZ, hq0] with ω h1 h2 hbad
    by_contra hgood
    rw [Set.mem_union, Set.mem_union, Set.mem_union] at hgood
    push Not at hgood
    obtain ⟨⟨⟨gA, gB⟩, gC⟩, gT⟩ := hgood
    obtain ⟨j, hj, hlt⟩ := hbad
    have gA' : W ω < (ε / 16) ^ 2 := not_le.1 gA
    have gB' : ∑ s ∈ Ico n N, q s ω / 2 < ε / 16 := not_le.1 gB
    have gC' : ∑ s ∈ Ico n N, V s ω ^ 2 < ε / 32 := not_le.1 gC
    have := H.unmask k hn hε hε2 ω (Z := fun s j =>
        ∑ i ∈ range j, (δ h k s i ω - (μ[δ h k s i | 𝓕 (s + 1)]) ω))
      (q := fun s => q s ω) (V := fun s => V s ω) h2
      (fun s hs j hj => h1 s hs j (mem_range.2 (by omega)))
      (fun s _ j hj => hUV s j hj ω)
      (fun a ha j hj => abs_le_of_sq_le_sq ((Wb a ha j hj ω).trans gA'.le) (by positivity))
      gB'.le gC'.le (fun j hj => by
        by_contra hc
        exact gT ⟨j, hj, not_le.1 hc⟩) j hj
    linarith
  refine hsub.trans ((measureReal_union_le _ _).trans ?_)
  have u1 := measureReal_union_le (μ := μ) (A ∪ B) C
  have u2 := measureReal_union_le (μ := μ) A B
  have e2 : 0 < ε ^ 2 := by positivity
  have fA : μ.real A ≤ 2949120 / ε ^ 2 * En D n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ e2]; linarith
  have fB : μ.real B ≤ 1152 / ε * En D n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]; linarith
  have fC : μ.real C ≤ 4608 / ε * En D n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]; linarith
  have inv : 1 / ε ≤ 1 / 2 / ε ^ 2 := by
    rw [div_le_div_iff₀ hε e2]; nlinarith
  have k1 : 1152 / ε * En D n + 4608 / ε * En D n ≤ 2880 / ε ^ 2 * En D n := by
    have := mul_le_mul_of_nonneg_right inv hE0
    have x1 : 1152 / ε * En D n + 4608 / ε * En D n = 5760 * (1 / ε * En D n) := by ring
    have x2 : 2880 / ε ^ 2 * En D n = 5760 * (1 / 2 / ε ^ 2 * En D n) := by ring
    rw [x1, x2]; linarith
  have k2 : 2949120 / ε ^ 2 * En D n + 2880 / ε ^ 2 * En D n ≤ 3000000 / ε ^ 2 * En D n := by
    rw [← add_mul, ← add_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) e2.le) hE0
  linarith

end masked

end RatioChain

end Kol.HM
