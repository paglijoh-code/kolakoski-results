import KolakoskiCore.HellingerMarkovMask
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Invariance
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# hellinger-markov, §2: the path space of the chain

`path P m x` is the law of `(X_0, …, X_m, X_m, …)` started from `X_0 = x`. For densities `f s > 0`
of the marginals `p s` with respect to a fixed measure, the ratios
`h s j = √(f (s+j) (X_s) / f s (X_s))` form a `RatioChain` (`ratioChain`).
The state space is an arbitrary measurable space.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kol.HM

variable {α : Type*} [MeasurableSpace α]

/-- Prepend a state to a path. -/
def cons (x : α) (ω : ℕ → α) : ℕ → α
  | 0 => x
  | t + 1 => ω t

lemma measurable_cons : Measurable fun q : α × (ℕ → α) => cons q.1 q.2 := by
  refine measurable_pi_iff.2 fun t => ?_
  cases t with
  | zero => exact measurable_fst
  | succ t => exact (measurable_pi_apply t).comp measurable_snd

/-- The path law with `m` steps. -/
noncomputable def path (P : Kernel α α) : ℕ → Kernel α (ℕ → α)
  | 0 => Kernel.deterministic (fun x _ => x) (measurable_pi_iff.2 fun _ => measurable_id)
  | m + 1 => ((Kernel.id : Kernel α α) ×ₖ (path P m ∘ₖ P)).map fun q => cons q.1 q.2

/-- `s` steps of the shift. -/
def sh (s : ℕ) (ω : ℕ → α) : ℕ → α := fun i => ω (s + i)

lemma measurable_sh (s : ℕ) : Measurable (sh (α := α) s) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

variable (P : Kernel α α) [IsMarkovKernel P]

instance (m : ℕ) : IsMarkovKernel (path P m) := by
  induction m with
  | zero => rw [path]; infer_instance
  | succ m ih => rw [path]; exact Kernel.IsMarkovKernel.map _ measurable_cons

lemma lintegral_path_succ (m : ℕ) (x : α) {g : (ℕ → α) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g ω ∂(path P (m + 1) x) = ∫⁻ y, ∫⁻ ω, g (cons x ω) ∂(path P m y) ∂(P x) := by
  have hc : Measurable fun q : α × (ℕ → α) => g (cons q.1 q.2) := hg.comp measurable_cons
  have hx : Measurable fun ω : ℕ → α => g (cons x ω) :=
    hg.comp (measurable_cons.comp measurable_prodMk_left)
  rw [path, Kernel.lintegral_map _ measurable_cons _ hg, Kernel.lintegral_prod _ _ _ hc,
    Kernel.id_apply, lintegral_dirac' _ (Measurable.lintegral_prod_right' hc),
    Kernel.lintegral_comp _ _ _ hx]

/-- The starting state is deterministic. -/
lemma lintegral_path_head (m : ℕ) (x : α) {φ : α → ℝ≥0∞} (hφ : Measurable φ)
    {g : (ℕ → α) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, φ (ω 0) * g ω ∂(path P m x) = φ x * ∫⁻ ω, g ω ∂(path P m x) := by
  have hφ' : Measurable fun ω : ℕ → α => φ (ω 0) := hφ.comp (measurable_pi_apply 0)
  have hm : Measurable fun ω : ℕ → α => φ (ω 0) * g ω := hφ'.mul hg
  cases m with
  | zero =>
      rw [path, Kernel.lintegral_deterministic' _ hm, Kernel.lintegral_deterministic' _ hg]
  | succ m =>
      rw [lintegral_path_succ P m x hm, lintegral_path_succ P m x hg]
      have h1 : Measurable fun ω : ℕ → α => g (cons x ω) :=
        hg.comp (measurable_cons.comp measurable_prodMk_left)
      simp only [cons]
      simp_rw [lintegral_const_mul _ h1]
      rw [lintegral_const_mul _ (h1.lintegral_kernel)]

/-- One step of the Markov property. -/
lemma lintegral_shift_one (μ : Measure α) (m : ℕ) {g : (ℕ → α) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (sh 1 ω) ∂(μ.bind (path P (m + 1))) = ∫⁻ ω, g ω ∂((μ.bind P).bind (path P m)) := by
  have hg1 : Measurable fun ω => g (sh 1 ω) := hg.comp (measurable_sh 1)
  rw [Measure.lintegral_bind (path P _).aemeasurable hg1.aemeasurable,
    Measure.lintegral_bind (path P _).aemeasurable hg.aemeasurable,
    Measure.lintegral_bind P.aemeasurable (hg.lintegral_kernel).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [lintegral_path_succ P m x hg1]
  have : ∀ ω : ℕ → α, sh 1 (cons x ω) = ω := fun ω => by
    ext i; simp only [sh, add_comm 1 i, cons]
  simp only [this]

/-- **Markov property** for marginals `p (s+1) = p s P`. -/
lemma lintegral_shift {p : ℕ → Measure α} (hp : ∀ s, p (s + 1) = (p s).bind P) (s m : ℕ)
    {g : (ℕ → α) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (sh s ω) ∂((p 0).bind (path P (s + m))) = ∫⁻ ω, g ω ∂((p s).bind (path P m)) := by
  induction s generalizing m g with
  | zero =>
      have : ∀ ω : ℕ → α, sh 0 ω = ω := fun ω => by ext i; simp [sh]
      simp only [this, zero_add]
  | succ s ih =>
      have e : ∀ ω : ℕ → α, sh (s + 1) ω = sh 1 (sh s ω) := fun ω => by
        ext i; simp only [sh]; congr 1; ring
      have hg1 : Measurable fun ω => g (sh 1 ω) := hg.comp (measurable_sh 1)
      simp only [e]
      rw [show s + 1 + m = s + (m + 1) by ring, ih (m + 1) hg1,
        lintegral_shift_one P _ _ hg, ← hp]

section density
variable {ν : Measure α} {p : ℕ → Measure α} {f : ℕ → α → ℝ}

/-- Changing the starting law by a density. -/
lemma lintegral_ratio (hf : ∀ s, Measurable (f s)) (h0 : ∀ s x, 0 < f s x)
    (hd : ∀ s, p s = ν.withDensity fun x => ENNReal.ofReal (f s x)) (s j : ℕ)
    {φ : α → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, ENNReal.ofReal (f (s + j) x / f s x) * φ x ∂(p s) = ∫⁻ x, φ x ∂(p (s + j)) := by
  have m1 := fun s => (hf s).ennreal_ofReal
  have m2 : Measurable fun x => ENNReal.ofReal (f (s + j) x / f s x) :=
    ((hf _).div (hf _)).ennreal_ofReal
  have m3 : Measurable fun x => ENNReal.ofReal (f (s + j) x / f s x) * φ x := m2.mul hφ
  rw [hd s, hd (s + j), lintegral_withDensity_eq_lintegral_mul _ (m1 _) m3,
    lintegral_withDensity_eq_lintegral_mul _ (m1 _) hφ]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (h0 s x).le, mul_div_cancel₀ _ (h0 s x).ne']

end density

/-- The ratio process on the path space. -/
noncomputable def hr (f : ℕ → α → ℝ) (s j : ℕ) (ω : ℕ → α) : ℝ :=
  √(f (s + j) (ω s) / f s (ω s))

/-- `D_s = ∫ (√f_{s+1} − √f_s)² dν`. -/
noncomputable def DD (ν : Measure α) (f : ℕ → α → ℝ) (s : ℕ) : ℝ :=
  ∫ x, (√(f (s + 1) x) - √(f s x)) ^ 2 ∂ν

section chain
variable {ν : Measure α} {p : ℕ → Measure α} {f : ℕ → α → ℝ}
  (hp : ∀ s, p (s + 1) = (p s).bind P)
  (hf : ∀ s, Measurable (f s)) (h0 : ∀ s x, 0 < f s x)
  (hd : ∀ s, p s = ν.withDensity fun x => ENNReal.ofReal (f s x))
include hp

/-- `X_s` has law `p s` for `s ≤ N`. -/
lemma map_eval {s N : ℕ} (hs : s ≤ N) :
    ((p 0).bind (path P N)).map (fun ω => ω s) = p s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [lintegral_map hφ (measurable_pi_apply s)]
  have hφ0 : Measurable fun ω : ℕ → α => φ (ω 0) := hφ.comp (measurable_pi_apply 0)
  have h1 := lintegral_shift P hp s m hφ0
  simp only [sh, add_zero] at h1
  rw [h1, Measure.lintegral_bind (path P _).aemeasurable hφ0.aemeasurable]
  refine lintegral_congr fun x => ?_
  have := lintegral_path_head P m x hφ (g := fun _ => 1) measurable_const
  simpa using this

include hf h0 hd

lemma ratio_step (s m j : ℕ) {φ : (ℕ → α) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, ENNReal.ofReal (hr f s j ω ^ 2) * φ (sh s ω) ∂((p 0).bind (path P (s + m))) =
      ∫⁻ ω, φ ω ∂((p (s + j)).bind (path P m)) := by
  have hr2 : ∀ ω, hr f s j ω ^ 2 = f (s + j) (ω s) / f s (ω s) := fun ω =>
    Real.sq_sqrt (div_pos (h0 _ _) (h0 _ _)).le
  have mρ : Measurable fun x => ENNReal.ofReal (f (s + j) x / f s x) :=
    ((hf _).div (hf _)).ennreal_ofReal
  have mG : Measurable fun ω : ℕ → α => ENNReal.ofReal (f (s + j) (ω 0) / f s (ω 0)) * φ ω :=
    (mρ.comp (measurable_pi_apply 0)).mul hφ
  have h1 := lintegral_shift P hp s m mG
  simp only [sh, add_zero] at h1
  simp only [hr2]
  rw [h1, Measure.lintegral_bind (path P _).aemeasurable mG.aemeasurable,
    Measure.lintegral_bind (path P _).aemeasurable hφ.aemeasurable,
    ← lintegral_ratio hf h0 hd s j hφ.lintegral_kernel]
  exact lintegral_congr fun x => lintegral_path_head P m x mρ hφ

theorem ratioChain [∀ s, IsProbabilityMeasure (p s)] (N : ℕ) :
    RatioChain ((p 0).bind (path P N)) (fun s => MeasurableSpace.comap (sh s) MeasurableSpace.pi)
      (hr f) (DD ν f) N where
  anti := by
    intro s t hst
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hst
    have : sh (α := α) (s + m) = sh m ∘ sh s := by
      ext ω i; simp only [sh, Function.comp]; congr 1; ring
    simp only
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_sh m).comap_le
  le s := (measurable_sh s).comap_le
  meas s _ j := by
    have : hr f s j = (fun ω : ℕ → α => √(f (s + j) (ω 0) / f s (ω 0))) ∘ sh s := by
      ext ω; simp [hr, sh]
    rw [this]
    exact (((hf _).div (hf _)).sqrt.comp (measurable_pi_apply 0)).comp (comap_measurable _)
  pos s j ω := Real.sqrt_pos.2 (div_pos (h0 _ _) (h0 _ _))
  zero s ω := by simp [hr, div_self (h0 s (ω s)).ne']
  step s hs j G hG := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hs
    obtain ⟨φ, hφ, rfl⟩ := hG.exists_eq_measurable_comp
    have e : ∀ ω : ℕ → α, sh (s + 1) ω = sh 1 (sh s ω) := fun ω => by
      ext i; simp only [sh]; congr 1; ring
    have h1 := ratio_step P hp hf h0 hd s (m + 1) j (hφ.comp (measurable_sh 1))
    have h2 := ratio_step P hp hf h0 hd (s + 1) m j hφ
    simp only [Function.comp] at h1 ⊢
    rw [show s + m + 1 = s + (m + 1) by ring]
    simp only [e] at h2 ⊢
    rw [h1, show s + (m + 1) = s + 1 + m by ring, h2, lintegral_shift_one P _ _ hφ, ← hp,
      show s + 1 + j = s + j + 1 by ring]
  one j := by
    have := ratio_step P hp hf h0 hd N 0 j (φ := fun _ => 1) measurable_const
    simp only [mul_one, add_zero] at this
    rw [this]; simp
  incr s hs i := by
    have mg : Measurable fun x => (√(f (s + (i + 1)) x / f s x) - √(f (s + i) x / f s x)) ^ 2 :=
      (((hf _).div (hf _)).sqrt.sub ((hf _).div (hf _)).sqrt).pow_const 2
    have h1 := integral_map (μ := (p 0).bind (path P N)) (measurable_pi_apply s).aemeasurable
      mg.aestronglyMeasurable
    rw [map_eval P hp hs] at h1
    simp only [hr]
    rw [← h1, hd s, integral_withDensity_eq_integral_toReal_smul (hf s).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), DD]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (h0 s x).le, smul_eq_mul, Real.sqrt_div' _ (h0 s x).le]
    rw [← sub_div, div_pow, Real.sq_sqrt (h0 s x).le, mul_div_cancel₀ _ (h0 s x).ne', add_assoc]

end chain

end Kol.HM
