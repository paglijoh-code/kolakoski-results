import Mathlib

/-!
# structure/decoding-group-random-elements, §§5, 6: from transforms to convergence in law

`law_lim`: averages on [0, ∞) × [0, 1] whose values at e^{−mx}t^j converge to those of a probability
measure converge at every bounded continuous function. Transforms of Gamma laws.
-/

namespace Kol.Rg
open MeasureTheory
open ProbabilityTheory
open Filter
open unitInterval

/-- The strip [0, ∞) × [0, 1]. -/
def Dm : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.2 ∈ Set.Icc (0:ℝ) 1}
lemma Dm_meas : MeasurableSet Dm := by unfold Dm; measurability

/-- A normalized positive linear functional on functions on the strip. -/
structure Avg (L : (ℝ × ℝ → ℝ) → ℝ) : Prop where
  add : ∀ f g, L (fun p => f p+g p) = L f+L g
  mul : ∀ (c : ℝ) f, L (fun p => c*f p) = c*L f
  mono : ∀ f g, (∀ p ∈ Dm, f p ≤ g p) → L f ≤ L g
  one : L (fun _ => 1) = 1

namespace Avg
variable {L : (ℝ × ℝ → ℝ) → ℝ} (h : Avg L)
include h
lemma congr {f g : ℝ × ℝ → ℝ} (e : ∀ p ∈ Dm, f p = g p) : L f = L g :=
  le_antisymm (h.mono _ _ fun p hp => (e p hp).le) (h.mono _ _ fun p hp => (e p hp).ge)
lemma const (c : ℝ) : L (fun _ => c) = c := by
  have := h.mul c fun _ => 1
  rw [h.one] at this; simpa using this
lemma sub (f g : ℝ × ℝ → ℝ) : L (fun p => f p-g p) = L f-L g := by
  have a := h.add f fun p => (-1)*g p
  rw [h.mul] at a
  rw [show (fun p => f p-g p) = fun p => f p+(-1)*g p by funext p; ring,a]; ring
lemma abs_le {f g : ℝ × ℝ → ℝ} (e : ∀ p ∈ Dm, |f p| ≤ g p) : |L f| ≤ L g := by
  rw [_root_.abs_le]
  constructor
  · have := h.mono (fun p => (-1)*g p) f fun p hp => by linarith [(_root_.abs_le.1 (e p hp)).1]
    rw [h.mul] at this; linarith
  · exact h.mono _ _ fun p hp => (_root_.abs_le.1 (e p hp)).2
end Avg

/-- (x, t) ↦ (e^{−x}, t). -/
noncomputable def em (p : ℝ × ℝ) : I × I :=
  (Set.projIcc 0 1 zero_le_one (Real.exp (-p.1)),Set.projIcc 0 1 zero_le_one p.2)
lemma em_cont : Continuous em := by unfold em; fun_prop
lemma em_fst {p : ℝ × ℝ} (hp : p ∈ Dm) : ((em p).1:ℝ) = Real.exp (-p.1) := by
  unfold em
  rw [Set.projIcc_of_mem zero_le_one ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.2 (by linarith [hp.1])⟩]
lemma em_snd {p : ℝ × ℝ} (hp : p ∈ Dm) : ((em p).2:ℝ) = p.2 := by
  unfold em
  rw [Set.projIcc_of_mem zero_le_one hp.2]

section
variable {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
lemma int_em (g : C(I × I,ℝ)) : Integrable (fun p => g (em p)) ν :=
  Integrable.of_bound (g.continuous.comp em_cont).aestronglyMeasurable ‖g‖
    (Eventually.of_forall fun _ => g.norm_coe_le_norm _)

/-- Convergence for continuous functions of (e^{−x}, t). -/
theorem lim_em {L : ℕ → (ℝ × ℝ → ℝ) → ℝ} (hL : ∀ᶠ n in atTop, Avg (L n)) (hν : ∀ᵐ p ∂ν, p ∈ Dm)
    (hT : ∀ m j : ℕ, Tendsto (fun n => L n fun p => Real.exp (-(m*p.1))*p.2^j) atTop
      (nhds (∫ p, Real.exp (-(m*p.1))*p.2^j ∂ν))) (g : C(I × I,ℝ)) :
    Tendsto (fun n => L n fun p => g (em p)) atTop (nhds (∫ p, g (em p) ∂ν)) := by
  let P : C(I × I,ℝ) → Prop := fun g =>
    Tendsto (fun n => L n fun p => g (em p)) atTop (nhds (∫ p, g (em p) ∂ν))
  let u : C(I × I,ℝ) := ⟨fun z => (z.1:ℝ),by fun_prop⟩
  let v : C(I × I,ℝ) := ⟨fun z => (z.2:ℝ),by fun_prop⟩
  let A : Subalgebra ℝ C(I × I,ℝ) := Algebra.adjoin ℝ {u,v}
  have hA : ∀ g ∈ A, P g := fun g hg => by
    replace hg : g ∈ Subalgebra.toSubmodule (Algebra.adjoin ℝ {u,v}) := hg
    rw [Algebra.adjoin_eq_span] at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m,j,rfl⟩ := (Submonoid.mem_closure_pair u v x).1 hx
      have e : ∀ p ∈ Dm, (u^m*v^j) (em p) = Real.exp (-(m*p.1))*p.2^j := fun p hp => by
        change ((em p).1:ℝ)^m*((em p).2:ℝ)^j = _
        rw [em_fst hp,em_snd hp,← Real.exp_nat_mul,mul_neg]
      have e2 : ∫ p, (u^m*v^j) (em p) ∂ν = ∫ p, Real.exp (-(m*p.1))*p.2^j ∂ν :=
        integral_congr_ae (hν.mono e)
      change Tendsto _ _ (nhds (∫ p, (u^m*v^j) (em p) ∂ν))
      rw [e2]
      exact (hT m j).congr' (hL.mono fun n h => (h.congr e).symm)
    | zero =>
      change Tendsto _ _ (nhds (∫ p, (0:ℝ) ∂ν))
      rw [integral_zero]
      exact tendsto_const_nhds.congr' (hL.mono fun n h => (h.const 0).symm)
    | add x y _ _ hx hy =>
      change Tendsto _ _ (nhds (∫ p, (x (em p)+y (em p)) ∂ν))
      rw [integral_add (int_em x) (int_em y)]
      exact (hx.add hy).congr' (hL.mono fun n h => (h.add _ _).symm)
    | smul c x _ hx =>
      change Tendsto _ _ (nhds (∫ p, c*x (em p) ∂ν))
      rw [integral_const_mul]
      exact (hx.const_mul c).congr' (hL.mono fun n h => (h.mul _ _).symm)
  have top : A.topologicalClosure = ⊤ := by
    refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A ?_
    intro x y hxy
    by_cases h : x.1 = y.1
    · refine ⟨v,⟨v,Algebra.subset_adjoin (by simp),rfl⟩,fun e => hxy (Prod.ext h (Subtype.ext e))⟩
    · exact ⟨u,⟨u,Algebra.subset_adjoin (by simp),rfl⟩,fun e => h (Subtype.ext e)⟩
  have gm : g ∈ closure (A : Set C(I × I,ℝ)) := by
    have : g ∈ A.topologicalClosure := by rw [top]; exact Algebra.mem_top
    exact this
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨k,hk,hd⟩ := Metric.mem_closure_iff.1 gm (ε/4) (by positivity)
  have near : ∀ z, |g z-k z| ≤ ε/4 := fun z => by
    rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist z).trans hd.le
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hL.and (Metric.tendsto_atTop'.1 (hA k hk) (ε/4) (by positivity) |>
    fun ⟨N,h⟩ => eventually_atTop.2 ⟨N+1,fun n hn => h n (by omega)⟩))
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨h,q⟩ := hN n hn
  have a : |L n (fun p => g (em p))-L n (fun p => k (em p))| ≤ ε/4 := by
    rw [← h.sub]
    refine (h.abs_le (g := fun _ => ε/4) fun p _ => near _).trans_eq (h.const _)
  have b : |∫ p, g (em p) ∂ν-∫ p, k (em p) ∂ν| ≤ ε/4 := by
    rw [← integral_sub (int_em g) (int_em k)]
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun p => g (em p)-k (em p)) (C := ε/4)
      (Eventually.of_forall fun p => near _)
    rwa [probReal_univ,mul_one,Real.norm_eq_abs] at this
  rw [Real.dist_eq] at q ⊢
  have c1 := abs_le.1 a
  have c2 := abs_le.1 b
  have c3 := abs_lt.1 q
  rw [abs_lt]; constructor <;> linarith [c1.1,c1.2,c2.1,c2.2,c3.1,c3.2]

/-- The cut-off min(1, Ku) times f(−log u, t). -/
noncomputable def cutf (f : ℝ × ℝ → ℝ) (hf : Continuous f) (B : ℝ) (hB : ∀ p, |f p| ≤ B) (K : ℕ) :
    C(I × I,ℝ) where
  toFun z := min 1 (K*(z.1:ℝ))*f (-Real.log z.1,z.2)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases h : (z.1:ℝ) = 0
    · have v : min 1 (K*(z.1:ℝ))*f (-Real.log z.1,z.2) = 0 := by rw [h]; simp
      change Tendsto _ (nhds z) (nhds (min 1 (K*(z.1:ℝ))*f (-Real.log z.1,z.2)))
      rw [v]
      have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
      refine squeeze_zero_norm (a := fun z : I × I => K*(z.1:ℝ)*B) (fun w => ?_) ?_
      · rw [Real.norm_eq_abs,abs_mul]
        have p : 0 ≤ (K:ℝ)*(w.1:ℝ) := mul_nonneg (Nat.cast_nonneg _) w.1.2.1
        rw [abs_of_nonneg (le_min zero_le_one p)]
        exact mul_le_mul (min_le_right _ _) (hB _) (abs_nonneg _) p
      · have c : Continuous fun z : I × I => K*(z.1:ℝ)*B := by fun_prop
        have := c.tendsto z
        rwa [h,mul_zero,zero_mul] at this
    · have c1 : ContinuousAt (fun z : I × I => (z.1:ℝ)) z := by fun_prop
      have c2 : ContinuousAt (fun z : I × I => (-Real.log z.1,(z.2:ℝ))) z :=
        (c1.log h).neg.prodMk (by fun_prop)
      exact (continuousAt_const.min (continuousAt_const.mul c1)).mul (hf.continuousAt.comp c2)

lemma cutf_em (f : ℝ × ℝ → ℝ) (hf : Continuous f) (B : ℝ) (hB : ∀ p, |f p| ≤ B) (K : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ Dm) : cutf f hf B hB K (em p) = min 1 (K*Real.exp (-p.1))*f p := by
  change min 1 (K*((em p).1:ℝ))*f (-Real.log (em p).1,(em p).2) = _
  rw [em_fst hp,em_snd hp,Real.log_exp,neg_neg]

/-- **Convergence in law from transforms.** -/
theorem law_lim {L : ℕ → (ℝ × ℝ → ℝ) → ℝ} (hL : ∀ᶠ n in atTop, Avg (L n)) (hν : ∀ᵐ p ∂ν, p ∈ Dm)
    (hT : ∀ m j : ℕ, Tendsto (fun n => L n fun p => Real.exp (-(m*p.1))*p.2^j) atTop
      (nhds (∫ p, Real.exp (-(m*p.1))*p.2^j ∂ν)))
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ p, |f p| ≤ B) :
    Tendsto (fun n => L n f) atTop (nhds (∫ p, f p ∂ν)) := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let φ : ℕ → ℝ × ℝ → ℝ := fun K p => min 1 (K*Real.exp (-p.1))
  have φ0 : ∀ K p, 0 ≤ φ K p := fun K p => le_min zero_le_one (by positivity)
  have φ1 : ∀ K p, φ K p ≤ 1 := fun K p => min_le_left _ _
  have φc : ∀ K, Continuous (φ K) := fun K => by fun_prop
  have φi : ∀ K, Integrable (φ K) ν := fun K => Integrable.of_bound (φc K).aestronglyMeasurable 1
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs,abs_of_nonneg (φ0 K p)]; exact φ1 K p)
  have φl : Tendsto (fun K => ∫ p, φ K p ∂ν) atTop (nhds 1) := by
    have : ∫ _ : ℝ × ℝ, (1:ℝ) ∂ν = 1 := by simp
    rw [← this]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun K => (φc K).aestronglyMeasurable) (integrable_const _)
      (fun K => Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs,abs_of_nonneg (φ0 K p)]; exact φ1 K p)
      (Eventually.of_forall fun p => ?_)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N,hN⟩ := exists_nat_ge (Real.exp p.1)
    refine eventually_atTop.2 ⟨N,fun K hK => (min_eq_left ?_).symm⟩
    have a : Real.exp p.1 ≤ K := hN.trans (by exact_mod_cast hK)
    calc (1:ℝ) = Real.exp p.1*Real.exp (-p.1) := by rw [← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right a (Real.exp_pos _).le
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨K,hK⟩ : ∃ K, (B+1)*(1-∫ p, φ K p ∂ν) < ε/8 := by
    have t : Tendsto (fun K => (B+1)*(1-∫ p, φ K p ∂ν)) atTop (nhds ((B+1)*(1-1))) :=
      (tendsto_const_nhds.sub φl).const_mul _
    rw [sub_self,mul_zero] at t
    exact (t.eventually_lt_const (by positivity)).exists
  let G := cutf f hf B hB K
  let H := cutf (fun _ => 1) continuous_const 1 (fun _ => by simp) K
  have t1 := lim_em hL hν hT G
  have t2 := lim_em hL hν hT H
  have eG : ∫ p, G (em p) ∂ν = ∫ p, φ K p*f p ∂ν :=
    integral_congr_ae (hν.mono fun p hp => cutf_em f hf B hB K hp)
  have eH : ∫ p, H (em p) ∂ν = ∫ p, φ K p ∂ν :=
    integral_congr_ae (hν.mono fun p hp => (cutf_em _ _ _ _ K hp).trans (mul_one _))
  rw [eG] at t1
  rw [eH] at t2
  have b1 : 0 < ε/(8*(B+1)) := by positivity
  have ev := (hL.and (Metric.tendsto_nhds.1 t1 (ε/8) (by positivity))).and
    (Metric.tendsto_nhds.1 t2 (ε/(8*(B+1))) b1)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ev
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨⟨h,q1⟩,q2⟩ := hN n hn
  have fi : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall hB)
  have fφ : Integrable (fun p => φ K p*f p) ν := Integrable.of_bound
    ((φc K).mul hf).aestronglyMeasurable B (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (φ0 K p)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (φ1 K p)).trans (hB p))
  have pt : ∀ p, |f p-φ K p*f p| ≤ B*(1-φ K p) := fun p => by
    rw [show f p-φ K p*f p = f p*(1-φ K p) by ring,abs_mul,abs_of_nonneg (sub_nonneg.2 (φ1 K p))]
    exact mul_le_mul_of_nonneg_right (hB p) (sub_nonneg.2 (φ1 K p))
  have a1 : |L n f-L n (fun p => G (em p))| ≤ B*(1-L n (fun p => H (em p))) := by
    rw [← h.sub,← h.one,← h.sub,← h.mul]
    refine h.abs_le fun p hp => ?_
    have e1 : G (em p) = φ K p*f p := cutf_em f hf B hB K hp
    have e2 : H (em p) = φ K p := (cutf_em _ _ _ _ K hp).trans (mul_one _)
    rw [e1,e2]; exact pt p
  have a2 : |∫ p, f p ∂ν-∫ p, φ K p*f p ∂ν| ≤ B*(1-∫ p, φ K p ∂ν) := by
    rw [← integral_sub fi fφ]
    have e : B*(1-∫ p, φ K p ∂ν) = ∫ p, B*(1-φ K p) ∂ν := by
      rw [integral_const_mul,integral_sub (integrable_const _) (φi K)]; simp
    rw [e]
    have i1 : Integrable (fun p => B*(1-φ K p)) ν := ((integrable_const 1).sub (φi K)).const_mul B
    exact norm_integral_le_of_norm_le (f := fun p => f p-φ K p*f p) i1 (Eventually.of_forall pt)
  rw [Real.dist_eq] at q1 q2 ⊢
  generalize L n (fun p => H (em p)) = x at *
  generalize L n (fun p => G (em p)) = y at *
  generalize ∫ p, φ K p ∂ν = z at *
  have q3 : B*|x-z| ≤ ε/8 := by
    have : (B+1)*|x-z| ≤ (B+1)*(ε/(8*(B+1))) := mul_le_mul_of_nonneg_left q2.le (by linarith)
    rw [show (B+1)*(ε/(8*(B+1))) = ε/8 by field_simp] at this
    linarith [abs_nonneg (x-z)]
  have q4 : B*(1-x) ≤ ε/8+B*(1-z) := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le (x-z)) B0
    linarith
  have z1 : 0 ≤ B*(1-z) := (abs_nonneg _).trans a2
  have z2 : B*(1-z) ≤ ε/8 := by
    rcases le_total 0 (1-z) with s | s
    · linarith
    · have := mul_nonneg B0 (neg_nonneg.2 s)
      linarith
  have c1 := abs_le.1 a1
  have c2 := abs_le.1 a2
  have c3 := abs_lt.1 q1
  rw [abs_lt]; constructor <;> linarith [c1.1,c1.2,c2.1,c2.2,c3.1,c3.2]
end

/-! ### Gamma laws -/

/-- The Gamma law of shape a and scale 2. -/
noncomputable def Gm (a : ℝ) : Measure ℝ := gammaMeasure a (1/2)
instance Gm_prob {a : ℝ} [h : Fact (0 < a)] : IsProbabilityMeasure (Gm a) :=
  isProbabilityMeasure_gammaMeasure h.1 (by norm_num)
instance : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
instance : Fact ((0:ℝ) < 2) := ⟨two_pos⟩
instance : Fact ((0:ℝ) < 3) := ⟨by norm_num⟩

lemma Gm_nonneg (a : ℝ) : ∀ᵐ x ∂Gm a, 0 ≤ x := by
  unfold Gm gammaMeasure
  rw [ae_iff,withDensity_apply _ (by measurability)]
  refine (setLIntegral_congr_fun (g := fun _ => 0) (by measurability) fun x hx => ?_).trans (by simp)
  exact gammaPDF_of_neg (not_le.1 hx)

/-- The transform of the Gamma law of shape a and scale 2 is (1 + 2λ)^{−a}. -/
theorem Gm_laplace {a l : ℝ} (ha : 0 < a) (hl : 0 ≤ l) :
    ∫ x, Real.exp (-(l*x)) ∂Gm a = (1+2*l)^(-a) := by
  have r0 : 0 < 1/2+l := by linarith
  have m : Measurable (gammaPDF a (1/2)) := (measurable_gammaPDFReal a (1/2)).ennreal_ofReal
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (by fun_prop)]
  unfold Gm gammaMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ m (by fun_prop)]
  have e : ∀ x, (gammaPDF a (1/2)*fun x => ENNReal.ofReal (Real.exp (-(l*x)))) x =
      ENNReal.ofReal ((1+2*l)^(-a))*gammaPDF a (1/2+l) x := fun x => by
    rw [Pi.mul_apply]
    rcases lt_or_ge x 0 with h | h
    · rw [gammaPDF_of_neg h,gammaPDF_of_neg h,zero_mul,mul_zero]
    · rw [gammaPDF_of_nonneg h,gammaPDF_of_nonneg h,← ENNReal.ofReal_mul' (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have p : (1/2+l)^a = (1/2:ℝ)^a*(1+2*l)^a := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]; congr 1; ring
      have q : (1+2*l)^(-a)*(1+2*l)^a = 1 := by
        rw [← Real.rpow_add (by linarith)]; simp
      have s : Real.exp (-((1/2+l)*x)) = Real.exp (-(1/2*x))*Real.exp (-(l*x)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [p,s]
      have w : ∀ u v c d e g h : ℝ, u*v = 1 → c/d*e*g*h = u*(c*v/d*e*(g*h)) := fun u v c d e g h k => by
        calc _ = 1*(c/d*e*g*h) := (one_mul _).symm
          _ = _ := by rw [← k]; ring
      exact w _ _ _ _ _ _ _ q
  rw [lintegral_congr e,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_gammaPDF_eq_one ha r0,mul_one,ENNReal.toReal_ofReal (by positivity)]
lemma Gm_laplace_nat {a : ℕ} (ha : 0 < a) {l : ℝ} (hl : 0 ≤ l) :
    ∫ x, Real.exp (-(l*x)) ∂Gm a = 1/(1+2*l)^a := by
  rw [Gm_laplace (Nat.cast_pos.2 ha) hl,Real.rpow_neg (by linarith),Real.rpow_natCast,one_div]

#print axioms law_lim
#print axioms Gm_laplace
end Kol.Rg
