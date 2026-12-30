import RgTilt
import RgWeak

/-!
# structure/decoding-group-random-elements, Theorems E and G: convergence in law
-/

namespace Kol.Rg
open Finset
open Kol.Fx
open MeasureTheory
open ProbabilityTheory
open Filter

lemma pairs_eq (n : ℕ) : ∑ k ∈ range n, Ex n (fun g => (cx n k g:ℝ)) =
    Ex n fun g => (fx n g:ℝ)*(fx n g-1) := by
  have e : ∀ s : Finset ℕ, ∑ k ∈ s, Ex n (fun g => (cx n k g:ℝ)) = Ex n fun g => ∑ k ∈ s, (cx n k g:ℝ) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty]; exact (Ex_const _).symm
    | insert a s ha ih =>
      rw [sum_insert ha,ih,← Ex_add]
      exact Ex_congr fun g _ => (sum_insert ha).symm
  rw [e]
  refine Ex_congr fun g hg => ?_
  have := fx_sq n g hg
  have : (fx n g:ℝ)^2 = fx n g+∑ k ∈ range n, (cx n k g:ℝ) := by exact_mod_cast this
  linarith

lemma pairs_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Ex n (fun g => (fx n g:ℝ)*(fx n g-1)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [mean_pairs]; linarith [Nat.cast_nonneg (α := ℝ) m]

/-- The pair-tilted mean of f(F_n/n, D/n). -/
noncomputable def tA (n : ℕ) (f : ℝ × ℝ → ℝ) : ℝ := tE n fun F k => f ((F:ℝ)/n,(k:ℝ)/n)
lemma tA_avg {n : ℕ} (hn : 2 ≤ n) : Avg (tA n) := by
  have p := pairs_pos hn
  have np : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
  refine ⟨fun f g => ?_,fun c f => ?_,fun f g h => ?_,?_⟩
  · unfold tA tE
    rw [← add_div,← sum_add_distrib]
    refine congrArg (· / _) (sum_congr rfl fun k _ => ?_)
    rw [← Ex_add]; exact Ex_congr fun g _ => mul_add _ _ _
  · unfold tA tE
    rw [← mul_div_assoc,mul_sum]
    refine congrArg (· / _) (sum_congr rfl fun k _ => ?_)
    rw [← Ex_mul]; exact Ex_congr fun g _ => mul_left_comm _ _ _
  · unfold tA tE
    refine div_le_div_of_nonneg_right (sum_le_sum fun k hk => Ex_mono fun g _ => ?_) p.le
    exact mul_le_mul_of_nonneg_left (h _ ⟨by positivity,by positivity,
      (div_le_one np).2 (by exact_mod_cast (mem_range.1 hk).le)⟩) (Nat.cast_nonneg _)
  · unfold tA tE
    simp only [mul_one]
    rw [pairs_eq,div_self p.ne']

/-- The survivor mean of f(F_n/n, 0). -/
noncomputable def sA (n : ℕ) (f : ℝ × ℝ → ℝ) : ℝ := sE n fun F => f ((F:ℝ)/n,0)
lemma sv_pos' {n : ℕ} (hn : 2 ≤ n) : 0 < sv n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn; exact sv_pos m
lemma sA_avg {n : ℕ} (hn : 2 ≤ n) : Avg (sA n) := by
  have p := sv_pos' hn
  refine ⟨fun f g => ?_,fun c f => ?_,fun f g h => ?_,?_⟩
  · unfold sA sE
    rw [← add_div,← Ex_add]
    refine congrArg (· / _) (Ex_congr fun g _ => ?_)
    split_ifs <;> simp
  · unfold sA sE
    rw [← mul_div_assoc,← Ex_mul]
    refine congrArg (· / _) (Ex_congr fun g _ => ?_)
    split_ifs <;> simp
  · unfold sA sE
    refine div_le_div_of_nonneg_right (Ex_mono fun g _ => ?_) p.le
    split_ifs
    · exact h _ ⟨by positivity,le_rfl,zero_le_one⟩
    · exact le_rfl
  · unfold sA sE
    rw [Ex_congr (f' := wf n 0) fun g _ => (wf_zero g).symm]
    exact div_self p.ne'

lemma Avg.fst {L : (ℝ × ℝ → ℝ) → ℝ} (h : Avg L) : Avg fun f => L fun p => f (p.1,0) :=
  ⟨fun _ _ => h.add _ _,fun _ _ => h.mul _ _,
    fun _ _ e => h.mono _ _ fun _ hp => e _ ⟨hp.1,le_rfl,zero_le_one⟩,h.one⟩

/-- x ↦ (x, 0) carries a law on [0, ∞) to a law on the strip. -/
noncomputable def ax (μ : Measure ℝ) : Measure (ℝ × ℝ) := μ.map fun x => (x,0)
lemma ax_meas : Measurable fun x : ℝ => (x,(0:ℝ)) := by fun_prop
lemma ax_int (μ : Measure ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) : ∫ p, f p ∂ax μ = ∫ x, f (x,0) ∂μ :=
  integral_map ax_meas.aemeasurable hf.aestronglyMeasurable

/-- One-dimensional form: transforms at λ = m = 0, 1, 2, … suffice. -/
theorem law_one {L : ℕ → (ℝ × ℝ → ℝ) → ℝ} (hL : ∀ᶠ n in atTop, Avg (L n)) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : ∀ᵐ x ∂μ, 0 ≤ x)
    (hT : ∀ m : ℕ, Tendsto (fun n => L n fun p => Real.exp (-(m*p.1))) atTop
      (nhds (∫ x, Real.exp (-(m*x)) ∂μ)))
    {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Tendsto (fun n => L n fun p => f p.1) atTop (nhds (∫ x, f x ∂μ)) := by
  have pr : IsProbabilityMeasure (ax μ) :=
    (Measure.isProbabilityMeasure_map_iff ax_meas.aemeasurable).2 inferInstance
  have := law_lim (ν := ax μ) (L := fun n f => L n fun p => f (p.1,0)) (hL.mono fun n h => h.fst)
    ((ae_map_iff ax_meas.aemeasurable Dm_meas).2 (h0.mono fun x hx => ⟨hx,le_rfl,zero_le_one⟩))
    (fun m j => by
      rw [ax_int μ (by fun_prop)]
      simp only
      rw [integral_mul_const]
      refine ((hT m).mul_const ((0:ℝ)^j)).congr' (hL.mono fun n h => ?_)
      have := h.mul ((0:ℝ)^j) fun p => Real.exp (-(m*p.1))
      rw [mul_comm,← this]
      exact h.congr fun p _ => mul_comm _ _)
    (f := fun p => f p.1) (hf.comp continuous_fst) (fun p => hB p.1)
  have e : ∫ p, f p.1 ∂ax μ = ∫ x, f x ∂μ := ax_int μ (f := fun p => f p.1) (hf.comp continuous_fst)
  rw [e] at this
  exact this

/-! ### The limit law of Theorem E -/

/-- The law of (X, Y, T): X, Y Gamma of shape 2 and scale 2, T uniform on [0, 1], independent. -/
noncomputable def XYT : Measure ((ℝ × ℝ) × ℝ) :=
  ((Gm 2).prod (Gm 2)).prod (volume.restrict (Set.Icc 0 1))
instance uni_prob : IsProbabilityMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) := ⟨by simp⟩
instance : IsProbabilityMeasure XYT := by unfold XYT; infer_instance
/-- (X + (1 − T)Y, T). -/
def mk (q : (ℝ × ℝ) × ℝ) : ℝ × ℝ := (q.1.1+(1-q.2)*q.1.2,q.2)
lemma mk_cont : Continuous mk := by unfold mk; fun_prop
/-- **The limit law of (F_n/n, D/n)**: the law of (X + (1 − T)Y, T). -/
noncomputable def Qn : Measure (ℝ × ℝ) := XYT.map mk
instance : IsProbabilityMeasure Qn :=
  (Measure.isProbabilityMeasure_map_iff mk_cont.measurable.aemeasurable).2 inferInstance

lemma XYT_ae : ∀ᵐ q ∂XYT, (0 ≤ q.1.1 ∧ 0 ≤ q.1.2) ∧ q.2 ∈ Set.Icc (0:ℝ) 1 := by
  have a : ∀ᵐ x ∂Gm 2, x ∈ Set.Ici (0:ℝ) := Gm_nonneg 2
  have b : ∀ᵐ t ∂volume.restrict (Set.Icc (0:ℝ) 1), t ∈ Set.Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  unfold XYT
  have c := (Measure.quasiMeasurePreserving_fst (μ := Gm 2) (ν := Gm 2)).ae a
  have d := (Measure.quasiMeasurePreserving_snd (μ := Gm 2) (ν := Gm 2)).ae a
  have e := (Measure.quasiMeasurePreserving_fst (μ := (Gm 2).prod (Gm 2))
    (ν := volume.restrict (Set.Icc (0:ℝ) 1))).ae (c.and d)
  have f := (Measure.quasiMeasurePreserving_snd (μ := (Gm 2).prod (Gm 2))
    (ν := volume.restrict (Set.Icc (0:ℝ) 1))).ae b
  exact e.and f
lemma Qn_ae : ∀ᵐ p ∂Qn, p ∈ Dm := by
  refine (ae_map_iff mk_cont.measurable.aemeasurable Dm_meas).2 (XYT_ae.mono fun q h => ⟨?_,h.2⟩)
  exact add_nonneg h.1.1 (mul_nonneg (sub_nonneg.2 h.2.2) h.1.2)

/-- The transform of the limit law. -/
theorem Qn_laplace {l : ℝ} (hl : 0 ≤ l) {ψ : ℝ → ℝ} (hψ : Measurable ψ) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc (0:ℝ) 1, |ψ t| ≤ B) :
    ∫ p, Real.exp (-(l*p.1))*ψ p.2 ∂Qn = ∫ t in (0:ℝ)..1, ψ t*dens l t := by
  unfold Qn
  have c0 : Measurable fun p : ℝ × ℝ => Real.exp (-(l*p.1))*ψ p.2 := by fun_prop
  rw [integral_map mk_cont.measurable.aemeasurable c0.aestronglyMeasurable]
  have c := c0.comp mk_cont.measurable
  have i : Integrable (fun q : (ℝ × ℝ) × ℝ => Real.exp (-(l*(mk q).1))*ψ (mk q).2) XYT := by
    refine Integrable.of_bound c.aestronglyMeasurable B (XYT_ae.mono fun q h => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)).trans (hB _ h.2)
    have : 0 ≤ (mk q).1 := add_nonneg h.1.1 (mul_nonneg (sub_nonneg.2 h.2.2) h.1.2)
    have := mul_nonneg hl this
    linarith
  unfold XYT at i ⊢
  rw [integral_prod_symm _ i,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have e : ∀ z : ℝ × ℝ, Real.exp (-(l*(mk (z,t)).1))*ψ (mk (z,t)).2 =
      ψ t*(Real.exp (-(l*z.1))*Real.exp (-(((1-t)*l)*z.2))) := fun z => by
    rw [← Real.exp_add]
    change Real.exp (-(l*(z.1+(1-t)*z.2)))*ψ t = _
    rw [mul_comm]; congr 2; ring
  rw [integral_congr_ae (Eventually.of_forall e),integral_const_mul,
    integral_prod_mul (fun x => Real.exp (-(l*x))) fun y => Real.exp (-(((1-t)*l)*y))]
  have g1 := Gm_laplace_nat (a := 2) (by norm_num) hl
  have g2 := Gm_laplace_nat (a := 2) (by norm_num) (mul_nonneg (sub_nonneg.2 ht.2) hl)
  norm_num only [Nat.cast_ofNat] at g1 g2
  rw [g1,g2]
  unfold dens
  rw [one_div_mul_one_div,mul_assoc 2]

/-- ∫_s^1 dt/((1 + 2λ)²(1 + 2(1 − t)λ)²) = a/((1 + 2λ)²(1 + 2aλ)), a = 1 − s. -/
lemma dens_int {l s : ℝ} (hl : 0 ≤ l) (hs : s ≤ 1) :
    ∫ t in s..1, dens l t = (1-s)/((1+2*l)^2*(1+2*(1-s)*l)) := by
  have p : ∀ t, t ≤ 1 → 0 < 1+2*(1-t)*l := fun t ht => by
    nlinarith [mul_nonneg (sub_nonneg.2 ht) hl]
  have b : 0 < 1+2*l := by linarith
  have d : ∀ t ∈ Set.uIcc s 1, HasDerivAt (fun t => t/((1+2*l)^3*(1+2*(1-t)*l))) (dens l t) t := fun t ht => by
    rw [Set.uIcc_of_le hs] at ht
    have q := p t ht.2
    have u : HasDerivAt (fun t => (1+2*l)^3*(1+2*(1-t)*l)) ((1+2*l)^3*(2*(-1)*l)) t :=
      ((((hasDerivAt_id' t).const_sub 1).const_mul 2).mul_const l).const_add 1 |>.const_mul ((1+2*l)^3)
    have nz : (1+2*l)^3*(1+2*(1-t)*l) ≠ 0 := (mul_pos (pow_pos b 3) q).ne'
    have v := (hasDerivAt_id' t).fun_div u nz
    refine v.congr_deriv ?_
    unfold dens
    have b' := b.ne'
    have q' := q.ne'
    generalize hX : 1+2*(1-t)*l = X at *
    have e : t*(2*l) = 1+2*l-X := by rw [← hX]; ring
    have e2 : 1*((1+2*l)^3*X)-t*((1+2*l)^3*(2*(-1)*l)) = (1+2*l)^4 := by linear_combination (1+2*l)^3*e
    rw [e2]
    field_simp
  have c : ContinuousOn (fun t => 1/((1+2*l)^2*(1+2*(1-t)*l)^2)) (Set.Icc s 1) :=
    have cc : Continuous fun t : ℝ => (1+2*l)^2*(1+2*(1-t)*l)^2 := by fun_prop
    continuousOn_const.div cc.continuousOn fun t ht => (mul_pos (pow_pos b 2) (pow_pos (p t ht.2) 2)).ne'
  have c : ContinuousOn (dens l) (Set.uIcc s 1) := by rw [Set.uIcc_of_le hs]; exact c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable]
  have q := p s hs
  have : 1+2*(1-(1:ℝ))*l = 1 := by ring
  rw [this]
  field_simp; ring

/-- A sequence within C/n of a constant converges to it. -/
lemma lim_n {a : ℕ → ℝ} {b C : ℝ} (h : ∀ n, 2 ≤ n → |a n-b| ≤ C/n) : Tendsto a atTop (nhds b) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (eventually_atTop.2 ⟨2,h⟩)
    (tendsto_const_div_atTop_nhds_zero_nat C)

lemma pow_lip (j : ℕ) : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, |s^j-t^j| ≤ j*|s-t| := fun s hs t ht => by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : s^(j+1)-t^(j+1) = s*(s^j-t^j)+(s-t)*t^j := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hs.1,abs_of_nonneg (pow_nonneg ht.1 j)]
    have a := (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans ih
    have b := mul_le_of_le_one_right (abs_nonneg (s-t)) (pow_le_one₀ ht.1 ht.2 (n := j))
    push_cast
    linarith

/-- **Theorem E, convergence in law**: under the pair-tilted law (F_n/n, D/n) converges in law to
(X + (1 − T)Y, T). -/
theorem theorem_E_law {f : ℝ × ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ p, |f p| ≤ B) :
    Tendsto (fun n => tE n fun F k => f ((F:ℝ)/n,(k:ℝ)/n)) atTop (nhds (∫ p, f p ∂Qn)) := by
  refine law_lim (L := tA) (eventually_atTop.2 ⟨2,fun n hn => tA_avg hn⟩) Qn_ae (fun m j => ?_) hf hB
  have b1 : ∀ t ∈ Set.Icc (0:ℝ) 1, |t^j| ≤ 1 := fun t ht => by
    rw [abs_of_nonneg (pow_nonneg ht.1 j)]; exact pow_le_one₀ ht.1 ht.2
  rw [Qn_laplace (Nat.cast_nonneg m) (ψ := fun t => t^j) (by fun_prop) b1]
  obtain ⟨C,_,h⟩ := theorem_E (L := m) (Nat.cast_nonneg m) zero_le_one (Nat.cast_nonneg j)
  refine lim_n (C := C) fun n hn => ?_
  have := h (fun t => t^j) b1 (pow_lip j) n hn m (Nat.cast_nonneg m) le_rfl
  have e : tA n (fun p => Real.exp (-(m*p.1))*p.2^j) =
      tE n fun F k => Real.exp (-(m:ℝ)*F/n)*((k:ℝ)/n)^j :=
    congrArg (tE n) (funext fun F => funext fun k => by
      beta_reduce
      rw [show -((m:ℝ)*((F:ℝ)/n)) = -(m:ℝ)*F/n by ring])
  rw [e]
  exact this

/-- **Theorem E, the size**: the limit of F_n/n is the Gamma law of shape 3 and scale 2. -/
theorem theorem_E_size {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Tendsto (fun n => tE n fun F _ => f ((F:ℝ)/n)) atTop (nhds (∫ x, f x ∂Gm 3)) := by
  refine law_one (L := tA) (eventually_atTop.2 ⟨2,fun n hn => tA_avg hn⟩) (Gm_nonneg 3) (fun m => ?_) hf hB
  have g := Gm_laplace_nat (a := 3) (by norm_num) (Nat.cast_nonneg (α := ℝ) m)
  norm_num only [Nat.cast_ofNat] at g
  obtain ⟨C,_,h⟩ := theorem_E (L := m) (Nat.cast_nonneg m) zero_le_one le_rfl
  refine lim_n (C := C) fun n hn => ?_
  have := h (fun _ => 1) (fun _ _ => by simp) (fun _ _ _ _ => by simp) n hn m (Nat.cast_nonneg m) le_rfl
  have i : ∫ t in (0:ℝ)..1, 1*(1/((1+2*(m:ℝ))^2*(1+2*(1-t)*m)^2)) = 1/(1+2*(m:ℝ))^3 := by
    have a := dens_int (l := m) (s := 0) (Nat.cast_nonneg m) zero_le_one
    unfold dens at a
    simp only [one_mul]
    rw [a]
    have : (0:ℝ) < 1+2*m := by positivity
    rw [sub_zero,mul_one]; field_simp
  rw [i] at this
  rw [g]
  have e : tA n (fun p => Real.exp (-(m*p.1))) = tE n fun F _ => Real.exp (-(m:ℝ)*F/n)*1 :=
    congrArg (tE n) (funext fun F => funext fun _ => by
      beta_reduce
      rw [mul_one,show -((m:ℝ)*((F:ℝ)/n)) = -(m:ℝ)*F/n by ring])
  rw [e]
  exact this

/-- **Theorem G, convergence in law**: given F_n > 0, F_n/n converges in law to the exponential law
of mean 2. -/
theorem theorem_G_law {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Tendsto (fun n => sE n fun F => f ((F:ℝ)/n)) atTop (nhds (∫ x, f x ∂expMeasure (1/2))) := by
  change Tendsto _ _ (nhds (∫ x, f x ∂Gm 1))
  refine law_one (L := sA) (eventually_atTop.2 ⟨2,fun n hn => sA_avg hn⟩) (Gm_nonneg 1) (fun m => ?_) hf hB
  have g := Gm_laplace_nat (a := 1) (by norm_num) (Nat.cast_nonneg (α := ℝ) m)
  rw [Nat.cast_one,pow_one] at g
  rw [g]
  obtain ⟨C,_,h⟩ := theorem_G (L := m) (Nat.cast_nonneg m)
  have t : Tendsto (fun n : ℕ => Real.log n/n) atTop (nhds 0) := by
    exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have a := lim_n (a := fun n => sE n (fun F => Real.exp (-(m:ℝ)*F/n))+2*(m:ℝ)/(1+2*m)*(Real.log n/n))
    (b := 1/(1+2*(m:ℝ))) (C := C) fun n hn => by
      have := h n hn m (Nat.cast_nonneg m) le_rfl
      convert this using 2; ring
  have b := a.sub (t.const_mul (2*(m:ℝ)/(1+2*m)))
  rw [mul_zero,sub_zero] at b
  refine b.congr fun n => ?_
  rw [add_sub_cancel_right]
  unfold sA
  congr 1; funext F; congr 1; ring

#print axioms theorem_E_law
#print axioms theorem_E_size
#print axioms theorem_G_law
end Kol.Rg
