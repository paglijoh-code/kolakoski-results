import HdSix
import HdGro

/-!
# measures/history-density, Theorem 6 (b): positive density for fair columns

The row has the law ν and the column of site 0 is fair and independent of the row.

* `low_dens`: under ν the row Δⁿx with the n letters below site 0 has the density ℓ_n/(3/2)^n.
* `theorem_six_b`: if Σ_h (3/(2A))^h·o(⌊A^h/2⌋) < ∞ for one A with 1 < A and A² < 9/4 − 0.0234², then d > 0
  almost surely.
* `theorem_six_b_rate`: if F(n,h) takes arbitrarily small values, then n^σ·o(n) is unbounded for every σ > 0.000301.
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology Kol.Uq
open Dk hiding pt
open FG hiding Q
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open Kol.Fx (St ex rs rs_ex rs_agr Le)
open scoped ENNReal

variable {x y : ℤ → Bool}

/-! ### The density of the row n levels up -/

/-- ℓ_n: the length of the n-cell above which site 0 of the row lies. -/
noncomputable def lh (n : ℕ) (z : Z) : ℝ := Le [z.1 0] z.2 n

lemma lh_pos (n : ℕ) (z : Z) : 0 < lh n z := by unfold lh; exact_mod_cast Le_pos (by simp) _ _

lemma lh_low (n : ℕ) : Low n (lh n) := fun x s t g => by
  show (Le [x 0] s n:ℝ) = Le [x 0] t n
  rw [Le_agr _ (Nat.le_succ n) g]

lemma measurable_lh (n : ℕ) : Measurable (lh n) := by
  have : Measurable fun q : R × Bool => (Le [q.2] q.1 n:ℝ) :=
    measurable_from_prod_countable_left fun a => (measurable_from_top (f := fun k : ℕ => (k:ℝ))).comp (measurable_Le [a] n)
  exact this.comp (measurable_snd.prodMk ((measurable_pi_apply 0).comp measurable_fst))

lemma lh_le (n : ℕ) (z : Z) : lh n z ≤ 2^n := by
  have (n : ℕ) : Le [z.1 0] z.2 n ≤ 2^n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Fx.Le_succ,pow_succ]
      have := valsum_le (Fx.Wr [z.1 0] z.2 n)
      change valsum _ ≤ 2*Le [z.1 0] z.2 n at this
      omega
  unfold lh; exact_mod_cast this n

lemma lh_int (n : ℕ) : Integrable (fun z => lh n z/(3/2)^n) (nu.prod fm) :=
  Integrable.of_bound ((measurable_lh n).div_const _).aestronglyMeasurable (2^n/(3/2)^n) (.of_forall fun z => by
    rw [Real.norm_of_nonneg (div_nonneg (lh_pos n z).le (by positivity))]
    exact div_le_div_of_nonneg_right (lh_le n z) (by positivity))

/-- The law with the density ℓ_n/(3/2)^n. -/
noncomputable def Wn (n : ℕ) : Measure Z := (nu.prod fm).withDensity fun z => ENNReal.ofReal (lh n z/(3/2)^n)

instance (n : ℕ) : IsFiniteMeasure (Wn n) := isFiniteMeasure_withDensity_ofReal (lh_int n).2

lemma Wn_box {E : Set (ℤ → Bool)} (hE : MeasurableSet E) (n : ℕ) (v : R) :
    Wn n (E ×ˢ Cy n v) = Nn n (E ×ˢ Cy n v) := by
  have mC := DZ.Ray.measurableSet_Cy n v
  have mS (a : Bool) : MeasurableSet ((E ∩ at0 a) ×ˢ Cy n v) := (hE.inter (meas_at0 a)).prod mC
  have e : E ×ˢ Cy n v = ⋃ a : Bool, (E ∩ at0 a) ×ˢ Cy n v := by
    ext z
    simp only [mem_iUnion,mem_prod,mem_inter_iff]
    exact ⟨fun h => ⟨z.1 0,⟨h.1,rfl⟩,h.2⟩,fun ⟨_,h⟩ => ⟨h.1.1,h.2⟩⟩
  have dj : Pairwise (Function.onFun Disjoint fun a : Bool => (E ∩ at0 a) ×ˢ Cy n v) := fun a b h =>
    Set.disjoint_left.2 fun z p q => h ((show z.1 0 = a from p.1.2).symm.trans q.1.2)
  have c (a : Bool) : ∫⁻ z in (E ∩ at0 a) ×ˢ Cy n v, ENNReal.ofReal (lh n z/(3/2)^n) ∂(nu.prod fm) =
      ENNReal.ofReal (nu.real (E ∩ at0 a)*(Le [a] v n/3^n)) := by
    rw [setLIntegral_congr_fun (g := fun _ => ENNReal.ofReal (Le [a] v n/(3/2)^n)) (mS a) fun z hz => by
      show ENNReal.ofReal ((Le [z.1 0] z.2 n:ℝ)/_) = _
      rw [show z.1 0 = a from hz.1.2,Le_agr _ (Nat.le_succ n) hz.2],setLIntegral_const,Measure.prod_prod,
      DZ.Ray.fm_Cy,← ofReal_measureReal (μ := nu),← ENNReal.ofReal_mul measureReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_pow,div_pow,one_pow]
    field_simp
  have p : (Nn n).real (E ×ˢ Cy n v) = _ := nu_dens n hE v
  rw [Wn,withDensity_apply _ (hE.prod mC)]
  conv_lhs => rw [e,lintegral_iUnion mS dj,tsum_fintype (L := .unconditional _),Finset.sum_congr rfl fun a _ => c a]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => by positivity,← p,ofReal_measureReal]

lemma low_event {n : ℕ} {A : Set Z} (mA : MeasurableSet A) (l : Low n (· ∈ A)) : Wn n A = Nn n A := by
  let S : St n → Set (ℤ → Bool) := fun v => {x | (x,ex v) ∈ A}
  have mS (v) : MeasurableSet (S v) := mA.preimage (measurable_id.prodMk measurable_const)
  have mC (v : R) := DZ.Ray.measurableSet_Cy n v
  have e : A = ⋃ v ∈ (Finset.univ : Finset (St n)), S v ×ˢ Cy n (ex v) := by
    ext ⟨x,s⟩
    simp only [mem_iUnion,Finset.mem_univ,exists_prop,true_and,mem_prod]
    constructor
    · intro h
      have g : Agr n s (ex (rs n s)) := rs_agr.1 (rs_ex _).symm
      exact ⟨_,(l x _ _ g).mp h,g⟩
    · rintro ⟨v,h,g⟩; exact (l x _ _ g).mpr h
  have dis : (↑(Finset.univ : Finset (St n)) : Set (St n)).PairwiseDisjoint fun v => S v ×ˢ Cy n (ex v) := by
    intro v _ w _ h
    refine Set.disjoint_left.2 fun z h1 h2 => h ?_
    have : Agr n (ex v) (ex w) := Agr.trans (Agr.symm h1.2) h2.2
    rw [← rs_ex v,← rs_ex w]; exact rs_agr.2 this
  rw [e,measure_biUnion_finset dis (fun v _ => (mS v).prod (mC _)),
    measure_biUnion_finset dis (fun v _ => (mS v).prod (mC _))]
  exact Finset.sum_congr rfl fun v _ => Wn_box (mS v) n _

/-- **The density of the row n levels up**, for a function of the row and of the first n letters of the column. -/
theorem low_dens {n : ℕ} {g : Z → ℝ} (m : Measurable g) (l : Low n g) :
    ∫ z, g (Uq.up^[n] z) ∂(nu.prod fm) = ∫ z, lh n z/(3/2)^n*g z ∂(nu.prod fm) := by
  have e : (Wn n).map g = (Nn n).map g := Measure.ext fun B hB => by
    rw [Measure.map_apply m hB,Measure.map_apply m hB]
    refine low_event (m hB) fun x s t h => ?_
    show (g (x,s) ∈ B) = (g (x,t) ∈ B)
    rw [l x s t h]
  have a : ∫ z, g z ∂(Nn n) = ∫ z, g (Uq.up^[n] z) ∂(nu.prod fm) :=
    integral_map (measurable_up.iterate n).aemeasurable m.aestronglyMeasurable
  have b : ∫ z, g z ∂(Wn n) = ∫ z, g z ∂(Nn n) := by
    have i {μ : Measure Z} : ∫ t, t ∂(μ.map g) = ∫ z, g z ∂μ :=
      integral_map m.aemeasurable measurable_id.aestronglyMeasurable
    rw [← i,← i,e]
  rw [← a,← b,Wn,integral_withDensity_eq_integral_toReal_smul ((measurable_lh n).div_const _).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (div_nonneg (lh_pos n z).le (by positivity)),smul_eq_mul]

lemma lh_up (n : ℕ) (z : Z) (hx : z.1 ∈ Xs) : lh n (Uq.up^[n] z) = ln n z.1 := by
  rw [ln_eq n hx,kz,lh,up_fst,Fx.Le,Fx.Wr,col_ps n z hx]
  rfl

/-! ### The conclusion -/

/-- D_h on the event ℓ_h > A^h. -/
noncomputable def Gh (A : ℝ) (h : ℕ) (z : Z) : ℝ := {z | A^h < lh h z}.indicator (Dh h) z

lemma measurable_Gh (A : ℝ) (h : ℕ) : Measurable (Gh A h) :=
  (measurable_Dh h).indicator (measurableSet_lt measurable_const (measurable_lh h))

lemma Gh_nonneg (A : ℝ) (h : ℕ) (z : Z) : 0 ≤ Gh A h z := indicator_nonneg (fun z _ => Dh_nonneg h z) z
lemma Gh_le (A : ℝ) (h : ℕ) (z : Z) : Gh A h z ≤ 1 :=
  indicator_le' (g := fun _ => (1:ℝ)) (fun z _ => Dh_le h z) (fun _ _ => zero_le_one) z

lemma int_Gh (A : ℝ) (h : ℕ) : Integrable (Gh A h) (nu.prod fm) :=
  Integrable.of_bound (measurable_Gh A h).aestronglyMeasurable 1 (.of_forall fun z => by
    rw [Real.norm_of_nonneg (Gh_nonneg A h z)]; exact Gh_le A h z)

lemma Gh_low (A : ℝ) (n : ℕ) : Low (n+1) (Gh A (n+1)) := fun x s t g => by
  have a := lh_low (n+1) x s t g
  have b := Dh_low n x s t (g.mono (Nat.le_succ n))
  by_cases c : A^(n+1) < lh (n+1) (x,s)
  · rw [Gh,Gh,indicator_of_mem c,indicator_of_mem (show A^(n+1) < lh (n+1) (x,t) from a ▸ c),b]
  · rw [Gh,Gh,indicator_of_notMem c,indicator_of_notMem (show ¬ A^(n+1) < lh (n+1) (x,t) from a ▸ c)]

/-- E_P[D_h ; ℓ_h > A^h] ≤ 2(3/(2A))^h·o(⌊A^h/2⌋). -/
theorem mean_Gh {A : ℝ} (A0 : 0 < A) (n : ℕ) :
    ∫ z, Gh A (n+1) z ∂(nu.prod fm) ≤ 2*((3/2/A)^(n+1)*Cp.om ⌊A^(n+1)/2⌋₊) := by
  set h := n+1
  set m := ⌊A^h/2⌋₊
  have m2 : 2*(m:ℝ) ≤ A^h := by
    have := Nat.floor_le (show 0 ≤ A^h/2 by positivity)
    change (m:ℝ) ≤ _ at this
    linarith
  have mL : MeasurableSet {x : ℤ → Bool | 2*(m:ℝ) ≤ ln h x} := measurableSet_le measurable_const (measurable_ln h)
  have iO : Integrable (Oh h) nu := .of_bound (measurable_Oh h).aestronglyMeasurable 1 (.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (Oh_nonneg h _)]; exact Oh_le h _)
  have iG : Integrable (fun z => lh h z/(3/2)^h*Gh A h z) (nu.prod fm) :=
    (lh_int h).mul_bdd (c := 1) (measurable_Gh A h).aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_of_nonneg (Gh_nonneg A h z)]; exact Gh_le A h z)
  have s1 : ∫ z, Gh A h z ∂(nu.prod fm) ≤ (3/2/A)^h*∫ z, lh h z/(3/2)^h*Gh A h z ∂(nu.prod fm) := by
    rw [← integral_const_mul]
    refine integral_mono (int_Gh A h) (iG.const_mul _) fun z => ?_
    show Gh A h z ≤ (3/2/A)^h*(lh h z/(3/2)^h*Gh A h z)
    by_cases c : A^h < lh h z
    · have e : (3/2/A)^h*(lh h z/(3/2)^h*Gh A h z) = lh h z/A^h*Gh A h z := by rw [div_pow]; field_simp
      rw [e]
      exact le_mul_of_one_le_left (Gh_nonneg A h z) ((one_le_div (by positivity)).2 c.le)
    · have : Gh A h z = 0 := indicator_of_notMem c _
      rw [this]; simp
  have s2 : ∫ z, Gh A h (Uq.up^[h] z) ∂(nu.prod fm) ≤
      ∫ z, {x : ℤ → Bool | 2*(m:ℝ) ≤ ln h x}.indicator (Oh h) z.1 ∂(nu.prod fm) := by
    refine integral_mono_ae ?_ ((iO.indicator mL).comp_fst fm) ?_
    · exact Integrable.of_bound ((measurable_Gh A h).comp (measurable_up.iterate h)).aestronglyMeasurable 1
        (.of_forall fun z => by rw [Real.norm_of_nonneg (Gh_nonneg A h _)]; exact Gh_le A h _)
    · filter_upwards [Dh_up n,Measure.quasiMeasurePreserving_fst.ae (ae_Xs nu_mem)] with z a hx
      have b := lh_up h z hx
      by_cases c : A^h < lh h (Uq.up^[h] z)
      · rw [Gh,indicator_of_mem c,a,indicator_of_mem (show 2*(m:ℝ) ≤ ln h z.1 by rw [← b]; exact m2.trans c.le)]
      · rw [Gh,indicator_of_notMem c]
        exact indicator_nonneg (fun x _ => Oh_nonneg h x) _
  have s3 : ∫ z, {x : ℤ → Bool | 2*(m:ℝ) ≤ ln h x}.indicator (Oh h) z.1 ∂(nu.prod fm) ≤ 2*Cp.om m := by
    rw [integral_fun_fst (μ := nu) (ν := fm) ({x : ℤ → Bool | 2*(m:ℝ) ≤ ln h x}.indicator (Oh h)),probReal_univ,one_smul,
      integral_indicator mL]
    exact lemma_two_b h m
  rw [low_dens (measurable_Gh A h) (Gh_low A n)] at s2
  have := mul_le_mul_of_nonneg_left (s2.trans s3) (show 0 ≤ (3/2/A)^h by positivity)
  linarith

/-- If the D_h of a history have a finite sum, then d > 0. -/
lemma pos_of_sum {z : Z} (q : ∀ n : ℕ, 0 < D 1 n z) (a : Summable fun h : ℕ => Dh (h+1) z) : 0 < d 1 z := by
  have q' (n : ℕ) : 0 < (D 1 n z).toReal := ENNReal.toReal_pos (q n).ne' (D_ne _ _ _)
  obtain ⟨c,c0,hc⟩ := prod_pos (a := fun n : ℕ => (D 1 (n+1:ℕ) z).toReal) (e := fun n => Dh (n+1) z)
    (fun n => q' _) (fun n => by
      have := (q' (n+1)).ne'
      unfold Dh; field_simp; ring) (fun n => Dh_nonneg _ _) a
  refine (ENNReal.ofReal_pos.2 c0).trans_le (le_iInf fun n => ?_)
  rw [ENNReal.ofReal_le_iff_le_toReal (D_ne _ _ _)]
  exact (hc n).trans (ENNReal.toReal_mono (D_ne _ _ _) (D_anti 1 (by exact_mod_cast Nat.le_succ n) _))

/-- **Theorem 6 (b)**, for fair columns. -/
theorem theorem_six_b {A : ℝ} (A1 : 1 < A) (hA : A^2 < (3/2)^2-(234/10000)^2)
    (s : Summable fun h : ℕ => (3/2/A)^h*Cp.om ⌊A^h/2⌋₊) : ∀ᵐ z ∂(nu.prod fm), 0 < d 1 z := by
  have A0 : 0 < A := by linarith
  have s' : Summable fun n : ℕ => ∫ z, Gh A (n+1) z ∂(nu.prod fm) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun z => Gh_nonneg A _ z) (fun n => mean_Gh A0 n)
      (((summable_nat_add_iff 1).2 s).mul_left 2)
  have g : ∀ᵐ s ∂fm, ∀ a : Bool, ∀ᶠ h : ℕ in atTop, A^h < Le [a] s h :=
    ae_all_iff.2 fun a => fair_growth (by simp) (DZ.smooth_single a) A1 (by norm_num at hA ⊢; exact hA)
  filter_upwards [ae_summable (fun n => measurable_Gh A (n+1)) (fun n => int_Gh A (n+1))
    (fun n => .of_forall fun z => Gh_nonneg A _ z) s',Measure.quasiMeasurePreserving_snd.ae g,
    ae_all_iff.2 (D_pos lw_Pr 1)] with z a b c
  refine pos_of_sum c ((summable_congr_atTop ?_).1 a)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (b (z.1 0))] with n hn
  exact indicator_of_mem (show A^(n+1) < lh (n+1) z from hn) _

/-- **Theorem 6 (b)**, second sentence: a sufficient rate. -/
theorem rate_pos {σ C : ℝ} (hσ : 301/1000000 < σ) (h : ∀ n : ℕ, (n:ℝ)^σ*Cp.om n ≤ C) :
    ∀ᵐ z ∂(nu.prod fm), 0 < d 1 z := by
  have σ0 : 0 < σ := by linarith
  obtain ⟨k,hk⟩ : ∃ k : ℝ, k = (3/2)^2-(234/10000)^2 := ⟨_,rfl⟩
  have L1 : (405/1000:ℝ) ≤ Real.log (3/2) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_bound' (x := 405/1000) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    refine this.trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have kl : 2*Real.log (3/2)-2435/10000000 ≤ Real.log k := by
    have a : k = (3/2)^2*(k/(3/2)^2) := by field_simp
    have b := Real.one_sub_inv_le_log_of_pos (show 0 < k/(3/2)^2 by rw [hk]; norm_num)
    rw [a,Real.log_mul (by norm_num) (by rw [hk]; norm_num),Real.log_pow]
    have c : -(2435/10000000:ℝ) ≤ 1-(k/(3/2)^2)⁻¹ := by rw [hk]; norm_num
    push_cast; linarith
  have key : Real.log (3/2) < (1+σ)*(Real.log k/2) := by nlinarith
  obtain ⟨a,a1,a2⟩ := exists_between ((div_lt_iff₀' (show 0 < 1+σ by linarith)).2 key)
  have a0 : 0 < a := lt_trans (div_pos (by linarith) (by linarith)) a1
  have a1 := (div_lt_iff₀' (show 0 < 1+σ by linarith)).1 a1
  set A := Real.exp a
  have A0 : 0 < A := Real.exp_pos a
  have A1 : 1 < A := Real.one_lt_exp_iff.2 a0
  have hA : A^2 < k := by
    have k0 : 0 < k := by rw [hk]; norm_num
    have e : A^2 = Real.exp (2*a) := by rw [two_mul,Real.exp_add,sq]
    rw [e]
    exact (Real.lt_log_iff_exp_lt k0).1 (by linarith)
  refine theorem_six_b A1 (hA.trans_eq hk) ?_
  have C0 : 0 ≤ C := by
    have := h 1
    rw [Nat.cast_one,Real.one_rpow,one_mul] at this
    exact (Cp.om_nonneg 1).trans this
  set r := 3/2/A*(A^σ)⁻¹
  have r0 : 0 < r := by positivity
  have r1 : r < 1 := by
    have e : r = Real.exp (Real.log (3/2)-(1+σ)*a) := by
      rw [Real.exp_sub,Real.exp_log (by norm_num),show (1+σ)*a = a+a*σ by ring,Real.exp_add,Real.exp_mul]
      simp only [r]; field_simp; rfl
    rw [e,Real.exp_lt_one_iff]; linarith
  have gt : ∀ᶠ n : ℕ in atTop, (4:ℝ) ≤ A^n := (tendsto_pow_atTop_atTop_of_one_lt A1).eventually_ge_atTop 4
  refine Summable.of_norm_bounded_eventually_nat (g := fun n => C*4^σ*r^n)
    ((summable_geometric_of_lt_one r0.le r1).mul_left _) ?_
  filter_upwards [gt] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Cp.om_nonneg _))]
  set m := ⌊A^n/2⌋₊
  have m1 : A^n/4 ≤ m := by have := Nat.lt_floor_add_one (A^n/2); change _ < (m:ℝ)+1 at this; linarith
  have p : (A^n/4)^σ*Cp.om m ≤ C :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) m1 σ0.le) (Cp.om_nonneg _)).trans (h m)
  have e : (A^n/4)^σ = (A^σ)^n/4^σ := by
    rw [Real.div_rpow (by positivity) (by norm_num),← Real.rpow_natCast,← Real.rpow_mul A0.le,mul_comm (n:ℝ),
      Real.rpow_mul A0.le,Real.rpow_natCast]
  rw [e,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at p
  have : Cp.om m ≤ C*4^σ/(A^σ)^n := (le_div_iff₀' (by positivity)).2 p
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
  simp only [r]
  rw [mul_pow,inv_pow]
  ring

/-- **Theorem 6 (b)**, second sentence: if F takes arbitrarily small values, then n^σ·o(n) is unbounded for every
σ > 0.000301. -/
theorem theorem_six_b_rate (f : ∀ e > 0, ∃ n h, Es.FF n h < e) {σ : ℝ} (hσ : 301/1000000 < σ) (C : ℝ) :
    ∃ n : ℕ, C < (n:ℝ)^σ*Cp.om n := by
  by_contra c
  push Not at c
  obtain ⟨z,a,b⟩ := ((rate_pos hσ c).and (theorem_six_a_iff.2 f)).exists
  exact a.ne' b

end Kol.Hd
