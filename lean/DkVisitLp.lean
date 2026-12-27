import DkVisit
import DkWinLp

/-! dekking-law, Theorem 7.2 in L^p and Corollary 7.4(a),(b). -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology ProbabilityTheory
variable {x y : ℤ → Bool} {η ξ μ : Law}

lemma union_le {E : ℕ → Set (ℤ → Bool)} {b : ℕ → ℝ} (le : ∀ n, nu.real (E n) ≤ b n) (s : Summable b) :
    nu.real (⋃ h, E h) ≤ ∑' n, b n := by
  have s1 : Summable fun h => nu.real (E h) := .of_nonneg_of_le (fun _ => measureReal_nonneg) le s
  have a := measure_iUnion_le (μ := nu) E
  have f : ∑' h, nu (E h) = ENNReal.ofReal (∑' h, nu.real (E h)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) s1]
    exact tsum_congr fun h => (ofReal_measureReal (measure_ne_top _ _)).symm
  rw [f] at a
  exact (ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun _ => measureReal_nonneg) a).trans (s1.tsum_le_tsum le s)

/-- Almost sure limits with uniform exponential tails are limits in L^p. -/
theorem Lp_of_tail {f : ℕ → (ℤ → Bool) → ℝ} (mf : ∀ n, Measurable (f n)) (f0 : ∀ n x, 0 ≤ f n x)
    {M c C : ℝ} (M0 : 0 ≤ M) (hC : 0 ≤ C)
    (t : ∀ k : ℕ, nu.real {x | ∃ n, (k:ℝ) < f n x-M} ≤ C*Real.exp (-k))
    (l : ∀ᵐ x ∂nu, Tendsto (fun n => f n x) atTop (𝓝 c)) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n => ∫ x, |f n x-c|^p ∂nu) atTop (𝓝 0) := by
  obtain ⟨G,hG,bG⟩ := dom_tail (η := nu) (fun n => (mf n).sub_const M) hC t hp
  set K := M+|c| with hK
  have K0 : 0 ≤ K := add_nonneg M0 (abs_nonneg _)
  have lim := tendsto_integral_of_dominated_convergence (μ := nu)
    (F := fun (n : ℕ) x => |f n x-c|^p) (f := fun _ => 0) (fun x => 2^p*(|G x|+K^p))
    (fun h => ((continuous_abs.measurable.comp ((mf h).sub_const _)).pow_const p).aestronglyMeasurable)
    ((hG.abs.add (integrable_const _)).const_mul _)
    (fun h => by
      filter_upwards [bG] with x a
      rw [Real.norm_of_nonneg (by positivity)]
      set d := f h x-M with hd
      have t : |f h x-c| ≤ 2*max (max d 0) K := by
        have b := abs_sub (f h x) c
        rw [abs_of_nonneg (f0 h x)] at b
        linarith [le_max_left (max d 0) K,le_max_right (max d 0) K,le_max_left d 0]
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
      filter_upwards [l] with x a
      have b := a.sub_const c
      rw [sub_self] at b
      have := b.abs.rpow_const (p := p) (.inr hp.le)
      rwa [abs_zero,Real.zero_rpow hp.ne'] at this)
  rwa [integral_zero] at lim

/-- −log of the mass that the component of x gives to the window of x on [a,a+k]. -/
noncomputable def VV (a : ℤ) (k : ℕ) (x : ℤ → Bool) : ℝ := -Real.log ((Kp x).real (Win x a (a+k)))
lemma VV_nonneg (a : ℤ) (k : ℕ) (x : ℤ → Bool) : 0 ≤ VV a k x := by
  have : IsProbabilityMeasure (Kp x) := inferInstanceAs (IsProbabilityMeasure (cK nu x))
  exact neg_nonneg.2 (Real.log_nonpos measureReal_nonneg measureReal_le_one)
lemma measurable_VV (a : ℤ) (k : ℕ) : Measurable (VV a k) := (measurable_kwin a k).log.neg

lemma VV_tail (a : ℤ) (k : ℕ) (t : ℝ) :
    nu.real {x | -Real.log (nu.real (Win x a (a+k)))+t < VV a k x} ≤ Real.exp (-t) := by
  refine nu_le (measurableSet_lt ((measurable_win a k).log.neg.add_const _) (measurable_VV a k)) ?_
  filter_upwards [kp_good,kp_self,kp_null (Z := (Xs)ᶜ) DZ.isClosed_Xs.measurableSet.compl (ae_Xs nu_mem)]
    with ω g s hX
  have := MX.prob g.1
  have r := ratio_tail (ξ := Kp ω) (μ := nu) (measurable_cf a k) (Real.exp_pos (-t)).le
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) r
  filter_upwards [s,ae_Xs g.1] with x e hx b
  have b : -Real.log (nu.real (Win x a (a+k)))+t < VV a k x := b
  change (Kp ω).real {y | cf a k y = cf a k x} < Real.exp (-t)*nu.real {y | cf a k y = cf a k x}
  rw [← Win_cf]
  rw [VV,e] at b
  have p : 0 < nu.real (Win x a (a+k)) := by
    rw [Win_mass]; exact m_pos (DZ.mem_Lg_Xs.1 (Kol.OM.wd_mem_Lg hx a (k+1)))
  rcases (measureReal_nonneg (μ := Kp ω) (s := Win x a (a+k))).eq_or_lt with z | z
  · rw [← z]; positivity
  · rw [← Real.log_lt_log_iff z (by positivity),Real.log_mul (Real.exp_pos _).ne' p.ne',Real.log_exp]
    linarith

lemma CW_nonneg : 0 ≤ CW := by
  have l43 : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold CW; positivity

theorem kwin_Lp {A : ℕ → ℤ} {N : ℕ → ℕ} (hN : ∀ n, N n ≤ 2*n)
    (T : ∀ᵐ x ∂nu, Tendsto (fun n : ℕ => VV (A n) (N n) x/Real.log n) atTop (𝓝 kap)) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => ∫ x, |VV (A n) (N n) x/Real.log n-kap|^p ∂nu) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 3]
  have s : Summable fun n : ℕ => 1/(((n+3:ℕ):ℝ))^2 :=
    (summable_nat_add_iff 3).2 (Real.summable_one_div_nat_pow.2 (by norm_num))
  refine Lp_of_tail (f := fun n x => VV (A (n+3)) (N (n+3)) x/Real.log ((n+3:ℕ):ℝ)) (M := CW+2)
    (C := ∑' n : ℕ, 1/(((n+3:ℕ):ℝ))^2) (fun n => (measurable_VV _ _).div_const _) (fun n x => ?_)
    (by linarith [CW_nonneg]) (tsum_nonneg fun _ => by positivity) (fun k => ?_)
    (T.mono fun x a => (tendsto_add_atTop_iff_nat 3).2 a) hp
  · have := log_three_le (show 3 ≤ n+3 by omega)
    exact div_nonneg (VV_nonneg _ _ _) (by linarith)
  let E : ℕ → Set (ℤ → Bool) := fun n => {x | -Real.log (nu.real (Win x (A (n+3)) (A (n+3)+N (n+3))))+
    (k+2)*Real.log ((n+3:ℕ):ℝ) < VV (A (n+3)) (N (n+3)) x}
  have sub : nu.real {x | ∃ n : ℕ, (k:ℝ) < VV (A (n+3)) (N (n+3)) x/Real.log ((n+3:ℕ):ℝ)-(CW+2)} ≤
      nu.real (⋃ n, E n) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_Xs nu_mem] with x hx
    rintro ⟨n,a⟩
    refine Set.mem_iUnion.2 ⟨n,?_⟩
    have L := log_three_le (show 3 ≤ n+3 by omega)
    have b := (win_bound hx (show 3 ≤ n+3 by omega) (A (n+3)) (hN (n+3))).2
    rw [div_le_iff₀ (by linarith)] at b
    have a := (lt_div_iff₀ (by linarith)).1 (lt_sub_iff_add_lt.1 a)
    change -Real.log (nu.real (Win x (A (n+3)) (A (n+3)+N (n+3))))+(k+2)*Real.log ((n+3:ℕ):ℝ) <
      VV (A (n+3)) (N (n+3)) x
    linarith
  refine sub.trans ((union_le (b := fun n => 1/(((n+3:ℕ):ℝ))^2*Real.exp (-k)) (fun n => ?_)
    (s.mul_right _)).trans (tsum_mul_right).le)
  refine (VV_tail _ _ _).trans ?_
  have L := log_three_le (show 3 ≤ n+3 by omega)
  have e : 1/(((n+3:ℕ):ℝ))^2 = Real.exp (-(2*Real.log ((n+3:ℕ):ℝ))) := by
    rw [Real.exp_neg,show 2*Real.log ((n+3:ℕ):ℝ) = ((2:ℕ):ℝ)*Real.log ((n+3:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
      Real.exp_log (by positivity),one_div]
  rw [e,← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left L (Nat.cast_nonneg (α := ℝ) k)
  linarith

/-- **Theorem 7.2** at μ-almost every x, with Ξ = Kp x. -/
theorem theorem_72_nu : ∀ᵐ x ∂nu,
    Tendsto (fun n : ℕ => VV (-(n:ℤ)) (2*n) x/Real.log n) atTop (𝓝 kap) ∧
    Tendsto (fun n : ℕ => VV 0 n x/Real.log n) atTop (𝓝 kap) ∧
    Tendsto (fun n : ℕ => VV (-(n:ℤ)) n x/Real.log n) atTop (𝓝 kap) := by
  have M (A : ℕ → ℤ) (N : ℕ → ℕ) :
      MeasurableSet {x | Tendsto (fun n : ℕ => VV (A n) (N n) x/Real.log n) atTop (𝓝 kap)} :=
    measurableSet_tendsto_fun (fun n => (measurable_VV _ _).div_const _) measurable_const
  refine ae_comp ((M _ _).inter ((M (fun _ => 0) fun n => n).inter (M _ _))) ?_
  filter_upwards [theorem_72,kp_self] with ω a s
  filter_upwards [a,s] with x a s
  have e1 (n : ℕ) : -(n:ℤ)+((2*n:ℕ):ℤ) = n := by push_cast; ring
  have e2 (n : ℕ) : (0:ℤ)+(n:ℤ) = n := zero_add _
  have e3 (n : ℕ) : -(n:ℤ)+(n:ℤ) = 0 := neg_add_cancel _
  unfold VV
  simp only [e1,e2,e3,s]
  exact a

/-- **Theorem 7.2**, in L^p for every p < ∞. -/
theorem theorem_72_Lp {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => ∫ x, |VV (-(n:ℤ)) (2*n) x/Real.log n-kap|^p ∂nu) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ x, |VV 0 n x/Real.log n-kap|^p ∂nu) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ x, |VV (-(n:ℤ)) n x/Real.log n-kap|^p ∂nu) atTop (𝓝 0) :=
  ⟨kwin_Lp (fun _ => le_rfl) (theorem_72_nu.mono fun _ a => a.1) hp,
   kwin_Lp (A := fun _ => 0) (N := fun n => n) (fun _ => by omega) (theorem_72_nu.mono fun _ a => a.2.1) hp,
   kwin_Lp (N := fun n => n) (fun _ => by omega) (theorem_72_nu.mono fun _ a => a.2.2) hp⟩

/-! ### Corollary 7.4 -/
/-- The mutual information of x_{-n}…x_n and the component Ξ: the mean of log Ξ(W)/μ(W). -/
noncomputable def mi (n : ℕ) : ℝ :=
  ∫ x, Real.log ((Kp x).real (Win x (-(n:ℤ)) n)/nu.real (Win x (-(n:ℤ)) n)) ∂nu

lemma int_of_L1 {f : ℕ → (ℤ → Bool) → ℝ} {c : ℝ} (i : ∀ᶠ n in atTop, Integrable (f n) nu)
    (h : Tendsto (fun n => ∫ x, |f n x-c|^(1:ℝ) ∂nu) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ∂nu) atTop (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (i.mono fun n a => ?_) h
  have : ∫ x, f n x ∂nu-c = ∫ x, (f n x-c) ∂nu := by
    rw [integral_sub a (integrable_const _)]; simp
  rw [this]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  exact integral_congr_ae (.of_forall fun x => by simp only [Real.rpow_one,Real.norm_eq_abs])

lemma kwin_pos (a : ℤ) (k : ℕ) : ∀ᵐ x ∂nu, 0 < (Kp x).real (Win x a (a+k)) := by
  refine ae_comp (measurableSet_lt measurable_const (measurable_kwin a k)) ?_
  filter_upwards [kp_good,kp_self] with ω g s
  have := MX.prob g.1
  have z : ∀ᵐ x ∂Kp ω, ∀ v : Fin (k+1) → Bool, (Kp ω) {y | cf a k y = v} = 0 → cf a k x ≠ v :=
    ae_all_iff.2 fun v => eventually_imp_distrib_left.2 fun h => ae_iff.2 (by simpa using h)
  filter_upwards [z,s] with x z s
  rw [s,Win_cf]
  exact ENNReal.toReal_pos (fun h => z _ h rfl) (measure_ne_top _ _)

lemma win_int (a : ℤ) (k : ℕ) : Integrable (fun x => -Real.log (nu.real (Win x a (a+k)))) nu := by
  have : (fun x => -Real.log (nu.real (Win x a (a+k)))) =
      (fun v : Fin (k+1) → Bool => -Real.log (nu.real {y | cf a k y = v})) ∘ cf a k := by
    funext x; simp only [Win_cf]; rfl
  rw [this]
  obtain ⟨C,hC⟩ := (Set.finite_range fun v : Fin (k+1) → Bool => ‖-Real.log (nu.real {y | cf a k y = v})‖).bddAbove
  exact .of_bound ((measurable_of_countable _).comp (measurable_cf a k)).aestronglyMeasurable C
    (.of_forall fun x => hC ⟨_,rfl⟩)

lemma VV_int (a : ℤ) (k : ℕ) : Integrable (VV a k) nu := by
  have := measurable_VV a k
  obtain ⟨G,hG,bG⟩ := dom_tail (η := nu) (f := fun _ x => VV a k x+Real.log (nu.real (Win x a (a+k))))
    (fun _ => (measurable_VV a k).add (measurable_win a k).log) (C := 1) (by norm_num) (fun j => by
      rw [one_mul]
      refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (VV_tail a k j)
      rintro x ⟨-,h⟩
      change -Real.log (nu.real (Win x a (a+k)))+j < VV a k x
      linarith) (p := 1) one_pos
  have i2 := win_int a k
  refine Integrable.mono' (hG.abs.add i2.abs) this.aestronglyMeasurable ?_
  filter_upwards [bG] with x b
  have v0 : 0 ≤ VV a k x := VV_nonneg a k x
  rw [Real.norm_of_nonneg v0]
  change _ ≤ |G x|+|-Real.log (nu.real (Win x a (a+k)))|
  have l := le_abs_self (-Real.log (nu.real (Win x a (a+k))))
  rcases le_total 0 (VV a k x+Real.log (nu.real (Win x a (a+k)))) with q | q
  · have := b 0 q
    rw [Real.rpow_one] at this
    linarith [le_abs_self (G x)]
  · linarith [abs_nonneg (G x)]

/-- **Corollary 7.4(a).** -/
theorem corollary_74a : Tendsto (fun n : ℕ => mi n/Real.log n) atTop (𝓝 (hb/gam)) := by
  have e1 (n : ℕ) : -(n:ℤ)+((2*n:ℕ):ℤ) = n := by push_cast; ring
  have a := int_of_L1 (.of_forall fun n => (VV_int _ _).div_const _) (theorem_72_Lp one_pos).1
  have b := window_entropy
  have c := b.sub a
  have : Real.log 3/gam-kap = hb/gam := by unfold kap; ring
  rw [this] at c
  refine c.congr fun n => ?_
  have i2 := win_int (-(n:ℤ)) (2*n)
  rw [e1] at i2
  rw [ent_eq (-(n:ℤ)),e1,integral_div,← sub_div,← integral_sub i2 (VV_int _ _)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [kwin_pos (-(n:ℤ)) (2*n),ae_Xs nu_mem] with x p hx
  have q : 0 < nu.real (Win x (-(n:ℤ)) (-(n:ℤ)+(2*n:ℕ))) := by
    rw [Win_mass]; exact m_pos (DZ.mem_Lg_Xs.1 (Kol.OM.wd_mem_Lg hx _ _))
  rw [VV]
  rw [e1] at p q ⊢
  rw [Real.log_div p.ne' q.ne']; ring

/-- The points with the same h-tile type as x. -/
def Bk (h : ℕ) (x : ℤ → Bool) : Set (ℤ → Bool) := {y | kz h y = kz h x}
lemma Bk_mass (hη : η ∈ MX) (h : ℕ) (hx : x ∈ Xs) : η.real (Bk h x) = ln h x*qq η h x := by
  have t := tl_nonpos_th_pos h hx
  have l := ln_int h hx
  have o := offset_uniform hη (A := univ) ⟨MeasurableSet.univ,rfl⟩ h (y := kz h x) (j := (-tl h x).toNat) (by omega)
  have k := mass_key hη (A := univ) ⟨MeasurableSet.univ,rfl⟩ h (kz h x)
  rw [univ_inter,univ_inter] at o k
  have : qq η h x = η.real (Of h (kz h x) (-tl h x).toNat) := measureReal_congr (by
    filter_upwards [ae_Xs hη] with y hy
    have a := addr_iff_key h hy hx
    have e : -(((-tl h x).toNat:ℕ):ℤ) = tl h x := by omega
    change (y 0 = x 0 ∧ addr h y = addr h x) ↔ (kz h y = kz h x ∧ tl h y = -(((-tl h x).toNat:ℕ):ℤ))
    rw [e]; exact a)
  rw [this,o,ln_eq h hx]; exact k

/-- **Corollary 7.4(b)**: the tile type of x costs log 3 − γ − h_back per level inside its component. -/
theorem corollary_74b : (∀ᵐ x ∂nu, Tendsto (fun h : ℕ => -Real.log ((Kp x).real (Bk h x))/h) atTop
      (𝓝 (Real.log 3-gam-hb))) ∧ hb ≤ Real.log 3-gam ∧ 1 ≤ kap := by
  have d := dimension_identity
  have b := mul_nonneg bal_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  refine ⟨?_,by linarith,by rw [kap_eq]; linarith [div_nonneg b gam_pos.le]⟩
  have P : ∀ᵐ x ∂nu, ∀ h, 0 < qq (Kp x) h x := by
    refine ae_comp (by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun h => measurableSet_lt measurable_const (measurable_qq h)) ?_
    filter_upwards [good_ae] with ω a
    filter_upwards [a] with x a
    exact (a 0).2.2.2
  filter_upwards [theorem_71,growth,P,kp_good,ae_Xs nu_mem] with x a c p g hx
  have t := a.sub c
  rw [show Real.log 3-hb-gam = Real.log 3-gam-hb by ring] at t
  refine t.congr fun h => ?_
  rw [Bk_mass g.1 h hx,Real.log_mul (ln_pos h hx).ne' (p h).ne',QQ]; ring

end Kol.Dk
#print axioms Kol.Dk.theorem_72_nu
#print axioms Kol.Dk.theorem_72_Lp
#print axioms Kol.Dk.corollary_74a
#print axioms Kol.Dk.corollary_74b
