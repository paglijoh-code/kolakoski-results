import MtInt

/-!
# structure/matched-counts, §3: Lemma 5(c), (d)

Under the change of law the pair (x, gx) has the product law λ × η.
-/

namespace Kol.Mt
open List hiding cons
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
open Kol.Dk (Sw Sw_ofFn Sw_congr Sw_mono Sw_add Sw_mul Sw_nonneg Sw_end Sw_one Sw_snoc Sw_bool)
open DZ.Ray (R Agr Cy fm)
open scoped Kol.Ca

lemma Sw_single {n : ℕ} {v : List Bool} (hv : v.length = n) (f : List Bool → ℝ) :
    Sw n (fun w => if w = v then f w else 0) = f v := by
  subst hv
  rw [Sw_ofFn,Finset.sum_eq_single_of_mem (fun k : Fin v.length => v[(k:ℕ)]) (Finset.mem_univ _)]
  · rw [List.ofFn_getElem]; exact ite_eq_left rfl
  · intro i _ hi
    refine ite_eq_right fun q => hi (List.ofFn_injective ?_)
    rw [q]; exact List.ofFn_getElem.symm

variable {β : ℝ} {la et : List Bool → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s : Ω → List Bool → Bool} {b : ℕ}

omit [IsProbabilityMeasure μ] in
lemma meas_ap (S : Sgn b μ s) (v : List Bool) (F : List Bool → ℝ) :
    Measurable fun ω => F (ap (s ω) v) := ((Dp_ap' (s := s) (v := v) le_rfl F).fin S).1

/-- The joint law of x|n and (gx)|n is the product. -/
theorem joint (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    (n : ℕ) {G : List Bool → List Bool → ℝ} (G0 : ∀ v w, 0 ≤ G v w) :
    ∫⁻ p, ENNReal.ofReal (G (ρ n p.2) (ap (s p.1) (ρ n p.2))) ∂QQ S la et =
      ENNReal.ofReal (Sw n fun v => Sw n fun w => G v w*(la v*et w)) := by
  rw [int_QQ' S h' h hl he n (φ := fun ω v => G v (ap (s ω) v))
    (fun v hv => Dp_ap' hv.le (G v)) (fun _ _ => G0 _ _) fun v => meas_ap S v (G v),← Sw_mul]
  congr 1
  refine Sw_congr _ fun v hv => ?_
  rw [uniform S v fun w => G v w*(la v*et w),hv,mul_div_cancel₀ _ (by positivity)]

/-- The first marginal is λ. -/
theorem marg_one (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    {L : Measure R} (hL : IsLaw L la) : (QQ S la et).map Prod.snd = L := by
  have := hL.1
  symm
  refine DZ.Ray.ext_Cy fun n x => ?_
  have e : (QQ S la et) (Prod.snd ⁻¹' {y | ρ n y = ρ n x}) =
      ∫⁻ p, ENNReal.ofReal (if ρ n p.2 = ρ n x then 1 else 0) ∂QQ S la et := by
    rw [← lintegral_indicator_one (measurable_snd (meas_pre n _))]
    refine lintegral_congr fun p => ?_
    by_cases q : ρ n p.2 = ρ n x
    · rw [indicator_of_mem (show p ∈ Prod.snd ⁻¹' {y | ρ n y = ρ n x} from q),ite_eq_left q]; simp
    · rw [indicator_of_notMem (show p ∉ Prod.snd ⁻¹' {y | ρ n y = ρ n x} from q),
        ite_eq_right q]; simp
  rw [Measure.map_apply measurable_snd (DZ.Ray.measurableSet_Cy n x),cy_eq,e,
    joint S h' h hl he n (G := fun v _ => if v = ρ n x then 1 else 0)
      fun v _ => by split_ifs <;> norm_num,← cy_eq,Cy_Cl,hL.2]
  congr 1
  have a : ∀ v : List Bool, (Sw n fun w => (if v = ρ n x then (1:ℝ) else 0)*(la v*et w)) =
      if v = ρ n x then la v else 0 := fun v => by
    split_ifs
    · rw [show (fun w => 1*(la v*et w)) = fun w => la v*et w from funext fun w => one_mul _,Sw_mul,
        (he.toAdd n).total n le_rfl,he.one,mul_one]
    · rw [show (fun w => 0*(la v*et w)) = fun w => 0*et w from funext fun w => by ring,Sw_mul,
        zero_mul]
  simp_rw [a]
  exact (Sw_single (DZ.Ray.length_pre _ _) la).symm

omit [IsProbabilityMeasure μ] in
lemma meas_ay (S : Sgn b μ s) : Measurable fun p : Ω × R => ay (s p.1) p.2 := by
  refine Measurable.of_eval fun n => ?_
  have m1 : Measurable fun p : Ω × R => p.2 n := (measurable_pi_apply n).comp measurable_snd
  have m2 : Measurable fun p : Ω × R => s p.1 (ρ n p.2) := by
    have e : (fun p : Ω × R => s p.1 (ρ n p.2)) ⁻¹' {true} =
        ⋃ v : List Bool, {p : Ω × R | s p.1 v = true} ∩ {p | ρ n p.2 = v} := by
      ext p; simp
    refine measurable_to_bool ?_
    rw [e]
    exact MeasurableSet.iUnion fun v => (((S.meas v).comp measurable_fst)
      (measurableSet_singleton true)).inter (measurable_snd (meas_pre n v))
  exact (measurable_of_finite fun q : Bool × Bool => (q.1 ^^ q.2)).comp (m1.prodMk m2)

/-- The second marginal is η. -/
theorem marg_two (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    {L : Measure R} (hL : IsLaw L et) :
    (QQ S la et).map (fun p => ay (s p.1) p.2) = L := by
  have := hL.1
  symm
  refine DZ.Ray.ext_Cy fun n x => ?_
  have e : (QQ S la et) ((fun p => ay (s p.1) p.2) ⁻¹' {y | ρ n y = ρ n x}) =
      ∫⁻ p, ENNReal.ofReal (if ap (s p.1) (ρ n p.2) = ρ n x then 1 else 0) ∂QQ S la et := by
    rw [← lintegral_indicator_one ((meas_ay S) (meas_pre n _))]
    refine lintegral_congr fun p => ?_
    rw [← pre_ay]
    by_cases q : ρ n (ay (s p.1) p.2) = ρ n x
    · rw [indicator_of_mem (show p ∈ (fun p : Ω × R => ay (s p.1) p.2) ⁻¹' {y | ρ n y = ρ n x}
        from q),ite_eq_left q]; simp
    · rw [indicator_of_notMem (show p ∉ (fun p : Ω × R => ay (s p.1) p.2) ⁻¹' {y | ρ n y = ρ n x}
        from q),ite_eq_right q]; simp
  rw [Measure.map_apply (meas_ay S) (DZ.Ray.measurableSet_Cy n x),cy_eq,e,
    joint S h' h hl he n (G := fun _ w => if w = ρ n x then 1 else 0)
      fun _ w => by split_ifs <;> norm_num,← cy_eq,Cy_Cl,hL.2]
  congr 1
  have a : ∀ v : List Bool, (Sw n fun w => (if w = ρ n x then (1:ℝ) else 0)*(la v*et w)) =
      et (ρ n x)*la v := fun v => by
    rw [mul_comm,← Sw_single (DZ.Ray.length_pre n x) fun w => la v*et w]
    exact Sw_congr _ fun w _ => by split_ifs <;> simp
  simp_rw [a]
  rw [Sw_mul,(hl.toAdd n).total n le_rfl,hl.one,mul_one]

/-- What holds for the change of law holds for almost every g and Q_g-almost every x. -/
theorem to_Qg (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    {P : Ω → R → Prop} (hP : ∀ᵐ p ∂QQ S la et, P p.1 p.2) :
    ∀ᵐ ω ∂μ, ∀ᵐ x ∂Qg la et (s ω), P ω x := by
  have a := Measure.ae_ae_of_ae_compProd (p := fun p => P p.1 p.2) hP
  rw [ae_withDensity_iff (meas_Ql S []).ennreal_ofReal] at a
  filter_upwards [a,Ql_pos S h' h hl he] with ω h1 h2
  exact Measure.ae_smul_measure (h1 (ENNReal.ofReal_pos.2 (h2 [])).ne') _

/-- **Lemma 5(d)**: Q_g gives full mass to E ∩ g⁻¹E′. -/
theorem five_d (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    {L L' : Measure R} (hL : IsLaw L la) (hL' : IsLaw L' et) {P P' : R → Prop}
    (hP : ∀ᵐ x ∂L, P x) (hP' : ∀ᵐ x ∂L', P' x) :
    ∀ᵐ ω ∂μ, ∀ᵐ x ∂Qg la et (s ω), P x ∧ P' (ay (s ω) x) := by
  refine to_Qg S h' h hl he (P := fun ω x => P x ∧ P' (ay (s ω) x)) ?_
  rw [← marg_one S h' h hl he hL] at hP
  rw [← marg_two S h' h hl he hL'] at hP'
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hP,
    ae_of_ae_map (meas_ay S).aemeasurable hP'] with p a c using ⟨a,c⟩

/-- E T^p is bounded under the change of law. -/
lemma T_mean (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et) (p : ℝ) :
    ∃ C, ∀ n, ∫⁻ q, ENNReal.ofReal (Tv la et (s q.1) (ρ n q.2)^p) ∂QQ S la et ≤
      ENNReal.ofReal C := by
  obtain ⟨C,C0,hC⟩ := nine S h' h hl he (p+1) (μ := μ)
  refine ⟨C,fun n => ?_⟩
  have m0 : ∀ ω v, 0 < la v*et (ap (s ω) v) := fun ω v => mul_pos (hl.pos _) (he.pos _)
  have dm : ∀ v : List Bool, Dp s v.length fun ω => la v*et (ap (s ω) v) := fun v =>
    Dp_ap' le_rfl fun w => la v*et w
  have mT : ∀ v, Measurable fun ω => Tv la et (s ω) v := fun v =>
    (meas_Ql S v).div ((dm v).fin S).1
  rw [int_QQ S h' h hl he n (Φ := fun ω v => ENNReal.ofReal (Tv la et (s ω) v^p)) fun v =>
    ((mT v).pow_const p).ennreal_ofReal]
  have t : ∀ i : Fin n → Bool, ∫⁻ ω, ENNReal.ofReal (Tv la et (s ω) (List.ofFn i)^p)*
      ENNReal.ofReal (2^n*Ql la et (s ω) (List.ofFn i)) ∂μ ≤
      ENNReal.ofReal (C*(2^n*∫ ω, la (List.ofFn i)*et (ap (s ω) (List.ofFn i)) ∂μ)) := fun i => by
    set v := List.ofFn i
    have q := hC v (fun ω => 2^n*(la v*et (ap (s ω) v))) ((dm v).comp (2^n*·))
      fun ω => mul_nonneg (by positivity) (m0 ω v).le
    rw [integral_const_mul] at q
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal q.2)
    have pos := Ql_pos S h' h hl he
    rw [ofReal_integral_eq_lintegral_ofReal q.1]
    · refine lintegral_congr_ae ?_
      filter_upwards [pos] with ω k
      have T0 : 0 < Tv la et (s ω) v := div_pos (k v) (m0 ω v)
      have e : Ql la et (s ω) v = la v*et (ap (s ω) v)*Tv la et (s ω) v := by
        rw [Tv,mul_div_cancel₀ _ (m0 ω v).ne']
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg T0.le p),Real.rpow_add_one T0.ne']
      congr 1
      rw [e]; ring
    · filter_upwards [pos] with ω k
      exact mul_nonneg (mul_nonneg (by positivity) (m0 ω v).le)
        (Real.rpow_nonneg (div_pos (k v) (m0 ω v)).le _)
  refine (Finset.sum_le_sum fun i _ => t i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg C0 (mul_nonneg (by positivity)
    (integral_nonneg fun ω => (m0 ω _).le))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have e : ∀ i : Fin n → Bool, ∫ ω, la (List.ofFn i)*et (ap (s ω) (List.ofFn i)) ∂μ =
      1/2^n*la (List.ofFn i) := fun i => by
    rw [uniform S (List.ofFn i) fun w => la (List.ofFn i)*et w,List.length_ofFn,Sw_mul,
      (he.toAdd n).total n le_rfl,he.one]; ring
  simp_rw [e]
  rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,← Sw_ofFn n la,
    (hl.toAdd n).total n le_rfl,hl.one]
  field_simp

/-- T^p ≤ n² for all large n, almost surely for the change of law. -/
lemma T_ae (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et) (p : ℝ) :
    ∀ᵐ q ∂QQ S la et, ∀ᶠ n : ℕ in atTop,
      Tv la et (s q.1) (ρ (n+1) q.2)^p ≤ ((n:ℝ)+1)^2 := by
  obtain ⟨C,hC⟩ := T_mean S h' h hl he p (μ := μ)
  have mT : ∀ n, Measurable fun q : Ω × R => ENNReal.ofReal (Tv la et (s q.1) (ρ n q.2)^p) :=
    fun n => by
      have e : (fun q : Ω × R => Tv la et (s q.1) (ρ n q.2)) = fun q => ∑ i : Fin n → Bool,
          (Prod.snd ⁻¹' {x : R | ρ n x = List.ofFn i}).indicator
            (fun q : Ω × R => Tv la et (s q.1) (List.ofFn i)) q := by
        funext q
        rw [Finset.sum_eq_single_of_mem (fun k : Fin n => q.2 k) (Finset.mem_univ _)]
        · rw [indicator_of_mem]; · rfl
          rfl
        · intro i _ hi
          refine indicator_of_notMem (fun z => hi ?_) _
          exact (List.ofFn_injective (show ρ n q.2 = List.ofFn i from z)).symm
      have : Measurable fun q : Ω × R => Tv la et (s q.1) (ρ n q.2) := by
        rw [e]
        refine Finset.measurable_fun_sum _ fun i _ => Measurable.indicator ?_
          (measurable_snd (meas_pre n _))
        exact ((meas_Ql S _).div (meas_ap S (List.ofFn i) fun w => la (List.ofFn i)*et w)).comp
          measurable_fst
      exact (this.pow_const p).ennreal_ofReal
  let A : ℕ → Set (Ω × R) := fun n => {q | ENNReal.ofReal (((n:ℝ)+1)^2) ≤
    ENNReal.ofReal (Tv la et (s q.1) (ρ (n+1) q.2)^p)}
  have hA : ∀ n, QQ S la et (A n) ≤ ENNReal.ofReal (C*(1/((n:ℝ)+1)^2)) := fun n => by
    have p0 : (0:ℝ) < ((n:ℝ)+1)^2 := by positivity
    have m := mul_meas_ge_le_lintegral (μ := QQ S la et) (mT (n+1)) (ENNReal.ofReal (((n:ℝ)+1)^2))
    have m := m.trans (hC (n+1))
    rw [mul_comm] at m
    rw [mul_one_div,ENNReal.ofReal_div_of_pos p0]
    exact ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 p0).ne')
      (Or.inl ENNReal.ofReal_ne_top) |>.2 m
  have sm : ∑' n, QQ S la et (A n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hA)
    have : Summable fun n : ℕ => 1/((n:ℝ)+1)^2 := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
      simpa using this
    exact (this.mul_left C).tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem sm] with q hq
  filter_upwards [hq] with n hn
  have : ENNReal.ofReal (Tv la et (s q.1) (ρ (n+1) q.2)^p) < ENNReal.ofReal (((n:ℝ)+1)^2) :=
    not_le.1 hn
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 this |>.le

/-- log T = o(n). -/
lemma log_T (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et) :
    ∀ᵐ ω ∂μ, ∀ᵐ x ∂Qg la et (s ω),
      Tendsto (fun n : ℕ => Real.log (Tv la et (s ω) (ρ n x))/n) atTop (𝓝 0) := by
  have z := to_Qg S h' h hl he (P := fun ω x => (∀ᶠ n : ℕ in atTop,
      Tv la et (s ω) (ρ (n+1) x)^(1:ℝ) ≤ ((n:ℝ)+1)^2) ∧ ∀ᶠ n : ℕ in atTop,
      Tv la et (s ω) (ρ (n+1) x)^(-1:ℝ) ≤ ((n:ℝ)+1)^2)
    ((T_ae S h' h hl he 1).and (T_ae S h' h hl he (-1)))
  filter_upwards [z,Ql_pos S h' h hl he] with ω a pos
  filter_upwards [a] with x ⟨a1,a2⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  have L : Tendsto (fun n : ℕ => 2*(Real.log ((n+1:ℕ):ℝ)/((n+1:ℕ):ℝ))) atTop (𝓝 0) := by
    have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).comp (tendsto_add_atTop_nat 1)
    simpa using this.const_mul 2
  refine squeeze_zero_norm' ?_ L
  filter_upwards [a1,a2] with n b1 b2
  have T0 : 0 < Tv la et (s ω) (ρ (n+1) x) := div_pos (pos _) (mul_pos (hl.pos _) (he.pos _))
  have n0 : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  have c1 := Real.log_le_log (Real.rpow_pos_of_pos T0 _) b1
  have c2 := Real.log_le_log (Real.rpow_pos_of_pos T0 _) b2
  rw [Real.log_rpow T0,Real.log_pow] at c1 c2
  push_cast at c1 c2 n0 ⊢
  rw [Real.norm_eq_abs,abs_div,abs_of_pos n0,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith,by linarith⟩) n0.le

/-- **Lemma 5(c)**: the pointwise rate of Q_g is d₁+d₂-log 2. -/
theorem five_c (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    {L L' : Measure R} (hL : IsLaw L la) (hL' : IsLaw L' et) {d₁ d₂ : ℝ}
    (r1 : ∀ᵐ x ∂L, Tendsto (fun n : ℕ => -Real.log (la (ρ n x))/n) atTop (𝓝 d₁))
    (r2 : ∀ᵐ x ∂L', Tendsto (fun n : ℕ => -Real.log (et (ρ n x))/n) atTop (𝓝 d₂)) :
    ∀ᵐ ω ∂μ, ∀ᵐ x ∂Qg la et (s ω), Tendsto (fun n : ℕ =>
      -Real.log ((Qg la et (s ω)).real (Cl (ρ n x)))/n) atTop (𝓝 (d₁+d₂-Real.log 2)) := by
  filter_upwards [five_d S h' h hl he hL hL' r1 r2,log_T S h' h hl he,ae_Gd S h' h hl he]
    with ω a c g
  filter_upwards [a,c] with x ⟨a1,a2⟩ c
  have t := ((a1.add a2).sub_const (Real.log 2)).sub c
  rw [sub_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (n:ℝ) ≠ 0 := by positivity
  have p1 := hl.pos (ρ n x)
  have p2 := he.pos (ap (s ω) (ρ n x))
  have T0 : 0 < Tv la et (s ω) (ρ n x) := div_pos (g.1 _) (mul_pos p1 p2)
  have e : (Qg la et (s ω)).real (Cl (ρ n x)) =
      2^n*(la (ρ n x)*et (ap (s ω) (ρ n x))*Tv la et (s ω) (ρ n x)) := by
    rw [measureReal_def,Qg_mass g,ENNReal.toReal_ofReal (mul_nonneg (by positivity) (g.1 _).le),
      DZ.Ray.length_pre,Tv,mul_div_cancel₀ _ (mul_pos p1 p2).ne']
  rw [e,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) T0.ne',
    Real.log_mul p1.ne' p2.ne',Real.log_pow,pre_ay]
  field_simp; ring

/-- A bound that separates large and small values. -/
lemma pow_sep {z δ : ℝ} (hz : 0 ≤ z) (hδ : 0 < δ) {p : ℝ} (hp : 1 ≤ p) :
    z^p ≤ δ*z^(p+1)+(δ⁻¹)^(p-1)*z := by
  rcases hz.eq_or_lt with rfl | z0
  · rw [Real.zero_rpow (by linarith),Real.zero_rpow (by linarith)]; simp
  have a : 0 ≤ δ*z^(p+1) := by positivity
  have c : 0 ≤ (δ⁻¹)^(p-1)*z := by positivity
  rcases le_total z δ⁻¹ with q | q
  · have := Real.rpow_le_rpow hz q (by linarith : 0 ≤ p-1)
    have e : z^p = z^(p-1)*z := by rw [← Real.rpow_add_one z0.ne']; congr 1; ring
    rw [e]; nlinarith
  · have e : z^(p+1) = z^p*z := Real.rpow_add_one z0.ne' p
    have : 1 ≤ δ*z := by
      have := mul_le_mul_of_nonneg_left q hδ.le
      rwa [mul_inv_cancel₀ hδ.ne'] at this
    have w : 0 ≤ z^p := by positivity
    rw [e]; nlinarith

lemma max_pow {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 ≤ q) : |x-y|^q ≤ x^q+y^q := by
  have a : 0 ≤ x^q := by positivity
  have c : 0 ≤ y^q := by positivity
  rcases le_total x y with h | h
  · have := Real.rpow_le_rpow (abs_nonneg (x-y)) (show |x-y| ≤ y by
      rw [abs_sub_comm,abs_of_nonneg (by linarith)]; linarith) hq
    linarith
  · have := Real.rpow_le_rpow (abs_nonneg (x-y)) (show |x-y| ≤ x by
      rw [abs_of_nonneg (by linarith)]; linarith) hq
    linarith

/-- The moments of Q_n are bounded. -/
lemma Qm_mom (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et) (p : ℝ) :
    ∃ K, ∀ n, ∫ ω, Qm la et (s ω) [] n^p ∂μ ≤ K := by
  obtain ⟨N,hN⟩ := exists_nat_ge |p|
  obtain ⟨c1,C1,p1⟩ := Pw.id.pow N
  obtain ⟨c2,C2,p2⟩ := Pw.inv.pow N
  have a1 := fun n => moment S h' h hl he p1 [] (Dp.const 1) (fun _ => zero_le_one) n
  have a2 := fun n => moment S h' h hl he p2 [] (Dp.const 1) (fun _ => zero_le_one) n
  simp_rw [one_mul] at a1 a2
  obtain ⟨K1,b1⟩ : ∃ K, ∀ n, ∫ ω, Qm la et (s ω) [] n^N ∂μ ≤ K := ⟨_,a1⟩
  obtain ⟨K2,b2⟩ : ∃ K, ∀ n, ∫ ω, (Qm la et (s ω) [] n)⁻¹^N ∂μ ≤ K := ⟨_,a2⟩
  refine ⟨K1+K2,fun n => ?_⟩
  have d := Dp_Qm (s := s) la et [] n
  have i1 := (d.comp fun x => x^N).int S
  have i2 := (d.comp fun x => x⁻¹^N).int S
  calc _ ≤ ∫ ω, (Qm la et (s ω) [] n^N+(Qm la et (s ω) [] n)⁻¹^N) ∂μ :=
        integral_mono ((d.comp fun x => x^p).int S) (i1.add i2) fun ω =>
          rpow_split (Qm_pos hl he _ _ _) hN
    _ ≤ _ := by rw [integral_add i1 i2]; exact add_le_add (b1 n) (b2 n)

/-- **Lemma 5(a)**: convergence in L^p for every real p ≥ 1. -/
theorem five_Lp (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n => ∫ ω, |Ql la et (s ω) []-Qm la et (s ω) [] n|^p ∂μ) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := Qm_mom S h' h hl he (p+1) (μ := μ)
  have iR := five_moments S h' h hl he (p+1) (μ := μ)
  set K' := ∫ ω, (Ql la et (s ω) [])^(p+1) ∂μ
  have t := L1_Ql S h' h hl he [] (μ := μ)
  have pos := Ql_pos S h' h hl he
  have iq := int_Ql S h' h hl he [] (μ := μ)
  have id := fun n => iq.sub ((Dp_Qm (s := s) la et [] n).int S)
  have key : ∀ δ : ℝ, 0 < δ → ∀ n, ∫ ω, |Ql la et (s ω) []-Qm la et (s ω) [] n|^p ∂μ ≤
      δ*(K'+K)+(δ⁻¹)^(p-1)*∫ ω, |Ql la et (s ω) []-Qm la et (s ω) [] n| ∂μ := fun δ hδ n => by
    have iQ := ((Dp_Qm (s := s) la et [] n).comp fun x => x^(p+1)).int S
    have I := ((iR.add iQ).const_mul δ).add ((id n).abs.const_mul ((δ⁻¹)^(p-1)))
    have b0 : ∀ᵐ ω ∂μ, |Ql la et (s ω) []-Qm la et (s ω) [] n|^p ≤
        δ*((Ql la et (s ω) [])^(p+1)+Qm la et (s ω) [] n^(p+1))+
        (δ⁻¹)^(p-1)*|Ql la et (s ω) []-Qm la et (s ω) [] n| := by
      filter_upwards [pos] with ω q
      refine (pow_sep (abs_nonneg _) hδ hp).trans (add_le_add_left (mul_le_mul_of_nonneg_left
        (max_pow (q []).le (Qm_pos hl he _ _ _).le (by linarith)) hδ.le) _)
    calc _ ≤ ∫ ω, (δ*((Ql la et (s ω) [])^(p+1)+Qm la et (s ω) [] n^(p+1))+
        (δ⁻¹)^(p-1)*|Ql la et (s ω) []-Qm la et (s ω) [] n|) ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity) I b0
      _ = δ*(K'+∫ ω, Qm la et (s ω) [] n^(p+1) ∂μ)+
          (δ⁻¹)^(p-1)*∫ ω, |Ql la et (s ω) []-Qm la et (s ω) [] n| ∂μ := by
          have e1 : ∫ ω, (δ*((Ql la et (s ω) [])^(p+1)+Qm la et (s ω) [] n^(p+1))+
              (δ⁻¹)^(p-1)*|Ql la et (s ω) []-Qm la et (s ω) [] n|) ∂μ =
              ∫ ω, δ*((Ql la et (s ω) [])^(p+1)+Qm la et (s ω) [] n^(p+1)) ∂μ+
              ∫ ω, (δ⁻¹)^(p-1)*|Ql la et (s ω) []-Qm la et (s ω) [] n| ∂μ :=
            integral_add ((iR.add iQ).const_mul δ) ((id n).abs.const_mul _)
          have e2 : ∫ ω, ((Ql la et (s ω) [])^(p+1)+Qm la et (s ω) [] n^(p+1)) ∂μ =
              K'+∫ ω, Qm la et (s ω) [] n^(p+1) ∂μ := integral_add iR iQ
          rw [e1,integral_const_mul,integral_const_mul,e2]
      _ ≤ _ := by have := hK n; gcongr
  have KK : 0 ≤ K'+K := by
    have a : 0 ≤ K' := integral_nonneg_of_ae (pos.mono fun ω q => Real.rpow_nonneg (q []).le _)
    have c := (integral_nonneg fun ω => Real.rpow_nonneg (Qm_pos hl he (s ω) [] 0).le _).trans (hK 0)
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have d0 : 0 < ε/(2*(K'+K+1)) := by positivity
  have t2 := (t.const_mul ((ε/(2*(K'+K+1)))⁻¹^(p-1))).const_add (ε/(2*(K'+K+1))*(K'+K))
  rw [mul_zero,add_zero] at t2
  have lt : ε/(2*(K'+K+1))*(K'+K) < ε := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 (t2.eventually (gt_mem_nhds lt))
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun ω => by positivity)]
  exact (key _ d0 n).trans_lt (hN n hn)

#print axioms five_Lp
#print axioms joint
#print axioms five_d
#print axioms five_c
end Kol.Mt
