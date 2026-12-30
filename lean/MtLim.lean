import MtMom

/-!
# structure/matched-counts, §3: the limits of Lemma 5(a), and the bound (9)

`Ql la et g v` is the limit of `Qm la et g v m`; for v empty it is R(g).
-/

namespace Kol.Mt
open List hiding cons
open Set MeasureTheory Filter Topology
open scoped ENNReal
open Kol.Dk (Sw Sw_ofFn Sw_congr Sw_mono Sw_add Sw_mul Sw_nonneg Sw_end Sw_one Sw_snoc Sw_bool)

section gen
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Fatou's lemma for real functions. -/
lemma fatou {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} {K : ℝ} (hi : ∀ m, Integrable (Y m) μ)
    (h0 : ∀ m ω, 0 ≤ Y m ω) (hK : ∀ᶠ m in atTop, ∫ ω, Y m ω ∂μ ≤ K)
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun m => Y m ω) atTop (𝓝 (Z ω))) :
    Integrable Z μ ∧ ∫ ω, Z ω ∂μ ≤ K := by
  have Z0 : ∀ᵐ ω ∂μ, 0 ≤ Z ω := by
    filter_upwards [hl] with ω h using ge_of_tendsto' h fun m => h0 m ω
  have mZ : AEStronglyMeasurable Z μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m => (hi m).aestronglyMeasurable) hl
  have K0 : 0 ≤ K := by
    obtain ⟨m,hm⟩ := hK.exists
    exact (integral_nonneg (h0 m)).trans hm
  have e : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ ≤ ENNReal.ofReal K := by
    calc _ = ∫⁻ ω, liminf (fun m => ENNReal.ofReal (Y m ω)) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hl] with ω h
          exact ((ENNReal.continuous_ofReal.tendsto _).comp h).liminf_eq.symm
      _ ≤ liminf (fun m => ∫⁻ ω, ENNReal.ofReal (Y m ω) ∂μ) atTop :=
          lintegral_liminf_le' fun m => (hi m).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ _ := by
          refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
          filter_upwards [hK] with m hm
          rw [← ofReal_integral_eq_lintegral_ofReal (hi m) (ae_of_all _ (h0 m))]
          exact ENNReal.ofReal_le_ofReal hm
  have iZ : Integrable Z μ := ⟨mZ,by
    rw [hasFiniteIntegral_iff_ofReal Z0]; exact e.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨iZ,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal iZ Z0] at e
  exact (ENNReal.ofReal_le_ofReal_iff K0).1 e

/-- Increments with geometric second moments: the sequence converges almost surely. -/
lemma ae_conv [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {C r : ℝ} (r0 : 0 < r) (r1 : r < 1)
    (hi : ∀ m, Integrable (fun ω => X (m+1) ω-X m ω) μ)
    (hi2 : ∀ m, Integrable (fun ω => (X (m+1) ω-X m ω)^2) μ)
    (h : ∀ m, ∫ ω, (X (m+1) ω-X m ω)^2 ∂μ ≤ C*r^m) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun m => X m ω) atTop (𝓝 l) := by
  set q := Real.sqrt r with hq
  have q0 : 0 < q := Real.sqrt_pos.2 r0
  have q1 : q < 1 := by rw [hq,Real.sqrt_lt' one_pos]; simpa using r1
  have qq : q*q = r := Real.mul_self_sqrt r0.le
  have C0 : 0 ≤ C := by have := (integral_nonneg fun ω => sq_nonneg _).trans (h 0); simpa using this
  have b : ∀ m, ∫ ω, |X (m+1) ω-X m ω| ∂μ ≤ (1+C)*q^m := fun m => by
    have p : 0 < q^m := pow_pos q0 m
    have : ∀ ω, |X (m+1) ω-X m ω| ≤ q^m+(q^m)⁻¹*(X (m+1) ω-X m ω)^2 := fun ω => by
      set d := X (m+1) ω-X m ω
      have e : (q^m)⁻¹*d^2*q^m = d^2 := by field_simp
      have a : |d| * q^m ≤ (q^m+(q^m)⁻¹*d^2)*q^m := by
        rw [add_mul,e,← sq_abs d]; nlinarith [sq_nonneg (|d|-q^m),abs_nonneg d]
      exact le_of_mul_le_mul_right a p
    have i := (hi2 m).const_mul (q^m)⁻¹
    calc _ ≤ ∫ ω, (q^m+(q^m)⁻¹*(X (m+1) ω-X m ω)^2) ∂μ :=
          integral_mono (hi m).abs ((integrable_const _).add i) this
      _ = q^m+(q^m)⁻¹*∫ ω, (X (m+1) ω-X m ω)^2 ∂μ := by
          rw [integral_add (integrable_const _) i,integral_const_mul]; simp
      _ ≤ q^m+(q^m)⁻¹*(C*r^m) := by gcongr; exact h m
      _ = _ := by rw [← qq,mul_pow]; field_simp
  have s : ∑' m, ∫⁻ ω, ENNReal.ofReal |X (m+1) ω-X m ω| ∂μ ≠ ⊤ := by
    have t : ∀ m, ∫⁻ ω, ENNReal.ofReal |X (m+1) ω-X m ω| ∂μ ≤ ENNReal.ofReal ((1+C)*q^m) :=
      fun m => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hi m).abs (ae_of_all _ fun ω => abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (b m)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum t)
    exact ((summable_geometric_of_lt_one q0.le q1).mul_left (1+C)).tsum_ofReal_ne_top
  rw [← lintegral_tsum fun m => (hi m).abs.aestronglyMeasurable.aemeasurable.ennreal_ofReal] at s
  have mm : AEMeasurable (fun ω => ∑' m, ENNReal.ofReal |X (m+1) ω-X m ω|) μ :=
    AEMeasurable.tsum fun m => (hi m).abs.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  filter_upwards [ae_lt_top' mm s] with ω hω
  have u : Summable fun m => X (m+1) ω-X m ω := by
    have := ENNReal.summable_toReal hω.ne
    refine Summable.of_abs (this.congr fun m => ENNReal.toReal_ofReal (abs_nonneg _))
  have v := u.hasSum.tendsto_sum_nat.add_const (X 0 ω)
  refine ⟨_,v.congr fun n => ?_⟩
  rw [Finset.sum_range_sub fun m => X m ω]; ring

end gen

variable {β : ℝ} {la et : List Bool → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s : Ω → List Bool → Bool} {b : ℕ}

/-- The limit of Qm. -/
noncomputable def Ql (la et : List Bool → ℝ) (g : List Bool → Bool) (v : List Bool) : ℝ :=
  limsup (fun m => Qm la et g v m) atTop

omit [IsProbabilityMeasure μ] in
lemma meas_Ql (S : Sgn b μ s) (v : List Bool) : Measurable fun ω => Ql la et (s ω) v :=
  Measurable.limsup fun m => ((Dp_Qm la et v m).fin S).1

lemma sq_bound (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    (v : List Bool) : ∃ K, 0 ≤ K ∧ ∀ m, ∫ ω, Qm la et (s ω) v m^2 ∂μ ≤ K := by
  obtain ⟨c,C,p⟩ := Pw.id.pow 2
  refine ⟨_,?_,fun m => by
    have := moment S h' h hl he p v (Dp.const 1) (fun _ => zero_le_one) m
    simp_rw [one_mul] at this; exact this⟩
  exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun ω => sq_nonneg _)

/-- Almost sure convergence. -/
theorem ae_Ql (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et) :
    ∀ᵐ ω ∂μ, ∀ v, Tendsto (fun m => Qm la et (s ω) v m) atTop (𝓝 (Ql la et (s ω) v)) := by
  rw [ae_all_iff]
  intro v
  obtain ⟨K,K0,hK⟩ := sq_bound S h' h hl he v (μ := μ)
  have d : ∀ m, Dp s (v.length+(m+1)) fun ω => Qm la et (s ω) v (m+1)-Qm la et (s ω) v m :=
    fun m => (Dp_Qm la et v (m+1)).comp₂ ((Dp_Qm la et v m).mono (by omega)) (· - ·)
  have r0 := rr_pos h h'
  filter_upwards [ae_conv (C := 2^b*K) r0 (rr_lt h') (fun m => (d m).int S)
    (fun m => ((d m).comp (·^2)).int S) fun m => by
      refine (incr S h' h hl he v m).trans ?_
      calc _ ≤ 2^b*rr β^m*K := mul_le_mul_of_nonneg_left (hK m) (by positivity)
        _ = _ := by ring] with ω ⟨l,hl⟩
  have e : Ql la et (s ω) v = l := hl.limsup_eq
  rw [e]; exact hl

/-- Orthogonality of the increments: the second moment of Q_m - Q_n. -/
lemma sq_diff (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    (v : List Bool) {K : ℝ} (hK : ∀ m, ∫ ω, Qm la et (s ω) v m^2 ∂μ ≤ K) (n : ℕ) :
    ∀ m, n ≤ m → ∫ ω, (Qm la et (s ω) v m-Qm la et (s ω) v n)^2 ∂μ ≤
      2^b*K*∑ j ∈ Finset.Ico n m, rr β^j := by
  have r0 := rr_pos h h'
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have dq := Dp_Qm (s := s) la et v m
    have dA : Dp s (v.length+m) fun ω => Qm la et (s ω) v m-Qm la et (s ω) v n :=
      dq.comp₂ ((Dp_Qm la et v n).mono (by omega)) (· - ·)
    have dA' := dA.mono (Nat.le_succ _)
    have dq' := dq.mono (Nat.le_succ _)
    have dU := Dp_Um (s := s) (la := la) (et := et) v m
    have L : ∀ i : Fin m → Bool, (v++List.ofFn i).length = v.length+m := fun i => by simp
    have z : ∫ ω, (Qm la et (s ω) v m-Qm la et (s ω) v n)*Qm la et (s ω) v m*
        Um la et (s ω) v m ∂μ = 0 := lin_zero S L (Dp_co v m) (dA.comp₂ dq (· * ·))
    have e : ∀ ω, (Qm la et (s ω) v (m+1)-Qm la et (s ω) v n)^2 =
        (Qm la et (s ω) v m-Qm la et (s ω) v n)^2+
        2*((Qm la et (s ω) v m-Qm la et (s ω) v n)*Qm la et (s ω) v m*Um la et (s ω) v m)+
        (Qm la et (s ω) v (m+1)-Qm la et (s ω) v m)^2 := fun ω => by rw [Qm_step hl he]; ring
    simp_rw [e]
    have i1 := (dA.comp (·^2)).int S
    have i2 : Integrable (fun ω => 2*((Qm la et (s ω) v m-Qm la et (s ω) v n)*Qm la et (s ω) v m*
        Um la et (s ω) v m)) μ :=
      ((dA'.comp₂ dq' (· * ·)).comp₂ dU fun x y => 2*(x*y)).int S
    have i3 : Integrable (fun ω => (Qm la et (s ω) v (m+1)-Qm la et (s ω) v m)^2) μ :=
      ((Dp_Qm la et v (m+1)).comp₂ (dq.mono (Nat.le_succ _)) fun x y => (x-y)^2).int S
    have i12 : Integrable (fun ω => (Qm la et (s ω) v m-Qm la et (s ω) v n)^2+
        2*((Qm la et (s ω) v m-Qm la et (s ω) v n)*Qm la et (s ω) v m*Um la et (s ω) v m)) μ :=
      i1.add i2
    rw [integral_add i12 i3,integral_add i1 i2,integral_const_mul,z,mul_zero,add_zero,
      Finset.sum_Ico_succ_top hm,mul_add]
    refine add_le_add ih ((incr S h' h hl he v m).trans ?_)
    calc _ ≤ 2^b*rr β^m*K := mul_le_mul_of_nonneg_left (hK m) (by positivity)
      _ = _ := by ring

lemma geo_Ico {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (n m : ℕ) :
    ∑ j ∈ Finset.Ico n m, r^j ≤ r^n/(1-r) := by
  rw [Finset.sum_Ico_eq_sum_range]
  calc _ = r^n*∑ j ∈ Finset.range (m-n), r^j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => pow_add _ _ _
    _ ≤ r^n*(1-r)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← tsum_geometric_of_lt_one r0 r1]
        exact (summable_geometric_of_lt_one r0 r1).sum_le_tsum _ fun j _ => pow_nonneg r0 j
    _ = _ := (div_eq_mul_inv _ _).symm

/-- **Lemma 5(a)**, the rate in mean square: E(R-R_n)² ≤ C r^n. -/
theorem five_rate (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    (v : List Bool) : ∃ C, 0 ≤ C ∧ ∀ n,
      Integrable (fun ω => (Ql la et (s ω) v-Qm la et (s ω) v n)^2) μ ∧
      ∫ ω, (Ql la et (s ω) v-Qm la et (s ω) v n)^2 ∂μ ≤ C*rr β^n := by
  obtain ⟨K,K0,hK⟩ := sq_bound S h' h hl he v (μ := μ)
  have r0 := rr_pos h h'
  have r1 := rr_lt h'
  refine ⟨2^b*K/(1-rr β),div_nonneg (by positivity) (by linarith),fun n => ?_⟩
  refine fatou (Y := fun m ω => (Qm la et (s ω) v m-Qm la et (s ω) v n)^2) (fun m =>
    (((Dp_Qm la et v m).mono (show v.length+m ≤ v.length+m+n by omega)).comp₂
      ((Dp_Qm la et v n).mono (by omega)) fun x y => (x-y)^2).int S)
    (fun _ _ => sq_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop n] with m hm
    refine (sq_diff S h' h hl he v hK n m hm).trans ?_
    calc _ ≤ 2^b*K*(rr β^n/(1-rr β)) :=
          mul_le_mul_of_nonneg_left (geo_Ico r0.le r1 n m) (by positivity)
      _ = _ := by ring
  · filter_upwards [ae_Ql S h' h hl he] with ω k
    exact ((k v).sub_const _).pow 2

/-- The limits are positive. -/
theorem Ql_pos (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et) :
    ∀ᵐ ω ∂μ, ∀ v, 0 < Ql la et (s ω) v := by
  rw [ae_all_iff]
  intro v
  have mY : ∀ m, Dp s (v.length+m) fun ω => (Qm la et (s ω) v m)⁻¹ := fun m =>
    (Dp_Qm la et v m).comp (·⁻¹)
  have b0 := fun m => moment S h' h hl he Pw.inv v (Dp.const 1) (fun _ => zero_le_one) m
  simp_rw [one_mul] at b0
  set K := Real.exp (2*2^b/(1-rr β))*∫ ω, (la v*et (ap (s ω) v))⁻¹ ∂μ
  have e : ∫⁻ ω, liminf (fun m => ENNReal.ofReal (Qm la et (s ω) v m)⁻¹) atTop ∂μ ≤
      ENNReal.ofReal K := by
    refine (lintegral_liminf_le fun m => ((mY m).fin S).1.ennreal_ofReal).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall fun m => ?_))
    rw [← ofReal_integral_eq_lintegral_ofReal ((mY m).int S)
      (ae_of_all _ fun ω => (inv_pos.2 (Qm_pos hl he _ v m)).le)]
    exact ENNReal.ofReal_le_ofReal (b0 m)
  have mm : Measurable fun ω => liminf (fun m => ENNReal.ofReal (Qm la et (s ω) v m)⁻¹) atTop :=
    Measurable.liminf fun m => ((mY m).fin S).1.ennreal_ofReal
  filter_upwards [ae_lt_top mm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top e),ae_Ql S h' h hl he]
    with ω h1 h2
  have h2 := h2 v
  refine lt_of_le_of_ne (ge_of_tendsto' h2 fun m => (Qm_pos hl he _ v m).le) fun z => ?_
  rw [← z] at h2
  have t : Tendsto (fun m => (Qm la et (s ω) v m)⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.2 ⟨h2,Eventually.of_forall fun m =>
      Qm_pos hl he _ v m⟩).inv_tendsto_nhdsGT_zero
  have e : liminf (fun m => ENNReal.ofReal (Qm la et (s ω) v m)⁻¹) atTop = ⊤ :=
    (ENNReal.tendsto_ofReal_atTop.comp t).liminf_eq
  rw [e] at h1
  exact lt_irrefl _ h1

/-- **(9)** for the powers x^N and x^(-N), with a weight that depends on the levels below |v|. -/
theorem nine_pow (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    {ψ : ℝ → ℝ} {a C : ℝ} (hψ : Pw ψ a C) (cψ : ∀ x, 0 < x → ContinuousAt ψ x) (v : List Bool)
    {F : Ω → ℝ} (hF : Dp s v.length F) (F0 : ∀ ω, 0 ≤ F ω) :
    Integrable (fun ω => F ω*ψ (Ql la et (s ω) v)) μ ∧
    ∫ ω, F ω*ψ (Ql la et (s ω) v) ∂μ ≤
      Real.exp (C*2^b/(1-rr β))*∫ ω, F ω*ψ (la v*et (ap (s ω) v)) ∂μ := by
  refine fatou (Y := fun m ω => F ω*ψ (Qm la et (s ω) v m)) (fun m =>
    ((hF.mono (Nat.le_add_right _ _)).comp₂ (Dp_Qm la et v m) fun x y => x*ψ y).int S)
    (fun m ω => mul_nonneg (F0 ω) (hψ.1 _ (Qm_pos hl he _ v m)))
    (Eventually.of_forall fun m => moment S h' h hl he hψ v hF F0 m) ?_
  filter_upwards [ae_Ql S h' h hl he,Ql_pos S h' h hl he] with ω k p
  exact ((cψ _ (p v)).tendsto.comp (k v)).const_mul _

lemma rpow_split {x : ℝ} (hx : 0 < x) {p : ℝ} {N : ℕ} (hN : |p| ≤ N) : x^p ≤ x^N+(x⁻¹)^N := by
  have := abs_le.1 hN
  rcases le_total 1 x with h | h
  · have a := Real.rpow_le_rpow_of_exponent_le h this.2
    rw [Real.rpow_natCast] at a
    have : 0 ≤ (x⁻¹)^N := by positivity
    linarith
  · have a := Real.rpow_le_rpow_of_exponent_ge hx h this.1
    rw [Real.rpow_neg hx.le,Real.rpow_natCast,← inv_pow] at a
    have : 0 ≤ x^N := by positivity
    linarith

/-- The mass of v in units of its mean: T_v = Q_g[v]/(2^n λ[v]η[gv]). -/
noncomputable def Tv (la et : List Bool → ℝ) (g : List Bool → Bool) (v : List Bool) : ℝ :=
  Ql la et g v/(la v*et (ap g v))

/-- **(9)**: E(T_v^p | g_n) ≤ C′_p for every real p, uniformly in v. -/
theorem nine (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et) (p : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (v : List Bool) (F : Ω → ℝ), Dp s v.length F → (∀ ω, 0 ≤ F ω) →
      Integrable (fun ω => F ω*Tv la et (s ω) v^p) μ ∧
      ∫ ω, F ω*Tv la et (s ω) v^p ∂μ ≤ C*∫ ω, F ω ∂μ := by
  obtain ⟨N,hN⟩ := exists_nat_ge |p|
  obtain ⟨c1,C1,p1⟩ := Pw.id.pow N
  obtain ⟨c2,C2,p2⟩ := Pw.inv.pow N
  refine ⟨Real.exp (C1*2^b/(1-rr β))+Real.exp (C2*2^b/(1-rr β)),by positivity,fun v F hF F0 => ?_⟩
  have m0 : ∀ ω, 0 < la v*et (ap (s ω) v) := fun ω => mul_pos (hl.pos _) (he.pos _)
  have dm : Dp s v.length fun ω => la v*et (ap (s ω) v) := Dp_ap' le_rfl fun w => la v*et w
  have d1 : Dp s v.length fun ω => F ω/(la v*et (ap (s ω) v))^N := hF.comp₂ dm fun x y => x/y^N
  have d2 : Dp s v.length fun ω => F ω*(la v*et (ap (s ω) v))^N := hF.comp₂ dm fun x y => x*y^N
  have a1 := nine_pow S h' h hl he p1 (fun x _ => (continuous_pow N).continuousAt) v d1
    fun ω => div_nonneg (F0 ω) (pow_nonneg (m0 ω).le N)
  have a2 := nine_pow S h' h hl he p2 (fun x hx => (continuousAt_inv₀ hx.ne').pow N) v d2
    fun ω => mul_nonneg (F0 ω) (pow_nonneg (m0 ω).le N)
  have e1 : ∀ ω, F ω/(la v*et (ap (s ω) v))^N*(la v*et (ap (s ω) v))^N = F ω := fun ω =>
    div_mul_cancel₀ _ (pow_pos (m0 ω) N).ne'
  have e2 : ∀ ω, F ω*(la v*et (ap (s ω) v))^N*(la v*et (ap (s ω) v))⁻¹^N = F ω := fun ω => by
    rw [mul_assoc,← mul_pow,mul_inv_cancel₀ (m0 ω).ne',one_pow,mul_one]
  simp_rw [e1] at a1
  simp_rw [e2] at a2
  have F1 : ∀ᵐ ω ∂μ, F ω*Tv la et (s ω) v^p ≤
      F ω/(la v*et (ap (s ω) v))^N*Ql la et (s ω) v^N+
      F ω*(la v*et (ap (s ω) v))^N*(Ql la et (s ω) v)⁻¹^N ∧ 0 ≤ F ω*Tv la et (s ω) v^p := by
    filter_upwards [Ql_pos S h' h hl he] with ω q
    have t : 0 < Tv la et (s ω) v := div_pos (q v) (m0 ω)
    refine ⟨?_,mul_nonneg (F0 ω) (Real.rpow_nonneg t.le _)⟩
    have := mul_le_mul_of_nonneg_left (rpow_split t hN) (F0 ω)
    refine this.trans (le_of_eq ?_)
    rw [Tv,inv_div,div_pow,div_pow,inv_pow]
    ring
  have mT : Measurable fun ω => F ω*Tv la et (s ω) v^p :=
    (hF.fin S).1.mul (((meas_Ql S v).div (dm.fin S).1).pow_const p)
  have i := a1.1.add a2.1
  have I : Integrable (fun ω => F ω*Tv la et (s ω) v^p) μ := by
    refine i.mono' mT.aestronglyMeasurable ?_
    filter_upwards [F1] with ω q
    rw [Real.norm_of_nonneg q.2]; exact q.1
  refine ⟨I,?_⟩
  calc _ ≤ ∫ ω, (F ω/(la v*et (ap (s ω) v))^N*Ql la et (s ω) v^N+
      F ω*(la v*et (ap (s ω) v))^N*(Ql la et (s ω) v)⁻¹^N) ∂μ :=
        integral_mono_ae I i (F1.mono fun ω q => q.1)
    _ ≤ _ := by rw [integral_add a1.1 a2.1,add_mul]; exact add_le_add a1.2 a2.2

/-- **Lemma 5(a)**: E R^p < ∞ for every real p. -/
theorem five_moments (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    (p : ℝ) : Integrable (fun ω => (Ql la et (s ω) [])^p) μ := by
  obtain ⟨C,_,hC⟩ := nine S h' h hl he p (μ := μ)
  have := (hC [] (fun _ => 1) (Dp.const 1) fun _ => zero_le_one).1
  simpa [Tv,ap_nil,hl.one,he.one] using this

/-- Each Q_m has the mean of Q_0. -/
lemma mean_Qm (S : Sgn b μ s) (hl : Rt β la) (he : Rt β et) (v : List Bool) {F : Ω → ℝ}
    (hF : Dp s v.length F) : ∀ m, ∫ ω, F ω*Qm la et (s ω) v m ∂μ =
      ∫ ω, F ω*(la v*et (ap (s ω) v)) ∂μ
  | 0 => by simp_rw [Qm_zero]
  | m+1 => by
    have dq := Dp_Qm (s := s) la et v m
    have dF := hF.mono (Nat.le_add_right v.length m)
    have L : ∀ i : Fin m → Bool, (v++List.ofFn i).length = v.length+m := fun i => by simp
    have z := lin_zero S L (Dp_co (la := la) (et := et) v m) (dF.comp₂ dq (· * ·))
    have e : ∀ ω, F ω*Qm la et (s ω) v (m+1) =
        F ω*Qm la et (s ω) v m+F ω*Qm la et (s ω) v m*Um la et (s ω) v m := fun ω => by
      rw [Qm_step hl he]; ring
    simp_rw [e]
    rw [integral_add ((dF.comp₂ dq (· * ·)).int S)
      ((((dF.comp₂ dq (· * ·)).mono (Nat.le_succ _)).comp₂ (Dp_Um v m) (· * ·)).int S),
      mean_Qm S hl he v hF m]
    exact add_eq_left.2 z

lemma int_Ql (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    (v : List Bool) : Integrable (fun ω => Ql la et (s ω) v) μ := by
  have := (nine_pow S h' h hl he Pw.id (fun x _ => continuousAt_id) v (Dp.const 1)
    fun _ => zero_le_one).1
  simpa using this

/-- Q_m → Q in mean. -/
lemma L1_Ql (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    (v : List Bool) : Tendsto (fun n => ∫ ω, |Ql la et (s ω) v-Qm la et (s ω) v n| ∂μ) atTop
      (𝓝 0) := by
  obtain ⟨C,C0,hC⟩ := five_rate S h' h hl he v (μ := μ)
  have r0 := rr_pos h h'
  rw [Metric.tendsto_atTop]
  intro ε hε
  have t : Tendsto (fun n => ε/2+(ε/2)⁻¹*(C*rr β^n)) atTop (𝓝 (ε/2+(ε/2)⁻¹*(C*0))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one r0.le (rr_lt h')).const_mul C).const_mul _).const_add _
  have := (t.eventually (gt_mem_nhds (show ε/2+(ε/2)⁻¹*(C*0) < ε by simp; linarith)))
  obtain ⟨N,hN⟩ := eventually_atTop.1 this
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun ω => abs_nonneg _)]
  refine lt_of_le_of_lt ?_ (hN n hn)
  have i := (hC n).1.const_mul (ε/2)⁻¹
  calc _ ≤ ∫ ω, (ε/2+(ε/2)⁻¹*(Ql la et (s ω) v-Qm la et (s ω) v n)^2) ∂μ := by
        refine integral_mono ((int_Ql S h' h hl he v).sub ((Dp_Qm la et v n).int S)).abs
          ((integrable_const _).add i) fun ω => ?_
        beta_reduce
        set d := Ql la et (s ω) v-Qm la et (s ω) v n
        have p : 0 < ε/2 := by linarith
        have e : (ε/2)⁻¹*d^2*(ε/2) = d^2 := by field_simp
        refine le_of_mul_le_mul_right ?_ p
        rw [add_mul,e,← sq_abs d]; nlinarith [sq_nonneg (|d|-ε/2),abs_nonneg d]
    _ ≤ _ := by
        rw [integral_add (integrable_const _) i,integral_const_mul]
        simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
        have := mul_le_mul_of_nonneg_left (hC n).2 (by positivity : 0 ≤ (ε/2)⁻¹)
        linarith

/-- The mean of the limit, with a weight: E(Q_g[v] | g_n) = 2^n λ[v]η[gv]. -/
theorem mean_Ql (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    (v : List Bool) {F : Ω → ℝ} (hF : Dp s v.length F) :
    ∫ ω, F ω*Ql la et (s ω) v ∂μ = ∫ ω, F ω*(la v*et (ap (s ω) v)) ∂μ := by
  obtain ⟨mF,B,hB⟩ := hF.fin S
  have iq := int_Ql S h' h hl he v (μ := μ)
  have im := fun n => (Dp_Qm (s := s) la et v n).int S
  have bF : ∀ᵐ ω ∂μ, ‖F ω‖ ≤ B := ae_of_all _ hB
  have key : ∀ n, |∫ ω, F ω*Ql la et (s ω) v ∂μ-∫ ω, F ω*(la v*et (ap (s ω) v)) ∂μ| ≤
      B*∫ ω, |Ql la et (s ω) v-Qm la et (s ω) v n| ∂μ := fun n => by
    rw [← mean_Qm S hl he v hF n,← integral_sub (iq.bdd_mul mF.aestronglyMeasurable bF)
      ((im n).bdd_mul mF.aestronglyMeasurable bF),← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono
      ((iq.bdd_mul mF.aestronglyMeasurable bF).sub
        ((im n).bdd_mul mF.aestronglyMeasurable bF)).abs ((iq.sub (im n)).abs.const_mul B)
        fun ω => ?_)
    beta_reduce
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_right (hB ω) (abs_nonneg _)
  have t := (L1_Ql S h' h hl he v (μ := μ)).const_mul B
  rw [mul_zero] at t
  have := ge_of_tendsto' t key
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))

/-- **Lemma 5(a)**: E R = 1. -/
theorem five_mean (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et) :
    ∫ ω, Ql la et (s ω) [] ∂μ = 1 := by
  have := mean_Ql S h' h hl he [] (Dp.const (s := s) 1) (μ := μ)
  simpa [ap_nil,hl.one,he.one] using this

#print axioms five_rate
#print axioms nine
#print axioms five_mean
#print axioms five_moments
end Kol.Mt
