import KolakoskiCore.DZFixed

/-!
# dekking-zero-one §10.6: Theorem 11(c)

* `Palm_lift`: `Δ̂(L_i μ) = μ`.
* `theorem11c`: `λ₋^p ≤ ∏ b_i ≤ λ₊^p` for a minimal periodic cycle.
* `no_cycle_of_eq`: if `λ₋ = λ₊`, no proper minimal `T`-periodic subshift exists.
* `rates_eq_of_isLittleO`, `rates_eq_of_bounded`, `rates_eq_of_sigma`: conditions for equal rates.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-- `Δ̂(L_i μ) = μ`. -/
theorem Palm_lift {Y Y' : Sh BX} {μ : Measure (ℤ → Bool)} (h : T Y' = Y) (hm : MinSub Y'.1)
    (hμ : μ ∈ Law Y.1) : Palm (lift Y' μ) = μ := by
  have hP := hμ.1
  have hk : (kf Y' : ENNReal) ≠ 0 := by exact_mod_cast (kf_pos (Y' := Y')).ne'
  obtain ⟨h0, h1⟩ := up_univ_ne h hm hμ
  have hae : ∀ᵐ z ∂μ, z ∈ Xs := by
    have : ∀ᵐ z ∂μ, z ∈ Y.1 := by rw [ae_iff]; exact hμ.2.2
    filter_upwards [this] with z hz; exact Y.2.sub hz
  have key : ∀ S : Set (ℤ → Bool), MeasurableSet S → up Y' μ (Bs ∩ Dz ⁻¹' S) = kf Y' * μ S := by
    intro S hS
    rw [up_apply (isClopen_Bs.isOpen.measurableSet.inter (measurable_Dz hS)), ← sum_Al h hm hμ hS]
    refine Finset.sum_congr rfl fun e _ => ?_
    have e2 : μ (Al Y' e ∩ TwA ∩ lf e ⁻¹' (zsh 1 ⁻¹' (Bs ∩ Dz ⁻¹' S))) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with z hz hc
      have a1 := mem_Bs_iff.1 hc.2.1
      rw [isRS_zsh, zero_add, IsRS, sub_self, (lf_mem hz e).2.2, lf_one hz hc.1.2] at a1
      exact a1 rfl
    rw [e2, add_zero]
    refine measure_congr ?_
    filter_upwards [hae] with z hz
    have b1 := lf_mem hz e
    have b2 := Dz_lf hz e
    refine ⟨fun hc => ⟨hc.1, ?_⟩, fun hc => ⟨hc.1, mem_Bs_iff.2 b1.2.1, ?_⟩⟩
    · have := hc.2.2; rwa [mem_preimage, b2] at this
    · rw [mem_preimage, b2]; exact hc.2
  have hc0 : (up Y' μ univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 h1
  have hc1 : (up Y' μ univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 h0
  refine Measure.ext fun S hS => ?_
  have hB : lift Y' μ Bs = (up Y' μ univ)⁻¹ * kf Y' := by
    have := key univ MeasurableSet.univ
    rw [preimage_univ, inter_univ, measure_univ, mul_one] at this
    rw [lift, smul_apply, smul_eq_mul, this]
  rw [Palm_apply _ hS, hB, lift, smul_apply, smul_eq_mul, key S hS, ← mul_assoc, ← mul_assoc,
    mul_assoc _ _ (kf Y' : ENNReal), ENNReal.inv_mul_cancel (mul_ne_zero hc0 hk)
      (ENNReal.mul_ne_top hc1 (ENNReal.natCast_ne_top _)), one_mul]

variable {h : Hi BX} {p : ℕ}

lemma Law_MX {Y : Sh BX} {μ : Measure (ℤ → Bool)} (hμ : μ ∈ Law Y.1) : μ ∈ MX :=
  ⟨hμ.1, hμ.2.1, measure_mono_null (compl_subset_compl.2 Y.2.sub) hμ.2.2⟩

lemma Palm_ml (hm : ∀ i, MinSub (h.1 i).1) {μ : Measure (ℤ → Bool)} (hμ : μ ∈ Law (h.1 0).1)
    (j i : ℕ) : Palm^[j] (ml h μ (i + j)) = ml h μ i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ← add_assoc]
    change Palm^[j] (Palm (lift (h.1 (i + j + 1)) (ml h μ (i + j)))) = _
    rw [Palm_lift (h.2 _) (hm _) (ml_mem hm hμ _), ih]

/-- The means along the lifting laws are periodic. -/
lemma bb_ml_per (hp : 1 ≤ p) (hper : ∀ i, h.1 (i + p) = h.1 i) (hm : ∀ i, MinSub (h.1 i).1)
    {μ : Measure (ℤ → Bool)} (hμ : μ ∈ Law (h.1 0).1) {R : ℕ}
    (hR : ∀ i < p, Det (h.1 i) (h.1 (i + 1)) R) (hfix : vv R (ml h μ p) = vv R μ) (i : ℕ) :
    vv R (ml h μ (i + p)) = vv R (ml h μ i) ∧ bb (ml h μ (i + p)) = bb (ml h μ i) := by
  have hb : ∀ i, vv R (ml h μ (i + p)) = vv R (ml h μ i) → bb (ml h μ (i + p)) = bb (ml h μ i) :=
    fun i e => by
      have := (ml_mem hm hμ (i + p)).1
      have := (ml_mem hm hμ i).1
      exact bb_congr e
  suffices hv : vv R (ml h μ (i + p)) = vv R (ml h μ i) from ⟨hv, hb i hv⟩
  induction i with
  | zero => rw [zero_add]; exact hfix
  | succ i ih =>
    have hR' : Det (h.1 i) (h.1 (i + 1)) R := by
      have := hR (i % p) (Nat.mod_lt _ hp)
      rwa [per_mod hper, ← per_mod hper (i % p + 1), Nat.mod_add_mod, per_mod hper] at this
    have e1 := vecMul_vv (h.2 i) (hm _) hR' (ml_mem hm hμ i)
    have m2 := ml_mem hm hμ (i + p)
    rw [hper] at m2
    have e2 := vecMul_vv (h.2 i) (hm _) hR' m2
    rw [ih, e1, hb i ih] at e2
    have hne : (kf (h.1 (i + 1)) : ℝ) * bb (ml h μ i) ≠ 0 :=
      (mul_pos (by exact_mod_cast kf_pos) bb_pos).ne'
    have e3 := smul_right_injective _ hne e2
    rw [show i + 1 + p = i + p + 1 by ring]
    change vv R (lift (h.1 (i + p + 1)) (ml h μ (i + p))) = vv R (lift (h.1 (i + 1)) (ml h μ i))
    rw [show i + p + 1 = i + 1 + p by ring, hper]
    exact e3.symm

/-- **Theorem 11(c), the bound**, with the means of Proposition 9.2. -/
theorem theorem11c (hp : 1 ≤ p) (hper : ∀ i, h.1 (i + p) = h.1 i) (hm : ∀ i, MinSub (h.1 i).1)
    (hX : ∃ i, (h.1 i).1 ≠ Xs) :
    fc h p < p ∧ ∃ b : ℕ → ℝ, IsIntegral ℤ (2 ^ fc h p * ∏ i ∈ Finset.range p, b i) ∧
      (∀ i, ∃ μ ∈ Law (h.1 i).1, bb μ = b i) ∧ (∃ i < p, b i ≠ 3 / 2) ∧
      lamM ^ p ≤ ∏ i ∈ Finset.range p, b i ∧ ∏ i ∈ Finset.range p, b i ≤ lamP ^ p := by
  obtain ⟨hf, μ, hμ, R, hR, hfix, ⟨M, v, hv, he⟩, -, ⟨i₀, h1, -, h2⟩⟩ := prop92_ml hp hper hm hX
  refine ⟨hf, fun i => bb (ml h μ i), isIntegral_of_vecMul _ hv he,
    fun i => ⟨_, ml_mem hm hμ i, rfl⟩, ⟨i₀, h1, h2⟩, ?_⟩
  refine rate_of_pow (Finset.prod_pos fun i _ => bb_pos) hp fun k => ?_
  have e1 : ∏ i ∈ Finset.range (k * p), bb (ml h μ i) =
      (∏ i ∈ Finset.range p, bb (ml h μ i)) ^ k := by
    have hper' : ∀ k i, bb (ml h μ (k * p + i)) = bb (ml h μ i) := fun k i => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← ih, ← (bb_ml_per hp hper hm hμ hR hfix (k * p + i)).2]; congr 2; ring
    induction k with
    | zero => simp
    | succ k ih =>
      rw [add_mul, one_mul, Finset.prod_range_add, ih, pow_succ]
      congr 1; exact Finset.prod_congr rfl fun i _ => hper' k i
  have e2 : ∏ j ∈ Finset.range (k * p), mb (Palm^[j + 1] (ml h μ (k * p))) =
      ∏ i ∈ Finset.range (k * p), bb (ml h μ i) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    have e3 := Palm_ml hm hμ (k * p - 1 - j + 1) j
    rw [show j + (k * p - 1 - j + 1) = k * p by omega] at e3
    rw [e3]; rfl
  have := eq102 (Law_MX (ml_mem hm hμ (k * p))) (k * p)
  rwa [e2, e1] at this

/-- `2^f (3/2)^p` with `f < p` is not an algebraic integer. -/
lemma not_isIntegral {f p : ℕ} (hf : f < p) : ¬ IsIntegral ℤ ((2 : ℝ) ^ f * (3 / 2) ^ p) := by
  intro hint
  have hq : IsIntegral ℤ (((2 ^ f * (3 / 2) ^ p : ℚ)) : ℝ) := by push_cast; exact hint
  obtain ⟨z, hz⟩ := Rat.exists_int_eq_of_isIntegral hq
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hf
  have h1 : z * 2 ^ (d + 1) = 3 ^ (f + d + 1) := by
    have h2 : ((z * 2 ^ (d + 1) : ℤ) : ℚ) = ((3 ^ (f + d + 1) : ℤ) : ℚ) := by
      push_cast
      rw [hz, div_pow, show (2 : ℚ) ^ (f + d + 1) = 2 ^ f * 2 ^ (d + 1) by rw [← pow_add]; congr 1]
      field_simp
    exact_mod_cast h2
  have h4 := Int.prime_two.dvd_of_dvd_pow (show (2 : ℤ) ∣ 3 ^ (f + d + 1) from
    ⟨z * 2 ^ d, by rw [← h1]; ring⟩)
  omega

lemma rates_eq_val (he : lamM = lamP) : lamM = 3 / 2 ∧ lamP = 3 / 2 := by
  have := rate_bounds
  constructor <;> linarith [this.2.1, this.2.2.1]

/-- **Theorem 11(c), the consequence.** Equal rates exclude every proper minimal `T`-periodic
subshift. -/
theorem no_periodic_of_eq (he : lamM = lamP) (Z : Sh BX) (hm : MinSub Z.1) (hp : 1 ≤ p)
    (hZ : T^[p] Z = Z) : Z.1 = Xs := by
  by_contra hne
  obtain ⟨hf, b, h1, -, -, h2, h3⟩ := theorem11c (h := cyc Z p hp hZ) hp (cyc_add hp hZ)
    (minSub_cyc hp hZ hm) ⟨0, hne⟩
  obtain ⟨e1, e2⟩ := rates_eq_val he
  rw [e1] at h2; rw [e2] at h3
  rw [le_antisymm h3 h2] at h1
  exact not_isIntegral hf h1

/-- Equal rates exclude LR points and finite cycles (9.4). -/
theorem no_LR_of_eq (he : lamM = lamP) : ¬ T7i ∧ ¬ T7ii ∧ ¬ T7iii ∧ ¬ T7iv := by
  have h4 : ¬ T7iv := fun ⟨Z, p, hp, hm, _, hne, hZ⟩ => hne (no_periodic_of_eq he Z hm hp hZ)
  exact ⟨fun h => h4 ((theorem7.out 1 4).1 h), fun h => h4 ((theorem7.out 2 4).1 h),
    fun h => h4 ((theorem7.out 3 4).1 h), h4⟩

/-! ### Conditions for equal rates -/

/-- The rates are equal if and only if `log(ℓ₊(n)/ℓ₋(n)) = o(n)`. -/
theorem rates_eq_iff : lamM = lamP ↔
    Tendsto (fun n : ℕ => Real.log ((lp n : ℝ) / lm n) / n) atTop (𝓝 0) := by
  have hb := rate_bounds
  have h1 : ∀ n, (0 : ℝ) < lm n := fun n => by exact_mod_cast one_le_lm n
  have h2 : ∀ n, (0 : ℝ) < lp n := fun n => by exact_mod_cast one_le_lp n
  have key : Tendsto (fun n : ℕ => Real.log ((lp n : ℝ) / lm n) / n) atTop
      (𝓝 (Real.log lamP - Real.log lamM)) := by
    have a1 := tendsto_lp.log (show lamP ≠ 0 by intro h; rw [h] at hb; norm_num at hb)
    have a2 := tendsto_lm.log (show lamM ≠ 0 by intro h; rw [h] at hb; norm_num at hb)
    refine (a1.sub a2).congr fun n => ?_
    rw [Real.log_rpow (h2 n), Real.log_rpow (h1 n), Real.log_div (h2 n).ne' (h1 n).ne']; ring
  constructor
  · intro he; rwa [he, sub_self] at key
  · intro h
    have := sub_eq_zero.1 (tendsto_nhds_unique key h)
    exact (Real.log_injOn_pos (show (0 : ℝ) < lamP by linarith [hb.2.2.1])
      (show (0 : ℝ) < lamM by linarith [hb.1]) this).symm

/-- `(Σ)`: the series `∑ ℓ₋(n)/ℓ₊(n)` diverges. -/
def Sig : Prop := ¬ Summable fun n : ℕ => (lm n : ℝ) / lp n

/-- `(Σ)` implies equal rates. -/
theorem rates_eq_of_sigma (h : Sig) : lamM = lamP := by
  have hb := rate_bounds
  by_contra hne
  have hlt : lamM < lamP := lt_of_le_of_ne (by linarith [hb.2.1, hb.2.2.1]) hne
  refine h (Summable.of_nonneg_of_le (fun n => by positivity) ratio_le ?_)
  exact (summable_geometric_of_lt_one (div_nonneg (by linarith [hb.1]) (by linarith [hb.2.2.1]))
    ((div_lt_one (by linarith [hb.2.2.1])).2 hlt)).mul_left 3

/-- A bounded ratio implies `(Σ)`. -/
theorem sigma_of_bounded {C : ℝ} (hC : ∀ n, (lp n : ℝ) ≤ C * lm n) : Sig := by
  intro h
  have h1 := h.tendsto_atTop_zero
  have h2 : ∀ n, (0 : ℝ) < lp n := fun n => by exact_mod_cast one_le_lp n
  have hC0 : 0 < C := by have := hC 0; rw [lp_zero, lm_zero] at this; norm_num at this; linarith
  have := ge_of_tendsto' h1 fun n => show 1 / C ≤ (lm n : ℝ) / lp n by
    rw [div_le_div_iff₀ hC0 (h2 n)]; linarith [hC n]
  have : 0 < 1 / C := by positivity
  linarith

end Ray
end DZ
end Kol
