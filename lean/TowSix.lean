import TowFive

/-! # One ray of the Kolakoski recursion: Theorem 6

`results/measures/one-ray`, Section 5: the mean square bias `Um n` = U_n under the label law, and the constant
`a` = a_* of Theorem 5. -/

namespace Kol.Tow
open Kol.DZ hiding lp
open Kol.DZ.Ray Kol.OM Filter Topology MeasureTheory

/-- Length times squared bias. -/
noncomputable def sqb (w : List Bool) : ℝ := (d w : ℝ) ^ 2 / w.length

/-- U_n: the mean square bias of a type of age n under the label law. -/
noncomputable def Um (n : ℕ) : ℝ := ES n sqb / (2 * 3 ^ n)

lemma sqb_eq (w : List Bool) : sqb w = w.length * bias w ^ 2 := by
  rw [sqb, bias]
  by_cases h : (w.length : ℝ) = 0
  · simp [h]
  · field_simp

lemma sqb_nonneg (w : List Bool) : 0 ≤ sqb w := by unfold sqb; positivity

lemma Um_nonneg (n : ℕ) : 0 ≤ Um n := by
  refine div_nonneg ?_ (by positivity)
  have := ES_mono (n := n) (F := fun _ => 0) (G := sqb) fun _ _ _ => sqb_nonneg _
  rwa [ES_const, mul_zero] at this

lemma Um_Dsq (n : ℕ) : Um n = Dsq n / 2 ^ (n + 1) := by
  have e : Dsq n = ((3 / 2 : ℝ) ^ n)⁻¹ * ES n sqb := by
    rw [Dsq, ← ES_mul]
    exact ES_congr fun c ts _ => by rw [sqb_eq, bias, div_pow, div_pow, sq_abs]; ring
  rw [e, Um, div_pow, pow_succ]; field_simp

theorem Um_zero : Um 0 = 1 := by simp [Um, ES, Sg, W, sqb, d]

lemma sqb_app {u v : List Bool} (hu : 1 ≤ u.length) (hv : 1 ≤ v.length) : sqb (u ++ v) ≤ sqb u + sqb v := by
  have p1 : (0 : ℝ) < u.length := by exact_mod_cast hu
  have p2 : (0 : ℝ) < v.length := by exact_mod_cast hv
  rw [sqb, sqb, sqb, d_append, List.length_append]; push_cast
  rw [div_add_div _ _ p1.ne' p2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ((d u : ℝ) * v.length - d v * u.length)]

/-- **Theorem 6, monotonicity.** -/
theorem Um_anti : Antitone Um := antitone_nat_of_succ_le fun n => by
  have h2 : ∀ t, Sg n (fun ts => sqb (W true (t :: ts))) ≤ 2 * Sg n (fun ts => sqb (W t ts)) := fun t => by
    calc _ ≤ Sg n (fun ts => sqb (W t ts) + sqb (W t (Bf [t] ts))) :=
          Sg_mono fun ts _ => by rw [W_true]; exact sqb_app (W_pos _ _) (W_pos _ _)
      _ = _ := by rw [Sg_add, Sg_Bf n [t] (fun ts => sqb (W t ts))]; ring
  have h1 : ∀ t, Sg n (fun ts => sqb (W false (t :: ts))) = Sg n (fun ts => sqb (W t ts)) := fun t =>
    Sg_congr fun ts _ => by rw [W_false]
  have key : ES (n + 1) sqb ≤ 3 * ES n sqb := by
    have a1 := h2 true
    have a2 := h2 false
    have a3 := h1 true
    have a4 := h1 false
    simp only [ES, Sg]
    linarith
  rw [Um, Um, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
  nlinarith [show (0 : ℝ) < 3 ^ n by positivity]

/-- U_∞. -/
noncomputable def Ui : ℝ := ⨅ n, Um n

theorem Um_lim : Tendsto Um atTop (𝓝 Ui) :=
  tendsto_atTop_ciInf Um_anti ⟨0, by rintro _ ⟨n, rfl⟩; exact Um_nonneg n⟩

lemma Ui_nonneg : 0 ≤ Ui := le_ciInf Um_nonneg

/-- **Formula (10).** -/
theorem ten (n : ℕ) : ((n : ℝ) + 1) * Um n / 18 ≤ Ray.Ent (n + 1) / 2 ^ (n + 1 + 1) ∧
    Ray.Ent (n + 1) / 2 ^ (n + 1 + 1) ≤ Real.log (Ray.lp (n + 1) / (3 / 2) ^ (n + 1)) := by
  refine ⟨?_, Ent_le (n + 1)⟩
  have h : ((n : ℝ) + 1) * Um n ≤ ∑ k ∈ Finset.range (n + 1), Dsq k / 2 ^ (k + 1) := by
    calc ((n : ℝ) + 1) * Um n = ∑ _k ∈ Finset.range (n + 1), Um n := by simp
      _ ≤ _ := Finset.sum_le_sum fun k hk => by
          rw [← Um_Dsq]; exact Um_anti (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  linarith [sum_Dsq (n + 1)]

/-- **Theorem 6(b), first statement.** -/
theorem six_b (h : lamP = 3 / 2) : Ui = 0 := by
  have h1 : Tendsto (fun n : ℕ => 18 * (Real.log ((Ray.lp n : ℝ) ^ (n : ℝ)⁻¹) - Real.log (3 / 2)))
      atTop (𝓝 0) := by
    have := ((tendsto_lp.log (by rw [h]; norm_num)).sub_const (Real.log (3 / 2))).const_mul 18
    rwa [h, sub_self, mul_zero] at this
  refine tendsto_nhds_unique Um_lim (squeeze_zero Um_nonneg (fun n => ?_) ((tendsto_add_atTop_iff_nat 1).2 h1))
  have h3 := (ten n).1.trans (ten n).2
  have h0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [Real.log_div (lp_pos _).ne' (by positivity), Real.log_pow] at h3
  rw [Real.log_rpow (lp_pos _)]
  refine le_of_mul_le_mul_left ?_ h0
  calc ((n + 1 : ℕ) : ℝ) * Um n = 18 * (((n : ℝ) + 1) * Um n / 18) := by push_cast; ring
    _ ≤ 18 * (Real.log (Ray.lp (n + 1)) - ((n + 1 : ℕ) : ℝ) * Real.log (3 / 2)) := by linarith
    _ = _ := by field_simp

/-! ### Comparison of means -/

/-- The mean square bias of the full rows under the length law. -/
noncomputable def Em (n : ℕ) : ℝ := ∫ v, db n v ^ 2 ∂nm

/-- **Formula (12).** -/
theorem twelve (n : ℕ) : Um (n + 1) = 2 / 3 * Em (n + 1) + 1 / 3 * Um n := by
  have hd : DepN n fun v => db (n + 1) v ^ 2 := fun v w e => by
    beta_reduce
    by_cases h : v n = w n
    · rw [db_dep (n + 1) v w fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        exacts [e i hi, h]]
    · have : db (n + 1) v = -db (n + 1) w := by
        rw [← db_flp]
        exact db_dep (n + 1) v (flp n w) fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · rw [e i hi]; exact (flp_agr n w i hi).symm
          · rw [flp_self]; cases h1 : v i <;> cases h2 : w i <;> simp_all
      rw [this, neg_sq]
  have e1 : Em (n + 1) = (2 * (3 / 2) ^ n)⁻¹ * ∫ v, sqb (W true (us 0 v (n + 1))) ∂fm := by
    rw [Em, int_nm hd, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    beta_reduce
    rw [sqb_eq, ← Wt_bits, lr, div_eq_inv_mul, mul_assoc]; rfl
  have e2 := int_us (n + 1) fun ts => sqb (W true ts)
  have e3 : ES (n + 1) sqb = Sg (n + 1) (fun ts => sqb (W true ts)) + ES n sqb := by
    rw [ES]; congr 1
  rw [e1, Um, Um, e3, ← e2, div_pow, pow_succ, pow_succ]
  generalize ∫ v, sqb (W true (us 0 v (n + 1))) ∂fm = x
  field_simp

theorem Em_lim : Tendsto Em atTop (𝓝 Ui) := by
  have h := (((tendsto_add_atTop_iff_nat 1).2 Um_lim).sub (Um_lim.const_mul (1 / 3))).const_mul (3 / 2)
  rw [show 3 / 2 * (Ui - 1 / 3 * Ui) = Ui by ring] at h
  refine (tendsto_add_atTop_iff_nat 1).1 (h.congr fun n => ?_)
  rw [twelve]; ring

/-! ### The constant a -/

/-- The property of Theorem 5 that defines a_*. -/
def IsA (a : ℝ) : Prop := 0 ≤ a ∧ a ≤ 1 ∧ ∀ᵐ v ∂nm,
  limsup (fun n => db n v) atTop = a ∧ liminf (fun n => db n v) atTop = -a

theorem isA_exists : ∃ a, IsA a := theorem_five

theorem isA_unique {a a' : ℝ} (h : IsA a) (h' : IsA a') : a = a' := by
  obtain ⟨v, h1, h2⟩ := (h.2.2.and h'.2.2).exists
  exact h1.1.symm.trans h2.1

/-- a_*. -/
noncomputable def as : ℝ := isA_exists.choose
lemma as_isA : IsA as := isA_exists.choose_spec

lemma as_ub {ε : ℝ} (hε : 0 < ε) : ∀ᵐ v ∂nm, ∀ᶠ n in atTop, |db n v| < as + ε := by
  filter_upwards [as_isA.2.2] with v hv
  have h1 := eventually_lt_of_limsup_lt (show limsup (fun n => db n v) atTop < as + ε by linarith [hv.1])
    (isBoundedUnder_of ⟨1, fun n => (abs_le.1 (db_abs n v)).2⟩)
  have h2 := eventually_lt_of_lt_liminf (show -(as + ε) < liminf (fun n => db n v) atTop by linarith [hv.2])
    (isBoundedUnder_of ⟨-1, fun n => (abs_le.1 (db_abs n v)).1⟩)
  filter_upwards [h1, h2] with n h3 h4
  exact abs_lt.2 ⟨h4, h3⟩

/-- a_* = 0 means that almost every ray has d_r → 0. -/
theorem as_zero_iff : as = 0 ↔ ∀ᵐ v ∂nm, Tendsto (fun n => db n v) atTop (𝓝 0) := by
  constructor
  · intro h
    filter_upwards [as_isA.2.2] with v hv
    refine tendsto_of_liminf_eq_limsup (by rw [hv.2, h, neg_zero]) (hv.1.trans h)
      (isBoundedUnder_of ⟨1, fun n => (abs_le.1 (db_abs n v)).2⟩)
      (isBoundedUnder_of ⟨-1, fun n => (abs_le.1 (db_abs n v)).1⟩)
  · intro h
    obtain ⟨v, h1, h2⟩ := (h.and as_isA.2.2).exists
    exact h2.1.symm.trans h1.limsup_eq

/-- **Theorem 6, the inequality a_*² ≥ U_∞.** -/
theorem as_sq : Ui ≤ as ^ 2 := by
  have h0 := as_isA.1
  have key : ∀ ε : ℝ, 0 < ε → Ui ≤ (as + ε) ^ 2 := fun ε hε => by
    have hm : ∀ n, Measurable fun v => max (db n v ^ 2) ((as + ε) ^ 2) := fun n =>
      ((measurable_db n).pow_const 2).max measurable_const
    have hb : ∀ n v, |max (db n v ^ 2) ((as + ε) ^ 2)| ≤ max 1 ((as + ε) ^ 2) := fun n v => by
      rw [abs_of_nonneg (le_max_of_le_left (sq_nonneg _))]
      refine max_le_max ?_ le_rfl
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (db_abs n v)
    have h1 : Tendsto (fun n => ∫ v, max (db n v ^ 2) ((as + ε) ^ 2) ∂nm) atTop
        (𝓝 (∫ _v, (as + ε) ^ 2 ∂nm)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => max 1 ((as + ε) ^ 2))
        (fun n => (hm n).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ (hb n)) ?_
      filter_upwards [as_ub hε] with v hv
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hv] with n hn
      rw [max_eq_right]
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hn.le 2
    rw [integral_const, probReal_univ, one_smul] at h1
    refine le_of_tendsto_of_tendsto' Em_lim h1 fun n => ?_
    refine integral_mono (Integrable.of_bound ((measurable_db n).pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun v => ?_)) (Integrable.of_bound (hm n).aestronglyMeasurable _ (ae_of_all _ (hb n)))
      fun v => le_max_left _ _
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (db_abs n v)
  have h2 : Tendsto (fun ε : ℝ => (as + ε) ^ 2) (𝓝[>] 0) (𝓝 (as ^ 2)) := by
    have : Continuous fun ε : ℝ => (as + ε) ^ 2 := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [add_zero] at this
  exact ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun ε hε => key ε hε)

/-- a_* = 0 gives U_∞ = 0. -/
theorem Ui_of_as (h : as = 0) : Ui = 0 := le_antisymm (by have := as_sq; rwa [h, zero_pow two_ne_zero] at this) Ui_nonneg

/-! ### Growth -/

lemma lr_eq (n : ℕ) (v : R) : lr n v = LL (n + 1) v / (2 * (3 / 2) ^ n) := rfl

/-- **Formula (11).** -/
theorem eleven (n : ℕ) (v : R) : lr (n + 1) v / lr n v = 1 + db (n + 1) v / 3 := by
  have := ratio (n + 1) v
  have h0 := (LL_real_pos (n + 1) v).ne'
  rw [div_eq_iff h0] at this
  rw [lr_eq, lr_eq, show n + 1 + 1 = n + 2 from rfl, this, pow_succ]; field_simp

/-- The reciprocal of the density of a ray converges. -/
theorem inv_conv : ∀ᵐ v ∂nm, ∃ c, Tendsto (fun n => (lr n v)⁻¹) atTop (𝓝 c) := by
  refine mart_conv_nonneg 0 (fun n v w e => ?_) (fun n v => (inv_pos.2 (lr_pos n v)).le) fun n v => ?_
  · rw [Nat.zero_add] at e; rw [lr_dep n v w e]
  · have a1 := (LL_real_pos (n + 2) v).ne'
    have a2 := (LL_real_pos (n + 2) (flp n v)).ne'
    have a3 := (LL_real_pos (n + 1) v).ne'
    rw [Nat.zero_add, lr_eq, lr_eq, lr_eq, show n + 1 + 1 = n + 2 from rfl, pow_succ]
    field_simp; ring

/-- **The dichotomy on a ray**: d_r → 0, or L_r/q^r → ∞. -/
theorem ray_alt : ∀ᵐ v ∂nm, Tendsto (fun n => db n v) atTop (𝓝 0) ∨ Tendsto (fun n => lr n v) atTop atTop := by
  filter_upwards [inv_conv] with v ⟨c, hc⟩
  have hp : ∀ n, 0 < (lr n v)⁻¹ := fun n => inv_pos.2 (lr_pos n v)
  by_cases h0 : c = 0
  · right
    subst h0
    have := (tendsto_nhdsWithin_iff.2 ⟨hc, Eventually.of_forall hp⟩).inv_tendsto_nhdsGT_zero
    exact this.congr fun n => inv_inv _
  · left
    have h1 := hc.div ((tendsto_add_atTop_iff_nat 1).2 hc) h0
    rw [div_self h0] at h1
    have h2 := (h1.sub_const 1).const_mul 3
    rw [sub_self, mul_zero] at h2
    refine (tendsto_add_atTop_iff_nat 1).1 (h2.congr fun n => ?_)
    have := eleven n v
    simp only [Pi.div_apply]
    rw [inv_div_inv, this]; ring

/-- **Theorem 6(d), rays.** -/
theorem six_d (h : 0 < as) : ∀ᵐ v ∂nm, Tendsto (fun n => (LL n v : ℝ) / (3 / 2) ^ n) atTop atTop := by
  filter_upwards [ray_alt, as_isA.2.2] with v h1 h2
  rcases h1 with h1 | h1
  · exact absurd (h2.1.symm.trans h1.limsup_eq) h.ne'
  · refine (tendsto_add_atTop_iff_nat 1).1 ?_
    refine (h1.const_mul_atTop (show (0 : ℝ) < 4 / 3 by norm_num)).congr fun n => ?_
    rw [lr_eq, pow_succ]; field_simp; ring

/-- **Theorem 6(d), extremes.** -/
theorem six_d_unbounded (h : 0 < as) : ¬ BddAbove (Set.range fun n => (Ray.lp n : ℝ) / (3 / 2) ^ n) := by
  rintro ⟨C, hC⟩
  obtain ⟨v, hv⟩ := (six_d h).exists
  obtain ⟨n, hn⟩ := (hv.eventually_gt_atTop C).exists
  have h1 : (LL n v : ℝ) / (3 / 2) ^ n ≤ Ray.lp n / (3 / 2) ^ n := by
    gcongr; exact LL_le_lp n v
  exact absurd (h1.trans (hC ⟨n, rfl⟩)) (not_le.2 hn)

/-- **Theorem 6(a)**: bounded extremes give absolute continuity. -/
theorem six_a_ac (h : BddAbove (Set.range fun n => (Ray.lp n : ℝ) / (3 / 2) ^ n)) : nm ≪ fm := by
  rcases ray_dich with h1 | h1
  · exact h1.1
  exfalso
  obtain ⟨C, hC⟩ := h
  have hb : ∀ n v, ‖lr n v‖ ≤ 3 / 4 * C := fun n v => by
    rw [Real.norm_eq_abs, abs_of_pos (lr_pos n v)]
    have h1 : (LL (n + 1) v : ℝ) / (3 / 2) ^ (n + 1) ≤ C := by
      refine le_trans (b := (Ray.lp (n + 1) : ℝ) / (3 / 2) ^ (n + 1)) ?_ (hC ⟨n + 1, rfl⟩)
      gcongr; exact LL_le_lp _ v
    calc lr n v = 3 / 4 * ((LL (n + 1) v : ℝ) / (3 / 2) ^ (n + 1)) := by
          rw [lr_eq, pow_succ]; field_simp; ring
      _ ≤ _ := by gcongr
  have h2 := tendsto_integral_of_dominated_convergence (fun _ => 3 / 4 * C)
    (fun n => ((lr_dep n).measurable.mono (Fil.le n) le_rfl).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hb n)) (lr_tendsto_zero h1)
  have h3 : ∀ n, ∫ v, lr n v ∂fm = 1 := fun n => by
    have := nm_Fil_real (n := n) (S := Set.univ) MeasurableSet.univ
    rwa [setIntegral_univ, probReal_univ] at this
  simp only [h3, integral_zero] at h2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

/-- **Theorem 6(a)**: absolute continuity gives a_* = 0. -/
theorem six_a (h : nm ≪ fm) : as = 0 := by
  rw [as_zero_iff]
  filter_upwards [ray_alt, h (lr_tendsto_density h)] with v h1 h2
  exact h1.resolve_right fun h3 => not_tendsto_nhds_of_tendsto_atTop h3 _ h2

/-- **Theorem 6(a)**: with absolute continuity the biases tend to 0 on fair-almost every ray as well. -/
theorem six_a_fair (h : nm ≪ fm) : ∀ᵐ v ∂fm, Tendsto (fun n => db n v) atTop (𝓝 0) := by
  rcases ray_dich with h1 | h1
  · exact h1.2 (as_zero_iff.1 (six_a h))
  · have := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular h h1
    exact absurd this (IsProbabilityMeasure.ne_zero nm)

/-- Under (FR), hence under (UB), a_* = 0. -/
theorem as_of_FR (h : FR) : as = 0 := as_zero_iff.2 (ae_of_all _ h)

end Kol.Tow
