import TowFour

/-! # One ray of the Kolakoski recursion: Theorem 5

`results/measures/one-ray`, 4.4. A zero–one law for the length law `nm` = ν̃ on rays, and the two constants. -/

namespace Kol.Tow
open Kol.DZ hiding lp
open Kol.DZ.Ray Kol.OM Filter Topology MeasureTheory
open scoped ENNReal

/-! ### The zero–one law -/

lemma ae_put {P : R → Prop} (h : ∀ᵐ v ∂nm, P v) (j : ℕ) : ∀ᵐ y ∂nm, P (put j y) := by
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null h
  rw [← nm_stat, Sys_apply _ _ h2, add_eq_zero, tsum_eq_zero_iff] at h3
  exact measure_mono_null (show {y | P (put j y)}ᶜ ⊆ put j ⁻¹' N from fun y hy => h1 hy) ((mul_eq_zero.1 (h3.1 j)).resolve_left (pL_ne j))

/-- **Zero–one law.** A set of rays that does not see the passage to the next double descendant and does not
see the reflection has mass 0 or 1. -/
theorem zero_one {A : Set R} (hA : MeasurableSet A) (h1 : ∀ j, ∀ᵐ y ∂nm, put j y ∈ A ↔ y ∈ A)
    (h2 : ∀ v, rho v ∈ A ↔ v ∈ A) : nm A = 0 ∨ nm A = 1 := by
  by_cases h0 : nm A = 0
  · exact Or.inl h0
  right
  have hs : Sys pL (nm.restrict A) = nm.restrict A := by
    refine Measure.ext fun S hS => ?_
    have e : ∀ (j : ℕ) (T : Set R), nm (put j ⁻¹' T ∩ A) = nm (put j ⁻¹' (T ∩ A)) := fun j T => by
      refine measure_congr ?_
      filter_upwards [h1 j] with y hy
      exact ⟨fun h => ⟨h.1, hy.2 h.2⟩, fun h => ⟨h.1, hy.1 h.2⟩⟩
    have e2 : rho ⁻¹' S ∩ A = rho ⁻¹' (S ∩ A) := by
      ext v; exact and_congr_right fun _ => (h2 v).symm
    have m1 : ∀ j, MeasurableSet (put j ⁻¹' S) := fun j => (continuous_put j).measurable hS
    have m2 : ∀ j, MeasurableSet (put j ⁻¹' (rho ⁻¹' S)) := fun j =>
      (continuous_put j).measurable (continuous_rho.measurable hS)
    rw [Sys_apply _ _ hS, Measure.restrict_apply hS]
    simp only [Measure.restrict_apply (m1 _), Measure.restrict_apply (m2 _), e, e2]
    rw [← Sys_apply _ _ (hS.inter hA), nm_stat]
  have hp : IsProbabilityMeasure ((nm A)⁻¹ • nm.restrict A) := ⟨by
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩
  have hu := Sys_unique (show Sys pL ((nm A)⁻¹ • nm.restrict A) = (nm A)⁻¹ • nm.restrict A by
    rw [Sys_smul, hs]) nm_stat
  have := congrArg (fun μ : Measure R => μ Aᶜ) hu
  simp only [smul_apply, Measure.restrict_apply hA.compl, Set.compl_inter_self, measure_empty,
    smul_zero] at this
  exact (prob_compl_eq_zero_iff hA).1 this.symm

/-- A function of rays that does not see these changes is almost surely constant. -/
theorem ae_const {f : R → ℝ} (hf : Measurable f) (h1 : ∀ j, ∀ᵐ y ∂nm, f (put j y) = f y)
    (h2 : ∀ v, f (rho v) = f v) : ∃ a, ∀ᵐ v ∂nm, f v = a := by
  refine exists_eventuallyEq_const_of_forall_separating (l := ae nm) (f := f) MeasurableSet fun U hU => ?_
  · have hA : MeasurableSet (f ⁻¹' U) := hf hU
    rcases zero_one hA (fun j => by
      filter_upwards [h1 j] with y hy
      rw [Set.mem_preimage, Set.mem_preimage, hy]) (fun v => by
        rw [Set.mem_preimage, Set.mem_preimage, h2]) with h | h
    · right; exact measure_eq_zero_iff_ae_notMem.1 h
    · left; exact (mem_ae_iff_prob_eq_one hA).2 h

/-! ### The bias of the next double descendant -/

lemma put_apply (j i : ℕ) (y : R) : put j y (j + 1 + i) = y i := by
  have := congrFun (tl_put j y) i
  rw [tl_iter_apply] at this
  rw [← this]; congr 1; omega

lemma put_flp (j n : ℕ) (y : R) : put j (flp n y) = flp (j + 1 + n) (put j y) := by
  funext i
  rcases lt_or_ge i (j + 1) with h | h
  · have e : put j (flp n y) i = put j y i := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · rw [(beg_put j _).1 i h, (beg_put j _).1 i h]
      · rw [(beg_put i _).2, (beg_put i _).2]
    rw [e]; exact (flp_agr (j + 1 + n) (put j y) i (by omega)).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [put_apply]
    by_cases hk : k = n
    · subst hk; rw [flp_self, flp_self, put_apply]
    · rw [show flp n y k = y k by simp [flp, hk], show flp (j + 1 + n) (put j y) (j + 1 + k) =
        put j y (j + 1 + k) by simp [flp, hk], put_apply]

lemma us_put (j : ℕ) (y : R) (r : ℕ) : us (j + 1) (put j y) r = us 0 y r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [us, us, ih, put_apply, Nat.zero_add]

/-- The row r of the ray y is a prefix of the row j+1+r of the ray `put j y`. -/
lemma Jr_put (j : ℕ) (y : R) (r : ℕ) : Jr (j + 1) 1 (put j y) r = Wt y r := by
  have e : (Wt (put j y) (j + 1)).take 1 = [true] := by
    rw [show Wt (put j y) (j + 1) = E (put j y j) (Wt (put j y) j) from rfl, (beg_put j y).2]
    obtain ⟨a, u, hu⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.1 (one_le_Wt (put j y) j))
    rw [hu]; cases a <;> rfl
  rw [Jr, e, us_put, Wt_bits]; rfl

lemma len_put (j : ℕ) (y : R) (r : ℕ) : LL r y ≤ LL (j + 1 + r) (put j y) := by
  have := (Jr_prefix (j + 1) 1 (put j y) r).length_le
  rwa [Jr_put] at this

/-- The first letter 2 of the row j+1 keeps a positive share of all later rows. -/
lemma quot_conv (j : ℕ) : ∀ᵐ y ∂nm, ∃ c, Tendsto (fun r => (LL (j + 1 + r) (put j y) : ℝ) / LL r y) atTop (𝓝 c) := by
  have := mart_conv_nonneg (f := fun n y => (LL (j + 1 + (n + 1)) (put j y) : ℝ) / LL (n + 1) y) 0
    (fun n v w e => ?_) (fun n v => by positivity) fun n v => ?_
  · filter_upwards [this] with y ⟨c, hc⟩
    exact ⟨c, (tendsto_add_atTop_iff_nat 1).1 hc⟩
  · rw [Nat.zero_add] at e
    have : LL (j + 1 + (n + 1)) (put j v) = LL (j + 1 + (n + 1)) (put j w) := by
      refine LL_succ_congr (n := j + 1 + n) fun i hi => ?_
      rcases lt_or_ge i (j + 1) with h | h
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
        · rw [(beg_put j _).1 i h, (beg_put j _).1 i h]
        · rw [(beg_put i _).2, (beg_put i _).2]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [put_apply, put_apply]; exact e k (by omega)
    beta_reduce
    rw [this, LL_succ_congr e]
  · rw [Nat.zero_add]
    rw [show n + 1 + 1 = n + 2 from rfl, mul_div_cancel₀ _ (LL_pos _ _).ne',
      mul_div_cancel₀ _ (LL_pos _ _).ne', mul_assoc, mul_div_cancel₀ _ (LL_pos _ _).ne', put_flp]
    exact_mod_cast LL_flp (j + 1 + n) (put j v)

/-- **The biases of a ray and of its next double descendant approach each other.** -/
theorem db_put (j : ℕ) : ∀ᵐ y ∂nm, Tendsto (fun r => db r y - db (j + 1 + r) (put j y)) atTop (𝓝 0) := by
  filter_upwards [quot_conv j, ae_put theorem_four j] with y ⟨c, hc⟩ h4
  have h5 := ((tendsto_add_atTop_iff_nat (j + 1)).2 h4).mul hc
  rw [zero_mul] at h5
  refine squeeze_zero_norm (fun r => ?_) h5
  rw [Real.norm_eq_abs]
  have p1 := LL_real_pos r y
  have p2 := LL_real_pos (j + 1 + r) (put j y)
  have e : de (j + 1 + r) (LL r y) (put j y) = LL r y * (db r y - db (j + 1 + r) (put j y)) := by
    have e1 : (Wt (put j y) (j + 1 + r)).take (LL r y) = Wt y r := by
      have := List.prefix_iff_eq_take.1 (Jr_prefix (j + 1) 1 (put j y) r)
      rw [Jr_put] at this; exact this.symm
    have e2 : (LL r y : ℝ) * db r y = d (Wt y r) := mul_div_cancel₀ _ p1.ne'
    rw [de, e1, mul_sub, e2]
  have h6 : |de (j + 1 + r) (LL r y) (put j y)| ≤ CC (j + 1 + r) (put j y) * LL (j + 1 + r) (put j y) := by
    rw [CC, div_mul_cancel₀ _ p2.ne']
    exact Finset.le_sup' (fun z => |de (j + 1 + r) z (put j y)|)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (len_put j y r)))
  rw [e, abs_mul, abs_of_pos p1] at h6
  rw [Nat.add_comm r (j + 1), ← mul_div_assoc, le_div_iff₀ p1, mul_comm]; exact h6

lemma db_rho (n : ℕ) (v : R) : db n (rho v) = db n v := by
  have h1 := ratio n (rho v)
  have h2 := ratio n v
  rw [LL_rho, LL_rho, h2] at h1; linarith

lemma db_dep (n : ℕ) : DepN n (db n) := fun v w e => by
  rw [db, db, DZ.Wt_congr e]

lemma db_flp (n : ℕ) (v : R) : db (n + 1) (flp n v) = -db (n + 1) v := by
  have e : Wt (flp n v) (n + 1) = (Wt v (n + 1)).map (!·) := by
    rw [show Wt (flp n v) (n + 1) = E (flp n v n) (Wt (flp n v) n) from rfl, flp_self,
      DZ.Wt_congr (flp_agr n v), DZ.Ray.E_not']; rfl
  rw [db, db, bias, bias, e, DZ.Ray.d_not, List.length_map]; push_cast; ring

/-! ### Upper limits -/

lemma limsup_le_of_sub {u w : ℕ → ℝ} {K : ℝ} (hw : ∀ n, |w n| ≤ K) (hu : ∀ n, |u n| ≤ K)
    (h : Tendsto (fun n => u n - w n) atTop (𝓝 0)) : limsup u atTop ≤ limsup w atTop := by
  have b1 : IsBoundedUnder (· ≤ ·) atTop w := isBoundedUnder_of ⟨K, fun n => (abs_le.1 (hw n)).2⟩
  have b2 : IsCoboundedUnder (· ≤ ·) atTop u :=
    (isBoundedUnder_of (r := (· ≥ ·)) ⟨-K, fun n => (abs_le.1 (hu n)).1⟩).isCoboundedUnder_le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine limsup_le_of_le b2 ?_
  filter_upwards [(tendsto_order.1 h).2 (ε / 2) (by linarith),
    eventually_lt_of_limsup_lt (show limsup w atTop < limsup w atTop + ε / 2 by linarith) b1] with n h1 h2
  linarith

lemma limsup_eq_of_sub {u w : ℕ → ℝ} {K : ℝ} (hw : ∀ n, |w n| ≤ K) (hu : ∀ n, |u n| ≤ K)
    (h : Tendsto (fun n => u n - w n) atTop (𝓝 0)) : limsup u atTop = limsup w atTop :=
  le_antisymm (limsup_le_of_sub hw hu h) (limsup_le_of_sub hu hw (by simpa using h.neg))

lemma limsup_shift (u : ℕ → ℝ) (N : ℕ) : limsup (fun r => u (N + r)) atTop = limsup u atTop := by
  simp only [Nat.add_comm N]; exact limsup_nat_add u N

lemma liminf_neg_real {u : ℕ → ℝ} (hu : ∀ n, |u n| ≤ 1) :
    liminf u atTop = -limsup (fun n => -u n) atTop := by
  have c1 : IsBoundedUnder (· ≤ ·) atTop fun n => -u n :=
    isBoundedUnder_of ⟨1, fun n => by linarith [(abs_le.1 (hu n)).1]⟩
  have c2 : IsBoundedUnder (· ≥ ·) atTop fun n => -u n :=
    isBoundedUnder_of ⟨-1, fun n => by change -1 ≤ -u n; linarith [(abs_le.1 (hu n)).2]⟩
  have d1 : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨1, fun n => (abs_le.1 (hu n)).2⟩
  have d2 : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨-1, fun n => (abs_le.1 (hu n)).1⟩
  have := (OrderIso.neg ℝ).limsup_apply (f := atTop) (u := fun n => -u n) c1 c2.isCoboundedUnder_le
    (by simp only [OrderIso.neg_apply, neg_neg]; exact d2)
    (by simp only [OrderIso.neg_apply, neg_neg]; exact d1.isCoboundedUnder_ge)
  have e : (OrderIso.neg ℝ) (limsup (fun n => -u n) atTop) = OrderDual.toDual (liminf u atTop) := by
    rw [this]; simp only [OrderIso.neg_apply, neg_neg]; rfl
  exact (OrderDual.toDual.injective e).symm

/-- The upper limit of |d_r|. -/
noncomputable def ul (v : R) : ℝ := limsup (fun n => |db n v|) atTop

lemma measurable_db (n : ℕ) : Measurable (db n) := (db_dep n).measurable.mono (Fil.le n) le_rfl

/-- **The upper limit of |d_r| is a constant**, for almost every ray. -/
theorem ul_const : ∃ a, ∀ᵐ v ∂nm, ul v = a := by
  refine ae_const (Measurable.limsup fun n => (measurable_db n).abs) (fun j => ?_) fun v => ?_
  · filter_upwards [db_put j] with y hy
    have h1 : Tendsto (fun r => |db (j + 1 + r) (put j y)| - |db r y|) atTop (𝓝 0) := by
      have hy' := hy.abs
      rw [abs_zero] at hy'
      refine squeeze_zero_norm (fun r => ?_) hy'
      rw [Real.norm_eq_abs, abs_sub_comm (db r y)]
      exact abs_abs_sub_abs_le_abs_sub _ _
    have h2 := limsup_eq_of_sub (K := 1) (fun n => by rw [abs_abs]; exact db_abs n y)
      (fun n => by rw [abs_abs]; exact db_abs _ (put j y)) h1
    rw [ul, ul, ← h2]
    exact (limsup_shift (fun n => |db n (put j y)|) (j + 1)).symm
  · simp only [ul, db_rho]

/-! ### Both signs occur -/

/-- When |d_{n+1}| exceeds c infinitely often, so does d_{n+1} with a prescribed sign. -/
theorem signs {c : ℝ} (hc : 0 ≤ c) (b : ℝ) (hb : b = 1 ∨ b = -1) :
    ∀ᵐ v ∂nm, (∃ᶠ n in atTop, c < |db (n + 1) v|) → ∃ᶠ n in atTop, c < b * db (n + 1) v := by
  classical
  set A : ℕ → Set R := fun n => {v | c < b * db n v} with hA
  have hAm : ∀ n, MeasurableSet[Fil n] (A n) := fun n => mem_Fil.2 fun v w e => by
    have h := db_dep n v w e
    constructor <;> intro q <;> simpa only [hA, Set.mem_ofPred_eq, h] using q
  set f : ℕ → R → ℝ := fun n v => if c < |db (n + 1) v| then (3 + b * |db (n + 1) v|) / 6 else 0 with hf
  have hb1 : |b| = 1 := by rcases hb with rfl | rfl <;> simp
  have hbb : ∀ n v, -1 ≤ b * |db n v| := fun n v => by
    refine (abs_le.1 ?_).1
    rw [abs_mul, hb1, one_mul, abs_abs]; exact db_abs n v
  have habs : ∀ n v, |db (n + 1) (flp n v)| = |db (n + 1) v| := fun n v => by rw [db_flp, abs_neg]
  have hdf : ∀ n, DepN n (f n) := fun n v w e => by
    have : |db (n + 1) v| = |db (n + 1) w| := by
      by_cases h : v n = w n
      · rw [db_dep (n + 1) v w fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          exacts [e i hi, h]]
      · rw [← habs n w, db_dep (n + 1) v (flp n w) fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · rw [e i hi]; exact (flp_agr n w i hi).symm
          · rw [flp_self]; cases h1 : v i <;> cases h2 : w i <;> simp_all]
    simp only [hf, this]
  have hce : ∀ n, nm[(A (n + 1)).indicator (1 : R → ℝ) | Fil n] =ᵐ[nm] f n := by
    intro n
    have hd1 : DepN (n + 1) ((A (n + 1)).indicator (1 : R → ℝ)) := dep_ind (fun _ _ _ => rfl) (hAm (n + 1))
    refine (ae_eq_condExp_of_forall_setIntegral_eq (Fil.le n) hd1.integrable
      (fun S _ _ => (hdf n).integrable.integrableOn) (fun S hS _ => ?_)
      (hdf n).measurable.stronglyMeasurable.aestronglyMeasurable).symm
    refine step_nm (hdf n) hd1 (fun v => ?_) hS
    have r1 : ∀ v, (LL (n + 2) v : ℝ) = LL (n + 1) v * (3 + db (n + 1) v) / 2 := fun v => by
      have := ratio (n + 1) v
      rw [div_eq_iff (LL_real_pos _ _).ne'] at this; rw [this]; ring
    have r2 : LL (n + 1) (flp n v) = LL (n + 1) v := LL_succ_congr (flp_agr n v)
    have r3 := db_flp n v
    rw [r1 v, r1 (flp n v), r2, r3]
    have i1 : (A (n + 1)).indicator (1 : R → ℝ) v = if c < b * db (n + 1) v then 1 else 0 := rfl
    have i2 : (A (n + 1)).indicator (1 : R → ℝ) (flp n v) = if c < -(b * db (n + 1) v) then 1 else 0 := by
      rw [← mul_neg, ← r3]; rfl
    rw [i1, i2]
    simp only [hf]
    generalize db (n + 1) v = y
    generalize (LL (n + 1) v : ℝ) = L
    rcases hb with rfl | rfl <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      split_ifs <;> first | (exfalso; linarith) | ring
    · rw [abs_of_nonpos hy]
      split_ifs <;> first | (exfalso; linarith) | ring
    · rw [abs_of_nonneg hy]
      split_ifs <;> first | (exfalso; linarith) | ring
    · rw [abs_of_nonpos hy]
      split_ifs <;> first | (exfalso; linarith) | ring
  have key := ae_mem_limsup_atTop_iff nm hAm
  filter_upwards [key, ae_all_iff.2 hce] with v h1 h2 h3
  have h4 : v ∈ limsup A atTop := by
    refine h1.2 ?_
    simp only [h2]
    have h0 : ∀ n, 0 ≤ f n v := fun n => by
      simp only [hf]; split_ifs
      · linarith [hbb (n + 1) v]
      · exact le_rfl
    refine (not_summable_iff_tendsto_nat_atTop_of_nonneg h0).1 fun hs => ?_
    have h5 := (tendsto_order.1 hs.tendsto_atTop_zero).2 (1 / 3) (by norm_num)
    obtain ⟨n, h6, h7⟩ := (h3.and_eventually h5).exists
    simp only [hf] at h7
    rw [ite_eq_left h6] at h7
    linarith [hbb (n + 1) v]
  rw [mem_limsup_iff_frequently_mem] at h4
  rw [frequently_atTop] at h4 ⊢
  intro N
  obtain ⟨m, hm, h5⟩ := h4 (N + 1)
  exact ⟨m - 1, by omega, by rwa [show m - 1 + 1 = m by omega]⟩

lemma lims_of {u : ℕ → ℝ} {a : ℝ} (hu : ∀ n, |u n| ≤ 1) (ha : limsup (fun n => |u n|) atTop = a)
    (h : ∀ q : ℚ, (0 : ℝ) ≤ q → (∃ᶠ n in atTop, (q : ℝ) < |u (n + 1)|) → ∃ᶠ n in atTop, (q : ℝ) < u (n + 1)) :
    limsup u atTop = a := by
  have b1 : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨1, fun n => (abs_le.1 (hu n)).2⟩
  have b2 : IsCoboundedUnder (· ≤ ·) atTop u :=
    (isBoundedUnder_of (r := (· ≥ ·)) ⟨-1, fun n => (abs_le.1 (hu n)).1⟩).isCoboundedUnder_le
  have b3 : IsBoundedUnder (· ≤ ·) atTop fun n => |u n| := isBoundedUnder_of ⟨1, hu⟩
  have b4 : IsCoboundedUnder (· ≤ ·) atTop fun n => |u n| :=
    (isBoundedUnder_of (r := (· ≥ ·)) ⟨0, fun n => abs_nonneg _⟩).isCoboundedUnder_le
  refine le_antisymm (ha ▸ limsup_le_limsup (Eventually.of_forall fun n => le_abs_self _) b2 b3) ?_
  by_contra hc
  rw [not_le] at hc
  have h0 : 0 ≤ limsup u atTop := by
    by_contra h0
    rw [not_le] at h0
    have e1 := eventually_lt_of_limsup_lt h0 b1
    have h1 : ¬ ∃ᶠ n in atTop, ((0 : ℚ) : ℝ) < u (n + 1) := by
      rw [not_frequently]
      filter_upwards [(tendsto_add_atTop_nat 1).eventually e1] with n hn
      rw [Rat.cast_zero]; exact not_lt.2 hn.le
    refine h1 (h 0 (by simp) (Eventually.frequently ?_))
    filter_upwards [(tendsto_add_atTop_nat 1).eventually e1] with n hn
    rw [Rat.cast_zero]; exact abs_pos.2 hn.ne
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hc
  rw [← ha] at h2
  have f1 : ∃ᶠ n in atTop, (q : ℝ) < |u n| := frequently_lt_of_lt_limsup b4 h2
  have f2 : ∃ᶠ n in atTop, (q : ℝ) < |u (n + 1)| := by
    rw [frequently_atTop] at f1 ⊢
    intro N
    obtain ⟨m, hm, h5⟩ := f1 (N + 1)
    exact ⟨m - 1, by omega, by rwa [show m - 1 + 1 = m by omega]⟩
  have f3 := h q (h0.trans h1.le) f2
  have e1 := (tendsto_add_atTop_nat 1).eventually (eventually_lt_of_limsup_lt h1 b1)
  obtain ⟨n, h5, h6⟩ := (f3.and_eventually e1).exists
  exact lt_asymm h5 h6

/-- **Theorem 5.** There is a number `a` in [0,1] such that for almost every ray the upper limit of the biases
of the full rows is `a` and their lower limit is `-a`. -/
theorem theorem_five : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ ∀ᵐ v ∂nm,
    limsup (fun n => db n v) atTop = a ∧ liminf (fun n => db n v) atTop = -a := by
  obtain ⟨a, ha⟩ := ul_const
  have s1 := fun q : ℚ => (show (0 : ℝ) ≤ q → ∀ᵐ v ∂nm, _ from fun h => signs h 1 (Or.inl rfl))
  have s2 := fun q : ℚ => (show (0 : ℝ) ≤ q → ∀ᵐ v ∂nm, _ from fun h => signs h (-1) (Or.inr rfl))
  have main : ∀ᵐ v ∂nm, limsup (fun n => db n v) atTop = a ∧ limsup (fun n => -db n v) atTop = a := by
    filter_upwards [ha, ae_all_iff.2 fun q => eventually_imp_distrib_left.2 (s1 q), ae_all_iff.2 fun q => eventually_imp_distrib_left.2 (s2 q)]
      with v h1 h2 h3
    refine ⟨lims_of (fun n => db_abs n v) h1 fun q hq h => by simpa using h2 q hq h,
      lims_of (fun n => by rw [abs_neg]; exact db_abs n v) (by simp only [abs_neg]; exact h1) fun q hq h => ?_⟩
    simp only [abs_neg] at h
    simpa using h3 q hq h
  have hb : 0 ≤ a ∧ a ≤ 1 := by
    obtain ⟨v, hv⟩ := ha.exists
    rw [← hv]
    have b4 : IsCoboundedUnder (· ≤ ·) atTop fun n => |db n v| :=
      (isBoundedUnder_of (r := (· ≥ ·)) ⟨0, fun n => abs_nonneg _⟩).isCoboundedUnder_le
    exact ⟨le_limsup_of_frequently_le (Eventually.of_forall fun n => abs_nonneg _).frequently
      (isBoundedUnder_of ⟨1, fun n => db_abs n v⟩),
      limsup_le_of_le b4 (Eventually.of_forall fun n => db_abs n v)⟩
  refine ⟨a, hb.1, hb.2, ?_⟩
  filter_upwards [main] with v hv
  refine ⟨hv.1, ?_⟩
  rw [liminf_neg_real (fun n => db_abs n v), hv.2]

end Kol.Tow
