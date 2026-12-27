/-
dekking-zero-one, Theorem 5(c): the finite-stack form of alternative I for quadratic complexity.
-/
import KolakoskiCore.DZKeys

/-!
* `ps s x m`: the number of the first `m` rows of a stack having at least `s²` factors of length
  `s`; `BS s m = B_s(m)`; `bs s = b_s`.
* `theorem5c_lim`: `B_s(m)/m → b_s`, and `b_s` is the least value of `π{p_Y(s) ≥ s²}` over
  stationary subshift laws `π`, i.e. (9.2).
* `theorem5c_I`, `theorem5c_II`: under I, `b_s = 1` for all large `s`; under II, `b_s → 0`.
* `theorem5c`: I is equivalent to (9.3), for any threshold in `(0, 1)`.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-! ### Passing rows -/

open Classical in
/-- The number of the first `m` rows with at least `s²` factors of length `s`. -/
noncomputable def ps (s : ℕ) (x : ℕ → ℤ → Bool) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun i => s ^ 2 ≤ px (x i) s).card

/-- `B_s(m)`: the least number of passing rows in a stack of `m` rows. -/
noncomputable def BS (s m : ℕ) : ℕ := sInf {k | ∃ x, Stk m x ∧ k = ps s x m}

lemma ps_le (s : ℕ) (x : ℕ → ℤ → Bool) (m : ℕ) : ps s x m ≤ m := by
  classical
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma BS_le_ps {s m : ℕ} {x : ℕ → ℤ → Bool} (h : Stk m x) : BS s m ≤ ps s x m :=
  Nat.sInf_le ⟨x, h, rfl⟩

lemma exists_BS (s m : ℕ) : ∃ x, Stk m x ∧ ps s x m = BS s m := by
  obtain ⟨y, hy⟩ := nonempty_Xs
  obtain ⟨x, h1, h2⟩ := Nat.sInf_mem (s := {k | ∃ x, Stk m x ∧ k = ps s x m})
    ⟨_, _, stk_of_mem hy m, rfl⟩
  exact ⟨x, h1, h2.symm⟩

lemma BS_le (s m : ℕ) : BS s m ≤ m := by
  obtain ⟨x, -, h⟩ := exists_BS s m; exact h ▸ ps_le _ _ _

lemma BS_add (s m n : ℕ) : BS s m + BS s n ≤ BS s (m + n) := by
  classical
  obtain ⟨x, h1, h2⟩ := exists_BS s (m + n)
  have h3 : ps s x (m + n) = ps s x m + ps s (fun i => x (m + i)) n := by
    simp only [ps, Finset.card_filter]; rw [Finset.sum_range_add]
  rw [← h2, h3]
  exact Nat.add_le_add (BS_le_ps fun i hi => h1 i (by omega))
    (BS_le_ps fun i hi => h1 (m + i) (by omega))

lemma subadd_BS (s : ℕ) : Subadditive fun m => -(BS s m : ℝ) := fun m n => by
  have : (BS s m : ℝ) + BS s n ≤ BS s (m + n) := by exact_mod_cast BS_add s m n
  beta_reduce; linarith

lemma bdd_BS (s : ℕ) : BddBelow (Set.range fun m : ℕ => -(BS s m : ℝ) / m) := by
  refine ⟨-1, ?_⟩
  rintro _ ⟨m, rfl⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have : (BS s m : ℝ) ≤ m := by exact_mod_cast BS_le s m
    beta_reduce
    rw [le_div_iff₀ hm0]; linarith

/-- `b_s = lim B_s(m)/m`. -/
noncomputable def bs (s : ℕ) : ℝ := -(subadd_BS s).lim

lemma tendsto_bs (s : ℕ) : Tendsto (fun m => (BS s m : ℝ) / m) atTop (𝓝 (bs s)) := by
  have := ((subadd_BS s).tendsto_lim (bdd_BS s)).neg
  refine this.congr fun m => ?_
  rw [neg_div, neg_neg]

lemma BS_div_le (s : ℕ) {m : ℕ} (hm : 1 ≤ m) : (BS s m : ℝ) / m ≤ bs s := by
  have := (subadd_BS s).lim_le_div (bdd_BS s) (n := m) (by omega)
  rw [neg_div] at this
  rw [bs]; linarith

/-! ### Passing subshifts -/

lemma continuous_pc (s : ℕ) : Continuous fun Y : Sh BX => pc Y.1 s := by
  classical
  have h : ∀ Y : Sh BX, pc Y.1 s =
      ∑ f : Fin s → Bool, if ofFn f ∈ Lg Y.1 then 1 else 0 := by
    intro Y
    rw [← Finset.card_filter, pc, ← ncard_coe_finset,
      ← Set.ncard_image_of_injective _ (ofFn_injective (n := s))]
    refine congrArg ncard (Set.ext fun w => ?_)
    constructor
    · rintro ⟨h1, rfl⟩
      refine ⟨fun i => w[i], ?_, by simp⟩
      simpa using h1
    · rintro ⟨f, h1, rfl⟩
      exact ⟨by simpa using h1, by simp⟩
  simp_rw [h]
  refine continuous_finsetSum _ fun f _ => ?_
  refine continuous_const.if (fun Y hY => ?_) continuous_const
  rw [(isClopen_occ (B := BX) (ofFn f)).frontier_eq] at hY
  exact hY.elim

lemma isClopen_pass (s : ℕ) : IsClopen {Y : Sh BX | s ^ 2 ≤ pc Y.1 s} :=
  (isClopen_discrete {n : ℕ | s ^ 2 ≤ n}).preimage (continuous_pc s)

lemma px_le_pc {Y : Sh BX} {y : ℤ → Bool} (hy : y ∈ Y.1) (s : ℕ) : px y s ≤ pc Y.1 s :=
  (px_eq_pc ⟨y, Y.2.sub hy⟩ s).le.trans
    (pc_mono_sub (Ob_sub (Y := Y) (x := ⟨y, Y.2.sub hy⟩) hy) s)

/-- (9.2), `≤`. -/
lemma bs_le {s : ℕ} {ρ : Measure (Sh BX)} (hρ : Stat ρ) :
    bs s ≤ ρ.real {Y | s ^ 2 ≤ pc Y.1 s} := by
  classical
  have := hρ.1
  set A : Set (Sh BX) := {Y | s ^ 2 ≤ pc Y.1 s} with hA
  have hm : MeasurableSet A := (isClopen_pass s).isOpen.measurableSet
  have hi : ∀ j, Measurable (T (B := BX))^[j] := fun j => hρ.2.measurable.iterate j
  refine le_of_tendsto (tendsto_bs s) ((eventually_ge_atTop 1).mono fun m hm1 => ?_)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  rw [div_le_iff₀ hm0]
  have h1 : ∀ Y : Sh BX, (BS s m : ℝ) ≤
      ∑ j ∈ Finset.range m, ((T^[j]) ⁻¹' A).indicator (fun _ => (1 : ℝ)) Y := by
    intro Y
    obtain ⟨y, hy⟩ := Y.2.ne
    refine (Nat.cast_le.2 (BS_le_ps (stk_of_mem (Y.2.sub hy) m))).trans ?_
    rw [ps, Finset.card_filter,
      ← Finset.sum_range_reflect (fun j => ((T^[j]) ⁻¹' A).indicator (fun _ => (1 : ℝ)) Y)]
    push_cast
    refine Finset.sum_le_sum fun j hj => ?_
    split_ifs with h'
    · rw [Set.indicator_of_mem]
      exact h'.trans (px_le_pc (iterate_mem Y hy _) s)
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h2 : ∀ j, Integrable (((T^[j]) ⁻¹' A).indicator fun _ => (1 : ℝ)) ρ := fun j =>
    (integrable_const _).indicator (hi _ hm)
  have h3 := integral_mono (μ := ρ) (integrable_const (BS s m : ℝ))
    (integrable_finsetSum _ fun j _ => h2 j) h1
  rw [integral_finsetSum _ fun j _ => h2 j] at h3
  simp only [integral_indicator_const _ (hi _ hm), smul_eq_mul, mul_one,
    (hρ.2.iterate _).measureReal_preimage hm.nullMeasurableSet] at h3
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at h3
  linarith

/-- (9.2), `≥`. -/
lemma exists_le_bs (s : ℕ) :
    ∃ ρ : Measure (Sh BX), Stat ρ ∧ ρ.real {Y | s ^ 2 ≤ pc Y.1 s} ≤ bs s := by
  classical
  choose x hx hxm using exists_BS s
  obtain ⟨lam, V, h1, h2, hV, hlim⟩ := exists_stack_law hx
  refine ⟨_, stat_map_Ob h1 h2, ?_⟩
  -- windows showing `s²` factors
  let F : List Bool → Set (List Bool) := fun w => {u | u <:+: w ∧ u.length = s}
  have hF : ∀ w, (F w).Finite := fun w =>
    (List.finite_length_eq Bool s).subset fun _ h => h.2
  let A : ℕ → Set (ℤ → Bool) := fun L => {x | s ^ 2 ≤ (F (Bl L x)).ncard}
  have hA : ∀ L, IsClopen (A L) := fun L =>
    isClosed_wd (-L) (2 * L + 1) fun w => s ^ 2 ≤ (F w).ncard
  have hsub : ∀ L (y : ℤ → Bool), F (Bl L y) ⊆ range fun a : ℤ => wd y a s := by
    rintro L y u ⟨⟨P, R, hPR⟩, hu⟩
    refine ⟨-L + P.length, ?_⟩
    have e : 2 * L + 1 = P.length + s + R.length := by
      have := congrArg length hPR; simp [Bl, length_wd, hu] at this; omega
    rw [Bl, e, wd_add, wd_add] at hPR
    exact (append_inj (append_inj hPR (by simp [hu])).1 (by simp)).2.symm
  have h4 : ∀ L, lam.real (Subtype.val ⁻¹' A L) ≤ bs s := by
    intro L
    refine le_of_tendsto_of_tendsto' (hlim _ (hA L)) ((tendsto_bs s).mono_left hV) fun n => ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    rw [← hxm n, ps, Finset.card_filter]; push_cast
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with h
    · exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
    · rw [Set.indicator_of_notMem]
      exact fun h' => h (le_trans h' (ncard_le_ncard (hsub L _) (finite_fac _ _)))
  have hFm : ∀ {L L'} (_ : L ≤ L') (y : ℤ → Bool), F (Bl L y) ⊆ F (Bl L' y) :=
    fun h y u hu => ⟨hu.1.trans (Bl_infix h _), hu.2⟩
  have hmono : Monotone fun L => (Subtype.val : BX.Z → ℤ → Bool) ⁻¹' A L :=
    fun L L' h y hy => le_trans hy (ncard_le_ncard (hFm h y.1) (hF _))
  have h5 := tendsto_measure_iUnion_atTop (μ := lam) hmono
  have h6 : lam.real (⋃ L, (Subtype.val : BX.Z → ℤ → Bool) ⁻¹' A L) ≤ bs s :=
    le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h5) h4
  rw [map_measureReal_apply measurable_Ob (isClopen_pass s).isOpen.measurableSet]
  refine (measureReal_mono ?_).trans h6
  intro y hy
  replace hy : s ^ 2 ≤ px y.1 s := by rw [px_eq_pc]; exact hy
  have h7 : ∀ᶠ L in atTop, ∀ u ∈ range fun a : ℤ => wd y.1 a s, u ∈ F (Bl L y.1) := by
    refine (eventually_all_finite (finite_fac y.1 s)).2 ?_
    rintro _ ⟨a, rfl⟩
    filter_upwards [eventually_ge_atTop (a.natAbs + s)] with L hL
    refine ⟨?_, length_wd _ _ _⟩
    rw [Bl]
    exact wd_sub _ (by omega) (by omega)
  obtain ⟨L, hL⟩ := h7.exists
  exact Set.mem_iUnion.2 ⟨L, hy.trans (ncard_le_ncard hL (hF _))⟩

/-- **Theorem 5 (c)**, the limit and (9.2): `B_s(m)/m → b_s`, and `b_s` is the least value of
`π{Y : p_Y(s) ≥ s²}` over stationary subshift laws `π`. -/
theorem theorem5c_lim (s : ℕ) :
    Tendsto (fun m => (BS s m : ℝ) / m) atTop (𝓝 (bs s)) ∧
    IsLeast {p | ∃ ρ : Measure (Sh BX), Stat ρ ∧ p = ρ.real {Y | s ^ 2 ≤ pc Y.1 s}} (bs s) := by
  refine ⟨tendsto_bs s, ?_, ?_⟩
  · obtain ⟨ρ, h1, h2⟩ := exists_le_bs s
    exact ⟨ρ, h1, le_antisymm (bs_le h1) h2⟩
  · rintro _ ⟨ρ, h, rfl⟩; exact bs_le h

/-! ### The two alternatives -/

/-- Under I, `b_s = 1` for all large `s`. -/
theorem theorem5c_I (h : AltI) : ∀ᶠ s in atTop, bs s = 1 := by
  obtain ⟨c, hc, h1⟩ := theorem5a_pow
  set e := 1 + Real.log 2 / Real.log (79 / 50) with he
  have h2 : 2 < e := by have := num_5a; linarith
  have h3 : Tendsto (fun s : ℕ => c * (s : ℝ) ^ (e - 2)) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  filter_upwards [h3.eventually_ge_atTop 1, eventually_ge_atTop 1] with s hs hs1
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have h4 : s ^ 2 ≤ pc Xs s := by
    have h5 : ((s ^ 2 : ℕ) : ℝ) ≤ pc Xs s := by
      refine le_trans ?_ (h1 s hs1)
      have : (s : ℝ) ^ e = (s : ℝ) ^ (e - 2) * (s : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hs0]; congr 1; push_cast; ring
      rw [this, ← mul_assoc]; push_cast
      exact le_mul_of_one_le_left (by positivity) hs
    exact_mod_cast h5
  obtain ⟨ρ, h5, h6⟩ := (theorem5c_lim s).2.1
  rw [h6, h ρ h5, measureReal_def, Measure.dirac_apply' _ (isClopen_pass s).isOpen.measurableSet,
    Set.indicator_of_mem (show full BX ∈ {Y : Sh BX | s ^ 2 ≤ pc Y.1 s} from h4)]
  simp

/-- Under II, `b_s → 0`. -/
theorem theorem5c_II (h2 : AltII) : Tendsto bs atTop (𝓝 0) := by
  obtain ⟨μ, hμ, hX⟩ := altII_law h2
  have := hμ.prob
  have hq := (hμ.free_density (hμ.ae_rank_lt hX)).1
  have hl : 0 < Real.log (71 / 50) := Real.log_pos (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ∀ᵐ h ∂μ, ∀ᶠ s in atTop, h ∈ {h : Hi BX | s ^ 2 ≤ pc (h.1 0).1 s} ↔ h ∈ (∅ : Set (Hi BX)) := by
    filter_upwards [hμ.ae_back] with h hb
    have h3 := hμ.eUp_le (hb 0) fr_29 (by norm_num)
    have h4 : ((1 + qf μ * (Real.log 2 / Real.log (2 - 29 / 50)) : ℝ) : EReal) < ((2 : ℝ) : EReal) := by
      rw [EReal.coe_lt_coe_iff]
      have h5 := num_5b
      have h6 : qf μ * (Real.log 2 / Real.log (71 / 50)) ≤
          1 / 2 * (Real.log 2 / Real.log (71 / 50)) := by gcongr
      have h7 : 1 / 2 * (Real.log 2 / Real.log (71 / 50)) =
        Real.log 2 / (2 * Real.log (71 / 50)) := by field_simp
      rw [show (2 : ℝ) - 29 / 50 = 71 / 50 by norm_num]; linarith
    have h5 := eventually_lt_of_limsup_lt (h3.trans_lt h4)
    filter_upwards [h5, eventually_ge_atTop 2] with s hs hs2
    refine iff_of_false (fun h' => ?_) (Set.notMem_empty _)
    have h' : ((s ^ 2 : ℕ) : ℝ) ≤ pc (h.1 0).1 s := by exact_mod_cast h'
    have hs0 : (1 : ℝ) < s := by exact_mod_cast hs2
    have hls : 0 < Real.log s := Real.log_pos hs0
    have h6 := Real.log_le_log (by positivity) h'
    push_cast at h6
    rw [Real.log_pow] at h6
    change ((Real.log (pc (h.1 0).1 s) / Real.log s : ℝ) : EReal) < _ at hs
    rw [EReal.coe_lt_coe_iff, div_lt_iff₀ hls] at hs
    push_cast at h6; linarith
  have hm : ∀ s, MeasurableSet {h : Hi BX | s ^ 2 ≤ pc (h.1 0).1 s} := fun s =>
    (measurable_ev 0) (isClopen_pass s).isOpen.measurableSet
  have h3 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop
    MeasurableSet.empty hm h1
  rw [measure_empty] at h3
  have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
  refine squeeze_zero (fun s => ?_) (fun s => ?_) h4
  · exact ge_of_tendsto' (tendsto_bs s) fun m => by positivity
  · refine (bs_le hμ.stat).trans (le_of_eq ?_)
    rw [map_measureReal_apply (measurable_ev 0) (isClopen_pass s).isOpen.measurableSet]
    rfl

/-- **Theorem 5 (c)**, (9.3): alternative I holds iff for arbitrarily large `s` there is `m ≥ 1`
such that every stack of `m` rows has at least `θ m` rows with at least `s²` factors of length `s`;
here `θ` is any fixed number in `(0, 1)`. -/
theorem theorem5c {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    AltI ↔ ∃ᶠ s : ℕ in atTop, ∃ m : ℕ, 1 ≤ m ∧ ∀ x, Stk m x → θ * m ≤ ps s x m := by
  constructor
  · intro h
    refine ((theorem5c_I h).mono fun s hs => ?_).frequently
    have h2 := tendsto_bs s
    rw [hs] at h2
    obtain ⟨m, hm, hm1⟩ := ((h2.eventually_const_lt h1).and (eventually_ge_atTop 1)).exists
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    refine ⟨m, hm1, fun x hx => ?_⟩
    rw [lt_div_iff₀ hm0] at hm
    exact hm.le.trans (by exact_mod_cast BS_le_ps hx)
  · intro h
    rw [altI_iff_not_altII]
    intro h2
    obtain ⟨s, ⟨m, hm1, hm⟩, hs⟩ :=
      (h.and_eventually ((theorem5c_II h2).eventually_lt_const h0)).exists
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    obtain ⟨x, hx, e⟩ := exists_BS s m
    have h3 := hm x hx
    rw [e, ← le_div_iff₀ hm0] at h3
    linarith [BS_div_le s hm1]

end DZ
end Kol
