import KolakoskiCore.DZCentre
import KolakoskiCore.DZMark

/-!
# dekking-zero-one §10.4: hits force central blocks of `C z_K`

* `Tr.hit`: a hit of `d` at cost `t` puts the central block of `C z_K` of radius `d - 1` in row `t + d`.
* `minimal_of_hits`, `noSub_of_hits`, `altI_of_hits`: Theorem 9 (i)–(iii), from hits to `X`.
* `MinLaw.AK_cases`, `theorem10d`: Theorem 10(d).
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

variable {B : Base}

/-- The central block of `C z_K` of radius `d - 1`. -/
noncomputable def Ck (d : ℕ) : List Bool := Bl (d - 1) (cpl Kz)

lemma mem_of_Ck {Y : Sh B} (h : ∀ d, 2 ≤ d → Ck d ∈ Lg Y.1) : cpl Kz ∈ Y.1 := by
  refine mem_of_words Y.2.closed Y.2.inv fun n => Lg_infix (v := Ck (n + 2)) ?_ (h _ (by omega))
  refine IsInfix.trans ?_ (Bl_infix (show n ≤ n + 2 - 1 by omega) _)
  rw [Bl, wd_add]
  exact (prefix_append _ _).isInfix

lemma Ck_mem {Y : Sh B} (h : cpl Kz ∈ Y.1) (d : ℕ) : Ck d ∈ Lg Y.1 := wd_mem_Lg h _ _

lemma exists_Ck {Y : Sh B} (h : cpl Kz ∉ Y.1) : ∃ d, 2 ≤ d ∧ Ck d ∉ Lg Y.1 := by
  by_contra! hc; exact h (mem_of_Ck hc)

/-- A hit at cost `t` puts a central block of `C z_K` in row `t + d`. -/
lemma Tr.hit {Y : ℕ → Sh B} {z : ℕ → ℤ → Bool} {r : R} (h : Tr z r) (hY : ∀ j, z j ∈ (Y j).1)
    {d t : ℕ} (hd : 2 ≤ d) (hh : Hit d t r) : Ck d ∈ Lg (Y (t + d)).1 := by
  obtain ⟨u, hu, hb⟩ := hh
  obtain ⟨m, hm⟩ := h.orb hu
  have h1 := hm.agree hd hb
  have : Ck d = Bl (d - 1) (zsh (m d) (z (d + t))) := (Bl_iff.2 h1).symm
  rw [this, add_comm t d]
  exact wd_mem_Lg ((inv_all (Y _).2.inv _ _).2 (hY _)) _ _

/-- Along every history there is a chain of lifts with a transition of row `0`. -/
lemma exists_chain (h : Hi B) : ∃ z r, Tr z r ∧ ∀ j, z j ∈ (h.1 j).1 := by
  obtain ⟨x, hx⟩ := (h.1 0).2.ne
  obtain ⟨a, ha⟩ := exists_isRS (B.sub ((h.1 0).2.sub hx))
  obtain ⟨z, r, h1, -, h3⟩ := exists_tr_hist h (x := zsh a x) ((inv_all (h.1 0).2.inv _ _).2 hx)
    (isRS_zsh.2 (by simpa using ha))
  exact ⟨z, r, h1, h3⟩

lemma above_self (m : ℕ) (Y : Sh B) : (above m Y).1 m = Y := by simp [above]

/-- **Theorem 9(i), ⟸.** -/
theorem minimal_of_hits (H : ∀ d, 1 ≤ d → ∃ t, ∀ r, Hit d t r) : MinSub Xs := by
  have key : ∀ Z : Sh BX, cpl Kz ∈ Z.1 := fun Z => mem_of_Ck fun d hd => by
    obtain ⟨t, ht⟩ := H d (by omega)
    obtain ⟨z, r, h1, h2⟩ := exists_chain (above (t + d) Z)
    have := h1.hit h2 hd (ht r)
    rwa [above_self] at this
  refine minimal_of_unique fun Z hZ => ?_
  let Z' : Sh BX := ⟨cpl ⁻¹' Z.1, hZ.cpl.ne, hZ.cpl.closed, hZ.cpl.inv, fun x hx => by
    have := cpl_mem_Xs (Z.2.sub hx); rwa [cpl_cpl] at this⟩
  have := key Z'
  change cpl (cpl Kz) ∈ Z.1 at this
  rwa [cpl_cpl] at this

lemma isClosed_sub (Y : Sh B) : IsClosed {Y' : Sh B | Y'.1 ⊆ Y.1} := by
  have : {Y' : Sh B | Y'.1 ⊆ Y.1} = ⋂ w ∈ {w | w ∉ Lg Y.1}, {Y' : Sh B | w ∈ Lg Y'.1}ᶜ := by
    ext Y'
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
    exact ⟨fun h w hw hw' => hw (Lg_mono h hw'), fun h => le_of_lang fun w hw => by
      by_contra hc; exact h w hc hw⟩
  rw [this]
  exact isClosed_biInter fun w _ => (isClopen_occ w).compl.1

/-- A subshift `Y` with `ΔY ⊆ Y` carries a history. -/
lemma exists_hist_in {Y : Sh B} (hY : (T Y).1 ⊆ Y.1) : ∃ h : Hi B, ∀ j, (h.1 j).1 ⊆ Y.1 := by
  have hi : ∀ k, (T^[k] Y).1 ⊆ Y.1 := by
    intro k
    induction k with
    | zero => exact subset_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact (T_mono ih).trans hY
  have hc : ∀ n, IsClosed {h : Hi B | ∀ j ≤ n, (h.1 j).1 ⊆ Y.1} := fun n => by
    have : {h : Hi B | ∀ j ≤ n, (h.1 j).1 ⊆ Y.1} =
        ⋂ j ∈ {j | j ≤ n}, ev j ⁻¹' {Y' : Sh B | Y'.1 ⊆ Y.1} := by
      ext h; simp [ev]
    rw [this]
    exact isClosed_biInter fun j _ => (isClosed_sub Y).preimage (continuous_ev j)
  obtain ⟨h, hh⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => {h : Hi B | ∀ j ≤ n, (h.1 j).1 ⊆ Y.1}) (fun n h hh j hj => hh j (by omega))
    (fun n => ⟨above n Y, fun j hj => by
      change (if j ≤ n then T^[n - j] Y else _).1 ⊆ _
      rw [ite_eq_left hj]; exact hi _⟩) (hc 0).isCompact hc
  exact ⟨h, fun j => Set.mem_iInter.1 hh j j le_rfl⟩

/-- If **N** fails, some subshift `Y` with `ΔY ⊆ Y` omits `C z_K`. -/
lemma exists_omit (hN : ¬ NoSub) : ∃ Y : Sh BX, (T Y).1 ⊆ Y.1 ∧ cpl Kz ∉ Y.1 := by
  by_cases hA : AK.1 = Xs
  · rw [NoSub] at hN
    push Not at hN
    obtain ⟨Y, hY, hD, hne⟩ := hN
    refine ⟨⟨Y, hY⟩, hD, fun h => hne (subset_antisymm hY.sub ?_)⟩
    have h1 : Kz ∈ Y := by
      have := hD ⟨_, h, rfl⟩
      rwa [DD_cpl, DD_Kz] at this
    rw [← hA]; exact AK_sub (Y := ⟨Y, hY⟩) h1
  · exact ⟨AK, by rw [T_AK], fun h => hA (AK_eq_Xs h)⟩

/-- **Theorem 9(iii), ⟸.** -/
theorem noSub_of_hits (H : ∀ d, 1 ≤ d → ∀ r, ∃ t, Hit d t r) : NoSub := by
  by_contra hN
  obtain ⟨Y, hY, hK⟩ := exists_omit hN
  obtain ⟨d, hd, hC⟩ := exists_Ck hK
  obtain ⟨h, hh⟩ := exists_hist_in hY
  obtain ⟨z, r, h1, h2⟩ := exists_chain h
  obtain ⟨t, ht⟩ := H d (by omega) r
  exact hC (Lg_mono (hh _) (h1.hit h2 hd ht))

/-! ### The event `A_K ⊆ Y` -/

lemma measurableSet_lt (A : Sh B) : MeasurableSet {Y : Sh B | A.1 ⊆ Y.1} := by
  have : {Y : Sh B | A.1 ⊆ Y.1} = ⋂ w ∈ Lg A.1, {Y : Sh B | w ∈ Lg Y.1} := by
    ext Y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h w hw => Lg_mono h hw, le_of_lang⟩
  rw [this]
  exact .biInter (Set.to_countable _) fun w _ => (isClopen_occ w).isOpen.measurableSet

/-- Under the ergodic minimiser either `Y = A_K` almost surely, or `z_K ∉ Y` almost surely. -/
theorem _root_.Kol.DZ.MinLaw.AK_cases {μ : Measure (Hi BX)} (hμ : MinLaw μ) :
    (∀ᵐ h ∂μ, ∀ i, h.1 i = AK) ∨ ∀ᵐ h ∂μ, ∀ i, Kz ∉ (h.1 i).1 := by
  have := hμ.prob
  have hm : MeasurableSet {h : Hi BX | AK.1 ⊆ (h.1 0).1} := measurable_ev 0 (measurableSet_lt AK)
  have hs : sg ⁻¹' {h : Hi BX | AK.1 ⊆ (h.1 0).1} ⊆ {h | AK.1 ⊆ (h.1 0).1} := by
    intro h hh
    change AK.1 ⊆ (h.1 1).1 at hh
    change AK.1 ⊆ (h.1 0).1
    rw [← h.2 0, ← T_AK]; exact T_mono hh
  rcases hμ.erg.ae_empty_or_univ_of_preimage_ae_le' hm.nullMeasurableSet
    hs.eventuallySubset (measure_ne_top _ _) with h | h
  · right
    refine hμ.ae_level (A := {Y : Sh BX | Kz ∉ Y.1}) ?_ ?_
    · have : {Y : Sh BX | Kz ∉ Y.1} = {Y : Sh BX | AK.1 ⊆ Y.1}ᶜ := by
        ext Y; exact not_congr ⟨AK_sub, fun h => h Kz_mem_AK⟩
      rw [this]; exact (measurableSet_lt AK).compl
    · filter_upwards [eventuallyEqSet_empty.1 h] with h hh hK
      exact hh (AK_sub hK)
  · left
    have h1 : ∀ᵐ h ∂μ, AK.1 ⊆ (ev 0 h).1 := eventuallyEqSet_univ.1 h
    have hst : Stat (Measure.dirac AK) := ⟨inferInstance, continuous_T.measurable, by
      rw [Measure.map_dirac' continuous_T.measurable, T_AK]⟩
    have h2 := hμ.min _ hst
    rw [integral_dirac] at h2
    have hi : Integrable (fun h : Hi BX => fS (ev 0 h)) μ :=
      (BoundedContinuousFunction.mkOfCompact ⟨fun h : Hi BX => fS (ev 0 h),
        continuous_fS.comp (continuous_ev 0)⟩).integrable μ
    have h3 : 0 ≤ᵐ[μ] fun h => fS (ev 0 h) - fS AK := by
      filter_upwards [h1] with h hh
      exact sub_nonneg.2 (fS_mono hh)
    have h4 : ∫ h, (fS (ev 0 h) - fS AK) ∂μ = 0 := by
      refine le_antisymm ?_ (integral_nonneg_of_ae h3)
      rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
      linarith
    have h5 := (integral_eq_zero_iff_of_nonneg_ae h3 (hi.sub (integrable_const _))).1 h4
    refine hμ.ae_level (A := {AK}) (measurableSet_singleton _) ?_
    filter_upwards [h1, h5] with h hh h'
    by_contra hne
    have := fS_strict hh fun e => hne e.symm
    simp only [Pi.zero_apply] at h'
    linarith

/-- **Theorem 10(d).** If the ergodic minimiser gives positive probability to subshifts with
arbitrarily long palindromes of one of the two kinds, it is the point mass at `A_K`. -/
theorem theorem10d {μ : Measure (Hi BX)} (hμ : MinLaw μ)
    (h : μ {h | Pal (ev 0 h).1 ∨ APal (ev 0 h).1} ≠ 0) :
    μ.map (ev 0) = Measure.dirac AK := by
  have := hμ.prob
  rcases hμ.AK_cases with h1 | h1
  · have h2 : (ev 0 : Hi BX → Sh BX) =ᵐ[μ] fun _ => AK := by
      filter_upwards [h1] with h hh using hh 0
    rw [Measure.map_congr h2, Measure.map_const, measure_univ, one_smul]
  · -- `z_K ∉ T³ Y` for almost every `Y`
    refine absurd ?_ h
    have hst : MeasurePreserving T (μ.map (ev 0)) (μ.map (ev 0)) := hμ.stat.2
    have hA : MeasurableSet {Y : Sh BX | Kz ∈ Y.1} := by
      have : {Y : Sh BX | Kz ∈ Y.1} = {Y : Sh BX | AK.1 ⊆ Y.1} := by
        ext Y; exact ⟨AK_sub, fun h => h Kz_mem_AK⟩
      rw [this]; exact measurableSet_lt AK
    have h2 : μ.map (ev 0) {Y : Sh BX | Kz ∈ Y.1} = 0 := by
      rw [Measure.map_apply (measurable_ev 0) hA]
      refine measure_mono_null (t := {h | ¬ ∀ i, Kz ∉ (h.1 i).1}) (fun h hh hc => hc 0 hh)
        (ae_iff.1 h1)
    have h3 := (hst.iterate 3).measure_preimage hA.nullMeasurableSet
    rw [h2, Measure.map_apply (measurable_ev 0)
      ((continuous_T.measurable.iterate 3) hA)] at h3
    exact measure_mono_null (fun h hh => Kz_mem_T3 hh) h3

/-! ### Theorem 9(ii), ⟸ -/

open scoped Classical in
/-- The number of costs `t < n` that miss `d` for `r`. -/
noncomputable def ms (d : ℕ) (r : R) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun t => ¬ Hit d t r).card

/-- **Theorem 9(ii), ⟸**, with the limit taken for each ray separately. -/
theorem altI_of_hits (H : ∀ d, 1 ≤ d → ∀ r, Tendsto (fun n : ℕ => (ms d r n : ℝ) / n) atTop (𝓝 0)) :
    AltI := by
  classical
  by_contra hI
  have hII : AltII := by by_contra h; exact hI (altI_iff_not_altII.2 h)
  obtain ⟨μ, hμ, hX⟩ := altII_law hII
  have := hμ.prob
  -- `C z_K ∉ Y` almost surely
  have h1 : ∀ᵐ h ∂μ, cpl Kz ∉ (h.1 0).1 := by
    rcases hμ.AK_cases with h | h
    · filter_upwards [h, hX] with h h1 h2 hK
      rw [h1 0] at h2 hK; exact h2 (AK_eq_Xs hK)
    · have hA : MeasurableSet {Y : Sh BX | cpl Kz ∉ Y.1} := by
        have : {Y : Sh BX | cpl Kz ∉ Y.1} =
            {Y : Sh BX | (Ob ⟨cpl Kz, cpl_mem_Xs Kz_mem_Xs⟩ : Sh BX).1 ⊆ Y.1}ᶜ := by
          ext Y
          exact not_congr ⟨fun h => Ob_sub (B := BX) (x := ⟨cpl Kz, cpl_mem_Xs Kz_mem_Xs⟩) h,
            fun h => h (self_mem_Ob (B := BX) _)⟩
        rw [this]; exact (measurableSet_lt _).compl
      have h2 : ∀ᵐ h ∂μ, ev 1 h ∈ {Y : Sh BX | cpl Kz ∉ Y.1} := by
        filter_upwards [h] with h hh hK
        refine hh 0 ?_
        rw [← h.2 0]
        exact ⟨_, hK, by rw [DD_cpl, DD_Kz]⟩
      rw [ae_iff] at h2 ⊢
      exact (hμ.preim hA.compl 1).symm.trans h2
  -- some central block is missing with positive probability
  obtain ⟨d, hd, hpos⟩ : ∃ d, 2 ≤ d ∧ μ {h | ev 0 h ∈ {Y : Sh BX | Ck d ∉ Lg Y.1}} ≠ 0 := by
    by_contra! hc
    have : ∀ᵐ h ∂μ, ∀ d, 2 ≤ d → Ck d ∈ Lg (h.1 0).1 := by
      refine ae_all_iff.2 fun d => ?_
      by_cases hd : 2 ≤ d
      · rw [ae_iff]
        refine measure_mono_null (fun h hh => ?_) (hc d hd)
        exact fun hK => hh fun _ => hK
      · exact .of_forall fun _ h => absurd h hd
    obtain ⟨h, h2, h3⟩ := (h1.and this).exists
    exact h2 (mem_of_Ck h3)
  have hA : MeasurableSet {Y : Sh BX | Ck d ∉ Lg Y.1} := (isClopen_occ (Ck d)).compl.isOpen.measurableSet
  obtain ⟨h, hh⟩ := (hμ.freq hA).exists
  obtain ⟨z, r, hz, hzY⟩ := exists_chain h
  -- missing levels are misses
  have hle : ∀ n : ℕ, (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      (if h.1 (j + 1) ∈ {Y : Sh BX | Ck d ∉ Lg Y.1} then (1 : ℝ) else 0) ≤
      (ms d r n : ℝ) / n + d / n := by
    intro n
    rw [← add_div, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_boole]
    have : ((Finset.range n).filter fun j => h.1 (j + 1) ∈ {Y : Sh BX | Ck d ∉ Lg Y.1}).card ≤
        ms d r n + d := by
      have hsub : ((Finset.range n).filter fun j => h.1 (j + 1) ∈ {Y : Sh BX | Ck d ∉ Lg Y.1}) ⊆
          (((Finset.range n).filter fun t => ¬ Hit d t r).image (· + (d - 1))) ∪
            Finset.range d := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        rw [Finset.mem_union, Finset.mem_image, Finset.mem_range]
        by_cases hjd : j < d
        · exact .inr hjd
        · refine .inl ⟨j - (d - 1), Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), fun hit => ?_⟩,
            by omega⟩
          refine hj.2 ?_
          have := hz.hit hzY hd hit
          rwa [show j - (d - 1) + d = j + 1 by omega] at this
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      rw [Finset.card_range]
      exact Nat.add_le_add_right Finset.card_image_le _
    exact_mod_cast this
  have hlim : Tendsto (fun n : ℕ => (ms d r n : ℝ) / n + d / n) atTop (𝓝 0) := by
    simpa using (H d (by omega) r).add (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ))
  have h0 := le_of_tendsto_of_tendsto' hh hlim hle
  exact hpos ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm h0 measureReal_nonneg))

end Ray
end DZ
end Kol
