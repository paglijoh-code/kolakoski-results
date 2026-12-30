import KcRoot

/-! `results/measures/keane-criteria`, Section 2.2: laws are towers over the roots, and maps that
commute with the block shift act on laws. -/
namespace Kol.Kc
open Kol.TT Kol.TZ Kol.FG Kol.DZ Kol.DZ.Ray Kol.Aer Set MeasureTheory Filter Topology
open Kol.OM (cpl Dz_cpl cpl_cpl exists_rs_eq)
open scoped ENNReal
variable {x y z : ℤ → Bool} {μ ξ η m : Measure (ℤ → Bool)}

lemma meas_B2 : MeasurableSet B2 := by
  have : B2 = Xs ∩ (Bs ∩ Dz ⁻¹' Bs) := by
    ext z; simp only [B2, Set.mem_ofPred_eq, mem_inter_iff, Set.mem_preimage, mem_Bs_iff]
  rw [this]
  exact measurableSet_Xs.inter (measurableSet_Bs.inter (measurable_Dz measurableSet_Bs))

lemma meas_tm : Measurable tm := by
  have h0 : Measurable fun z : ℤ → Bool => val (Dz z 0) :=
    (measurable_of_countable val).comp ((measurable_pi_apply 0).comp measurable_Dz)
  have h1 : Measurable fun z : ℤ → Bool => val (Dz z 1) :=
    (measurable_of_countable val).comp ((measurable_pi_apply 1).comp measurable_Dz)
  exact h0.add (h1.ite (measurable_Dz (measurable_Dz (measurableSet_letter true))) measurable_const)

lemma meas_tme (j : ℕ) : MeasurableSet {z | tm z = j} := meas_tm (measurableSet_singleton j)

lemma S2_pre (E : Set (ℤ → Bool)) : S2 ⁻¹' E =
    ⋃ j ∈ Finset.range 5, ({z | tm z = j} ∩ zsh (j : ℤ) ⁻¹' E) := by
  ext z
  simp only [Set.mem_preimage, mem_iUnion, Finset.mem_range, mem_inter_iff, Set.mem_ofPred_eq,
    exists_prop]
  constructor
  · intro h; exact ⟨tm z, by have := (tm_le z).2; omega, rfl, h⟩
  · rintro ⟨j, -, rfl, h⟩; exact h

lemma meas_S2 : Measurable S2 := fun E hE => by
  rw [S2_pre]
  exact Finset.measurableSet_biUnion _ fun j _ => (meas_tme j).inter (measurable_zsh _ hE)

lemma S2_split (m : Measure (ℤ → Bool)) {A E : Set (ℤ → Bool)} (hA : MeasurableSet A)
    (hE : MeasurableSet E) : m (A ∩ S2 ⁻¹' E) =
      ∑ j ∈ Finset.range 5, m (A ∩ {z | tm z = j} ∩ zsh (j : ℤ) ⁻¹' E) := by
  rw [S2_pre, inter_iUnion₂, measure_biUnion_finset]
  · exact Finset.sum_congr rfl fun j _ => by rw [inter_assoc]
  · intro i _ j _ hij
    refine Set.disjoint_left.2 fun z h h' => hij ?_
    exact h.2.1.symm.trans h'.2.1
  · exact fun j _ => hA.inter ((meas_tme j).inter (measurable_zsh _ hE))

lemma mp_meas (hξ : MeasurePreserving (zsh 1) ξ ξ) (n : ℕ) {E : Set (ℤ → Bool)}
    (hE : MeasurableSet E) : ξ (zsh (n : ℤ) ⁻¹' E) = ξ E := by
  have := hξ.iterate n
  rw [zsh_one_iterate] at this
  exact this.measure_preimage hE.nullMeasurableSet

/-- The block shift does not increase mass on the roots. -/
lemma S2_le (hξ : MeasurePreserving (zsh 1) ξ ξ) {E : Set (ℤ → Bool)} (hE : MeasurableSet E) :
    ξ (B2 ∩ S2 ⁻¹' E) ≤ ξ (B2 ∩ E) := by
  rw [S2_split ξ meas_B2 hE]
  set G : ℕ → Set (ℤ → Bool) := fun j => zsh (-(j : ℤ)) ⁻¹' (B2 ∩ {z | tm z = j}) ∩ E with hG
  have mG j : MeasurableSet (G j) := (measurable_zsh _ (meas_B2.inter (meas_tme j))).inter hE
  have e j : ξ (B2 ∩ {z | tm z = j} ∩ zsh (j : ℤ) ⁻¹' E) = ξ (G j) := by
    rw [← mp_meas hξ j (mG j)]
    congr 1; ext z
    simp only [hG, mem_inter_iff, Set.mem_preimage, zsh_zsh, neg_add_cancel, zsh_zero]
  have w j z (h : z ∈ G j) : zsh (-(j : ℤ)) z ∈ B2 ∧ S2 (zsh (-(j : ℤ)) z) = z := by
    refine ⟨h.1.1, ?_⟩
    have : tm (zsh (-(j : ℤ)) z) = j := h.1.2
    rw [S2, this, zsh_zsh, add_neg_cancel, zsh_zero]
  rw [Finset.sum_congr rfl fun j _ => e j, ← measure_biUnion_finset _ fun j _ => mG j]
  · refine measure_mono fun z hz => ?_
    simp only [mem_iUnion] at hz
    obtain ⟨j, -, h⟩ := hz
    obtain ⟨h1, h2⟩ := w j z h
    exact ⟨h2 ▸ (S2_co h1).1, h.2⟩
  · intro i _ j _ hij
    refine Set.disjoint_left.2 fun z h h' => hij ?_
    obtain ⟨h1, h2⟩ := w i z h
    obtain ⟨h3, h4⟩ := w j z h'
    have q := S2_inj h1 h3 (h2.trans h4.symm)
    have a : tm (zsh (-(i : ℤ)) z) = i := h.1.2
    have b : tm (zsh (-(j : ℤ)) z) = j := h'.1.2
    rw [← a, ← b, q]

/-- The restriction to the roots is invariant under the block shift. -/
theorem root_inv [IsFiniteMeasure ξ] (hξ : MeasurePreserving (zsh 1) ξ ξ)
    {E : Set (ℤ → Bool)} (hE : MeasurableSet E) : ξ (B2 ∩ S2 ⁻¹' E) = ξ (B2 ∩ E) := by
  refine le_antisymm (S2_le hξ hE) ?_
  have h := S2_le hξ hE.compl
  have a := measure_inter_add_sdiff (μ := ξ) B2 (meas_S2 hE)
  have b := measure_inter_add_sdiff (μ := ξ) B2 hE
  rw [preimage_compl, ← sdiff_eq, ← sdiff_eq] at h
  have f : ξ (B2 \ E) ≠ ∞ := measure_ne_top _ _
  refine (ENNReal.add_le_add_iff_right f).1 ?_
  rw [b, ← a]; gcongr

/-! ### Towers -/

/-- The tower over a measure on the roots. -/
noncomputable def Tw (m : Measure (ℤ → Bool)) : Measure (ℤ → Bool) :=
  ∑ j ∈ Finset.range 4, (m.restrict {z | j < tm z}).map (zsh (j : ℤ))

lemma meas_lt (j : ℕ) : MeasurableSet {z | j < tm z} := meas_tm (measurableSet_Ioi (a := j))

lemma Tw_apply {E : Set (ℤ → Bool)} (hE : MeasurableSet E) :
    Tw m E = ∑ j ∈ Finset.range 4, m ({z | j < tm z} ∩ zsh (j : ℤ) ⁻¹' E) := by
  rw [Tw, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.map_apply (measurable_zsh _) hE, Measure.restrict_apply (measurable_zsh _ hE),
    inter_comm]

lemma tm_step (j : ℕ) (E : Set (ℤ → Bool)) (hE : MeasurableSet E) :
    m ({z | j < tm z} ∩ E) = m ({z | tm z = j + 1} ∩ E) + m ({z | j + 1 < tm z} ∩ E) := by
  rw [← measure_union _ ((meas_lt _).inter hE)]
  · congr 1; ext z
    simp only [mem_inter_iff, mem_union, Set.mem_ofPred_eq, ← or_and_right]
    exact and_congr_left fun _ => by omega
  · refine Set.disjoint_left.2 fun z h h' => ?_
    have a : tm z = j + 1 := h.1
    have b : j + 1 < tm z := h'.1
    omega

/-- A tower over an invariant measure is invariant. -/
theorem Tw_inv [IsFiniteMeasure m]
    (h : ∀ E, MeasurableSet E → m (S2 ⁻¹' E) = m E) : MeasurePreserving (zsh 1) (Tw m) (Tw m) := by
  refine ⟨measurable_zsh 1, Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply (measurable_zsh 1) hE, Tw_apply (measurable_zsh 1 hE), Tw_apply hE]
  have p (j : ℕ) : zsh (j : ℤ) ⁻¹' (zsh 1 ⁻¹' E) = zsh ((j + 1 : ℕ) : ℤ) ⁻¹' E := by
    ext z; simp only [Set.mem_preimage, zsh_zsh]; rw [add_comm]; push_cast; rfl
  have s := S2_split m MeasurableSet.univ hE
  rw [univ_inter, h E hE] at s
  have z0 : m (univ ∩ {z | tm z = 0} ∩ zsh ((0 : ℕ) : ℤ) ⁻¹' E) = 0 := by
    have : {z : ℤ → Bool | tm z = 0} = ∅ := by
      ext z; have := (tm_le z).1
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]; omega
    rw [this]; simp
  have t4 : m ({z | 4 < tm z} ∩ zsh ((4 : ℕ) : ℤ) ⁻¹' E) = 0 := by
    have : {z : ℤ → Bool | 4 < tm z} = ∅ := by
      ext z; have := (tm_le z).2
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]; omega
    rw [this]; simp
  have t0 : m ({z | 0 < tm z} ∩ zsh ((0 : ℕ) : ℤ) ⁻¹' E) = m E := by
    congr 1; ext z; have := (tm_le z).1
    simp only [mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Nat.cast_zero, zsh_zero]
    exact and_iff_right (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, univ_inter, zero_add] at s z0 ⊢
  simp only [p, fun j => tm_step (m := m) j _ (measurable_zsh ((j + 1 : ℕ) : ℤ) hE)]
  rw [z0, zero_add] at s
  simp only [zero_add] at t0 t4 ⊢
  norm_num only [Nat.reduceAdd] at t0 t4 s ⊢
  rw [t0, t4, s]
  ring

/-- Over the roots a tower gives the measure back. -/
theorem Tw_root (h : m B2ᶜ = 0) {E : Set (ℤ → Bool)} (hE : MeasurableSet E) :
    Tw m (B2 ∩ E) = m E := by
  rw [Tw_apply (meas_B2.inter hE), Finset.sum_eq_single 0]
  · refine measure_congr ?_
    filter_upwards [show ∀ᵐ z ∂m, z ∈ B2 from h] with z hz
    have := (tm_le z).1
    change (0 < tm z ∧ zsh ((0 : ℕ) : ℤ) z ∈ B2 ∩ E) ↔ z ∈ E
    rw [Nat.cast_zero, zsh_zero]
    exact ⟨fun h => h.2.2, fun h => ⟨by omega, hz, h⟩⟩
  · intro j _ hj
    refine measure_mono_null (fun z hz => ?_) h
    exact fun hB => no_return hB (Nat.pos_of_ne_zero hj) hz.1 hz.2.1
  · simp

lemma Tw_Xs (h : m B2ᶜ = 0) : Tw m Xsᶜ = 0 := by
  rw [Tw_apply measurableSet_Xs.compl]
  refine Finset.sum_eq_zero fun j _ => measure_mono_null (fun z hz => ?_) h
  exact fun hB => hz.2 (zsh_mem_Xs hB.1 _)

lemma Dz_one (y : ℤ → Bool) : Dz y 0 = decide (y 0 = y 1) := by
  by_cases h : y 0 = y 1 <;> simp [Dz, h]

/-- Every point is within distance 3 above a root. -/
lemma above (hx : x ∈ Xs) : ∃ j : ℕ, zsh (-(j : ℤ)) x ∈ B2 ∧ j < tm (zsh (-(j : ℤ)) x) := by
  have hN := noTri_of_mem_Xs hx
  have h0 := isRS_hd hN
  obtain ⟨s, s1, s2⟩ : ∃ s : ℕ, hd x = zsh (-(s : ℤ)) x ∧ s < val (Dz (hd x) 0) := by
    rcases st_cases x with ⟨h, h'⟩ | ⟨h, -⟩
    · refine ⟨1, by rw [hd, h]; rfl, ?_⟩
      have : Dz (hd x) 0 = true := by rw [Dz_one, hd, h]; simpa using h'
      rw [this]; decide
    · refine ⟨0, by rw [hd, h]; rfl, ?_⟩
      cases Dz (hd x) 0 <;> decide
  have hy : hd x ∈ Xs := zsh_mem_Xs hx _
  have hNy := noTri_of_mem_Xs hy
  set y := hd x
  have h1 : Dz y ∈ Xs := Dz_mem_Xs hy h0
  by_cases c : IsRS (Dz y) 0
  · refine ⟨s, s1 ▸ ⟨hy, h0, c⟩, s1 ▸ ?_⟩
    unfold tm; omega
  · have c1 : Dz y (-1) = Dz y 0 := by simpa [IsRS] using c
    have r := rs_succ_eq hNy h0 (-1)
    rw [neg_add_cancel, rs_zero] at r
    have e := Dz_shift hNy h0 (-1)
    have k1 : zsh (-((s + val (Dz y (-1)) : ℕ) : ℤ)) x = zsh (rs y (-1)) y := by
      rw [s1, zsh_zsh, ← s1]; congr 1; push_cast; omega
    have g : Dz (Dz (zsh (rs y (-1)) y)) 0 = true := by
      rw [Dz_one, e]; simpa using c1
    refine ⟨s + val (Dz y (-1)), ?_, ?_⟩
    · rw [k1]
      refine ⟨zsh_mem_Xs hy _, isRS_zsh.2 (by simpa using isRS_rs hNy h0 (-1)), ?_⟩
      rw [e]
      have := noTri_of_mem_Xs h1 (-2)
      norm_num at this
      simp only [IsRS, zsh_apply]; norm_num
      intro h; exact this h c1
    · rw [k1, tm, ite_eq_left g, e]
      simp only [zsh_apply]; norm_num
      omega

end Kol.Kc
