/-
dekking-zero-one, Corollary 1.1: where alternative I sits.
-/
import KolakoskiCore.DZOne

/-!
* `altI_of_minimal`: `X` minimal `⟹ I`.
* `altI_iff_dense`: `I ⟺ I′`.
* `NoSub`, `noSub_of_altI`: `I ⟹ N`. `dekking_of_noSub`: `N ⟹` Dekking's conjecture.
* `periodic_dense`: under I every `Δ`-periodic point has a dense orbit.
* `corollary11`: the whole statement.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology
open FC (Yh)

/-- **I′**: every `Δ`-invariant Borel probability on `X` is carried by points with dense orbit. -/
def AltI' : Prop := ∀ lam : Measure BX.Z, IsProbabilityMeasure lam → MeasurePreserving DZ1 lam lam →
  ∀ᵐ x ∂lam, (Ob x).1 = Xs

/-- **N**: no proper subshift `Y ⊊ X` has `ΔY ⊆ Y`. -/
def NoSub : Prop := ∀ Y : Set (ℤ → Bool), IsSub BX Y → DD '' Y ⊆ Y → Y = Xs

theorem altI_of_minimal (h : MinSub Xs) : AltI := by
  intro ρ hρ
  have := hρ.1
  refine eq_dirac_iff.2 ?_
  have : {Y : Sh BX | Y.1 ≠ Xs} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun Y hY =>
    hY (h.min Y.1 Y.2.sub Y.2.ne Y.2.closed Y.2.inv)
  rw [this, measure_empty]

theorem altI'_of_altI (h : AltI) : AltI' := by
  intro lam h1 h2
  have h3 := h _ (stat_map_Ob h1 h2)
  have := (stat_map_Ob h1 h2).1
  have h4 := eq_dirac_iff.1 h3
  have hm : MeasurableSet {Y : Sh BX | Y.1 ≠ Xs} := (measurableSet_eqXs (B := BX)).compl
  rw [Measure.map_apply measurable_Ob hm] at h4
  exact h4

theorem altI_of_altI' (h : AltI') : AltI := by
  intro ρ hρ
  have := hρ.1
  refine eq_dirac_iff.2 ?_
  have h1 : ∀ U ∈ Lg Xs, ∀ᵐ Y ∂ρ, U ∈ Lg Y.1 := by
    intro U hU
    obtain ⟨lam, a1, a2, a3⟩ := exists_inv_le U
    have e : lam.real {x | U ∈ Lg (Ob x).1} = 1 := by
      have : ∀ᵐ x ∂lam, x ∈ {x | U ∈ Lg (Ob x).1} :=
        (h lam a1 a2).mono fun x hx => by rw [Set.mem_ofPred_eq, hx]; exact hU
      rw [measureReal_def, show lam {x | U ∈ Lg (Ob x).1} = 1 from (mem_ae_iff_prob_eq_one
        (measurable_Ob (isClopen_occ U).isOpen.measurableSet)).1 this]; simp
    have h2 := (e ▸ a3).trans (dU_le hρ)
    have h3 : ρ.real {Y | U ∈ Lg Y.1} = 1 := le_antisymm measureReal_le_one h2
    rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h3
    exact (mem_ae_iff_prob_eq_one (isClopen_occ U).isOpen.measurableSet).2 h3
  have h2 : ∀ᵐ Y ∂ρ, ∀ U : List Bool, U ∈ Lg Xs → U ∈ Lg Y.1 := by
    rw [ae_all_iff]; intro U
    by_cases hU : U ∈ Lg Xs
    · exact (h1 U hU).mono fun _ hY _ => hY
    · exact .of_forall fun _ h => absurd h hU
  refine measure_mono_null (fun Y (hY : Y.1 ≠ Xs) => ?_) (ae_iff.1 h2)
  refine fun hY' => hY ?_
  exact subset_antisymm Y.2.sub (le_of_lang (Y := full BX) (Y' := Y) hY')

/-- **I ⟺ I′**. -/
theorem altI_iff_dense : AltI ↔ AltI' := ⟨altI'_of_altI, altI_of_altI'⟩

/-- Under I, upper bounds on time averages of `f` from any subshift are at least `f(X)`. -/
lemma altI_avg (h : AltI) (Y : Sh BX) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {c : ℝ}
    (hc : ∀ k, birkhoffAverage ℝ T fS (n k) Y ≤ c) : fS (full BX) ≤ c := by
  obtain ⟨μ, U, -, h1, h2⟩ := exists_invariant_limit continuous_T (fun _ => Y) hn
  have h3 := h2 fS continuous_fS
  have h4 : (μ : Measure (Sh BX)) = _ := h μ ⟨inferInstance, h1⟩
  have h5 : ∫ Y, fS Y ∂(μ : Measure (Sh BX)) = fS (full BX) := by
    rw [h4, integral_dirac' _ _ continuous_fS.stronglyMeasurable]
  rw [h5] at h3
  exact le_of_tendsto' h3 hc

/-- **I ⟹ N**. -/
theorem noSub_of_altI (h : AltI) : NoSub := by
  intro Y hY hD
  by_contra hne
  let Y' : Sh BX := ⟨Y, hY⟩
  have h1 : ∀ k, (T^[k] Y').1 ⊆ Y := by
    intro k
    induction k with
    | zero => exact subset_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact (image_mono ih).trans hD
  have h2 := altI_avg h Y' (n := fun k => k + 1) (tendsto_add_atTop_nat 1) (c := fS Y') fun k => by
    rw [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_le_iff₀ (by positivity)]
    refine (Finset.sum_le_card_nsmul _ _ (fS Y') fun j _ => fS_mono (h1 j)).trans (le_of_eq ?_)
    simp
  exact absurd h2 (not_le.2 (fS_strict hY.sub fun e => hne (congrArg Subtype.val e)))

/-- `X_K` is not empty. -/
lemma nonempty_Yh : Yh.Nonempty := by
  let y : ℕ → ℤ → Bool := fun n z => k (n + z).toNat
  obtain ⟨x, hx⟩ : ∃ x, Tendsto y (hyperfilter ℕ : Ultrafilter ℕ) (𝓝 x) :=
    ⟨_, (Ultrafilter.map y (hyperfilter ℕ)).le_nhds_lim⟩
  refine ⟨x, fun a n => ?_⟩
  have h1 : ∀ᶠ m in (hyperfilter ℕ : Ultrafilter ℕ), wd (y m) a n = wd x a n :=
    hx.eventually ((isClosed_wd a n (· = wd x a n)).isOpen.mem_nhds rfl)
  have h2 : ∀ᶠ m in (hyperfilter ℕ : Ultrafilter ℕ), a.natAbs ≤ m :=
    (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite : (hyperfilter ℕ : Filter ℕ) ≤ atTop)
      (eventually_ge_atTop a.natAbs)
  obtain ⟨m, h3, h4⟩ := (h1.and h2).exists
  refine ⟨(m + a).toNat, ?_⟩
  rw [← h3, ← TT.ofFn_k, wd]
  congr 1; funext i
  change k _ = k _
  congr 1; omega

/-- **N ⟹ Dekking's conjecture**. -/
theorem dekking_of_noSub (h : NoSub) : Tgt.Dekking := by
  have h1 : Yh = Xs := by
    refine h Yh ⟨nonempty_Yh, isClosed_Yh, OM.Yh_inv,
      Yh_sub_Xs⟩ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact Dz_mem_Yh (zsh_mem_Yh hx _) (isRS_hd (noTri_of_mem_Yh hx))
  intro w hw
  obtain ⟨p, hp⟩ := Lg_Yh (h1 ▸ mem_Lg_Xs.2 hw)
  exact ⟨p, hp⟩

lemma iterate_DZ1 (x : BX.Z) (k : ℕ) : (DZ1^[k] x).1 = DD^[k] x.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

/-- Under I every `Δ`-periodic point has a dense orbit. -/
theorem periodic_dense (h : AltI) {x : ℤ → Bool} (hx : x ∈ Xs) {p : ℕ} (hp : 1 ≤ p)
    (hper : DD^[p] x = x) : ∀ w, DB.Smooth w → ∃ a : ℤ, wd x a w.length = w := by
  let x' : BX.Z := ⟨x, hx⟩
  have h1 : T^[p] (Ob x') = Ob x' := by
    have : ∀ k, T^[k] (Ob x') = Ob (DZ1^[k] x') := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Ob_DZ1]
    rw [this]; congr 1; exact Subtype.ext ((iterate_DZ1 _ _).trans hper)
  have h2 : ∀ m, birkhoffSum T fS (m * p) (Ob x') = m * birkhoffSum T fS p (Ob x') := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : T^[m * p] (Ob x') = Ob x' := by
        rw [mul_comm, Function.iterate_mul]; exact Function.iterate_fixed h1 m
      rw [Nat.succ_mul, birkhoffSum_add_right_apply, ih, e]; push_cast; ring
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h3 := altI_avg h (Ob x') (n := fun k => (k + 1) * p)
    (tendsto_atTop_mono (fun k => (Nat.le_succ k).trans
      (Nat.le_mul_of_pos_right _ hp)) tendsto_id) (c := birkhoffSum T fS p (Ob x') / p)
    fun k => by
      rw [birkhoffAverage, h2, smul_eq_mul]
      refine le_of_eq ?_
      push_cast; field_simp
  have h4 : Ob x' = full BX := by
    by_contra hne
    have h5 : birkhoffSum T fS p (Ob x') < p * fS (full BX) := by
      rw [birkhoffSum]
      have : ∑ _k ∈ Finset.range p, fS (full BX) = p * fS (full BX) := by simp
      rw [← this]
      exact Finset.sum_lt_sum (fun k _ => fS_mono (T^[k] (Ob x')).2.sub)
        ⟨0, Finset.mem_range.2 hp, fS_strict (Ob x').2.sub hne⟩
    rw [le_div_iff₀ hp0, mul_comm] at h3
    linarith
  intro w hw
  have h5 : w ∈ Lg (Ob x').1 := by rw [h4]; exact mem_Lg_Xs.2 hw
  exact mem_Lg_Ob.1 h5

/-- Under I some point of `X` has a dense orbit. -/
theorem transitive_of_altI (h : AltI) : ∃ x : BX.Z, (Ob x).1 = Xs := by
  obtain ⟨lam, h1, h2, -⟩ := exists_inv_le []
  exact (altI'_of_altI h lam h1 h2).exists

/-- **Corollary 1.1.** `X` minimal `⟹ I ⟺ I′ ⟺ Γ = 1 ⟺ (F) ⟹ N ⟹` Dekking's conjecture; and I
implies that every `Δ`-periodic smooth point contains every smooth word, and that `X` has a point
of dense orbit. -/
theorem corollary11 :
    (MinSub Xs → AltI) ∧ (AltI ↔ AltI') ∧ (AltI ↔ Gam = 1) ∧ (AltI ↔ ∃ δ > 0, FF δ) ∧
    (AltI → NoSub) ∧ (NoSub → Tgt.Dekking) ∧
    (AltI → ∀ x ∈ Xs, ∀ p ≥ 1, DD^[p] x = x →
      ∀ w, DB.Smooth w → ∃ a : ℤ, wd x a w.length = w) ∧
    (AltI → ∃ x : BX.Z, (Ob x).1 = Xs) :=
  ⟨altI_of_minimal, altI_iff_dense, altI_iff_gam, F_iff_altI.symm, noSub_of_altI,
    dekking_of_noSub, fun h _ hx _ hp hper => periodic_dense h hx hp hper, transitive_of_altI⟩

end DZ
end Kol
