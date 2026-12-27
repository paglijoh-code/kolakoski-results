import KolakoskiCore.DZFairMeas

/-!
# dekking-zero-one §10.9: densities along cylinders

* `flp n`: flip the letter `n`; it preserves the fair measure.
* `Fil`: the filtration of the first letters; `DepN n X`: `X` depends on the first `n` letters.
* `superm_conv`: a nonnegative process `X n`, depending on the first `n` letters, whose average over
  the two continuations does not increase, converges almost surely.
* `lr n v = ν̃[p]/𝔪̃[p]`, `p = v[0, n)`; `lr_tendsto_density` (`ν̃ ≪ 𝔪̃`), `lr_tendsto_zero`
  (`ν̃ ⊥ 𝔪̃`).
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology
open scoped ENNReal NNReal
open SymbolicDynamics.OneSided (initSeg measurable_initSeg)

/-- Flip the letter `n`. -/
def flp (n : ℕ) (v : R) : R := fun i => if i = n then !v i else v i

lemma flp_self (n : ℕ) (v : R) : flp n v n = !v n := by simp [flp]
lemma flp_agr (n : ℕ) (v : R) : Agr n (flp n v) v := fun k hk => by
  simp [flp, show k ≠ n by omega]
lemma flp_flp (n : ℕ) (v : R) : flp n (flp n v) = v := by
  funext i; by_cases h : i = n <;> simp [flp, h]
lemma flp_congr {n m : ℕ} {v w : R} (h : Agr m v w) : Agr m (flp n v) (flp n w) := fun k hk => by
  simp only [flp, h k hk]
@[fun_prop] lemma measurable_flp (n : ℕ) : Measurable (flp n) :=
  (continuous_of_agr fun m => ⟨m, fun _ _ => flp_congr⟩).measurable

lemma fm_flp (n : ℕ) : fm.map (flp n) = fm := by
  have : IsProbabilityMeasure (fm.map (flp n)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_flp n).aemeasurable).2 inferInstance
  refine ext_Cy fun m v => ?_
  have : flp n ⁻¹' Cy m v = Cy m (flp n v) := by
    ext w
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := flp_congr (n := n) (show Agr m (flp n w) v from h); rwa [flp_flp] at this
    · have := flp_congr (n := n) (show Agr m w (flp n v) from h); rwa [flp_flp] at this
  rw [Measure.map_apply (measurable_flp n) (measurableSet_Cy m v), this, fm_Cy, fm_Cy]

/-- `X` depends on the first `n` letters. -/
def DepN {α : Type*} (n : ℕ) (X : R → α) : Prop := ∀ v w, Agr n v w → X v = X w

lemma exw_initSeg (n : ℕ) (v : R) : Agr n (exw (initSeg n v)) v := fun k hk =>
  exw_apply (initSeg n v) ⟨k, hk⟩

lemma DepN.eq_comp {α : Type*} {n : ℕ} {X : R → α} (h : DepN n X) :
    X = (fun w => X (exw w)) ∘ initSeg n := funext fun v => (h _ _ (exw_initSeg n v)).symm

/-- The filtration of the first letters. -/
def Fil : Filtration ℕ (inferInstance : MeasurableSpace R) where
  seq n := MeasurableSpace.comap (initSeg n) inferInstance
  mono' m n h := by
    rintro S ⟨T, hT, rfl⟩
    refine ⟨{w | initSeg m (exw w) ∈ T}, (Set.toFinite _).measurableSet, ?_⟩
    ext v
    have : initSeg m (exw (initSeg n v)) = initSeg m v :=
      funext fun i => exw_initSeg n v i (by have := i.2; omega)
    simp only [mem_preimage, mem_ofPred_eq, this]
  le' n := (measurable_initSeg n).comap_le

lemma DepN.measurable {α : Type*} [MeasurableSpace α] {n : ℕ} {X : R → α} (h : DepN n X) :
    Measurable[Fil n] X := by
  rw [h.eq_comp]
  exact (measurable_of_finite _).comp (comap_measurable _)

lemma DepN.finite_range {α : Type*} {n : ℕ} {X : R → α} (h : DepN n X) : (range X).Finite := by
  rw [h.eq_comp]; exact (Set.finite_range fun w => X (exw w)).subset (range_comp_subset_range (initSeg n) _)

lemma DepN.integrable {n : ℕ} {X : R → ℝ} (h : DepN n X) {μ : Measure R} [IsFiniteMeasure μ] :
    Integrable X μ := by
  obtain ⟨C, hC⟩ := (h.finite_range.image fun x => ‖x‖).bddAbove
  exact Integrable.of_bound (h.measurable.mono (Fil.le n) le_rfl).aestronglyMeasurable C
    (ae_of_all _ fun v => hC ⟨X v, ⟨v, rfl⟩, rfl⟩)

lemma mem_Fil {n : ℕ} {S : Set R} : MeasurableSet[Fil n] S ↔ ∀ v w, Agr n v w → (v ∈ S ↔ w ∈ S) := by
  constructor
  · rintro ⟨T, -, rfl⟩ v w h
    have : initSeg n v = initSeg n w := funext fun i => h i i.2
    simp only [mem_preimage, this]
  · intro h
    refine ⟨{w | exw w ∈ S}, (Set.toFinite _).measurableSet, ?_⟩
    ext v; exact h _ _ (exw_initSeg n v)

lemma iSup_Fil : (⨆ n, Fil n) = (inferInstance : MeasurableSpace R) := by
  refine le_antisymm (iSup_le Fil.le) ?_
  refine (show (inferInstance : MeasurableSpace R) = _ from
    SymbolicDynamics.OneSided.pi_eq_generateFrom_prefixSets).le.trans ?_
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨n, T, rfl⟩
  exact le_iSup (fun n => (Fil n : MeasurableSpace R)) n _ ⟨T, (Set.toFinite _).measurableSet, rfl⟩

/-- Averaging over the letter `n`. -/
lemma setIntegral_flp {n : ℕ} {S : Set R} (hS : MeasurableSet[Fil n] S) {X : R → ℝ}
    (hX : Integrable X fm) : 2 * ∫ v in S, X v ∂fm = ∫ v in S, (X v + X (flp n v)) ∂fm := by
  have hm := Fil.le n _ hS
  have mp : MeasurePreserving (flp n) fm fm := ⟨measurable_flp n, fm_flp n⟩
  have hX' : Integrable (fun v => X (flp n v)) fm := mp.integrable_comp_of_integrable hX
  rw [integral_add hX.integrableOn hX'.integrableOn, two_mul]
  congr 1
  rw [← integral_indicator hm, ← integral_indicator hm]
  have he : (fun v => S.indicator (fun v => X (flp n v)) v) = fun v => S.indicator X (flp n v) := by
    funext v
    have := (mem_Fil.1 hS) _ _ (flp_agr n v)
    by_cases h : v ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (this.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt this.1 h)]
  rw [he, ← integral_map (f := S.indicator X) (measurable_flp n).aemeasurable (by
    rw [fm_flp]; exact (hX.indicator hm).aestronglyMeasurable), fm_flp]

lemma superm {X : ℕ → R → ℝ} (hd : ∀ n, DepN n (X n))
    (hs : ∀ n v, X (n + 1) v + X (n + 1) (flp n v) ≤ 2 * X n v) :
    Supermartingale X Fil fm := by
  refine supermartingale_of_setIntegral_succ_le (fun n => (hd n).measurable.stronglyMeasurable)
    (fun n => (hd n).integrable) fun n S hS => ?_
  have h1 := setIntegral_flp hS (hd (n + 1)).integrable
  have h2 : ∫ v in S, (X (n + 1) v + X (n + 1) (flp n v)) ∂fm ≤ ∫ v in S, 2 * X n v ∂fm := by
    refine integral_mono ?_ ((hd n).integrable.const_mul 2).integrableOn fun v => hs n v
    exact ((hd (n + 1)).integrable.add ((show MeasurePreserving (flp n) fm fm from
      ⟨measurable_flp n, fm_flp n⟩).integrable_comp_of_integrable (hd (n + 1)).integrable)).integrableOn
  rw [integral_const_mul] at h2; linarith

/-- **Convergence of nonnegative supermartingales** along the letters. -/
theorem superm_conv {X : ℕ → R → ℝ} (hd : ∀ n, DepN n (X n)) (h0 : ∀ n v, 0 ≤ X n v)
    (hs : ∀ n v, X (n + 1) v + X (n + 1) (flp n v) ≤ 2 * X n v) :
    ∀ᵐ v ∂fm, ∃ c, Tendsto (fun n => X n v) atTop (𝓝 c) := by
  have hS := superm hd hs
  have hb : ∀ n, eLpNorm ((-X) n) 1 fm ≤ ENNReal.ofReal (∫ v, X 0 v ∂fm) := fun n => by
    rw [Pi.neg_apply, eLpNorm_neg, eLpNorm_one_eq_lintegral_eNorm (hd n).integrable.aestronglyMeasurable]
    have : ∀ v, ‖X n v‖ₑ = ENNReal.ofReal (X n v) := fun v => Real.eNorm_of_nonneg (h0 n v)
    simp only [this]
    rw [← ofReal_integral_eq_lintegral_ofReal (hd n).integrable (ae_of_all _ (h0 n))]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hS.setIntegral_le (Nat.zero_le n) (MeasurableSet.univ (α := R))
    simpa using this
  have := hS.neg.exists_ae_tendsto_of_bdd ((iSup_le hb).trans_lt ENNReal.ofReal_lt_top)
  filter_upwards [this] with v ⟨c, hc⟩
  exact ⟨-c, by simpa using hc.neg⟩

/-! ### The ratios -/

/-- `l(p) = ν̃[p]/𝔪̃[p] = L_{n+1}(p)/(2 (3/2)^n)` for `p = v[0, n)`. -/
noncomputable def lr (n : ℕ) (v : R) : ℝ := LL (n + 1) v / (2 * (3 / 2) ^ n)

lemma LL_succ_congr {n : ℕ} {v w : R} (h : Agr n v w) : LL (n + 1) v = LL (n + 1) w := by
  rw [LL, LL, Wt, Wt, length_E', length_E', DZ.Wt_congr h]

lemma lr_dep (n : ℕ) : DepN n (lr n) := fun v w h => by rw [lr, lr, LL_succ_congr h]

lemma LL_pos (n : ℕ) (v : R) : 0 < (LL n v : ℝ) := by
  exact_mod_cast (one_le_lm n).trans (lm_le_LL n v)

lemma lr_pos (n : ℕ) (v : R) : 0 < lr n v := div_pos (LL_pos _ _) (by positivity)

lemma lr_zero (v : R) : lr 0 v = 1 := by rw [lr, LL_one]; norm_num

lemma LL_flp (n : ℕ) (v : R) : LL (n + 2) v + LL (n + 2) (flp n v) = 3 * LL (n + 1) v := by
  cases h : v n
  · exact LL_two Agr.rfl' (flp_agr n v) h (by rw [flp_self, h]; rfl)
  · rw [add_comm]; exact LL_two (flp_agr n v) Agr.rfl' (by rw [flp_self, h]; rfl) h

lemma lr_flp (n : ℕ) (v : R) : lr (n + 1) v + lr (n + 1) (flp n v) = 2 * lr n v := by
  have : (LL (n + 2) v : ℝ) + LL (n + 2) (flp n v) = 3 * LL (n + 1) v := by exact_mod_cast LL_flp n v
  rw [lr, lr, lr, ← add_div, this, pow_succ]; field_simp

/-- On `Fil n`, `ν̃` has density `lr n`. -/
lemma nm_Fil {n : ℕ} {S : Set R} (hS : MeasurableSet[Fil n] S) :
    ∫⁻ v in S, ENNReal.ofReal (lr n v) ∂fm = nm S := by
  obtain ⟨T, -, rfl⟩ := hS
  have hm := SymbolicDynamics.OneSided.measurableSet_initSeg_preimage T
  rw [← withDensity_apply _ hm, SymbolicDynamics.OneSided.measure_initSeg_preimage,
    SymbolicDynamics.OneSided.measure_initSeg_preimage]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Cy_exw, withDensity_apply _ (measurableSet_Cy n _),
    setLIntegral_congr_fun (g := fun _ => ENNReal.ofReal (lr n (exw w))) (measurableSet_Cy n _)
      fun v hv => by simp only [lr_dep n v _ hv],
    setLIntegral_const, fm_Cy, nm_Cy, ← ENNReal.ofReal_mul (lr_pos _ _).le]
  congr 1
  rw [lr, one_div, inv_pow, div_pow]; field_simp

lemma nm_Fil_real {n : ℕ} {S : Set R} (hS : MeasurableSet[Fil n] S) :
    ∫ v in S, lr n v ∂fm = nm.real S := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun v => (lr_pos n v).le)
    ((lr_dep n).integrable (μ := fm)).integrableOn.aestronglyMeasurable, nm_Fil hS]; rfl

/-- If `ν̃ ≪ 𝔪̃`, the ratios converge to the density. -/
theorem lr_tendsto_density (h : nm ≪ fm) :
    ∀ᵐ v ∂fm, Tendsto (fun n => lr n v) atTop (𝓝 (nm.rnDeriv fm v).toReal) := by
  set D : R → ℝ := fun v => (nm.rnDeriv fm v).toReal with hD
  have hi : Integrable D fm := Measure.integrable_toReal_rnDeriv
  have h1 : ∀ n, lr n =ᵐ[fm] fm[D | Fil n] := fun n => by
    refine ae_eq_condExp_of_forall_setIntegral_eq (Fil.le n) hi
      (fun S _ _ => ((lr_dep n).integrable (μ := fm)).integrableOn) (fun S hS _ => ?_)
      (lr_dep n).measurable.stronglyMeasurable.aestronglyMeasurable
    rw [nm_Fil_real hS, Measure.setIntegral_toReal_rnDeriv h]
  have h2 : fm[D | ⨆ n, Fil n] = D := by
    rw [iSup_Fil]
    exact condExp_of_stronglyMeasurable le_rfl
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.stronglyMeasurable hi
  have h3 := tendsto_ae_condExp (μ := fm) (ℱ := Fil) D
  rw [h2] at h3
  filter_upwards [h3, ae_all_iff.2 h1] with v h4 h5
  exact h4.congr fun n => (h5 n).symm

lemma lr_conv : ∀ᵐ v ∂fm, ∃ c, Tendsto (fun n => lr n v) atTop (𝓝 c) :=
  superm_conv lr_dep (fun n v => (lr_pos n v).le) fun n v => (lr_flp n v).le

/-- An open set is the increasing union of its cylinder sets. -/
lemma open_exhaust {U : Set R} (hU : IsOpen U) :
    ∃ V : ℕ → Set R, (∀ m, MeasurableSet[Fil m] (V m)) ∧ Monotone V ∧ U = ⋃ m, V m := by
  let V : ℕ → Set R := fun m => {v | Cy m v ⊆ U}
  have hV : ∀ m, MeasurableSet[Fil m] (V m) := fun m => mem_Fil.2 fun v w h => by
    change Cy m v ⊆ U ↔ Cy m w ⊆ U; rw [Cy_congr h]
  have hmono : Monotone V := fun m n h v (hv : Cy m v ⊆ U) => fun w hw => hv (Agr.mono hw h)
  have hUV : U = ⋃ m, V m := by
    ext v
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · obtain ⟨I, u, h1, h2⟩ := isOpen_pi_iff.1 hU v hv
      refine mem_iUnion.2 ⟨I.sup id + 1, fun w hw => h2 fun i hi => ?_⟩
      rw [hw i (by have := Finset.le_sup (f := id) hi; simp at this; omega)]
      exact (h1 i hi).2
    · obtain ⟨m, hm⟩ := mem_iUnion.1 hv
      exact hm Agr.rfl'
  exact ⟨V, hV, hmono, hUV⟩

/-- The lower limit of the ratios has integral at most `ν̃(U)` over an open set. -/
lemma liminf_open {U : Set R} (hU : IsOpen U) :
    ∫⁻ v in U, liminf (fun n => ENNReal.ofReal (lr n v)) atTop ∂fm ≤ nm U := by
  obtain ⟨V, hV, hmono, hUV⟩ := open_exhaust hU
  have hmeas : ∀ n, Measurable fun v => ENNReal.ofReal (lr n v) := fun n =>
    ((lr_dep n).measurable.mono (Fil.le n) le_rfl).ennreal_ofReal
  have hb : ∀ m, ∫⁻ v in V m, liminf (fun n => ENNReal.ofReal (lr n v)) atTop ∂fm ≤ nm U := fun m => by
    refine (lintegral_liminf_le hmeas).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 hb
    refine (hN (max N m) (le_max_left _ _)).trans ?_
    rw [nm_Fil (Fil.mono (le_max_right N m) _ (hV m))]
    exact measure_mono (hUV ▸ subset_iUnion V m)
  conv_lhs => rw [hUV]
  rw [setLIntegral_iUnion_of_directed _ (hmono.directed_le)]
  exact iSup_le hb

/-- If `ν̃ ⊥ 𝔪̃`, the ratios tend to `0`. -/
theorem lr_tendsto_zero (h : nm ⟂ₘ fm) :
    ∀ᵐ v ∂fm, Tendsto (fun n => lr n v) atTop (𝓝 0) := by
  obtain ⟨N, hN, h1, h2⟩ := h
  set G : R → ℝ≥0∞ := fun v => liminf (fun n => ENNReal.ofReal (lr n v)) atTop with hG
  have hmeas : Measurable G := Measurable.liminf fun n =>
    ((lr_dep n).measurable.mono (Fil.le n) le_rfl).ennreal_ofReal
  have h3 : ∫⁻ v, G v ∂fm = 0 := by
    have : ∫⁻ v, G v ∂fm = ∫⁻ v in N, G v ∂fm := by
      rw [← lintegral_add_compl _ hN, Measure.restrict_eq_zero.2 h2, lintegral_zero_measure, add_zero]
    rw [this, ← nonpos_iff_eq_zero]
    refine le_of_forall_gt fun ε hε => ?_
    obtain ⟨U, hNU, hU, hlt⟩ := Set.exists_isOpen_lt_of_lt N ε (by rw [h1]; exact hε)
    exact (lintegral_mono_set hNU).trans_lt ((liminf_open hU).trans_lt hlt)
  have h4 := (lintegral_eq_zero_iff hmeas).1 h3
  filter_upwards [h4, lr_conv] with v h5 ⟨c, hc⟩
  have h6 : G v = ENNReal.ofReal c := (ENNReal.tendsto_ofReal hc).liminf_eq
  have h7 : c ≤ 0 := by
    rw [h6] at h5; exact ENNReal.ofReal_eq_zero.1 h5
  have h8 : 0 ≤ c := ge_of_tendsto' hc fun n => (lr_pos n v).le
  rwa [le_antisymm h7 h8] at hc

end Ray
end DZ
end Kol
