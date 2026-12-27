/-
dekking-zero-one, §9.8: lifting laws and window matrices.
-/
import KolakoskiCore.DZWindow
import Foundations.Analysis.CompactBaseEigenvector
import Foundations.Algebra.RatioLimit

/-!
* `Law Y`: shift-invariant probabilities carried by `Y`.
* `up Y' μ`, `lift Y' μ`: the lifting law `L_i μ` of §9.8, before and after normalisation.
* `vv R μ`: the vector of window probabilities; `Mt Y Y' R`: the window matrix.
* `vecMul_vv`: `v(μ) M = 2^{free} b(μ) v(Lμ)`.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-- Shift-invariant probabilities carried by `Y`. -/
def Law (Y : Set (ℤ → Bool)) : Set (Measure (ℤ → Bool)) :=
  {μ | IsProbabilityMeasure μ ∧ MeasurePreserving (zsh 1) μ μ ∧ μ Yᶜ = 0}

/-- The points starting with `2`. -/
def TwA : Set (ℤ → Bool) := {z | z 0 = true}

lemma measurableSet_TwA : MeasurableSet TwA :=
  (measurable_pi_apply (X := fun _ : ℤ => Bool) 0) (measurableSet_singleton true)

lemma int_ind {μ : Measure (ℤ → Bool)} [IsFiniteMeasure μ] {S : Set (ℤ → Bool)}
    (hS : MeasurableSet S) : Integrable (S.indicator (1 : (ℤ → Bool) → ℝ)) μ :=
  (integrable_const (1 : ℝ)).indicator hS

/-- The mean run length `b(μ)`: the mean letter. -/
noncomputable def bb (μ : Measure (ℤ → Bool)) : ℝ := 1 + μ.real {x | x 0 = true}

/-- `b(μ) = ∫ z₀ dμ`. -/
lemma bb_eq {μ : Measure (ℤ → Bool)} [IsProbabilityMeasure μ] :
    bb μ = ∫ z, (val (z 0) : ℝ) ∂μ := by
  have hm : MeasurableSet {x : ℤ → Bool | x 0 = true} := measurableSet_TwA
  have : (fun z : ℤ → Bool => (val (z 0) : ℝ)) =
      fun z => 1 + {x : ℤ → Bool | x 0 = true}.indicator 1 z := by
    funext z; cases h : z 0 <;> simp [val, h]; norm_num
  rw [this, integral_add (integrable_const _)
    (int_ind hm), integral_indicator_one hm]
  simp [bb]

section Lift

variable {Y Y' : Sh BX} {μ : Measure (ℤ → Bool)}

/-- The bits allowed at `z`. -/
def Al (Y' : Sh BX) (e : Bool) : Set (ℤ → Bool) := {z | lf e z ∈ Y'.1}

lemma measurableSet_Al (e : Bool) : MeasurableSet (Al Y' e) :=
  measurable_lf e Y'.2.closed.measurableSet

/-- The lifting law `L_i μ`, not normalised. -/
noncomputable def up (Y' : Sh BX) (μ : Measure (ℤ → Bool)) : Measure (ℤ → Bool) :=
  ∑ e : Bool, ((μ.restrict (Al Y' e)).map (lf e) +
    (μ.restrict (Al Y' e ∩ TwA)).map fun z => zsh 1 (lf e z))

lemma up_apply {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    up Y' μ S = ∑ e : Bool, (μ (Al Y' e ∩ lf e ⁻¹' S) +
      μ (Al Y' e ∩ TwA ∩ lf e ⁻¹' (zsh 1 ⁻¹' S))) := by
  rw [up, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 := measurable_lf e hS
  have h2 := measurable_lf e (measurable_zsh 1 hS)
  rw [add_apply, Measure.map_apply (measurable_lf e) hS,
    Measure.map_apply (f := fun z => zsh 1 (lf e z))
      ((measurable_zsh 1).comp (measurable_lf e)) hS,
    Measure.restrict_apply h1, Measure.restrict_apply
      (show MeasurableSet ((fun z => zsh 1 (lf e z)) ⁻¹' S) from h2),
    inter_comm, inter_comm (Al Y' e ∩ TwA)]
  rfl

open Classical in
/-- The number of allowed bits: `2` at a free step, `1` otherwise. -/
noncomputable def kf (Y' : Sh BX) : ℕ := if Sym Y'.1 then 2 else 1

lemma kf_pos : 0 < kf Y' := by rw [kf]; split_ifs <;> norm_num

variable (h : T Y' = Y) (hm : MinSub Y'.1)

include h hm

lemma sum_Al (hμ : μ ∈ Law Y.1) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    ∑ e : Bool, μ (Al Y' e ∩ S) = kf Y' * μ S := by
  have hae : ∀ᵐ z ∂μ, z ∈ Y.1 := by
    rw [ae_iff]; exact hμ.2.2
  by_cases hs : Sym Y'.1
  · have : ∀ e, μ (Al Y' e ∩ S) = μ S := fun e => measure_congr (by
      filter_upwards [hae] with z hz
      exact ⟨fun h => h.2, fun hS => ⟨lift_both hs (by rwa [h]) e, hS⟩⟩)
    simp only [this, kf, hs, ite_true]
    simp [two_mul]
  · obtain ⟨β, h1, -⟩ := lemma94 h hm hs
    rw [Fintype.sum_bool, ← measure_union₀ ((measurableSet_Al _).inter hS).nullMeasurableSet]
    · rw [kf, ite_eq_right hs, Nat.cast_one, one_mul]
      refine measure_congr ?_
      filter_upwards [hae] with z hz
      refine ⟨fun h => h.elim (·.2) (·.2), fun hS => ?_⟩
      cases hb : β z
      · exact Or.inr ⟨(h1 z hz _).2 hb.symm, hS⟩
      · exact Or.inl ⟨(h1 z hz _).2 hb.symm, hS⟩
    · refine measure_mono_null (t := Y.1ᶜ) (fun z hz hzY => ?_) hμ.2.2
      have e1 := (h1 z hzY _).1 hz.1.1
      have e2 := (h1 z hzY _).1 hz.2.1
      rw [← e2] at e1; exact Bool.noConfusion e1

lemma up_univ (hμ : μ ∈ Law Y.1) : up Y' μ univ = kf Y' * (1 + μ TwA) := by
  have := hμ.1
  rw [up_apply MeasurableSet.univ]
  simp only [preimage_univ, inter_univ]
  rw [Finset.sum_add_distrib, sum_Al h hm hμ measurableSet_TwA]
  have := sum_Al h hm hμ MeasurableSet.univ
  simp only [inter_univ, measure_univ] at this
  rw [this, mul_add]

lemma up_univ_real (hμ : μ ∈ Law Y.1) : (up Y' μ).real univ = kf Y' * bb μ := by
  have := hμ.1
  rw [measureReal_def, up_univ h hm hμ, ENNReal.toReal_mul,
    ENNReal.toReal_add ENNReal.one_ne_top (measure_ne_top _ _)]
  rfl

omit h hm in
lemma bb_pos : 0 < bb μ := by have := measureReal_nonneg (μ := μ) (s := {x | x 0 = true}); rw [bb]; linarith

omit h hm in
/-- The lifting law `L_i μ`. -/
noncomputable def lift (Y' : Sh BX) (μ : Measure (ℤ → Bool)) : Measure (ℤ → Bool) :=
  (up Y' μ univ)⁻¹ • up Y' μ

omit h hm in
lemma up_shift (hμ : μ ∈ Law Y.1) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    up Y' μ (zsh 1 ⁻¹' S) = up Y' μ S := by
  have hae : ∀ᵐ z ∂μ, z ∈ Y.1 := by rw [ae_iff]; exact hμ.2.2
  have hX : ∀ z ∈ Y.1, z ∈ Xs := fun z hz => Y.2.sub hz
  have hA : ∀ z ∈ Y.1, ∀ e, z ∈ Al Y' e ↔ zsh 1 z ∈ Al Y' (!e) := fun z hz e => by
    change lf e z ∈ Y'.1 ↔ lf (!e) (zsh 1 z) ∈ Y'.1
    rw [← lf_step (hX z hz)]; exact (inv_all Y'.2.inv _ _).symm
  have hS1 := measurable_zsh 1 hS
  rw [up_apply hS1, up_apply hS]
  have key : ∀ e, μ (Al Y' e ∩ lf e ⁻¹' (zsh 1 ⁻¹' S)) +
      μ (Al Y' e ∩ TwA ∩ lf e ⁻¹' (zsh 1 ⁻¹' (zsh 1 ⁻¹' S))) =
      μ (Al Y' (!e) ∩ lf (!e) ⁻¹' S) + μ (Al Y' e ∩ TwA ∩ lf e ⁻¹' (zsh 1 ⁻¹' S)) := by
    intro e
    have m1 := measurable_lf e hS1
    have m2 := measurable_lf (!e) hS
    have m3 := measurable_lf e (measurable_zsh 1 hS1)
    rw [← hμ.2.1.measure_preimage ((measurableSet_Al _).inter m2).nullMeasurableSet,
      ← measure_inter_add_sdiff (Al Y' e ∩ lf e ⁻¹' (zsh 1 ⁻¹' S)) measurableSet_TwA,
      ← measure_inter_add_sdiff (zsh 1 ⁻¹' (Al Y' (!e) ∩ lf (!e) ⁻¹' S)) measurableSet_TwA]
    have e1 : μ (Al Y' e ∩ lf e ⁻¹' (zsh 1 ⁻¹' S) ∩ TwA) =
        μ (Al Y' e ∩ TwA ∩ lf e ⁻¹' (zsh 1 ⁻¹' S)) := by rw [inter_right_comm]
    have e2 : μ ((Al Y' e ∩ lf e ⁻¹' (zsh 1 ⁻¹' S)) \ TwA) =
        μ (zsh 1 ⁻¹' (Al Y' (!e) ∩ lf (!e) ⁻¹' S) \ TwA) := measure_congr (by
      filter_upwards [hae] with z hz
      refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨(hA z hz e).1 h1, ?_⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨(hA z hz e).2 h1, ?_⟩, h3⟩⟩
      all_goals
        have h0 : z 0 = false := by simpa [TwA] using h3
        have := lf_step (hX z hz) e
        rw [h0] at this
        change zsh 1 _ = _ at this
      · change lf (!e) (zsh 1 z) ∈ S
        rw [← this]; exact h2
      · change zsh 1 (lf e z) ∈ S
        rw [this]; exact h2)
    have e3 : μ (Al Y' e ∩ TwA ∩ lf e ⁻¹' (zsh 1 ⁻¹' (zsh 1 ⁻¹' S))) =
        μ (zsh 1 ⁻¹' (Al Y' (!e) ∩ lf (!e) ⁻¹' S) ∩ TwA) := measure_congr (by
      filter_upwards [hae] with z hz
      refine ⟨fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨(hA z hz e).1 h1, ?_⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨(hA z hz e).2 h1, h3⟩, ?_⟩⟩
      all_goals
        have h0 : z 0 = true := h3
        have := lf_step (hX z hz) e
        rw [h0, show ((val true : ℕ) : ℤ) = 1 + 1 from rfl, ← zsh_zsh] at this
      · change lf (!e) (zsh 1 z) ∈ S
        rw [← this]; exact h2
      · change zsh 1 (zsh 1 (lf e z)) ∈ S
        rw [this]; exact h2)
    rw [e1, e2, e3]; ring
  rw [Fintype.sum_bool, Fintype.sum_bool, key true, key false]
  simp only [Bool.not_true, Bool.not_false]
  ring

lemma up_univ_ne (hμ : μ ∈ Law Y.1) : up Y' μ univ ≠ 0 ∧ up Y' μ univ ≠ ⊤ := by
  have := hμ.1
  rw [up_univ h hm hμ]
  refine ⟨mul_ne_zero (by exact_mod_cast (kf_pos (Y' := Y')).ne') (by simp), ?_⟩
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, measure_ne_top _ _⟩)

/-- `L_i μ` is an invariant probability on `Y_{i+1}`. -/
theorem lift_mem (hμ : μ ∈ Law Y.1) : lift Y' μ ∈ Law Y'.1 := by
  obtain ⟨h0, h1⟩ := up_univ_ne h hm hμ
  refine ⟨⟨by rw [lift, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]⟩,
    ⟨measurable_zsh 1, Measure.ext fun S hS => ?_⟩, ?_⟩
  · rw [Measure.map_apply (measurable_zsh 1) hS, lift, smul_apply, smul_apply,
      up_shift hμ hS]
  · rw [lift, smul_apply, up_apply Y'.2.closed.measurableSet.compl]
    have : ∀ e, Al Y' e ∩ lf e ⁻¹' Y'.1ᶜ = ∅ ∧ Al Y' e ∩ TwA ∩ lf e ⁻¹' (zsh 1 ⁻¹' Y'.1ᶜ) = ∅ :=
      fun e => ⟨by ext z; exact ⟨fun hz => hz.2 hz.1, fun hz => hz.elim⟩, by
        ext z; exact ⟨fun hz => hz.2 ((Y'.2.inv _).2 hz.1.1), fun hz => hz.elim⟩⟩
    simp only [this, measure_empty, add_zero, Finset.sum_const_zero, smul_zero]

lemma lift_real (hμ : μ ∈ Law Y.1) (S : Set (ℤ → Bool)) :
    (up Y' μ).real S = kf Y' * bb μ * (lift Y' μ).real S := by
  obtain ⟨h0, h1⟩ := up_univ_ne h hm hμ
  rw [← up_univ_real h hm hμ, lift, measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
    ← measureReal_def, ← mul_assoc, mul_inv_cancel₀, one_mul]
  exact (ENNReal.toReal_pos h0 h1).ne'

omit h hm in
lemma lf_one {z : ℤ → Bool} (hz : z ∈ Xs) (h0 : z 0 = true) (e : Bool) : lf e z 1 = e := by
  obtain ⟨hX, hr, h0'⟩ := lf_mem hz e
  have hN := noTri_of_mem_Xs hX
  by_contra hne
  have hs : IsRS (lf e z) 1 := by
    change lf e z (1 - 1) ≠ lf e z 1
    rw [sub_self, h0']; exact fun h => hne h.symm
  obtain ⟨n, hn⟩ := exists_rs_eq hN hr hs
  have h1 : rs (lf e z) 1 = 2 := by
    have := rs_succ_eq hN hr 0
    rwa [Dz_lf hz, rs_zero, zero_add, zero_add, h0] at this
  have hmo := strictMono_rs hN hr
  have a1 : 0 < n := hmo.lt_iff_lt.1 (by rw [rs_zero, ← hn]; norm_num)
  have a2 : n < 1 := hmo.lt_iff_lt.1 (by rw [h1, ← hn]; norm_num)
  omega

/-- The output of a free step is balanced. -/
theorem bb_lift_of_free (hs : Sym Y'.1) (hμ : μ ∈ Law Y.1) : bb (lift Y' μ) = 3 / 2 := by
  have := hμ.1
  have hae : ∀ᵐ z ∂μ, z ∈ Y.1 := by rw [ae_iff]; exact hμ.2.2
  have hX : ∀ z ∈ Y.1, z ∈ Xs := fun z hz => Y.2.sub hz
  have hal : ∀ z ∈ Y.1, ∀ e, z ∈ Al Y' e := fun z hz e => lift_both hs (by rwa [h]) e
  have h1 : up Y' μ TwA = 1 + μ TwA := by
    rw [up_apply measurableSet_TwA, Fintype.sum_bool]
    have a1 : μ (Al Y' true ∩ lf true ⁻¹' TwA) = 1 := by
      rw [← measure_univ (μ := μ)]
      refine measure_congr ?_
      filter_upwards [hae] with z hz
      exact ⟨fun _ => trivial, fun _ => ⟨hal z hz _, (lf_mem (hX z hz) true).2.2⟩⟩
    have a2 : μ (Al Y' true ∩ TwA ∩ lf true ⁻¹' (zsh 1 ⁻¹' TwA)) = μ TwA := by
      refine measure_congr ?_
      filter_upwards [hae] with z hz
      exact ⟨fun h => h.1.2, fun h => ⟨⟨hal z hz _, h⟩, by
        change zsh 1 (lf true z) 0 = true
        rw [zsh_apply]; exact lf_one (hX z hz) h true⟩⟩
    have a3 : μ (Al Y' false ∩ lf false ⁻¹' TwA) = 0 := by
      refine measure_mono_null (t := Y.1ᶜ) (fun z hz hzY => ?_) hμ.2.2
      have := (lf_mem (hX z hzY) false).2.2
      have h2 : lf false z 0 = true := hz.2
      rw [this] at h2; exact Bool.noConfusion h2
    have a4 : μ (Al Y' false ∩ TwA ∩ lf false ⁻¹' (zsh 1 ⁻¹' TwA)) = 0 := by
      refine measure_mono_null (t := Y.1ᶜ) (fun z hz hzY => ?_) hμ.2.2
      have h2 : zsh 1 (lf false z) 0 = true := hz.2
      rw [zsh_apply] at h2
      have := lf_one (hX z hzY) hz.1.2 false
      rw [show (0 : ℤ) + 1 = 1 from rfl, this] at h2; exact Bool.noConfusion h2
    rw [a1, a2, a3, a4, add_zero, add_zero]
  have h2 := lift_real h hm hμ TwA
  rw [measureReal_def, h1, ENNReal.toReal_add ENNReal.one_ne_top (measure_ne_top _ _),
    kf, ite_eq_left hs] at h2
  have h3 : (1 : ENNReal).toReal + (μ TwA).toReal = bb μ := rfl
  rw [h3] at h2
  have hb := bb_pos (μ := μ)
  change 1 + (lift Y' μ).real TwA = 3 / 2
  push_cast at h2
  have : bb μ * (1 - 2 * (lift Y' μ).real TwA) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h <;> linarith

end Lift

/-! ### Windows -/

/-- The words of length `2R + 1`. -/
abbrev Wd (R : ℕ) := List.Vector Bool (2 * R + 1)

/-- The window of a point. -/
def win (R : ℕ) (z : ℤ → Bool) : Wd R := ⟨Bl R z, length_wd _ _ _⟩

lemma win_eq {R : ℕ} {z z' : ℤ → Bool} : win R z = win R z' ↔ Bl R z = Bl R z' :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

lemma isClopen_win {R : ℕ} (w : Wd R) : IsClopen (win R ⁻¹' {w}) := by
  have hc : IsLocallyConstant (win R) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have : ∀ᶠ y in 𝓝 x, ∀ k ∈ Finset.Icc (-(R : ℤ)) R, y k = x k := by
      rw [Finset.eventually_all]
      intro k _
      exact (continuous_apply k).continuousAt.eventually_mem
        ((isOpen_discrete {x k}).mem_nhds rfl)
    filter_upwards [this] with y hy
    exact win_eq.2 (Bl_iff.2 fun k h1 h2 => hy k (Finset.mem_Icc.2 ⟨h1, h2⟩))
  exact hc.isClopen_fiber w

/-- The vector of window probabilities `v(μ)`. -/
noncomputable def vv (R : ℕ) (μ : Measure (ℤ → Bool)) : Wd R → ℝ := fun w => μ.real (win R ⁻¹' {w})

lemma sum_vv {R : ℕ} {μ : Measure (ℤ → Bool)} [IsProbabilityMeasure μ] : ∑ w, vv R μ w = 1 := by
  have := measureReal_biUnion_finset (μ := μ) (s := Finset.univ) (f := fun w => win R ⁻¹' {w})
    (fun w _ w' _ hne => Disjoint.preimage _ (disjoint_singleton.2 hne))
    (fun w _ => (isClopen_win w).isOpen.measurableSet)
  rw [show ∑ w, vv R μ w = ∑ w ∈ Finset.univ, μ.real (win R ⁻¹' {w}) from rfl, ← this]
  have : (⋃ w ∈ (Finset.univ : Finset (Wd R)), win R ⁻¹' {w}) = univ := by
    ext z; simp
  rw [this, probReal_univ]

section Matrix

variable (Y Y' : Sh BX) (R : ℕ)

open Classical in
/-- The number of pairs (allowed bit, child) of `z` with window `w'`. -/
noncomputable def cn (z : ℤ → Bool) (w' : Wd R) : ℕ :=
  ∑ e : Bool, ((if z ∈ Al Y' e ∧ win R (lf e z) = w' then 1 else 0) +
    if (z ∈ Al Y' e ∧ z ∈ TwA) ∧ win R (zsh 1 (lf e z)) = w' then 1 else 0)

open Classical in
/-- The window matrix `M_i`. -/
noncomputable def Mt : Matrix (Wd R) (Wd R) ℕ := fun w w' =>
  if h : ∃ z ∈ Y.1, win R z = w then cn Y' R h.choose w' else 0

/-- The radius `R` determines the allowed bits. -/
def Det : Prop := ∀ z ∈ Y.1, ∀ z' ∈ Y.1, Bl R z = Bl R z' → ∀ e, z ∈ Al Y' e ↔ z' ∈ Al Y' e

variable {Y Y' R}

lemma cn_congr (hR : Det Y Y' R) {z z' : ℤ → Bool} (hz : z ∈ Y.1) (hz' : z' ∈ Y.1)
    (h : win R z = win R z') (w' : Wd R) : cn Y' R z w' = cn Y' R z' w' := by
  have h := win_eq.1 h
  have hX : z ∈ Xs := Y.2.sub hz
  have hX' : z' ∈ Xs := Y.2.sub hz'
  have h0 : z 0 = z' 0 := Bl_iff.1 h 0 (by omega) (by omega)
  have key : ∀ e : Bool, ∀ s : ℤ, 0 ≤ s → s < val (z 0) → ∀ k : ℤ, -R ≤ k → k ≤ R →
      lf e z (s + k) = lf e z' (s + k) := by
    intro e s hs hs' k h1 h2
    have hx := lf_mem hX e
    have hx' := lf_mem hX' e
    have hN := noTri_of_mem_Xs hx.1
    have hN' := noTri_of_mem_Xs hx'.1
    have hr : rs (lf e z) 1 = val (z 0) := by
      have := rs_succ_eq hN hx.2.1 0
      rwa [Dz_lf hX, rs_zero, zero_add, zero_add] at this
    have := (twin hN hx.2.1 hN' hx'.2.1 (M := R) (fun k h1 h2 => by
      rw [Dz_lf hX, Dz_lf hX']; exact Bl_iff.1 h k h1 h2) hs (by rwa [hr])).2 k h1 h2
    rw [this, hx.2.2, hx'.2.2]; simp
  refine Finset.sum_congr rfl fun e _ => ?_
  classical
  have hA := hR z hz z' hz' h e
  have hT : z ∈ TwA ↔ z' ∈ TwA := by change z 0 = _ ↔ z' 0 = _; rw [h0]
  have e0 : win R (lf e z) = win R (lf e z') := win_eq.2 (Bl_iff.2 fun k h1 h2 => by
    have := key e 0 le_rfl (by cases z 0 <;> simp [val]) k h1 h2
    rwa [zero_add] at this)
  have e1 : z ∈ TwA → win R (zsh 1 (lf e z)) = win R (zsh 1 (lf e z')) := fun ht =>
    win_eq.2 (Bl_iff.2 fun k h1 h2 => by
      have ht : z 0 = true := ht
      have := key e 1 (by norm_num) (by rw [ht]; simp [val]) k h1 h2
      rw [zsh_apply, zsh_apply, add_comm k]; exact this)
  congr 1
  · rw [e0]; exact ite_congr (by rw [hA]) (fun _ => rfl) fun _ => rfl
  · by_cases ht : z ∈ TwA
    · rw [e1 ht]; exact ite_congr (by rw [hA, hT]) (fun _ => rfl) fun _ => rfl
    · have ht' := fun h => ht (hT.2 h)
      rw [ite_eq_right fun h => ht h.1.2, ite_eq_right fun h => ht' h.1.2]

lemma Mt_win (hR : Det Y Y' R) {z : ℤ → Bool} (hz : z ∈ Y.1) (w' : Wd R) :
    Mt Y Y' R (win R z) w' = cn Y' R z w' := by
  have h : ∃ x ∈ Y.1, win R x = win R z := ⟨z, hz, rfl⟩
  rw [Mt, dite_eq_left h]
  exact cn_congr hR h.choose_spec.1 hz h.choose_spec.2 w'

lemma up_win (hR : Det Y Y' R) {μ : Measure (ℤ → Bool)} (hμ : μ ∈ Law Y.1) (w' : Wd R) :
    (up Y' μ).real (win R ⁻¹' {w'}) = ∑ w, vv R μ w * (Mt Y Y' R w w' : ℝ) := by
  classical
  have := hμ.1
  have hae : ∀ᵐ z ∂μ, z ∈ Y.1 := by rw [ae_iff]; exact hμ.2.2
  have hw := (isClopen_win w').isOpen.measurableSet
  have m1 : ∀ e, MeasurableSet (Al Y' e ∩ lf e ⁻¹' (win R ⁻¹' {w'})) := fun e =>
    (measurableSet_Al e).inter (measurable_lf e hw)
  have m2 : ∀ e, MeasurableSet (Al Y' e ∩ TwA ∩ lf e ⁻¹' (zsh 1 ⁻¹' (win R ⁻¹' {w'}))) := fun e =>
    ((measurableSet_Al e).inter measurableSet_TwA).inter (measurable_lf e (measurable_zsh 1 hw))
  have h1 : (up Y' μ).real (win R ⁻¹' {w'}) = ∫ z, (cn Y' R z w' : ℝ) ∂μ := by
    rw [measureReal_def, up_apply hw, ENNReal.toReal_sum (fun e _ => by simp [measure_ne_top])]
    have : ∀ z, (cn Y' R z w' : ℝ) = ∑ e : Bool,
        ((Al Y' e ∩ lf e ⁻¹' (win R ⁻¹' {w'})).indicator (1 : (ℤ → Bool) → ℝ) z +
        (Al Y' e ∩ TwA ∩ lf e ⁻¹' (zsh 1 ⁻¹' (win R ⁻¹' {w'}))).indicator 1 z) := by
      intro z
      rw [cn]; push_cast
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [indicator_apply, Pi.one_apply]
      congr 1 <;> exact ite_congr rfl (fun _ => rfl) fun _ => rfl
    simp only [this]
    rw [integral_finsetSum _ fun e _ => ?_]
    rotate_left
    · exact (int_ind (m1 e)).add (int_ind (m2 e))
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_add (int_ind (m1 e))
      (int_ind (m2 e)), integral_indicator_one (m1 e),
      integral_indicator_one (m2 e), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  have h2 : ∫ z, (cn Y' R z w' : ℝ) ∂μ =
      ∫ z, ∑ w, (win R ⁻¹' {w}).indicator (1 : (ℤ → Bool) → ℝ) z * (Mt Y Y' R w w' : ℝ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [← Mt_win hR hz, Finset.sum_eq_single (win R z)]
    · simp
    · intro w _ hne
      rw [indicator_of_notMem (show z ∉ win R ⁻¹' {w} from fun h => hne (Eq.symm h)), zero_mul]
    · simp
  rw [h1, h2, integral_finsetSum _ fun w _ => (int_ind
    (isClopen_win w).isOpen.measurableSet).mul_const _]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_mul_const, integral_indicator_one (isClopen_win w).isOpen.measurableSet]
  rfl

open scoped Matrix in
/-- `v(μ) M_i = 2^{free_i} b(μ) v(L_i μ)`. -/
theorem vecMul_vv (h : T Y' = Y) (hm : MinSub Y'.1) (hR : Det Y Y' R) {μ : Measure (ℤ → Bool)}
    (hμ : μ ∈ Law Y.1) :
    vv R μ ᵥ* (Mt Y Y' R).map (Nat.cast : ℕ → ℝ) = (kf Y' * bb μ) • vv R (lift Y' μ) := by
  funext w'
  rw [Pi.smul_apply, smul_eq_mul, vv, ← lift_real h hm hμ, up_win hR hμ]
  rfl

/-- Some radius determines the allowed bits, and so does every larger one. -/
lemma exists_det (h : T Y' = Y) (hm : MinSub Y'.1) : ∃ R₀, ∀ R ≥ R₀, Det Y Y' R := by
  by_cases hs : Sym Y'.1
  · exact ⟨0, fun R _ z hz z' hz' _ e =>
      ⟨fun _ => lift_both hs (by rwa [h]) e, fun _ => lift_both hs (by rwa [h]) e⟩⟩
  · obtain ⟨β, h1, -, ⟨R₀, h3⟩, -⟩ := lemma94 h hm hs
    refine ⟨R₀, fun R hR z hz z' hz' hB e => ?_⟩
    have : Bl R₀ z = Bl R₀ z' := Bl_iff.2 fun k k1 k2 => Bl_iff.1 hB k (by omega) (by omega)
    change lf e z ∈ Y'.1 ↔ lf e z' ∈ Y'.1
    rw [h1 z hz, h1 z' hz', h3 z hz z' hz' this]

end Matrix

/-! ### The convex sets `K_i` -/

section Kset

lemma isClosed_law {Y : Set (ℤ → Bool)} (hY : IsClosed Y) :
    IsClosed {ν : ProbabilityMeasure (ℤ → Bool) | (ν : Measure (ℤ → Bool)) ∈ Law Y} := by
  have h1 : {ν : ProbabilityMeasure (ℤ → Bool) | (ν : Measure (ℤ → Bool)) ∈ Law Y} =
      invariantProbabilityMeasures (zsh 1) ∩
        {ν : ProbabilityMeasure (ℤ → Bool) | (ν : Measure (ℤ → Bool)) Yᶜ = 0} := by
    ext ν; exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨inferInstance, h.1, h.2⟩⟩
  rw [h1]
  refine (isClosed_invariantProbabilityMeasures (OM.continuous_zsh 1)).inter ?_
  rw [isClosed_iff_ultrafilter]
  intro ν U hU hS
  have h2 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (μs := id) hU hY.isOpen_compl
  refine le_antisymm (h2.trans ?_) zero_le
  have : (fun i : ProbabilityMeasure (ℤ → Bool) => ((id i : ProbabilityMeasure _) :
      Measure (ℤ → Bool)) Yᶜ) =ᶠ[(U : Filter _)] fun _ => 0 := hS
  rw [liminf_congr this, liminf_const]

lemma continuous_vv (R : ℕ) :
    Continuous fun ν : ProbabilityMeasure (ℤ → Bool) => vv R (ν : Measure (ℤ → Bool)) := by
  refine continuous_pi fun w => ?_
  have hc := (isClopen_win w).continuous_indicator (continuous_one (M := ℝ))
  have := ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (X := ℤ → Bool) (BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩)
  refine this.congr fun ν => ?_
  exact integral_indicator_one (isClopen_win w).isOpen.measurableSet

lemma isCompact_K {Y : Set (ℤ → Bool)} (hY : IsClosed Y) (R : ℕ) : IsCompact (vv R '' Law Y) := by
  have := ((isClosed_law hY).isCompact).image (continuous_vv R)
  convert this using 1
  ext v
  constructor
  · rintro ⟨μ, hμ, rfl⟩; exact ⟨⟨μ, hμ.1⟩, hμ, rfl⟩
  · rintro ⟨ν, hν, rfl⟩; exact ⟨ν, hν, rfl⟩

lemma convex_K {Y : Set (ℤ → Bool)} (R : ℕ) : Convex ℝ (vv R '' Law Y) := by
  rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ a b ha hb hab
  have := hμ.1
  have := hν.1
  refine ⟨ENNReal.ofReal a • μ + ENNReal.ofReal b • ν, ⟨⟨?_⟩, ⟨measurable_zsh 1, ?_⟩, ?_⟩, ?_⟩
  · simp [← ENNReal.ofReal_add ha hb, hab]
  · rw [Measure.map_add _ _ (measurable_zsh 1), Measure.map_smul _ (measurable_zsh 1).aemeasurable,
      Measure.map_smul _ (measurable_zsh 1).aemeasurable, hμ.2.1.map_eq, hν.2.1.map_eq]
  · have e1 := hμ.2.2
    have e2 := hν.2.2
    rw [add_apply, smul_apply, smul_apply, e1, e2, smul_zero, smul_zero, add_zero]
  · funext w
    simp [vv, measureReal_def, ENNReal.toReal_add, ENNReal.mul_ne_top, measure_ne_top, ha, hb]

lemma nonempty_law (Y : Sh BX) : (Law Y.1).Nonempty := by
  have : CompactSpace Y.1 := isCompact_iff_compactSpace.1 Y.2.closed.isCompact
  have : Nonempty Y.1 := Y.2.ne.to_subtype
  let F : Y.1 → Y.1 := fun z => ⟨zsh 1 z.1, (Y.2.inv _).2 z.2⟩
  have hF : Continuous F := ((OM.continuous_zsh 1).comp continuous_subtype_val).subtype_mk _
  obtain ⟨μ, hμ, -, hp⟩ := exists_measurePreserving_probabilityMeasure hF
  refine ⟨μ.map Subtype.val, ?_, ⟨measurable_zsh 1, ?_⟩, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 hp
  · rw [Measure.map_map (measurable_zsh 1) measurable_subtype_coe]
    conv_rhs => rw [← hμ.map_eq, Measure.map_map measurable_subtype_coe hF.measurable]
    rfl
  · rw [Measure.map_apply measurable_subtype_coe Y.2.closed.measurableSet.compl]
    simp

end Kset

open scoped Matrix in
/-- An eigenvalue of a matrix of natural numbers is an algebraic integer. -/
lemma isIntegral_of_vecMul {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℕ) {v : n → ℝ}
    (hv : v ≠ 0) {t : ℝ} (h : v ᵥ* M.map (Nat.cast : ℕ → ℝ) = t • v) : IsIntegral ℤ t := by
  have h1 : (Matrix.scalar n t - M.map (Nat.cast : ℕ → ℝ)).det = 0 :=
    Matrix.exists_vecMul_eq_zero_iff.1 ⟨v, hv, by
      rw [Matrix.vecMul_sub, h, sub_eq_zero, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
        Matrix.vecMul_smul, Matrix.vecMul_one]⟩
  rw [← Matrix.eval_charpoly] at h1
  refine ⟨(M.map (Nat.cast : ℕ → ℤ)).charpoly, Matrix.charpoly_monic _, ?_⟩
  have h2 : M.map (Nat.cast : ℕ → ℝ) = (M.map (Nat.cast : ℕ → ℤ)).map (algebraMap ℤ ℝ) := by
    ext i j; simp
  rwa [h2, Matrix.charpoly_map, Polynomial.eval_map] at h1

/-! ### Proposition 9.2 -/

section Prop92

variable {h : Hi BX} {p : ℕ}

/-- The laws `μ_0, μ_1 = L_0 μ_0, …`. -/
noncomputable def ml (h : Hi BX) (μ : Measure (ℤ → Bool)) : ℕ → Measure (ℤ → Bool)
  | 0 => μ
  | i + 1 => lift (h.1 (i + 1)) (ml h μ i)

lemma ml_mem (hm : ∀ i, MinSub (h.1 i).1) {μ : Measure (ℤ → Bool)} (hμ : μ ∈ Law (h.1 0).1)
    (i : ℕ) : ml h μ i ∈ Law (h.1 i).1 := by
  induction i with
  | zero => exact hμ
  | succ i ih => exact lift_mem (h.2 i) (hm _) ih

/-- The product `M_0 M_1 ⋯ M_{n-1}`. -/
noncomputable def Pm (h : Hi BX) (R n : ℕ) : Matrix (Wd R) (Wd R) ℕ :=
  ((List.range n).map fun i => Mt (h.1 i) (h.1 (i + 1)) R).prod

open scoped Matrix in
lemma vecMul_Pm (hm : ∀ i, MinSub (h.1 i).1) {R : ℕ}
    (hR : ∀ i < p, Det (h.1 i) (h.1 (i + 1)) R) {μ : Measure (ℤ → Bool)}
    (hμ : μ ∈ Law (h.1 0).1) (n : ℕ) (hn : n ≤ p) :
    vv R μ ᵥ* (Pm h R n).map (Nat.cast : ℕ → ℝ) =
      (∏ i ∈ Finset.range n, (kf (h.1 (i + 1)) * bb (ml h μ i))) • vv R (ml h μ n) := by
  induction n with
  | zero => simp [Pm, ml]
  | succ n ih =>
    have : Pm h R (n + 1) = Pm h R n * Mt (h.1 n) (h.1 (n + 1)) R := by
      simp [Pm, List.range_succ]
    rw [this, show ((Pm h R n * Mt (h.1 n) (h.1 (n + 1)) R).map (Nat.cast : ℕ → ℝ)) =
      (Pm h R n).map (Nat.cast : ℕ → ℝ) * (Mt (h.1 n) (h.1 (n + 1)) R).map (Nat.cast : ℕ → ℝ) from
      Matrix.map_mul (f := Nat.castRingHom ℝ), ← Matrix.vecMul_vecMul, ih (by omega),
      Matrix.smul_vecMul, vecMul_vv (h.2 n) (hm _) (hR n (by omega)) (ml_mem hm hμ n), smul_smul,
      Finset.prod_range_succ]
    rfl

lemma prod_kf (h : Hi BX) (p : ℕ) :
    ∏ i ∈ Finset.range p, (kf (h.1 (i + 1)) : ℝ) = 2 ^ fc h p := by
  classical
  rw [fc, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [kf]; split_ifs <;> simp

lemma bb_congr {R : ℕ} {μ ν : Measure (ℤ → Bool)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : vv R μ = vv R ν) : bb μ = bb ν := by
  classical
  have key : ∀ (μ : Measure (ℤ → Bool)) [IsProbabilityMeasure μ],
      μ.real {x | x 0 = true} = ∑ w ∈ Finset.univ.filter
        (fun w : Wd R => ∃ x : ℤ → Bool, x 0 = true ∧ win R x = w), vv R μ w := by
    intro μ _
    rw [show ∑ w ∈ Finset.univ.filter
        (fun w : Wd R => ∃ x : ℤ → Bool, x 0 = true ∧ win R x = w), vv R μ w =
        ∑ w ∈ Finset.univ.filter (fun w : Wd R => ∃ x : ℤ → Bool, x 0 = true ∧ win R x = w),
          μ.real (win R ⁻¹' {w}) from rfl, ← measureReal_biUnion_finset
      (fun w _ w' _ hne => Disjoint.preimage _ (disjoint_singleton.2 hne))
      (fun w _ => (isClopen_win w).isOpen.measurableSet)]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion,
      mem_preimage, mem_singleton_iff, exists_prop]
    constructor
    · intro hx; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨y, hy, rfl⟩, hxy⟩
      rw [Bl_iff.1 (win_eq.1 hxy) 0 (by omega) (by omega)]; exact hy
  rw [bb, bb, key μ, key ν, h]

open scoped Matrix in
/-- Proposition 9.2, with the lifting laws `ml h μ` and the window vector fixed by the cycle. -/
theorem prop92_ml (hp : 1 ≤ p) (hper : ∀ i, h.1 (i + p) = h.1 i) (hm : ∀ i, MinSub (h.1 i).1)
    (hX : ∃ i, (h.1 i).1 ≠ Xs) :
    fc h p < p ∧ ∃ μ ∈ Law (h.1 0).1, ∃ R : ℕ, (∀ i < p, Det (h.1 i) (h.1 (i + 1)) R) ∧
      vv R (ml h μ p) = vv R μ ∧
      (∃ (M : ℕ → Matrix (Wd R) (Wd R) ℕ) (v : Wd R → ℝ), v ≠ 0 ∧
        v ᵥ* (((List.range p).map M).prod).map (Nat.cast : ℕ → ℝ) =
          (2 ^ fc h p * ∏ i ∈ Finset.range p, bb (ml h μ i)) • v) ∧
      (∀ i < p, Sym (h.1 i).1 → bb (ml h μ i) = 3 / 2) ∧
      ∃ i < p, ¬ Sym (h.1 i).1 ∧ bb (ml h μ i) ≠ 3 / 2 := by
  classical
  have hf := fc_lt hp hper hX
  refine ⟨hf, ?_⟩
  choose r hr using fun i => exists_det (h.2 i) (hm (i + 1))
  set R := (Finset.range p).sup r with hRdef
  have hR : ∀ i < p, Det (h.1 i) (h.1 (i + 1)) R := fun i hi =>
    hr i R (Finset.le_sup (f := r) (Finset.mem_range.2 hi))
  have h0p : h.1 p = h.1 0 := by have := hper 0; rwa [zero_add] at this
  set c : Measure (ℤ → Bool) → ℝ := fun μ =>
    ∏ i ∈ Finset.range p, (kf (h.1 (i + 1)) * bb (ml h μ i)) with hc
  have hc0 : ∀ μ, 0 < c μ := fun μ => Finset.prod_pos fun i _ =>
    mul_pos (by exact_mod_cast kf_pos) bb_pos
  let l : (Wd R → ℝ) →L[ℝ] ℝ := ∑ w, ContinuousLinearMap.proj w
  have hl : ∀ v, l v = ∑ w, v w := fun v => by simp [l]
  let A : (Wd R → ℝ) →L[ℝ] (Wd R → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.vecMulLinear ((Pm h R p).map (Nat.cast : ℕ → ℝ)))
  have hA : ∀ v, A v = v ᵥ* (Pm h R p).map (Nat.cast : ℕ → ℝ) := fun v => rfl
  have hl1 : ∀ v ∈ vv R '' Law (h.1 0).1, l v = 1 := by
    rintro _ ⟨μ, hμ, rfl⟩; have := hμ.1; rw [hl, sum_vv]
  have hpp : ∀ μ ∈ Law (h.1 0).1, ml h μ p ∈ Law (h.1 0).1 := fun μ hμ => by
    have := ml_mem hm hμ p; rwa [h0p] at this
  have hAv : ∀ μ ∈ Law (h.1 0).1, A (vv R μ) = c μ • vv R (ml h μ p) := fun μ hμ => by
    rw [hA]; exact vecMul_Pm hm hR hμ p le_rfl
  have hlA : ∀ μ ∈ Law (h.1 0).1, l (A (vv R μ)) = c μ := fun μ hμ => by
    rw [hAv μ hμ, map_smul, hl1 _ ⟨_, hpp μ hμ, rfl⟩, smul_eq_mul, mul_one]
  obtain ⟨_, ⟨μ, hμ, rfl⟩, t, -, he⟩ := ContinuousLinearMap.exists_eigenvector_of_isCompact_convex
    (isCompact_K (h.1 0).2.closed R) (convex_K R) ((nonempty_law (h.1 0)).image _) l hl1 A
    (by rintro _ ⟨μ, hμ, rfl⟩; rw [hlA μ hμ]; exact hc0 μ)
    (by
      rintro _ ⟨μ, hμ, rfl⟩
      rw [hlA μ hμ, hAv μ hμ, smul_smul, inv_mul_cancel₀ (hc0 μ).ne', one_smul]
      exact ⟨_, hpp μ hμ, rfl⟩)
  have ht : t = c μ := by
    have := hlA μ hμ
    rw [he, map_smul, hl1 _ ⟨_, hμ, rfl⟩, smul_eq_mul, mul_one] at this
    exact this
  have hfix : vv R (ml h μ p) = vv R μ := by
    have := hAv μ hμ
    rw [he, ht] at this
    exact (smul_right_injective _ (hc0 μ).ne' this).symm
  have hcp : c μ = 2 ^ fc h p * ∏ i ∈ Finset.range p, bb (ml h μ i) := by
    rw [hc]; change ∏ i ∈ Finset.range p, _ = _
    rw [Finset.prod_mul_distrib, prod_kf]
  have hv0 : vv R μ ≠ 0 := fun h0 => by
    have := hl1 _ ⟨μ, hμ, rfl⟩
    rw [h0, map_zero] at this; exact zero_ne_one this
  have heig : vv R μ ᵥ* (Pm h R p).map (Nat.cast : ℕ → ℝ) =
      (2 ^ fc h p * ∏ i ∈ Finset.range p, bb (ml h μ i)) • vv R μ := by
    rw [← hcp, ← ht]; exact he
  have hbal : ∀ i < p, Sym (h.1 i).1 → bb (ml h μ i) = 3 / 2 := by
    intro i hi hs
    cases i with
    | zero =>
      have := hμ.1
      have := (hpp μ hμ).1
      change bb μ = _
      rw [← bb_congr hfix]
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
      exact bb_lift_of_free (h.2 q) (hm _) (by rwa [h0p]) (ml_mem hm hμ q)
    | succ i => exact bb_lift_of_free (h.2 i) (hm _) hs (ml_mem hm hμ i)
  refine ⟨μ, hμ, R, hR, hfix, ⟨_, vv R μ, hv0, heig⟩, hbal, ?_⟩
  by_contra! hcon
  have hall : ∀ i < p, bb (ml h μ i) = 3 / 2 := fun i hi => by
    by_cases hs : Sym (h.1 i).1
    · exact hbal i hi hs
    · exact hcon i hi hs
  have hint := isIntegral_of_vecMul _ hv0 heig
  rw [Finset.prod_congr rfl fun i hi => hall i (Finset.mem_range.1 hi), Finset.prod_const,
    Finset.card_range] at hint
  have hq : IsIntegral ℤ (((2 ^ fc h p * (3 / 2) ^ p : ℚ)) : ℝ) := by push_cast; exact hint
  obtain ⟨z, hz⟩ := Rat.exists_int_eq_of_isIntegral hq
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hf
  have h1 : z * 2 ^ (d + 1) = 3 ^ p := by
    have h2 : ((z * 2 ^ (d + 1) : ℤ) : ℚ) = ((3 ^ p : ℤ) : ℚ) := by
      push_cast
      rw [hz, div_pow]
      have : (2 : ℚ) ^ p = 2 ^ fc h p * 2 ^ (d + 1) := by
        rw [← pow_add]; congr 1
      rw [this]; field_simp
    exact_mod_cast h2
  have h3 : (2 : ℤ) ∣ 3 ^ p := ⟨z * 2 ^ d, by rw [← h1]; ring⟩
  have h4 := Int.prime_two.dvd_of_dvd_pow h3
  omega

open scoped Matrix in
/-- **Proposition 9.2 (integer transfer).** Let `Y_0, …, Y_{p-1}` be a cycle of spatially minimal
proper subshifts with `f` free steps. Then `f < p`, and there are spatially invariant
probabilities `μ_i` on `Y_i` with `2^f ∏ b(μ_i)` an eigenvalue of a product of `p` matrices of
natural numbers. The output of a free step is balanced, and some `μ_i` after a step that is not
free is not balanced (`b = 3/2` is balance). -/
theorem prop92 (hp : 1 ≤ p) (hper : ∀ i, h.1 (i + p) = h.1 i) (hm : ∀ i, MinSub (h.1 i).1)
    (hX : ∃ i, (h.1 i).1 ≠ Xs) :
    fc h p < p ∧ ∃ μ : ℕ → Measure (ℤ → Bool), (∀ i, μ i ∈ Law (h.1 i).1) ∧
      (∃ (R : ℕ) (M : ℕ → Matrix (Wd R) (Wd R) ℕ) (v : Wd R → ℝ), v ≠ 0 ∧
        v ᵥ* (((List.range p).map M).prod).map (Nat.cast : ℕ → ℝ) =
          (2 ^ fc h p * ∏ i ∈ Finset.range p, bb (μ i)) • v) ∧
      (∀ i < p, Sym (h.1 i).1 → bb (μ i) = 3 / 2) ∧
      ∃ i < p, ¬ Sym (h.1 i).1 ∧ bb (μ i) ≠ 3 / 2 := by
  obtain ⟨h1, μ, hμ, R, -, -, ⟨M, v, h2⟩, h3, h4⟩ := prop92_ml hp hper hm hX
  exact ⟨h1, ml h μ, ml_mem hm hμ, ⟨R, M, v, h2⟩, h3, h4⟩

end Prop92

end DZ
end Kol
