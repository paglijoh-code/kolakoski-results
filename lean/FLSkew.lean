import FLTypes
import Foundations.Dynamics.Ergodic.Birkhoff

/-! free-levels: the laws for which a character is a coboundary form a measurable set.

For a character φ there is one measurable set `Dc φ` of points that has mass one for every ergodic
law for which φ is a coboundary, and mass zero for every other ergodic law. It is read off from the
averages of the twisted skew product. -/
namespace Kol.FL
open Kol.TT Kol.TZ Kol.FG Set MeasureTheory Filter Topology
open scoped ENNReal
variable {η : Measure (ℤ → Bool)}

/-- The fair coin. -/
noncomputable def coin : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count

lemma coin_null {T : Set Bool} : coin T = 0 ↔ T = ∅ := by
  rw [coin,smul_apply,smul_eq_mul,mul_eq_zero,Measure.count_eq_zero_iff]
  simp

instance : IsProbabilityMeasure coin := by
  refine ⟨?_⟩
  rw [coin,smul_apply,smul_eq_mul,Measure.count_univ]
  simp [ENNReal.inv_mul_cancel]

lemma coin_flip (b : Bool) : coin.map (fun s => (b ^^ s)) = coin := by
  cases b
  · simp
  · have i : Function.Injective fun s : Bool => (true ^^ s) := by decide
    refine Measure.ext fun T _ => ?_
    rw [Measure.map_apply (measurable_of_countable _) (Set.toFinite T).measurableSet,coin,
      smul_apply,smul_apply,← Measure.count_injective_image i,image_preimage_eq T (by
        intro s; exact ⟨!s,by cases s <;> rfl⟩)]

lemma coin_int (f : Bool → ℝ) : ∫ s, f s ∂coin = (f false + f true)/2 := by
  rw [integral_fintype (Integrable.of_finite)]
  have h : ∀ s : Bool, coin.real {s} = 2⁻¹ := fun s => by
    rw [measureReal_def,coin,smul_apply,Measure.count_singleton]; simp
  simp only [h,Fintype.sum_bool,smul_eq_mul]
  ring

/-- The skew product. -/
def Tw (φ : (ℤ → Bool) → Bool) (p : (ℤ → Bool) × Bool) : (ℤ → Bool) × Bool :=
  (zsh 1 p.1,φ p.1 ^^ p.2)

lemma tw_mp [IsFiniteMeasure η] {φ : (ℤ → Bool) → Bool} (hφ : Measurable φ)
    (h : MeasurePreserving (zsh 1) η η) :
    MeasurePreserving (Tw φ) (η.prod coin) (η.prod coin) :=
  h.skew_product (g := fun y s => (φ y ^^ s))
    (meas_xor (hφ.comp measurable_fst) measurable_snd) (.of_forall fun y => coin_flip (φ y))

lemma null_iff [IsFiniteMeasure η] {S : Set ((ℤ → Bool) × Bool)} (hS : MeasurableSet S) :
    η.prod coin S = 0 ↔ ∀ᵐ y ∂η, ∀ s, (y,s) ∉ S := by
  rw [Measure.measure_prod_null hS]
  refine eventually_congr (.of_forall fun y => ?_)
  change coin _ = 0 ↔ _
  rw [coin_null,eq_empty_iff_forall_notMem]
  rfl

/-- If φ is no coboundary, the skew product is ergodic. -/
theorem tw_ergodic [IsFiniteMeasure η] {φ : (ℤ → Bool) → Bool} (hφ : Measurable φ)
    (he : Ergodic (zsh 1) η) (h : ¬ Cob η φ) : Ergodic (Tw φ) (η.prod coin) := by
  classical
  refine erg_mk (tw_mp hφ he.toMeasurePreserving) fun S hS hT => ?_
  let u : Bool → (ℤ → Bool) → Bool := fun s y => decide ((y,s) ∈ S)
  have hu : ∀ s, Measurable (u s) := fun s =>
    measurable_to_bool (by
      convert (measurable_id.prodMk measurable_const : Measurable fun y : ℤ → Bool => (y,s)) hS
        using 1
      ext y; simp [u])
  have st : ∀ y s, u (φ y ^^ s) (zsh 1 y) = u s y := fun y s => by
    have a : (y,s) ∈ Tw φ ⁻¹' S ↔ (y,s) ∈ S := by rw [hT]
    exact decide_eq_decide.2 a
  obtain ⟨c,hc⟩ := inv_const he (g := fun y => (u false y ^^ u true y))
    (meas_xor (hu _) (hu _)) (.of_forall fun y => by
      have a := st y false
      have b := st y true
      cases e : φ y
      · rw [e] at a b
        change u false _ = _ at a
        change u true _ = _ at b
        change (u false (zsh 1 y) ^^ u true (zsh 1 y)) = _
        rw [a,b]
      · rw [e] at a b
        change u true _ = _ at a
        change u false _ = _ at b
        change (u false (zsh 1 y) ^^ u true (zsh 1 y)) = _
        rw [a,b,Bool.xor_comm])
  cases c
  · have q : ∀ᵐ y ∂η, u true y = u false y := by
      filter_upwards [hc] with y a
      cases h1 : u false y <;> cases h2 : u true y <;> simp [h1,h2] at a ⊢
    obtain ⟨d,hd⟩ := inv_const he (g := u false) (hu _) (by
      filter_upwards [q] with y a
      cases e : φ y
      · have b := st y false
        rwa [e] at b
      · have b := st y true
        rw [e,a] at b
        exact b)
    cases d
    · left
      rw [null_iff hS]
      filter_upwards [q,hd] with y a b s
      have g : u s y = false := by cases s; exacts [b,a.trans b]
      exact of_decide_eq_false g
    · right
      rw [null_iff hS.compl]
      filter_upwards [q,hd] with y a b s
      have g : u s y = true := by cases s; exacts [b,a.trans b]
      exact fun k => k (of_decide_eq_true g)
  · refine absurd ⟨u false,hu _,?_⟩ h
    filter_upwards [hc] with y a
    have b := st y false
    have b' := st y true
    cases e : φ y
    · rw [e] at b
      change u false _ = _ at b
      rw [b,Bool.false_xor]
    · rw [e] at b'
      change u false _ = _ at b'
      rw [b']
      revert a
      generalize u false y = p; generalize u true y = q
      revert p q; decide

/-- The sign of a bit. -/
def sg (b : Bool) : ℝ := if b then -1 else 1

/-- The twisted test function of a set. -/
noncomputable def tst (A : Set (ℤ → Bool)) (p : (ℤ → Bool) × Bool) : ℝ :=
  sg p.2 * A.indicator 1 p.1

lemma measurable_sg : Measurable sg := measurable_of_countable _

lemma measurable_tst {A : Set (ℤ → Bool)} (hA : MeasurableSet A) : Measurable (tst A) :=
  (measurable_sg.comp measurable_snd).mul ((measurable_one.indicator hA).comp measurable_fst)

lemma tst_le (A : Set (ℤ → Bool)) (p : (ℤ → Bool) × Bool) : |tst A p| ≤ 1 := by
  unfold tst sg
  by_cases h : p.1 ∈ A <;> cases p.2 <;> simp [h]

/-- The twisted averages, from the sign +1. -/
noncomputable def av (φ : (ℤ → Bool) → Bool) (A : Set (ℤ → Bool)) (n : ℕ) (y : ℤ → Bool) : ℝ :=
  birkhoffAverage ℝ (Tw φ) (tst A) n (y,false)

lemma measurable_av {φ : (ℤ → Bool) → Bool} (hφ : Measurable φ) {A : Set (ℤ → Bool)}
    (hA : MeasurableSet A) (n : ℕ) : Measurable (av φ A n) := by
  have m : Measurable (Tw φ) := ((measurable_zsh 1).comp measurable_fst).prodMk
    (meas_xor (hφ.comp measurable_fst) measurable_snd)
  exact (measurable_birkhoffAverage m (measurable_tst hA) n).comp
    (measurable_id.prodMk measurable_const)

/-- The countable algebra of test sets. -/
noncomputable def Alg : Set (Set (ℤ → Bool)) :=
  generateSetAlgebra (MeasurableSpace.countableGeneratingSet (ℤ → Bool))

lemma alg_count : Alg.Countable :=
  countable_generateSetAlgebra (MeasurableSpace.countable_countableGeneratingSet)

lemma alg_gen : MeasurableSpace.generateFrom Alg = (inferInstance : MeasurableSpace (ℤ → Bool)) := by
  have hg := generateFrom_generateSetAlgebra_eq
    (𝒜 := MeasurableSpace.countableGeneratingSet (ℤ → Bool))
  rwa [MeasurableSpace.generateFrom_countableGeneratingSet] at hg

lemma alg_meas {A : Set (ℤ → Bool)} (h : A ∈ Alg) : MeasurableSet A := by
  have := MeasurableSpace.measurableSet_generateFrom h
  rwa [alg_gen] at this

lemma alg_pi : IsPiSystem Alg := fun _ hs _ ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht

/-- The points where some twisted average does not tend to zero. -/
def Dc (φ : (ℤ → Bool) → Bool) : Set (ℤ → Bool) :=
  ⋃ A ∈ Alg, {y | Tendsto (fun n => av φ A n y) atTop (𝓝 0)}ᶜ

lemma measurableSet_Dc {φ : (ℤ → Bool) → Bool} (hφ : Measurable φ) : MeasurableSet (Dc φ) :=
  .biUnion alg_count fun _ hA =>
    (measurableSet_tendsto (𝓝 0) fun n => measurable_av hφ (alg_meas hA) n).compl

/-- An ergodic law without the coboundary gives `Dc φ` mass zero. -/
theorem dc_zero [IsProbabilityMeasure η] {φ : (ℤ → Bool) → Bool} (hφ : Measurable φ)
    (he : Ergodic (zsh 1) η) (h : ¬ Cob η φ) : η (Dc φ) = 0 := by
  refine (measure_biUnion_null_iff alg_count).2 fun A hA => ?_
  have mA := alg_meas hA
  have hi : Integrable (tst A) (η.prod coin) :=
    .of_bound (measurable_tst mA).aestronglyMeasurable 1 (.of_forall (tst_le A))
  have b := (tw_ergodic hφ he h).ae_tendsto_birkhoffAverage hi
  have z : ∫ p, tst A p ∂η.prod coin = 0 := by
    rw [integral_prod _ hi]
    have : ∀ y, ∫ s, tst A (y,s) ∂coin = 0 := fun y => by
      rw [coin_int]; simp [tst,sg]
    simp [this]
  rw [z] at b
  have m : MeasurableSet {p : (ℤ → Bool) × Bool |
      Tendsto (fun n => birkhoffAverage ℝ (Tw φ) (tst A) n p) atTop (𝓝 0)} := by
    have m' : Measurable (Tw φ) := ((measurable_zsh 1).comp measurable_fst).prodMk
      (meas_xor (hφ.comp measurable_fst) measurable_snd)
    exact measurableSet_tendsto (𝓝 0) fun n => measurable_birkhoffAverage m' (measurable_tst mA) n
  have c := (null_iff m.compl).1 b
  have d : ∀ᵐ y ∂η, y ∉ {y | Tendsto (fun n => av φ A n y) atTop (𝓝 0)}ᶜ :=
    c.mono fun y a => a false
  have d' := ae_iff.1 d
  simp only [not_not] at d'
  exact d'

/-- An ergodic law with the coboundary gives `Dc φ` full mass. -/
theorem dc_one [IsProbabilityMeasure η] {φ : (ℤ → Bool) → Bool}
    (he : Ergodic (zsh 1) η) (h : Cob η φ) : η (Dc φ)ᶜ = 0 := by
  obtain ⟨g,hg,e⟩ := h
  have mG : MeasurableSet {y | g y = true} := hg (measurableSet_singleton true)
  -- some test set separates the two signs
  obtain ⟨A,hA,ne⟩ : ∃ A ∈ Alg, η (A ∩ {y | g y = true}) ≠ η (A ∩ {y | g y = true}ᶜ) := by
    by_contra! no
    have eq : η.restrict {y | g y = true} = η.restrict {y | g y = true}ᶜ := by
      refine ext_of_generate_finite Alg alg_gen.symm alg_pi (fun A hA => ?_) ?_
      · rw [Measure.restrict_apply (alg_meas hA),Measure.restrict_apply (alg_meas hA)]
        exact no A hA
      · rw [Measure.restrict_apply .univ,Measure.restrict_apply .univ]
        exact no _ isSetAlgebra_generateSetAlgebra.univ_mem
    have a := congrArg (fun m : Measure (ℤ → Bool) => m {y | g y = true}) eq
    have b := congrArg (fun m : Measure (ℤ → Bool) => m {y | g y = true}ᶜ) eq
    rw [Measure.restrict_apply mG,Measure.restrict_apply mG,inter_self,inter_compl_self,
      measure_empty] at a
    rw [Measure.restrict_apply mG.compl,Measure.restrict_apply mG.compl,inter_self,
      compl_inter_self,measure_empty] at b
    have t := measure_add_measure_compl (μ := η) mG
    rw [a,← b,add_zero,measure_univ] at t
    exact zero_ne_one t
  have mA := alg_meas hA
  let f : (ℤ → Bool) → ℝ := fun y => sg (g y) * A.indicator 1 y
  have mf : Measurable f := (measurable_sg.comp hg).mul (measurable_one.indicator mA)
  have hi : Integrable f η := .of_bound mf.aestronglyMeasurable 1
    (.of_forall fun y => tst_le A (y,g y))
  have I : ∫ y, f y ∂η ≠ 0 := by
    have o : f = fun y => (A ∩ {y | g y = true}ᶜ).indicator (fun _ => (1:ℝ)) y -
        (A ∩ {y | g y = true}).indicator (fun _ => (1:ℝ)) y := by
      funext y
      by_cases h1 : y ∈ A <;> cases h2 : g y <;> simp [f,sg,h1,h2]
    rw [o,integral_sub ((integrable_const _).indicator (mA.inter mG.compl))
      ((integrable_const _).indicator (mA.inter mG)),integral_indicator (mA.inter mG.compl),
      integral_indicator (mA.inter mG)]
    simp only [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply MeasurableSet.univ,
      univ_inter]
    intro z
    refine ne ((measureReal_eq_measureReal_iff).1 ?_)
    linarith
  have it : ∀ᵐ y ∂η, ∀ k : ℕ, g (zsh 1 ((zsh 1)^[k] y)) =
      (φ ((zsh 1)^[k] y) ^^ g ((zsh 1)^[k] y)) := ae_all_iff.2 fun k =>
    (he.toMeasurePreserving.iterate k).quasiMeasurePreserving.ae e
  have b := he.ae_tendsto_birkhoffAverage hi
  refine measure_mono_null (t := {y | ¬ (Tendsto (fun n => birkhoffAverage ℝ (zsh 1) f n y) atTop
    (𝓝 (∫ y, f y ∂η)) ∧ ∀ k : ℕ, g (zsh 1 ((zsh 1)^[k] y)) =
      (φ ((zsh 1)^[k] y) ^^ g ((zsh 1)^[k] y)))}) ?_ (ae_iff.1 (b.and it))
  rintro y hy ⟨b,i⟩
  refine hy (mem_biUnion hA fun z => ?_)
  have orb : ∀ k : ℕ, (Tw φ)^[k] (y,false) = ((zsh 1)^[k] y,g ((zsh 1)^[k] y) ^^ g y) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',i k]
      simp only [Tw,Bool.xor_assoc]
  have sm : ∀ a b : Bool, sg (a ^^ b) = sg b * sg a := by
    intro a b; cases a <;> cases b <;> simp [sg]
  have av' : ∀ n, av φ A n y = sg (g y) * birkhoffAverage ℝ (zsh 1) f n y := fun n => by
    simp only [av,birkhoffAverage,birkhoffSum,smul_eq_mul]
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [orb]
    simp only [tst,f]
    rw [sm,mul_assoc]
  have l := b.const_mul (sg (g y))
  have z' : Tendsto (fun n => av φ A n y) atTop (𝓝 0) := z
  rw [show (fun n => av φ A n y) = fun n => sg (g y) * birkhoffAverage ℝ (zsh 1) f n y from
    funext av'] at z'
  have := tendsto_nhds_unique l z'
  rcases mul_eq_zero.1 this with a | a
  · revert a; cases g y <;> simp [sg]
  · exact I a

theorem dc_iff [IsProbabilityMeasure η] {φ : (ℤ → Bool) → Bool} (hφ : Measurable φ)
    (he : Ergodic (zsh 1) η) : Cob η φ ↔ η (Dc φ) ≠ 0 := by
  refine ⟨fun h z => ?_,fun h => by_contra fun g => h (dc_zero hφ he g)⟩
  have a := measure_add_measure_compl (μ := η) (measurableSet_Dc hφ)
  rw [z,dc_one he h,add_zero,measure_univ] at a
  exact zero_ne_one a

#print axioms dc_iff
end Kol.FL
