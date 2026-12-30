import KcErg
import OdAtom
import KolakoskiCore.BarrierDeriv

/-! `results/measures/keane-criteria`, Section 2.2: Corollary 7 (positive mass suffices, words in the
involutions, statistically reversible points), the arrow of time, and Theorem 8. -/
namespace Kol.Kc
open Kol.TT Kol.TZ Kol.FG Kol.DZ.Ray Kol.Aer Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.FL (Gd nuP Kp kp_good kp_iter measurable_Kp)
open Kol.OM (cpl cpl_cpl)
open scoped ENNReal
variable {x y z : ℤ → Bool} {μ ξ η : Measure (ℤ → Bool)} {T : (ℤ → Bool) → ℤ → Bool} {w : List Bool}

/-! ### Measurability and transfer -/

/-- A countable algebra which generates the Borel sets. -/
noncomputable def Alg : Set (Set (ℤ → Bool)) :=
  generateSetAlgebra (MeasurableSpace.countableGeneratingSet (ℤ → Bool))

lemma alg_count : Alg.Countable := countable_generateSetAlgebra
  (MeasurableSpace.countable_countableGeneratingSet (α := ℤ → Bool))

lemma alg_meas {s : Set (ℤ → Bool)} (h : s ∈ Alg) : MeasurableSet s := by
  have := MeasurableSpace.measurableSet_generateFrom h; rwa [Alg, Od.alg_eq] at this

/-- Two laws agree on the algebra. -/
def Agree (μ ν : Measure (ℤ → Bool)) : Prop := ∀ s ∈ Alg, μ s = ν s

lemma agree_iff {ν : Measure (ℤ → Bool)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Agree μ ν ↔ μ = ν :=
  ⟨fun h => ext_of_generate_finite _ Od.alg_eq.symm
    (fun _ hs _ ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht) h (by simp),
    fun h _ _ => by rw [h]⟩

lemma meas_agree {α : Type*} [MeasurableSpace α] {f g : α → Measure (ℤ → Bool)} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {a | Agree (f a) (g a)} := by
  have : {a | Agree (f a) (g a)} = ⋂ s ∈ Alg, {a | f a s = g a s} := by ext a; simp [Agree]
  rw [this]
  exact .biInter alg_count fun s h => measurableSet_eq_fun
    ((Measure.measurable_coe (alg_meas h)).comp hf) ((Measure.measurable_coe (alg_meas h)).comp hg)

lemma ae_comp {p : (ℤ → Bool) → Prop} (hp : MeasurableSet {x | p x})
    (h : ∀ᵐ ω ∂nu, ∀ᵐ x ∂Kp ω, p x) : ∀ᵐ x ∂nu, p x := by
  change nu {x | p x}ᶜ = 0
  have m : Measurable fun ω => Kp ω {x | p x}ᶜ :=
    (Measure.measurable_coe hp.compl).comp measurable_Kp
  rw [← lint_Kp hp.compl, lintegral_eq_zero_iff m]
  exact h

lemma kp_own : ∀ᵐ ω ∂nu, ∀ᵐ x ∂Kp ω, Kp x = Kp ω :=
  nu_mem.2.1.ae_condExpKernel_eq_of_ergodic bind_cK (cK_ergodic nu_mem)

lemma mapP' (hT : Measurable T) (ξ : Measure (ℤ → Bool)) [IsProbabilityMeasure ξ] :
    IsProbabilityMeasure (ξ.map T) :=
  ⟨by rw [Measure.map_apply hT .univ, Set.preimage_univ, measure_univ]⟩

instance (ω : ℤ → Bool) : IsProbabilityMeasure (Kp ω) :=
  inferInstanceAs (IsProbabilityMeasure (cK nu ω))

/-- The component at the image point is the image of the component. -/
theorem kp_at (hT : Measurable T) (hn : nu.map T = nu) (hg : ∀ η, Gd η → Gd (η.map T)) :
    ∀ᵐ x ∂nu, Kp (T x) = (Kp x).map T := by
  let κ : Kernel (ℤ → Bool) (ℤ → Bool) := (cK nu).map T
  have hκ ω : κ ω = (Kp ω).map T := Kernel.map_apply _ hT ω
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hT
  have hb : nu.bind κ = nu := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.bind_apply hS κ.aemeasurable]
    conv_rhs => rw [← hn, Measure.map_apply hT hS, ← lint_Kp (hT hS)]
    exact lintegral_congr fun ω => by rw [hκ, Measure.map_apply hT hS]
  have h1 := nu_mem.2.1.ae_condExpKernel_eq_of_ergodic hb
    (by filter_upwards [kp_good] with ω g; rw [hκ]; exact (hg _ g).2)
  have mm : Measurable fun x => (Kp x).map T := by
    have : (fun x => (Kp x).map T) = κ := by funext ω; exact (hκ ω).symm
    rw [this]; exact κ.measurable
  have q : ∀ᵐ x ∂nu, Agree (Kp (T x)) ((Kp x).map T) := by
    refine ae_comp (meas_agree (measurable_Kp.comp hT) mm) ?_
    filter_upwards [h1, kp_own] with ω a b
    rw [hκ] at a
    have a : ∀ᵐ x ∂Kp ω, Kp (T x) = (Kp ω).map T := ae_of_ae_map hT.aemeasurable a
    filter_upwards [a, b] with x a b
    rw [a, b]; intro _ _; rfl
  filter_upwards [q] with x h
  have := mapP' hT (Kp x)
  exact agree_iff.1 h

lemma kp_rf : ∀ᵐ x ∂nu, Kp (rf x) = (Kp x).map rf := kp_at measurable_rf nu_rf fun _ => rf_gd

lemma kp_shift : ∀ᵐ x ∂nu, Kp (zsh 1 x) = Kp x := by
  filter_upwards [kp_at (measurable_zsh 1) nu_mem.2.1.map_eq fun η h => by rwa [h.1.2.1.map_eq],
    kp_good] with x a g
  rw [a, g.1.2.1.map_eq]

/-! ### Corollary 7 -/

lemma measurable_maprf : Measurable fun η : Measure (ℤ → Bool) => η.map rf :=
  Measure.measurable_map _ measurable_rf

/-- The mass of the reversible components is 0 or 1. -/
theorem rev_zero_one : (∀ᵐ ω ∂nu, (Kp ω).map rf ≠ Kp ω) ∨ ∀ᵐ ω ∂nu, (Kp ω).map rf = Kp ω := by
  have e (ξ : Measure (ℤ → Bool)) (h : ξ ∈ MX) : Agree (ξ.map rf) ξ ↔ ξ.map rf = ξ := by
    have := MX.prob h
    have := mapP' measurable_rf ξ
    exact agree_iff
  rcases theorem6 (A := {ξ | Agree (ξ.map rf) ξ}) (meas_agree measurable_maprf measurable_id)
    (fun ξ g h => (e _ g.palm.1).2 (by rw [← Palm_rf g.1, (e _ g.1).1 h])) with h | h
  · left; filter_upwards [h, kp_good] with ω a g b using a ((e _ g.1).2 b)
  · right; filter_upwards [h, kp_good] with ω a g using (e _ g.1).1 a

/-- **Corollary 7.** The reversible components have mass 0 or 1, and mass 1 exactly when `ν` is
ergodic; a positive mass suffices. -/
theorem corollary7 : Ergodic (zsh 1) nu ↔ ¬ ∀ᵐ ω ∂nu, (Kp ω).map rf ≠ Kp ω := by
  constructor
  · intro h h'
    obtain ⟨ω, a, b⟩ := (h'.and ((theorem5.out 1 3).1 h)).exists
    exact a b
  · exact fun h => (theorem5.out 1 3).2 (rev_zero_one.resolve_left h)

/-- The generators `I, I₁, C` of the group acting on laws, numbered so that the derivative moves
each to the next one; from 3 on the identity. -/
noncomputable def gn : ℕ → Measure (ℤ → Bool) → Measure (ℤ → Bool)
  | 0 => La Iv
  | 1 => La Iw
  | 2 => fun ξ => ξ.map cpl
  | _ => id

/-- A word in the generators. -/
noncomputable def act (h : List ℕ) (ξ : Measure (ℤ → Bool)) : Measure (ℤ → Bool) := h.foldr gn ξ

lemma gn_mem (n : ℕ) (hξ : ξ ∈ MX) : gn n ξ ∈ MX := by
  match n with
  | 0 => exact La_mem good_Iv hξ
  | 1 => exact La_mem good_Iw hξ
  | 2 => exact cpl_MX hξ
  | n+3 => exact hξ

lemma act_mem (h : List ℕ) (hξ : ξ ∈ MX) : act h ξ ∈ MX := by
  induction h with
  | nil => exact hξ
  | cons n h ih => exact gn_mem n ih

lemma Palm_gn (n : ℕ) (hξ : ξ ∈ MX) : Palm (gn n ξ) = gn (n+1) (Palm ξ) := by
  match n with
  | 0 => exact Palm_Iv hξ
  | 1 => exact Palm_Iw hξ
  | 2 => exact palm_cpl hξ
  | n+3 => rfl

lemma Palm_act (h : List ℕ) (hξ : ξ ∈ MX) : Palm (act h ξ) = act (h.map (·+1)) (Palm ξ) := by
  induction h with
  | nil => rfl
  | cons n h ih =>
    change Palm (gn n (act h ξ)) = gn (n+1) (act (h.map (·+1)) (Palm ξ))
    rw [Palm_gn n (act_mem h hξ), ih]

lemma act_big (h : List ℕ) (ξ : Measure (ℤ → Bool)) :
    act (((h.map (·+1)).map (·+1)).map (·+1)) ξ = ξ := by
  induction h with
  | nil => rfl
  | cons n h ih => exact ih

/-- Three derivatives erase the involutions: `D³(Rhξ) = R D³ξ`. -/
theorem three_steps (h : List ℕ) (hξ : ξ ∈ MX) :
    Palm^[3] ((act h ξ).map rf) = (Palm^[3] ξ).map rf := by
  rw [rf_iter (act_mem h hξ)]
  have a := MX.palm_mem hξ
  have b := MX.palm_mem a
  change (Palm (Palm (Palm (act h ξ)))).map rf = _
  rw [Palm_act h hξ, Palm_act _ a, Palm_act _ b, act_big]; rfl

/-- **Corollary 7, second part.** If for some `h` in the group generated by `C, I₁, I` a positive
mass of components is fixed by `Rh`, then `ν` is ergodic. -/
theorem corollary7_words (h : List ℕ) (p : ¬ ∀ᵐ ω ∂nu, (act h (Kp ω)).map rf ≠ Kp ω) :
    Ergodic (zsh 1) nu := by
  refine corollary7.2 fun a => p ?_
  filter_upwards [kp_iter (p := fun η => η.map rf ≠ η) a 3, kp_good] with ω b g e
  refine b ?_
  rw [← three_steps h g.1, e]

/-- For `h = C`: complemented reflection. -/
theorem corollary7_cpl (p : ¬ ∀ᵐ ω ∂nu, ((Kp ω).map cpl).map rf ≠ Kp ω) : Ergodic (zsh 1) nu :=
  corollary7_words [2] p

/-! ### Frequencies -/

/-- The cylinder of a word at the origin. -/
def cy (w : List Bool) : Set (ℤ → Bool) := {x | wd x 0 w.length = w}

lemma meas_cy (w : List Bool) : MeasurableSet (cy w) := measurableSet_wd 0 w.length (· = w)

lemma zsh_cy {a : ℤ} : zsh a x ∈ cy w ↔ wd x a w.length = w := by
  change wd (zsh a x) 0 _ = w ↔ _; rw [wd_zsh, zero_add]

/-- The word `w` has frequency `c` in the right half of `x`. -/
def Fq (w : List Bool) (x : ℤ → Bool) (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (((Finset.range n).filter fun i : ℕ => wd x i w.length = w).card : ℝ)/n)
    atTop (𝓝 c)

/-- Every finite word has the same frequency as its mirror image. -/
def StatRev (x : ℤ → Bool) : Prop := ∀ w, ∃ c, Fq w x c ∧ Fq w.reverse x c

lemma count_eq (w : List Bool) (x : ℤ → Bool) (n : ℕ) :
    (((Finset.range n).filter fun i : ℕ => wd x i w.length = w).card : ℝ) =
      ∑ i ∈ Finset.range n, (cy w).indicator (fun _ => (1:ℝ)) (zsh i x) := by
  classical
  rw [Finset.card_filter]; push_cast
  exact Finset.sum_congr rfl fun i _ => by simp only [indicator_apply, zsh_cy]

lemma fq_birk (w : List Bool) (x : ℤ → Bool) (n : ℕ) :
    birkhoffAverage ℝ (zsh 1) ((cy w).indicator fun _ => (1:ℝ)) n x =
      (((Finset.range n).filter fun i : ℕ => wd x i w.length = w).card : ℝ)/n := by
  rw [count_eq, birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div]
  simp only [zsh_one_iterate]

lemma fq_erg (g : Gd ξ) : ∀ᵐ x ∂ξ, ∀ w, Fq w x (ξ.real (cy w)) := by
  have := MX.prob g.1
  refine ae_all_iff.2 fun w => ?_
  have i : Integrable ((cy w).indicator fun _ => (1:ℝ)) ξ := (integrable_const 1).indicator (meas_cy w)
  filter_upwards [g.2.ae_tendsto_birkhoffAverage i] with x h
  rw [integral_indicator_const _ (meas_cy w), smul_eq_mul, mul_one] at h
  exact h.congr fun n => fq_birk w x n

/-- Almost every point has the word frequencies of its component. -/
theorem fq_ae : ∀ᵐ x ∂nu, ∀ w, Fq w x ((Kp x).real (cy w)) := by
  refine ae_all_iff.2 fun w => ?_
  have mm : Measurable fun x => (Kp x).real (cy w) :=
    ((Measure.measurable_coe (meas_cy w)).comp measurable_Kp).ennreal_toReal
  have mc (n : ℕ) : Measurable fun x : ℤ → Bool =>
      (((Finset.range n).filter fun i : ℕ => wd x i w.length = w).card : ℝ)/n := by
    simp only [count_eq]
    refine Measurable.div_const (Finset.measurable_fun_sum (Finset.range n) fun (i : ℕ) _ => ?_) _
    exact ((measurable_const (a := (1:ℝ))).indicator (meas_cy w)).comp (measurable_zsh i)
  have s : MeasurableSet {x | Fq w x ((Kp x).real (cy w))} := by
    have e : {x | Fq w x ((Kp x).real (cy w))} = {x | Tendsto (fun n : ℕ =>
        (((Finset.range n).filter fun i : ℕ => wd x i w.length = w).card : ℝ)/n
          -(Kp x).real (cy w)) atTop (𝓝 0)} := by
      ext x; exact (tendsto_sub_nhds_zero_iff (G := ℝ)).symm
    rw [e]
    exact measurableSet_tendsto (𝓝 (0:ℝ)) fun n => (mc n).sub mm
  refine ae_comp s ?_
  filter_upwards [kp_good, kp_own] with ω g o
  filter_upwards [fq_erg g, o] with x a b
  rw [b]; exact a w

lemma rf_cy (hξ : ξ ∈ MX) (w : List Bool) : (ξ.map rf).real (cy w) = ξ.real (cy w.reverse) := by
  rw [map_measureReal_apply measurable_rf (meas_cy w),
    ← (mp_zsh hξ (-w.length)).measureReal_preimage (meas_cy w.reverse).nullMeasurableSet]
  congr 1; ext x
  rw [Set.mem_preimage, Set.mem_preimage, zsh_cy, List.length_reverse]
  change wd (rf x) 0 _ = w ↔ _
  rw [wd_rf, neg_zero, zero_sub, List.reverse_eq_iff]

/-- A law in `MX` is determined by the masses of the words. -/
lemma cy_ext (hξ : ξ ∈ MX) (hη : η ∈ MX) (h : ∀ w, ξ.real (cy w) = η.real (cy w)) : ξ = η := by
  have := MX.prob hξ
  have := MX.prob hη
  refine BD.ext_zero hξ.2.1 hη.2.1 fun n v => ?_
  have e : SymbolicDynamics.TwoSided.segCylinder 0 v = cy (List.ofFn v) := by
    ext x
    rw [SymbolicDynamics.TwoSided.mem_segCylinder]
    change _ ↔ wd x 0 (List.ofFn v).length = _
    rw [List.length_ofFn, wd, List.ofFn_inj, funext_iff]
  rw [e]; exact h _

lemma rev_iff (hξ : ξ ∈ MX) : ξ.map rf = ξ ↔ ∀ w, ξ.real (cy w) = ξ.real (cy w.reverse) := by
  constructor
  · intro h w; rw [← rf_cy hξ, h]
  · exact fun h => cy_ext (rf_MX hξ) hξ fun w => by rw [rf_cy hξ, h w]

/-- Almost every point is statistically reversible exactly when its component is reversible. -/
theorem statRev_iff : ∀ᵐ x ∂nu, (StatRev x ↔ (Kp x).map rf = Kp x) := by
  filter_upwards [fq_ae, kp_good] with x f g
  rw [rev_iff g.1]
  constructor
  · intro h w
    obtain ⟨c, a, b⟩ := h w
    rw [tendsto_nhds_unique (f w) a, tendsto_nhds_unique (f w.reverse) b]
  · exact fun h w => ⟨_, f w, by rw [h w]; exact f _⟩

/-- **Corollary 7, the display.** `ν` is ergodic exactly when with positive probability a point is
statistically reversible. -/
theorem corollary7_points : Ergodic (zsh 1) nu ↔ 0 < nu {x | StatRev x} := by
  rw [corollary7, pos_iff_ne_zero, Ne, measure_eq_zero_iff_ae_notMem, not_iff_not]
  constructor <;> intro h
  · filter_upwards [h, statRev_iff] with x a b c using a (b.1 c)
  · filter_upwards [h, statRev_iff] with x a b c using a (b.2 c)

/-! ### The arrow of time -/

/-- A real number which encodes a law. -/
noncomputable def cod (ξ : Measure (ℤ → Bool)) : ℝ :=
  embeddingReal (List Bool → ℝ) fun w => ξ.real (cy w)

lemma measurable_cod : Measurable cod :=
  (measurableEmbedding_embeddingReal _).measurable.comp
    (measurable_pi_iff.2 fun w => (Measure.measurable_coe (meas_cy w)).ennreal_toReal)

lemma cod_inj (hξ : ξ ∈ MX) (hη : η ∈ MX) (h : cod ξ = cod η) : ξ = η :=
  cy_ext hξ hη fun w => congrFun ((measurableEmbedding_embeddingReal _).injective h) w

/-- **The arrow of time.** If `ν` is not ergodic, there is a Borel sign which is invariant under the
shift and changes under reflection. -/
theorem arrow (h : ¬ Ergodic (zsh 1) nu) : ∃ Ω : (ℤ → Bool) → ℤ, Measurable Ω ∧
    (∀ x, Ω x = 1 ∨ Ω x = -1) ∧ (∀ᵐ x ∂nu, Ω (zsh 1 x) = Ω x) ∧ ∀ᵐ x ∂nu, Ω (rf x) = -Ω x := by
  have n : ∀ᵐ ω ∂nu, (Kp ω).map rf ≠ Kp ω := by
    by_contra c; exact h (corollary7.2 c)
  refine ⟨fun x => if cod (Kp x) < cod ((Kp x).map rf) then 1 else -1, ?_, fun x => ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_lt (measurable_cod.comp measurable_Kp)
      (measurable_cod.comp (measurable_maprf.comp measurable_Kp))) measurable_const measurable_const
  · dsimp only; split_ifs <;> simp
  · filter_upwards [kp_shift] with x a; rw [a]
  · filter_upwards [kp_rf, n, kp_good] with x a b g
    have e : ((Kp x).map rf).map rf = Kp x := by
      rw [Measure.map_map measurable_rf measurable_rf]
      convert Measure.map_id using 2
      funext y; exact rf_rf y
    rw [a, e]
    have ne : cod ((Kp x).map rf) ≠ cod (Kp x) := fun q => b (cod_inj (rf_MX g.1) g.1 q)
    rcases lt_or_gt_of_ne ne with l | l
    · rw [ite_eq_left l, ite_eq_right (not_lt.2 l.le)]; norm_num
    · rw [ite_eq_right (not_lt.2 l.le), ite_eq_left l]

/-! ### Theorem 8 -/

/-- `X` is uniquely ergodic: `ν` is its only invariant law. -/
def UE : Prop := ∀ μ ∈ MX, μ = nu

lemma ue_of_gd (h : ∀ ξ, Gd ξ → ξ = nu) : UE := fun μ hμ => by
  have := MX.prob hμ
  refine Measure.ext fun E hE => ?_
  conv_lhs => rw [← bind_cK (μ := μ), Measure.bind_apply hE (cK μ).aemeasurable]
  have : ∀ᵐ ω ∂μ, cK μ ω E = nu E := by
    filter_upwards [cK_mem hμ, cK_ergodic hμ] with ω a b
    rw [h _ ⟨a, b⟩]
  rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]

/-- **Theorem 8 (unique ergodicity as universal reversibility).** -/
theorem theorem8 : UE ↔ ∀ μ ∈ MX, μ.map rf = μ := by
  constructor
  · intro h μ hμ; rw [h μ hμ, nu_rf]
  · intro h
    have s ξ (hξ : ξ ∈ MX) : ξ.map cpl = ξ := sym_of_rev hξ (h ξ hξ) (h _ (La_mem good_Iv hξ))
    exact ue_of_gd fun ξ g => (lemma1_5 g.1 g.2 fun j => s _ (g.iter j).1).1

end Kol.Kc
