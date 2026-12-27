/-
dekking-zero-one, §3: upward histories of subshifts, the ergodic minimising law, and the limit
lemma behind Lemma 3.1 (i) and (v).
-/
import KolakoskiCore.DZSpace

/-!
`Hi B` is the space of sequences `(Y_i)_{i ≥ 0}` in `𝒮_Z` with `ΔY_{i+1} = Y_i`; the shift `sg`
moves up one level (it is a homeomorphism, so `Hi B` is the natural extension of `T`).

* `exists_minLaw`: an ergodic `sg`-invariant law whose level-`0` marginal minimises `∫ f` among all
  stationary subshift laws.
* `MinLaw.limit`: for a generic history, limits of the empirical laws of arbitrary paths
  `z_j ∈ Y_j`, `Δz_{j+1} = z_j`, are carried by pairs `(Y, z)` with `z` dense in `Y`.
* `MinLaw.ae_directed` (Lemma 3.1 (i)), `MinLaw.local_forcing` (Lemma 3.1 (v)).
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology

variable {B : Base}

/-- Upward histories. -/
abbrev Hi (B : Base) : Type := {Y : ℕ → Sh B // ∀ i, T (Y (i + 1)) = Y i}

lemma isClosed_Hi : IsClosed {Y : ℕ → Sh B | ∀ i, T (Y (i + 1)) = Y i} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_eq (continuous_T.comp (continuous_apply _))
    (continuous_apply _)

instance : CompactSpace (Hi B) := isCompact_iff_compactSpace.1 isClosed_Hi.isCompact

instance : SecondCountableTopology (Hi B) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance : TopologicalSpace.MetrizableSpace (Hi B) :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable _

instance : Nonempty (Hi B) := ⟨⟨fun _ => full B, fun _ => T_full⟩⟩

/-- The shift up one level. -/
def sg (h : Hi B) : Hi B := ⟨fun i => h.1 (i + 1), fun i => h.2 (i + 1)⟩

lemma continuous_sg : Continuous (sg : Hi B → Hi B) :=
  continuous_induced_rng.2 (continuous_pi fun i => (continuous_apply (i + 1)).comp
    continuous_subtype_val)

/-- Level `i` of a history. -/
def ev (i : ℕ) (h : Hi B) : Sh B := h.1 i

lemma continuous_ev (i : ℕ) : Continuous (ev i : Hi B → Sh B) :=
  (continuous_apply i).comp continuous_subtype_val

lemma measurable_ev (i : ℕ) : Measurable (ev i : Hi B → Sh B) := (continuous_ev i).measurable

lemma sg_iter (n i : ℕ) (h : Hi B) : (sg^[n] h).1 i = h.1 (i + n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (sg^[n] h).1 (i + 1) = _
    rw [ih, add_right_comm, add_assoc]

lemma T_iter (h : Hi B) (i k : ℕ) : T^[k] (h.1 (i + k)) = h.1 i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ← add_assoc, h.2, ih]

/-- The history `T^m Y, …, T Y, Y, Δ⁻¹Y, …`. -/
def above (m : ℕ) (Y : Sh B) : Hi B := ⟨fun i => if i ≤ m then T^[m - i] Y else Up^[i - m] Y, by
  intro i
  beta_reduce
  by_cases h : i + 1 ≤ m
  · rw [ite_eq_left h, ite_eq_left (by omega), ← Function.iterate_succ_apply' T,
      show (m - (i + 1)).succ = m - i by omega]
  · by_cases h' : i ≤ m
    · obtain rfl : i = m := by omega
      simp [T_Up]
    · rw [ite_eq_right h, ite_eq_right h', show i + 1 - m = (i - m) + 1 by omega,
        Function.iterate_succ_apply', T_Up]⟩

/-- `λ` is a stationary subshift law. -/
def Stat (ρ : Measure (Sh B)) : Prop := IsProbabilityMeasure ρ ∧ MeasurePreserving T ρ ρ

lemma integrable_fS (ρ : Measure (Sh B)) [IsFiniteMeasure ρ] : Integrable fS ρ :=
  (BoundedContinuousFunction.mkOfCompact ⟨fS, continuous_fS⟩).integrable ρ

/-- An ergodic law on histories whose marginal minimises `∫ f` among stationary laws. -/
structure MinLaw (μ : Measure (Hi B)) : Prop where
  prob : IsProbabilityMeasure μ
  erg : Ergodic sg μ
  min : ∀ ρ : Measure (Sh B), Stat ρ → ∫ h, fS (ev 0 h) ∂μ ≤ ∫ Y, fS Y ∂ρ

theorem exists_minLaw (B : Base) : ∃ μ : Measure (Hi B), MinLaw μ := by
  obtain ⟨π, -, hπE, hπ⟩ := exists_ergodic_isMaxOn_integral (continuous_T (B := B))
    (BoundedContinuousFunction.mkOfCompact ⟨fun Y => -fS Y, continuous_fS.neg⟩)
  obtain ⟨μ, -, hμE, hμ⟩ := exists_ergodic_isMaxOn_integral (continuous_sg (B := B))
    (BoundedContinuousFunction.mkOfCompact ⟨fun h => -fS (ev 0 h),
      (continuous_fS.comp (continuous_ev 0)).neg⟩)
  obtain ⟨Y, hY⟩ := (hπE.ae_tendsto_birkhoffAverage (integrable_fS _)).exists
  obtain ⟨ν, U, hU, hν, hlim⟩ := exists_invariant_limit (continuous_sg (B := B))
    (fun k => above (k - 1) Y) tendsto_id
  have h1 : ∫ h, fS (ev 0 h) ∂(ν : Measure (Hi B)) = ∫ Y, fS Y ∂(π : Measure (Sh B)) := by
    refine tendsto_nhds_unique (hlim _ (continuous_fS.comp (continuous_ev 0)))
      ((hY.mono_left hU).congr fun k => ?_)
    simp only [birkhoffAverage, birkhoffSum, id]
    congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    simp only [ev, sg_iter, zero_add, above]
    rw [ite_eq_left (by omega)]
  refine ⟨μ, inferInstance, hμE, fun ρ ⟨hρ, hρT⟩ => ?_⟩
  have h2 := hμ (show ν ∈ _ from hν)
  have h3 := hπ (show (⟨ρ, hρ⟩ : ProbabilityMeasure (Sh B)) ∈ _ from hρT)
  simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, integral_neg,
    Set.mem_ofPred_eq] at h2 h3
  have h3' : -∫ Y, fS Y ∂ρ ≤ -∫ Y, fS Y ∂(π : Measure (Sh B)) := h3
  linarith

/-! ### Generic histories -/

/-- `CY = Y`. -/
def Sym (Y : Set (ℤ → Bool)) : Prop := ∀ x ∈ Y, cpl x ∈ Y

/-- The complement of a word. -/
def cw (w : List Bool) : List Bool := w.map (!·)

@[simp] lemma length_cw (w : List Bool) : (cw w).length = w.length := by simp [cw]
@[simp] lemma cw_cw (w : List Bool) : cw (cw w) = w := by simp [cw, Function.comp_def]
lemma wd_cpl' (x : ℤ → Bool) (a : ℤ) (n : ℕ) : wd (cpl x) a n = cw (wd x a n) := wd_cpl x a n

lemma sym_iff {Y : Sh B} : Sym Y.1 ↔ ∀ w ∈ Lg Y.1, cw w ∈ Lg Y.1 := by
  constructor
  · rintro h w ⟨x, hx, a, hw⟩
    exact ⟨cpl x, h x hx, a, by rw [wd_cpl', length_cw, hw]⟩
  · intro h x hx
    refine mem_of_words Y.2.closed Y.2.inv fun n => ?_
    rw [wd_cpl']; exact h _ (wd_mem_Lg hx _ _)

lemma measurableSet_sym : MeasurableSet {Y : Sh B | Sym Y.1} := by
  have : {Y : Sh B | Sym Y.1} = ⋂ w, ({Y | w ∈ Lg Y.1}ᶜ ∪ {Y | cw w ∈ Lg Y.1}) := by
    ext Y; simp [sym_iff, imp_iff_not_or]
  rw [this]
  exact .iInter fun w => (isClopen_occ w).isOpen.measurableSet.compl.union
    (isClopen_occ _).isOpen.measurableSet

lemma measurableSet_directed : MeasurableSet {Y : Sh B | OM.Directed Y.1} := by
  have : {Y : Sh B | OM.Directed Y.1} = ⋂ u, ⋂ v, ({Y | u ∈ Lg Y.1}ᶜ ∪ ({Y | v ∈ Lg Y.1}ᶜ ∪
      ⋃ V, ⋃ _ : u <:+: V ∧ v <:+: V, {Y | V ∈ Lg Y.1})) := by
    ext Y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
      Set.mem_iUnion, exists_prop, ← imp_iff_not_or]
    exact ⟨fun h u v hu hv => (h u hu v hv).imp fun V hV => ⟨hV.2, hV.1⟩,
      fun h u hu v hv => (h u v hu hv).imp fun V hV => ⟨hV.2, hV.1⟩⟩
  rw [this]
  have h := fun w => (isClopen_occ (B := B) w).isOpen.measurableSet
  exact .iInter fun u => .iInter fun v => (h u).compl.union ((h v).compl.union
    (.iUnion fun V => .iUnion fun _ => h V))

open Classical in
/-- The histories `H n` have, along their levels `1, …, n`, asymptotically the `μ`-frequencies of the
events `cyl F`, and of `CY ≠ Y`. -/
def GoodS (μ : Measure (Hi B)) (H : ℕ → Hi B) : Prop :=
  (∀ F : Finset (List Bool), Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
    ∑ j ∈ Finset.range n, if (H n).1 (j + 1) ∈ cyl B F then (1 : ℝ) else 0) atTop
      (𝓝 (μ.real {h | ev 0 h ∈ cyl B F}))) ∧
  Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
    ∑ j ∈ Finset.range n, if ¬ Sym ((H n).1 (j + 1)).1 then (1 : ℝ) else 0) atTop
      (𝓝 (μ.real {h | ¬ Sym (ev 0 h).1}))

/-- The history is generic for the events at level `1`: all `cyl F`, and `CY ≠ Y`. -/
def Good (μ : Measure (Hi B)) (h : Hi B) : Prop := GoodS μ fun _ => h

namespace MinLaw

variable {μ : Measure (Hi B)}

lemma preim (hμ : MinLaw μ) {A : Set (Sh B)} (hA : MeasurableSet A) (i : ℕ) :
    μ {h | ev i h ∈ A} = μ {h | ev 0 h ∈ A} := by
  refine Eq.trans ?_ ((hμ.erg.toMeasurePreserving.iterate i).measure_preimage
    ((measurable_ev 0 hA).nullMeasurableSet))
  congr 1; ext h; simp [ev, sg_iter]

lemma ae_level (hμ : MinLaw μ) {A : Set (Sh B)} (hA : MeasurableSet A)
    (h0 : ∀ᵐ h ∂μ, ev 0 h ∈ A) : ∀ᵐ h ∂μ, ∀ i, h.1 i ∈ A := by
  refine ae_all_iff.2 fun i => ?_
  rw [ae_iff] at h0 ⊢
  exact (hμ.preim hA.compl i).trans h0

lemma freq (hμ : MinLaw μ) {A : Set (Sh B)} (hA : MeasurableSet A) [DecidablePred (· ∈ A)] :
    ∀ᵐ h ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ j ∈ Finset.range n, if h.1 (j + 1) ∈ A then (1 : ℝ) else 0) atTop
        (𝓝 (μ.real {h | ev 0 h ∈ A})) := by
  have := hμ.prob
  have hm : MeasurableSet {h : Hi B | ev 1 h ∈ A} := measurable_ev 1 hA
  have h1 := hμ.erg.ae_tendsto_birkhoffAverage
    ((integrable_const (1 : ℝ)).indicator hm)
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    hμ.preim hA 1] at h1
  filter_upwards [h1] with h hh
  refine hh.congr fun n => ?_
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Set.indicator, Set.mem_ofPred_eq, ev, sg_iter, add_comm 1 j]

theorem ae_good (hμ : MinLaw μ) : ∀ᵐ h ∂μ, Good μ h := by
  classical
  refine (ae_all_iff.2 fun F => ?_).and ?_
  · convert hμ.freq (isClopen_cyl F).isOpen.measurableSet
  · convert hμ.freq (measurableSet_sym (B := B)).compl using 1

/-- The level-`0` marginal is stationary. -/
lemma stat (hμ : MinLaw μ) : Stat (μ.map (ev 0)) := by
  have := hμ.prob
  refine ⟨(Measure.isProbabilityMeasure_map_iff (measurable_ev 0).aemeasurable).2 inferInstance,
    continuous_T.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply continuous_T.measurable hA, Measure.map_apply (measurable_ev 0) hA,
    Measure.map_apply (measurable_ev 0) (continuous_T.measurable hA)]
  have := hμ.preim (continuous_T.measurable hA) 1
  refine Eq.trans this.symm ?_
  congr 1; ext h
  change T (h.1 (0 + 1)) ∈ A ↔ h.1 0 ∈ A
  rw [h.2 0]

end MinLaw

/-! ### Paths and their limits -/

/-- The pairs `z ∈ Y`. -/
abbrev Pr (B : Base) : Type := {p : Sh B × (ℤ → Bool) // p.2 ∈ p.1.1}

/-- "`φ` of the central block of `z` lies in `L(Y)`" is clopen. -/
lemma isClopen_block (φ : List Bool → List Bool) (a : ℤ) (n : ℕ) :
    IsClopen {p : Sh B × (ℤ → Bool) | φ (wd p.2 a n) ∈ Lg p.1.1} := by
  have e : {p : Sh B × (ℤ → Bool) | φ (wd p.2 a n) ∈ Lg p.1.1} =
      ⋃ g : Fin n → Bool, ({Y : Sh B | φ (List.ofFn g) ∈ Lg Y.1} ×ˢ
        {x : ℤ → Bool | wd x a n = List.ofFn g}) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod]
    constructor
    · intro h; exact ⟨fun i => p.2 (a + i), h, rfl⟩
    · rintro ⟨g, h1, h2⟩; rw [h2]; exact h1
  rw [e]
  exact isClopen_iUnion_of_finite fun g => (isClopen_occ _).prod (isClosed_wd a n (· = _))

lemma isClosed_Pr : IsClosed {p : Sh B × (ℤ → Bool) | p.2 ∈ p.1.1} := by
  have : {p : Sh B × (ℤ → Bool) | p.2 ∈ p.1.1} =
      ⋂ a : ℤ, ⋂ n : ℕ, {p | id (wd p.2 a n) ∈ Lg p.1.1} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, id]
    exact mem_iff_words p.1.2.closed p.1.2.inv
  rw [this]; exact isClosed_iInter fun a => isClosed_iInter fun n => (isClopen_block id a n).1

instance : CompactSpace (Pr B) := isCompact_iff_compactSpace.1 isClosed_Pr.isCompact

instance : SecondCountableTopology (Pr B) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance : TopologicalSpace.MetrizableSpace (Pr B) :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable _

/-- `Ψ(Y, z) = (ΔY, Δz)`. -/
def Psi (p : Pr B) : Pr B := ⟨(T p.1.1, DD p.1.2), ⟨p.1.2, p.2, rfl⟩⟩

lemma continuous_Psi : Continuous (Psi : Pr B → Pr B) :=
  ((continuous_T.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_DD.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

/-- The point of a pair, in `Z`. -/
def pt (p : Pr B) : B.Z := ⟨p.1.2, p.1.1.2.sub p.2⟩

lemma continuous_pt : Continuous (pt : Pr B → B.Z) :=
  (continuous_snd.comp continuous_subtype_val).subtype_mk _

/-- A path of length `n` in a history: `z_j ∈ Y_j` for `j ≤ n` and `Δz_{j+1} = z_j`. -/
structure IsPath (h : Hi B) (n : ℕ) (z : ℕ → ℤ → Bool) : Prop where
  mem : ∀ j ≤ n, z j ∈ (h.1 j).1
  der : ∀ j < n, DD (z (j + 1)) = z j

lemma IsPath.mono {h : Hi B} {n m : ℕ} {z : ℕ → ℤ → Bool} (hz : IsPath h n z) (hm : m ≤ n) :
    IsPath h m z := ⟨fun j hj => hz.mem j (hj.trans hm), fun j hj => hz.der j (hj.trans_le hm)⟩

/-- Every point of level `0` starts an infinite path. -/
lemma exists_path (h : Hi B) {z : ℤ → Bool} (hz : z ∈ (h.1 0).1) :
    ∃ w : ℕ → ℤ → Bool, w 0 = z ∧ ∀ n, IsPath h n w := by
  have key : ∀ i, ∀ y ∈ (h.1 i).1, ∃ x ∈ (h.1 (i + 1)).1, DD x = y := by
    intro i y hy
    rw [← h.2 i] at hy; exact hy
  choose! g hg1 hg2 using key
  let w : ℕ → ℤ → Bool := fun n => Nat.rec z (fun i y => g i y) n
  have hw : ∀ n, w n ∈ (h.1 n).1 := fun n => by
    induction n with
    | zero => exact hz
    | succ n ih => exact hg1 n _ ih
  exact ⟨w, rfl, fun n => ⟨fun j _ => hw j, fun j _ => hg2 j _ (hw j)⟩⟩

lemma IsPath.iter {h : Hi B} {n : ℕ} {z : ℕ → ℤ → Bool} (hz : IsPath h n z) (i : ℕ) (hi : i ≤ n) :
    (Psi^[i] ⟨(h.1 n, z n), hz.mem n le_rfl⟩).1 = (h.1 (n - i), z (n - i)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := ih (by omega)
    change (T _, DD _) = _
    rw [this]
    have e : n - i = n - (i + 1) + 1 := by omega
    rw [e]; exact Prod.ext (h.2 _) (hz.der _ (by omega))

open Classical in
/-- **The limit lemma.** Along a generic history, empirical laws of paths of lengths `n k → ∞` have
a `Ψ`-invariant limit whose first marginal is the marginal of the history law; almost every pair
`(Y, z)` has `z` dense in `Y`. -/
theorem MinLaw.limitS {μ : Measure (Hi B)} (hμ : MinLaw μ) {H : ℕ → Hi B} (hh : GoodS μ H) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) {z : ℕ → ℕ → ℤ → Bool} (hz : ∀ k, IsPath (H (n k)) (n k) (z k)) :
    ∃ (lam : Measure (Pr B)) (U : Ultrafilter ℕ), IsProbabilityMeasure lam ∧
      (U : Filter ℕ) ≤ atTop ∧ MeasurePreserving Psi lam lam ∧
      lam.map (fun p => p.1.1) = μ.map (ev 0) ∧ (∀ᵐ p ∂lam, Ob (pt p) = p.1.1) ∧
      ∀ A : Set (Sh B × (ℤ → Bool)), IsClopen A → Tendsto (fun k => (n k : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (n k), if ((H (n k)).1 (j + 1), z k (j + 1)) ∈ A then (1 : ℝ) else 0) U
          (𝓝 (lam.real {p | p.1 ∈ A})) := by
  have hprob := hμ.prob
  obtain ⟨lam, U, hU, hinv, hlim⟩ := exists_invariant_limit (continuous_Psi (B := B))
    (fun k => ⟨((H (n k)).1 (n k), z k (n k)), (hz k).mem _ le_rfl⟩) hn
  have hfst : Continuous fun p : Pr B => p.1.1 := continuous_fst.comp continuous_subtype_val
  have hA : ∀ A : Set (Sh B × (ℤ → Bool)), IsClopen A → Tendsto (fun k => (n k : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (n k), if ((H (n k)).1 (j + 1), z k (j + 1)) ∈ A then (1 : ℝ) else 0) U
        (𝓝 ((lam : Measure (Pr B)).real {p | p.1 ∈ A})) := by
    intro A hA
    refine (tendsto_birkhoffAverage_indicator hlim
      (hA.preimage continuous_subtype_val)).congr fun k => ?_
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have := (hz k).iter (n k - 1 - j) (by omega)
    simp only [Set.indicator, Set.mem_preimage, this, Pi.one_apply,
      show n k - (n k - 1 - j) = j + 1 by omega]
  have hmarg : (lam : Measure (Pr B)).map (fun p => p.1.1) = μ.map (ev 0) := by
    have := (Measure.isProbabilityMeasure_map_iff (μ := (lam : Measure (Pr B)))
      hfst.aemeasurable).2 inferInstance
    refine ext_cyl fun F => ?_
    have hc := isClopen_cyl (B := B) F
    rw [Measure.map_apply hfst.measurable hc.isOpen.measurableSet,
      Measure.map_apply (measurable_ev 0) hc.isOpen.measurableSet]
    have h1 := hA (Prod.fst ⁻¹' cyl B F) (hc.preimage continuous_fst)
    have h2 := ((hh.1 F).comp hn).mono_left hU
    have h3 := tendsto_nhds_unique h1 h2
    exact (measureReal_eq_measureReal_iff).1 h3
  refine ⟨lam, U, inferInstance, hU, hinv, hmarg, ?_, hA⟩
  -- the law of the orbit closure is stationary
  have hOm : Measurable fun p : Pr B => Ob (pt p) := measurable_Ob.comp continuous_pt.measurable
  have hst : Stat ((lam : Measure (Pr B)).map fun p => Ob (pt p)) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff hOm.aemeasurable).2 inferInstance, continuous_T.measurable, ?_⟩
    rw [Measure.map_map continuous_T.measurable hOm]
    have : (T ∘ fun p : Pr B => Ob (pt p)) = (fun p => Ob (pt p)) ∘ Psi := by
      funext p; exact (Ob_DZ1 (pt p)).symm
    rw [this, ← Measure.map_map hOm continuous_Psi.measurable, hinv.map_eq]
  have h1 := hμ.min _ hst
  rw [integral_map hOm.aemeasurable continuous_fS.aestronglyMeasurable] at h1
  have h2 : ∫ h, fS (ev 0 h) ∂μ = ∫ p, fS p.1.1 ∂(lam : Measure (Pr B)) := by
    rw [← integral_map (measurable_ev 0).aemeasurable continuous_fS.aestronglyMeasurable,
      ← hmarg, integral_map hfst.aemeasurable continuous_fS.aestronglyMeasurable]
  have hle : ∀ p : Pr B, fS (Ob (pt p)) ≤ fS p.1.1 := fun p => fS_mono (Ob_sub p.2)
  have hi1 : Integrable (fun p : Pr B => fS (Ob (pt p))) (lam : Measure (Pr B)) := by
    have := integrable_fS ((lam : Measure (Pr B)).map fun p => Ob (pt p))
    exact (integrable_map_measure continuous_fS.aestronglyMeasurable hOm.aemeasurable).1 this
  have hi2 : Integrable (fun p : Pr B => fS p.1.1) (lam : Measure (Pr B)) := by
    have := (Measure.isProbabilityMeasure_map_iff (μ := (lam : Measure (Pr B)))
      hfst.aemeasurable).2 inferInstance
    exact (integrable_map_measure continuous_fS.aestronglyMeasurable hfst.aemeasurable).1
      (integrable_fS ((lam : Measure (Pr B)).map fun p => p.1.1))
  have h3 := (integral_eq_iff_of_ae_le hi1 hi2 (.of_forall hle)).1
    (le_antisymm (integral_mono hi1 hi2 hle) (h2 ▸ h1))
  filter_upwards [h3] with p hp
  by_contra hne
  exact (fS_strict (Ob_sub p.2) hne).ne hp

open Classical in
/-- `MinLaw.limitS` for one generic history. -/
theorem MinLaw.limit {μ : Measure (Hi B)} (hμ : MinLaw μ) {h : Hi B} (hh : Good μ h) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) {z : ℕ → ℕ → ℤ → Bool} (hz : ∀ k, IsPath h (n k) (z k)) :
    ∃ (lam : Measure (Pr B)) (U : Ultrafilter ℕ), IsProbabilityMeasure lam ∧
      (U : Filter ℕ) ≤ atTop ∧ MeasurePreserving Psi lam lam ∧
      lam.map (fun p => p.1.1) = μ.map (ev 0) ∧ (∀ᵐ p ∂lam, Ob (pt p) = p.1.1) ∧
      ∀ A : Set (Sh B × (ℤ → Bool)), IsClopen A → Tendsto (fun k => (n k : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (n k), if (h.1 (j + 1), z k (j + 1)) ∈ A then (1 : ℝ) else 0) U
          (𝓝 (lam.real {p | p.1 ∈ A})) :=
  hμ.limitS hh hn hz

/-- An orbit closure is language-transitive. -/
lemma directed_Ob (x : B.Z) : OM.Directed (Ob x).1 := by
  intro u hu v hv
  obtain ⟨a, ha⟩ := mem_Lg_Ob.1 hu
  obtain ⟨b, hb⟩ := mem_Lg_Ob.1 hv
  exact directed_aux (self_mem_Ob x) ha hb

/-- **Lemma 3.1 (i)**: almost surely every level is language-transitive. -/
theorem MinLaw.ae_directed {μ : Measure (Hi B)} (hμ : MinLaw μ) :
    ∀ᵐ h ∂μ, ∀ i, OM.Directed (h.1 i).1 := by
  have := hμ.prob
  refine hμ.ae_level measurableSet_directed ?_
  obtain ⟨h, hh⟩ := hμ.ae_good.exists
  obtain ⟨z, hz⟩ := (h.1 0).2.ne
  obtain ⟨w, -, hw⟩ := exists_path h hz
  obtain ⟨lam, -, -, -, -, hm, hd, -⟩ := hμ.limit hh tendsto_id (z := fun _ => w) fun k => hw k
  have hfst : Measurable fun p : Pr B => p.1.1 :=
    (continuous_fst.comp continuous_subtype_val).measurable
  have h1 : ∀ᵐ Y ∂(lam.map fun p : Pr B => p.1.1), OM.Directed Y.1 := by
    rw [ae_map_iff hfst.aemeasurable measurableSet_directed]
    filter_upwards [hd] with p hp
    rw [← hp]; exact directed_Ob _
  rw [hm, ae_map_iff (measurable_ev 0).aemeasurable measurableSet_directed] at h1
  exact h1

/-- The central block `z[-M, M]`. -/
def Bl (M : ℕ) (z : ℤ → Bool) : List Bool := wd z (-M) (2 * M + 1)

lemma Bl_infix {m M : ℕ} (h : m ≤ M) (z : ℤ → Bool) : Bl m z <:+: Bl M z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨wd z (-(m + d : ℕ)) d, wd z (m + 1) d, ?_⟩
  rw [Bl, Bl, show 2 * (m + d) + 1 = d + (2 * m + 1) + d by ring, wd_add _ _ (d + (2 * m + 1)) d,
    wd_add _ _ d (2 * m + 1), show -((m + d : ℕ) : ℤ) + (d : ℕ) = -(m : ℤ) by push_cast; ring,
    show -((m + d : ℕ) : ℤ) + ((d + (2 * m + 1) : ℕ) : ℤ) = m + 1 by push_cast; ring]

/-- `j` is a violation at radius `M` for the path `z`: level `j + 1` is not symmetric, but contains
the complement of the central block of `z_{j+1}`. -/
def Viol (h : Hi B) (z : ℕ → ℤ → Bool) (M j : ℕ) : Prop :=
  ¬ Sym (h.1 (j + 1)).1 ∧ cw (Bl M (z (j + 1))) ∈ Lg (h.1 (j + 1)).1

lemma cw_infix {u v : List Bool} (h : u <:+: v) : cw u <:+: cw v := by
  obtain ⟨A, C, rfl⟩ := h; exact ⟨cw A, cw C, by simp [cw]⟩

open Classical in
/-- **Lemma 3.1 (v)**, uniform local forcing, along a generic sequence of histories. -/
theorem MinLaw.local_forcingS {μ : Measure (Hi B)} (hμ : MinLaw μ) {H : ℕ → Hi B} (hh : GoodS μ H)
    {ε : ℝ} (hε : 0 < ε) : ∃ M n₀, ∀ n ≥ n₀, ∀ z, IsPath (H n) n z →
      (((Finset.range n).filter (Viol (H n) z M)).card : ℝ) ≤ ε * n := by
  have hprob := hμ.prob
  by_contra hcon
  push Not at hcon
  choose n hn z hz hv using fun k : ℕ => hcon k k
  have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  obtain ⟨lam, U, hlam, hU, -, hm, hd, hA⟩ := hμ.limitS hh hn' hz
  have hfst : Measurable fun p : Pr B => p.1.1 :=
    (continuous_fst.comp continuous_subtype_val).measurable
  let A : ℕ → Set (Sh B × (ℤ → Bool)) := fun m => {p | cw (Bl m p.2) ∈ Lg p.1.1}ᶜ
  have hAc : ∀ m, IsClopen (A m) := fun m => (isClopen_block cw _ _).compl
  set c := μ.real {h | ¬ Sym (ev 0 h).1}
  -- the frequency bound at every fixed radius
  have hbd : ∀ m, lam.real {p | p.1 ∈ A m} ≤ c - ε := by
    intro m
    refine le_of_tendsto_of_tendsto (hA _ (hAc m))
      (((hh.2.comp hn').sub_const ε).mono_left hU) (hU ?_)
    filter_upwards [eventually_ge_atTop (m + 1)] with k hk
    have hnk : (0 : ℝ) < n k := by exact_mod_cast (show 0 < n k by have := hn k; omega)
    simp only [Function.comp]
    have h1 : (∑ j ∈ Finset.range (n k), if ((H (n k)).1 (j + 1), z k (j + 1)) ∈ A m then (1 : ℝ) else 0) +
        (((Finset.range (n k)).filter (Viol (H (n k)) (z k) k)).card : ℝ) ≤
        ∑ j ∈ Finset.range (n k), if ¬ Sym ((H (n k)).1 (j + 1)).1 then (1 : ℝ) else 0 := by
      rw [Finset.card_filter]; push_cast
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      by_cases hs : Sym ((H (n k)).1 (j + 1)).1
      · have h2 : ((H (n k)).1 (j + 1), z k (j + 1)) ∉ A m := fun hc =>
          hc (sym_iff.1 hs _ (wd_mem_Lg ((hz k).mem _ hj) _ _))
        have h3 : ¬ Viol (H (n k)) (z k) k j := fun hc => hc.1 hs
        simp [h2, h3, hs]
      · by_cases h3 : Viol (H (n k)) (z k) k j
        · have h2 : ((H (n k)).1 (j + 1), z k (j + 1)) ∉ A m := fun hc =>
            hc (Lg_infix (cw_infix (Bl_infix (by omega) _)) h3.2)
          simp [h2, h3, hs]
        · simp only [h3, hs, ite_false, add_zero, not_false_eq_true, ite_true]
          split_ifs <;> norm_num
    have h2 : (n k : ℝ)⁻¹ * (ε * n k) = ε := by field_simp
    have h3 := mul_le_mul_of_nonneg_left (h1.trans' (add_le_add le_rfl (hv k).le))
      (inv_nonneg.2 hnk.le)
    rw [mul_add, h2] at h3
    refine le_sub_iff_add_le.2 ?_
    convert h3
  -- letting the radius grow
  have hmono : Monotone fun m => {p : Pr B | p.1 ∈ A m} := fun m m' hmm p hp hc =>
    hp (Lg_infix (cw_infix (Bl_infix hmm _)) hc)
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top lam _)).comp
    (tendsto_measure_iUnion_atTop (μ := lam) hmono)
  have h1 : lam.real (⋃ m, {p : Pr B | p.1 ∈ A m}) ≤ c - ε :=
    le_of_tendsto' hlim fun m => hbd m
  have h2 : c = lam.real {p | ¬ Sym p.1.1.1} := by
    have hS := (measurableSet_sym (B := B)).compl
    have := congrArg (fun ρ => ρ {Y : Sh B | Sym Y.1}ᶜ) hm
    simp only [Measure.map_apply hfst hS, Measure.map_apply (measurable_ev 0) hS] at this
    exact (congrArg ENNReal.toReal this).symm
  have h3 : lam.real {p | ¬ Sym p.1.1.1} ≤ lam.real (⋃ m, {p : Pr B | p.1 ∈ A m}) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hd] with p hp hs
    by_contra hcon
    refine hs (sym_iff.2 fun w hw => ?_)
    have hc : ∀ m, cw (Bl m p.1.2) ∈ Lg p.1.1.1 := fun m => by
      by_contra h'; exact hcon (Set.mem_iUnion.2 ⟨m, h'⟩)
    rw [← hp] at hw
    obtain ⟨a, ha⟩ := mem_Lg_Ob.1 hw
    change wd p.1.2 a w.length = w at ha
    have hinf : w <:+: Bl (a.natAbs + w.length) p.1.2 := by
      obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le
        (show 0 ≤ a + (a.natAbs + w.length : ℕ) by omega)
      obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le
        (show r + w.length ≤ 2 * (a.natAbs + w.length) + 1 by omega)
      refine ⟨wd p.1.2 (-(a.natAbs + w.length : ℕ)) r, wd p.1.2 (a + w.length) q, ?_⟩
      rw [Bl, hq, wd_add, wd_add, show -((a.natAbs + w.length : ℕ) : ℤ) + r = a by omega, ha,
        show -((a.natAbs + w.length : ℕ) : ℤ) + ((r + w.length : ℕ) : ℤ) = a + w.length by omega]
    exact Lg_infix (cw_infix hinf) (hc _)
  linarith

open Classical in
/-- **Lemma 3.1 (v)**, uniform local forcing. -/
theorem MinLaw.local_forcing {μ : Measure (Hi B)} (hμ : MinLaw μ) {h : Hi B} (hh : Good μ h)
    {ε : ℝ} (hε : 0 < ε) : ∃ M n₀, ∀ n ≥ n₀, ∀ z, IsPath h n z →
      (((Finset.range n).filter (Viol h z M)).card : ℝ) ≤ ε * n :=
  hμ.local_forcingS hh hε

end DZ
end Kol
