import AerThree
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Limit laws of colours and flips (`results/measures/almost-every-row`, Sections 1 and 5). -/
namespace Kol.Aer
open Kol.DZ Kol.DZ.Ray List MeasureTheory Filter Topology
open scoped ENNReal

variable {β γ : R} {n m : ℕ} {c : Bool} {u v w : List Bool} {y : ℕ → Bool}

lemma measurable_ta (n : ℕ) : Measurable (ta n) := by
  refine measurable_pi_iff.2 fun k => measurable_to_bool ?_
  exact meas_of_agr (n + k) fun {β γ} h => by
    rw [Set.mem_preimage, Set.mem_preimage, ta_congr n (h.mono (by omega))]

lemma measurable_pair (n : ℕ) : Measurable fun β : R => (β, ta n β) :=
  measurable_id.prodMk (measurable_ta n)

/-- The law of `(β, τ^{(n)})`, with `β` fair. -/
noncomputable def Jn (n : ℕ) : ProbabilityMeasure (R × R) :=
  ⟨fm.map fun β => (β, ta n β), ⟨by
    rw [Measure.map_apply (measurable_pair n)
      .univ, Set.preimage_univ, measure_univ]⟩⟩

/-- The average of the laws of `(β, τ^{(n)})` over `n ≤ N`. -/
noncomputable def Vn' (N : ℕ) : ProbabilityMeasure (R × R) :=
  ⟨((N : ℝ≥0∞) + 1)⁻¹ • ∑ n ∈ Finset.range (N + 1), (Jn n : Measure (R × R)), ⟨by
    rw [smul_apply, sum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      smul_eq_mul]
    rw [Nat.cast_succ, ENNReal.inv_mul_cancel (by simp) (by finiteness)]⟩⟩

/-- A limit law in the plain sense. -/
def IsLim (Λ : ProbabilityMeasure (R × R)) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j => Jn (φ j)) atTop (𝓝 Λ)

/-- An averaged limit law. -/
def IsAvg (Λ : ProbabilityMeasure (R × R)) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j => Vn' (φ j)) atTop (𝓝 Λ)

lemma Jn_real (n : ℕ) {A : Set (R × R)} (hA : MeasurableSet A) :
    (Jn n : Measure (R × R)).real A = fm.real {β | (β, ta n β) ∈ A} := by
  rw [measureReal_def, Jn, ProbabilityMeasure.coe_mk,
    Measure.map_apply (measurable_pair n)
      hA]; rfl

lemma Vn_real (N : ℕ) (A : Set (R × R)) : (Vn' N : Measure (R × R)).real A =
    ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), (Jn n : Measure (R × R)).real A := by
  rw [measureReal_def, Vn', ProbabilityMeasure.coe_mk, smul_apply, sum_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_sum (by finiteness), ENNReal.toReal_inv]
  congr 2
  norm_cast

lemma tendsto_clopen {M : ℕ → ProbabilityMeasure (R × R)} {Λ : ProbabilityMeasure (R × R)}
    (h : Tendsto M atTop (𝓝 Λ)) {A : Set (R × R)} (hA : IsClopen A) :
    Tendsto (fun j => (M j : Measure (R × R)).real A) atTop (𝓝 ((Λ : Measure (R × R)).real A)) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (by
      rw [hA.frontier_eq, measure_empty]))

/-- What passes from the laws `Jₙ` to their averages. -/
lemma avg_tendsto {A : Set (R × R)} {a : ℝ}
    (h : Tendsto (fun n => (Jn n : Measure (R × R)).real A) atTop (𝓝 a)) :
    Tendsto (fun n => (Vn' n : Measure (R × R)).real A) atTop (𝓝 a) := by
  have := (tendsto_add_atTop_iff_nat 1).2 h.cesaro
  exact this.congr fun n => (Vn_real n A).symm

/-- Occurrence in the first `m` levels, compared at `β` and `β + τ`. -/
def Dm (w : List Bool) (m : ℕ) : Set (R × R) :=
  {p | ¬ (p.1 ∈ Oe [false] w m ↔ xo p.1 p.2 ∈ Oe [false] w m)}

lemma continuous_xo : Continuous fun p : R × R => xo p.1 p.2 :=
  continuous_pi fun i => (continuous_of_discreteTopology (f := fun q : Bool × Bool => (q.1 ^^ q.2))).comp
    (g := fun q : Bool × Bool => (q.1 ^^ q.2)) (f := fun p : R × R => (p.1 i, p.2 i))
    (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))

lemma clopen_Oe (u w : List Bool) (m : ℕ) : IsClopen (Oe u w m) := isClopen_of_agr m Oe_agr

lemma clopen_Dm (w : List Bool) (m : ℕ) : IsClopen (Dm w m) := by
  have a := (clopen_Oe [false] w m).preimage (continuous_fst (X := R) (Y := R))
  have b := (clopen_Oe [false] w m).preimage continuous_xo
  have : Dm w m = (Prod.fst ⁻¹' Oe [false] w m \ (fun p : R × R => xo p.1 p.2) ⁻¹' Oe [false] w m) ∪
      ((fun p : R × R => xo p.1 p.2) ⁻¹' Oe [false] w m \ Prod.fst ⁻¹' Oe [false] w m) := by
    ext p
    simp only [Dm, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff, Set.mem_preimage]
    tauto
  rw [this]; exact (a.diff b).union (b.diff a)

/-- The probability that `w` occurs in `Φ(β)`, but not in the first `m` levels. -/
noncomputable def ep (w : List Bool) (m : ℕ) : ℝ := fm.real ({β | Oy (Phi β) w} \ Oe [false] w m)

lemma meas_OyPhi (w : List Bool) : MeasurableSet {β | Oy (Phi β) w} := measurable_Phi (meas_Oy w)

lemma ep_tendsto (w : List Bool) : Tendsto (ep w) atTop (𝓝 0) := by
  have anti : Antitone fun m => {β | Oy (Phi β) w} \ Oe [false] w (m + 1) := fun a b h =>
    Set.sdiff_subset_sdiff_right fun β (hb : w <:+: _) =>
      hb.trans (Uw_mono (by omega) (by omega) β).isInfix
  have t := tendsto_measure_iInter_atTop (μ := fm)
    (fun m => ((meas_OyPhi w).diff (Oe_meas [false] w (m + 1))).nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  have z : fm (⋂ m, {β | Oy (Phi β) w} \ Oe [false] w (m + 1)) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_Gd] with β h hb
    rw [Set.mem_iInter] at hb
    obtain ⟨n, hn, e⟩ := (oy_Phi h).1 (hb 0).1
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (hb r).2 e
  rw [z] at t
  exact (tendsto_add_atTop_iff_nat 1).1 ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t)

lemma sub_Phi (h : Gd β) (hm : 1 ≤ m) (hb : β ∈ Oe [false] w m) : Oy (Phi β) w :=
  (oy_Phi h).2 ⟨m, hm, hb⟩

lemma ae_fl {p : R → Prop} (h : ∀ᵐ β ∂fm, p β) (n : ℕ) : ∀ᵐ β ∂fm, p (fl n β) := by
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null h
  have := fm_fl n h2
  rw [h3] at this
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with β hb
  by_contra t; exact hb (h1 t)

/-- The difference of two events moves by little between two levels. -/
lemma Jn_Dm (w : List Bool) (hm : 1 ≤ m) (h : m ≤ n) :
    (Jn n : Measure (R × R)).real (Dm w m) ≤ fm.real (Dn w n) + 2 * ep w m := by
  rw [Jn_real n (clopen_Dm w m).isClosed.measurableSet]
  let X : Set R := {β | Oy (Phi β) w} \ Oe [false] w m
  have mX : MeasurableSet X := (meas_OyPhi w).diff (Oe_meas _ _ _)
  have e : fm.real (fl n ⁻¹' X) = ep w m := by rw [measureReal_def, fm_fl n mX]; rfl
  have : fm.real {β | (β, ta n β) ∈ Dm w m} ≤ fm.real (Dn w n ∪ (X ∪ fl n ⁻¹' X)) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_Gd, ae_fl ae_Gd n] with β g g' hb
    by_contra k
    have k1 : β ∉ Dn w n := fun q => k (.inl q)
    have k2 : β ∉ X := fun q => k (.inr (.inl q))
    have k3 : fl n β ∉ X := fun q => k (.inr (.inr q))
    have up {γ : R} (h' : γ ∈ Oe [false] w m) : γ ∈ Oe [false] w n :=
      IsInfix.trans h' (Uw_mono hm h γ).isInfix
    have dn {γ : R} (hg : Gd γ) (h' : γ ∈ Oe [false] w n) (kk : γ ∉ X) : γ ∈ Oe [false] w m := by
      by_contra t; exact kk ⟨sub_Phi hg (by omega) h', t⟩
    refine hb ⟨fun a => ?_, fun a => ?_⟩
    · refine dn g' ?_ k3
      by_contra t; exact k1 (.inl ⟨up a, t⟩)
    · refine dn g ?_ k2
      by_contra t; exact k1 (.inr ⟨up (γ := fl n β) a, t⟩)
  refine this.trans ((measureReal_union_le _ _).trans ?_)
  have := measureReal_union_le (μ := fm) X (fl n ⁻¹' X)
  rw [e] at this
  change _ ≤ ep w m + ep w m at this
  linarith

/-- What is used about a limit law: the colours and the crossed colours are fair, and (Lemma 3) a
word occurs in `Φ(β + τ)` if and only if it occurs in `Φ(β)`. -/
structure Fairly (Λ : Measure (R × R)) : Prop where
  fst : Λ.map Prod.fst = fm
  xor : Λ.map (fun p => xo p.1 p.2) = fm
  cross : ∀ᵐ p ∂Λ, ∀ w, Oy (Phi p.1) w ↔ Oy (Phi (xo p.1 p.2)) w

lemma law_eq {M : ℕ → ProbabilityMeasure (R × R)} {Λ : ProbabilityMeasure (R × R)}
    (h : Tendsto M atTop (𝓝 Λ)) {f : R × R → R} (hf : Continuous f)
    (e : ∀ A, MeasurableSet A → Tendsto (fun j => (M j : Measure (R × R)).real (f ⁻¹' A)) atTop
      (𝓝 (fm.real A))) : (Λ : Measure (R × R)).map f = fm := by
  have : IsProbabilityMeasure ((Λ : Measure (R × R)).map f) :=
    ⟨by rw [Measure.map_apply hf.measurable .univ, Set.preimage_univ, measure_univ]⟩
  refine ext_Cy fun n v => ?_
  have c : IsClopen (Cy n v) := isClopen_of_agr n fun {β γ} t =>
    ⟨fun s k hk => (t k hk).symm.trans (s k hk), fun s k hk => (t k hk).trans (s k hk)⟩
  have := tendsto_nhds_unique (tendsto_clopen h (c.preimage hf)) (e _ (measurableSet_Cy n v))
  rw [Measure.map_apply hf.measurable (measurableSet_Cy n v)]
  exact (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1 this

lemma fairly_of {M : ℕ → ProbabilityMeasure (R × R)} {Λ : ProbabilityMeasure (R × R)}
    (h : Tendsto M atTop (𝓝 Λ))
    (h1 : ∀ A, MeasurableSet A → ∀ j, (M j : Measure (R × R)).real (Prod.fst ⁻¹' A) = fm.real A)
    (h2 : ∀ A, MeasurableSet A → ∀ j,
      (M j : Measure (R × R)).real ((fun p : R × R => xo p.1 p.2) ⁻¹' A) = fm.real A)
    (h3 : ∀ w, ∀ m ≥ 1, ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) ∧
      ∀ j, (M j : Measure (R × R)).real (Dm w m) ≤ s j + 2 * ep w m) :
    Fairly (Λ : Measure (R × R)) := by
  have f1 : (Λ : Measure (R × R)).map Prod.fst = fm :=
    law_eq h continuous_fst fun A hA => by simp only [h1 A hA, tendsto_const_nhds]
  have f2 : (Λ : Measure (R × R)).map (fun p => xo p.1 p.2) = fm :=
    law_eq h continuous_xo fun A hA => by simp only [h2 A hA, tendsto_const_nhds]
  refine ⟨f1, f2, ae_all_iff.2 fun w => ?_⟩
  have g1 : ∀ᵐ p ∂(Λ : Measure (R × R)), Gd p.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (f1 ▸ ae_Gd)
  have g2 : ∀ᵐ p ∂(Λ : Measure (R × R)), Gd (xo p.1 p.2) :=
    ae_of_ae_map continuous_xo.measurable.aemeasurable (f2 ▸ ae_Gd)
  let D : Set (R × R) := {p | ¬ (Oy (Phi p.1) w ↔ Oy (Phi (xo p.1 p.2)) w)}
  change (Λ : Measure (R × R)) D = 0
  have bd (m : ℕ) (hm : 1 ≤ m) : (Λ : Measure (R × R)).real D ≤ 4 * ep w m := by
    let X : Set R := {β | Oy (Phi β) w} \ Oe [false] w m
    have mX : MeasurableSet X := (meas_OyPhi w).diff (Oe_meas _ _ _)
    have e1 : (Λ : Measure (R × R)).real (Prod.fst ⁻¹' X) = ep w m := by
      rw [measureReal_def, ← Measure.map_apply measurable_fst mX, f1]; rfl
    have e2 : (Λ : Measure (R × R)).real ((fun p : R × R => xo p.1 p.2) ⁻¹' X) = ep w m := by
      rw [measureReal_def, ← Measure.map_apply continuous_xo.measurable mX, f2]; rfl
    have a : (Λ : Measure (R × R)).real D ≤ (Λ : Measure (R × R)).real (Dm w m ∪
        (Prod.fst ⁻¹' X ∪ (fun p : R × R => xo p.1 p.2) ⁻¹' X)) := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [g1, g2] with p q1 q2 hp
      by_contra k
      have k1 : p ∉ Dm w m := fun q => k (.inl q)
      have k2 : p.1 ∉ X := fun q => k (.inr (.inl q))
      have k3 : xo p.1 p.2 ∉ X := fun q => k (.inr (.inr q))
      have i {γ : R} (hg : Gd γ) (kk : γ ∉ X) : Oy (Phi γ) w ↔ γ ∈ Oe [false] w m :=
        ⟨fun a => by_contra fun t => kk ⟨a, t⟩, sub_Phi hg hm⟩
      exact hp ((i q1 k2).trans ((not_not.1 k1).trans (i q2 k3).symm))
    have b : (Λ : Measure (R × R)).real (Dm w m) ≤ 2 * ep w m := by
      obtain ⟨s, s1, s2⟩ := h3 w m hm
      have := le_of_tendsto_of_tendsto' (tendsto_clopen h (clopen_Dm w m))
        (s1.add_const (2 * ep w m)) s2
      rwa [zero_add] at this
    have c := measureReal_union_le (μ := (Λ : Measure (R × R))) (Dm w m)
      (Prod.fst ⁻¹' X ∪ (fun p : R × R => xo p.1 p.2) ⁻¹' X)
    have d := measureReal_union_le (μ := (Λ : Measure (R × R))) (Prod.fst ⁻¹' X)
      ((fun p : R × R => xo p.1 p.2) ⁻¹' X)
    linarith
  have := ge_of_tendsto ((ep_tendsto w).const_mul 4) (eventually_atTop.2 ⟨1, bd⟩)
  rw [mul_zero] at this
  exact (measureReal_eq_zero_iff (by finiteness)).1 (le_antisymm this measureReal_nonneg)

lemma Jn_fst (n : ℕ) {A : Set R} (hA : MeasurableSet A) :
    (Jn n : Measure (R × R)).real (Prod.fst ⁻¹' A) = fm.real A := Jn_real n (measurable_fst hA)

lemma Jn_xor (n : ℕ) {A : Set R} (hA : MeasurableSet A) :
    (Jn n : Measure (R × R)).real ((fun p : R × R => xo p.1 p.2) ⁻¹' A) = fm.real A := by
  rw [Jn_real n (continuous_xo.measurable hA)]
  exact congrArg ENNReal.toReal (fm_fl n hA)

lemma Jn_cross (w : List Bool) (hm : 1 ≤ m) : ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) ∧
    ∀ n, (Jn n : Measure (R × R)).real (Dm w m) ≤ s n + 2 * ep w m := by
  refine ⟨fun n => if m ≤ n then fm.real (Dn w n) else 1, ?_, fun n => ?_⟩
  · refine (three_cross w).congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [ite_eq_left hn]
  · by_cases t : m ≤ n
    · simp only [ite_eq_left t]; exact Jn_Dm w hm t
    · simp only [ite_eq_right t]
      have : (0 : ℝ) ≤ ep w m := measureReal_nonneg
      have := measureReal_le_one (μ := (Jn n : Measure (R × R))) (s := Dm w m)
      linarith

theorem IsLim.fairly {Λ : ProbabilityMeasure (R × R)} (h : IsLim Λ) : Fairly (Λ : Measure (R × R)) := by
  obtain ⟨φ, h1, h2⟩ := h
  refine fairly_of h2 (fun A hA j => Jn_fst _ hA) (fun A hA j => Jn_xor _ hA) fun w m hm => ?_
  obtain ⟨s, s1, s2⟩ := Jn_cross w hm
  exact ⟨s ∘ φ, s1.comp h1.tendsto_atTop, fun j => s2 _⟩

theorem IsAvg.fairly {Λ : ProbabilityMeasure (R × R)} (h : IsAvg Λ) : Fairly (Λ : Measure (R × R)) := by
  obtain ⟨φ, h1, h2⟩ := h
  have cst (N : ℕ) (a : ℝ) : ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ _n ∈ Finset.range (N + 1), a = a := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
  refine fairly_of h2 (fun A hA j => ?_) (fun A hA j => ?_) fun w m hm => ?_
  · rw [Vn_real]; simp only [Jn_fst _ hA, cst]
  · rw [Vn_real]; simp only [Jn_xor _ hA, cst]
  · obtain ⟨s, s1, s2⟩ := Jn_cross w hm
    refine ⟨_, ((tendsto_add_atTop_iff_nat 1).2 s1.cesaro).comp h1.tendsto_atTop, fun j => ?_⟩
    rw [Vn_real, ← cst (φ j) (2 * ep w m)]
    change _ ≤ ((φ j + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (φ j + 1), s n + _
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => s2 n) (by positivity)

end Kol.Aer
