import AerLim

/-! Theorem 4 of `results/measures/almost-every-row`: the two crossing maps and averages. -/
namespace Kol.Aer
open Kol.DZ Kol.DZ.Ray List MeasureTheory Filter Topology
open scoped ENNReal

variable {β γ : R} {n m : ℕ} {c : Bool} {u v w : List Bool} {y : ℕ → Bool}

/-- The new colours after crossing the letter `a` at height `n`: the map `A` of the note for the
letter 1 and `B` for the letter 2. -/
def cr (a : Bool) : ℕ → R → R
  | 0, β => β
  | n + 1, β => Ray.cons (β 0 ^^ (Ew [a] n (tl β)).length.bodd) (cr a n (tl β))

/-- `W_n(a u; v) = W_n(a; v) W_n(u; A_a v)`. -/
lemma cross_cr (a : Bool) (u : List Bool) (n : ℕ) :
    ∀ β, Ew (a :: u) n β = Ew [a] n β ++ Ew u n (cr a n β) := by
  induction n with
  | zero => intro β; rfl
  | succ n ih => intro β; rw [Ew, ih, E_append]; rfl

lemma cr_false (n : ℕ) : ∀ β, cr false n β = fl n β := by
  induction n with
  | zero => intro β; funext i; exact (Bool.xor_false _).symm
  | succ n ih =>
    intro β; funext i
    cases i with
    | zero => rfl
    | succ i => exact congrFun (ih (tl β)) i

lemma cr_congr (a : Bool) (n : ℕ) : ∀ {β γ}, Agr n β γ → Agr n (cr a n β) (cr a n γ) := by
  induction n with
  | zero => intro _ _ _ k hk; omega
  | succ n ih =>
    intro β γ h k hk
    have h' : Agr n (tl β) (tl γ) := fun k hk => h (k + 1) (by omega)
    cases k with
    | zero => change (_ ^^ _) = (_ ^^ _); rw [h 0 hk, Ew_congr _ _ h']
    | succ k => exact ih h' k (by omega)

/-- Formula (1) for `A`, below the top letter. -/
lemma cr_top_false (n : ℕ) : ∀ β, Agr n (cr false (n + 1) β) (cr (β n) n β) := by
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro β k hk
    cases k with
    | zero => change (_ ^^ _) = (_ ^^ _); rw [Ew_top]; rfl
    | succ k => exact ih (tl β) k (by omega)

/-- Formula (1) for `B`, below the top letter. -/
lemma cr_top_true (n : ℕ) : ∀ β, Agr n (cr true (n + 1) β) (cr (β n) n (cr (β n) n β)) := by
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro β k hk
    cases k with
    | zero =>
      change (β 0 ^^ (Ew [true] (n + 1) (tl β)).length.bodd) =
        ((β 0 ^^ (Ew [β (n + 1)] n (tl β)).length.bodd) ^^
          (Ew [β (n + 1)] n (cr (β (n + 1)) n (tl β))).length.bodd)
      rw [Ew_top, show E (tl β n) [true] = [β (n + 1), β (n + 1)] from rfl, cross_cr, length_append,
        Nat.bodd_add, Bool.xor_assoc]
    | succ k => exact ih (tl β) k (by omega)

/-! ### Averages -/

/-- The average over `n ≤ N`. -/
noncomputable def av (g : ℕ → ℝ) (N : ℕ) : ℝ := ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), g n

lemma av_lim {g : ℕ → ℝ} {a : ℝ} (h : Tendsto g atTop (𝓝 a)) : Tendsto (av g) atTop (𝓝 a) :=
  (tendsto_add_atTop_iff_nat 1).2 h.cesaro

lemma av_sub (g h : ℕ → ℝ) (N : ℕ) : av (fun n => g n - h n) N = av g N - av h N := by
  rw [av, av, av, Finset.sum_sub_distrib, mul_sub]

lemma av_add (g h : ℕ → ℝ) (N : ℕ) : av (fun n => g n + h n) N = av g N + av h N := by
  rw [av, av, av, Finset.sum_add_distrib, mul_add]

lemma av_mul (c : ℝ) (g : ℕ → ℝ) (N : ℕ) : av (fun n => c * g n) N = c * av g N := by
  rw [av, av, ← Finset.mul_sum, mul_left_comm]

/-- Averages do not see finitely many terms. -/
lemma av_ev {g h : ℕ → ℝ} (e : ∀ n ≥ m, g n = h n) : Tendsto (fun N => av g N - av h N) atTop (𝓝 0) := by
  have : Tendsto (fun n => g n - h n) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [e n hn, sub_self]
  exact (av_lim this).congr (av_sub g h)

/-- A shift by 1 does not change the limits of averages. -/
lemma av_shift {g : ℕ → ℝ} (h0 : ∀ n, 0 ≤ g n) (h1 : ∀ n, g n ≤ 1) :
    Tendsto (fun N => av (fun n => g (n + 1)) N - av g N) atTop (𝓝 0) := by
  have t : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine squeeze_zero_norm (fun N => ?_) t
  have : av (fun n => g (n + 1)) N - av g N = ((N + 1 : ℕ) : ℝ)⁻¹ * (g (N + 1) - g 0) := by
    rw [av, av, ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_range_sub]
  rw [this, norm_mul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨?_, ?_⟩)
  · linarith [h0 (N + 1), h1 0]
  · linarith [h1 (N + 1), h0 0]

/-! ### Sets that depend on finitely many letters -/

/-- `D` depends on the first `m` letters of both sequences only. -/
def Fd (m : ℕ) (D : Set (R × R)) : Prop :=
  ∀ p q : R × R, Agr m p.1 q.1 → Agr m p.2 q.2 → (p ∈ D ↔ q ∈ D)

lemma Fd.mono {D : Set (R × R)} (h : Fd m D) (hn : m ≤ n) : Fd n D :=
  fun p q a b => h p q (a.mono hn) (b.mono hn)

lemma Fd.clopen {D : Set (R × R)} (h : Fd m D) : IsClopen D := by
  let r : R × R → (Fin m → Bool) × (Fin m → Bool) := fun p => (fun i => p.1 i, fun i => p.2 i)
  have hr : Continuous r := (continuous_pi fun _ => (continuous_apply _).comp continuous_fst).prodMk
    (continuous_pi fun _ => (continuous_apply _).comp continuous_snd)
  have : D = r ⁻¹' (r '' D) := by
    ext p
    refine ⟨fun hp => ⟨p, hp, rfl⟩, fun ⟨q, hq, e⟩ => (h q p (fun k hk => ?_) fun k hk => ?_).1 hq⟩
    · exact congrFun (congrArg Prod.fst e) ⟨k, hk⟩
    · exact congrFun (congrArg Prod.snd e) ⟨k, hk⟩
  rw [this]
  exact (isClopen_discrete _).preimage hr

/-- Two finite measures with the same values on these sets are equal. -/
lemma ext_fd {μ ν : Measure (R × R)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ m D, Fd m D → μ.real D = ν.real D) : μ = ν := by
  have e (m D) (hD : Fd m D) : μ D = ν D :=
    (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1 (h m D hD)
  refine ext_of_generate_finite {D | ∃ m, Fd m D} (le_antisymm ?_ ?_) ?_ (fun D ⟨m, hD⟩ => e m D hD)
    (e 0 _ fun _ _ _ _ => Iff.rfl)
  · have a : Measurable[MeasurableSpace.generateFrom {D | ∃ m, Fd m D}] fun p : R × R => (p.1, p.2) := by
      refine Measurable.prodMk (meas_ray fun i => ?_) (meas_ray fun i => ?_)
      · exact measurable_to_bool (MeasurableSpace.measurableSet_generateFrom ⟨i + 1, fun p q a _ => by
          change p.1 i = true ↔ q.1 i = true
          rw [a i (by omega)]⟩)
      · exact measurable_to_bool (MeasurableSpace.measurableSet_generateFrom ⟨i + 1, fun p q _ a => by
          change p.2 i = true ↔ q.2 i = true
          rw [a i (by omega)]⟩)
    exact fun D hD => a hD
  · exact MeasurableSpace.generateFrom_le fun D ⟨m, hD⟩ => (Fd.clopen hD).isClosed.measurableSet
  · rintro D ⟨m, hD⟩ D' ⟨m', hD'⟩ -
    exact ⟨max m m', fun p q a b => and_congr (hD.mono (le_max_left _ _) p q a b)
      (hD'.mono (le_max_right _ _) p q a b)⟩

/-- The next letter is fair and independent. -/
lemma half_step {S : Set R} {P : Bool → Set R} (h : ∀ c {β γ}, Agr n β γ → (β ∈ P c ↔ γ ∈ P c))
    (e : ∀ β, β ∈ S ↔ β ∈ P (β n)) : 2 * fm.real S = fm.real (P false) + fm.real (P true) := by
  have k (c) : fm.real (P c ∩ {β | β n = c}) = fm.real (P c) * 2⁻¹ := by
    rw [measureReal_def, indep_letter (h c), ENNReal.toReal_mul]; norm_num [measureReal_def]
  have : S = (P false ∩ {β | β n = false}) ∪ (P true ∩ {β | β n = true}) := by
    ext β
    rw [e]
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    cases β n <;> simp
  rw [this, measureReal_union (Set.disjoint_left.2 fun β a b => by
      have a : β n = false := a.2
      have b : β n = true := b.2
      exact Bool.false_ne_true (a.symm.trans b))
    ((meas_of_agr n (h true)).inter (meas_letter n true)), k, k]
  ring

/-- `Pr((β, A_a β) ∈ D)`. -/
noncomputable def p1 (a : Bool) (D : Set (R × R)) (n : ℕ) : ℝ := fm.real {β | (β, cr a n β) ∈ D}

/-- `Pr((β, A_a² β) ∈ D)`. -/
noncomputable def p2 (a : Bool) (D : Set (R × R)) (n : ℕ) : ℝ := fm.real {β | (β, cr a n (cr a n β)) ∈ D}

lemma p1_step {D : Set (R × R)} (h : Fd m D) (hn : m ≤ n) :
    2 * p1 false D (n + 1) = p1 false D n + p1 true D n :=
  half_step (n := n) (P := fun c => {β | (β, cr c n β) ∈ D})
    (fun c _ _ t => h.mono hn _ _ t (cr_congr c n t))
    fun β => h.mono hn _ _ (fun _ _ => rfl) (cr_top_false n β)

lemma p2_step {D : Set (R × R)} (h : Fd m D) (hn : m ≤ n) :
    2 * p1 true D (n + 1) = p2 false D n + p2 true D n :=
  half_step (n := n) (P := fun c => {β | (β, cr c n (cr c n β)) ∈ D})
    (fun c _ _ t => h.mono hn _ _ t (cr_congr c n (cr_congr c n t)))
    fun β => h.mono hn _ _ (fun _ _ => rfl) (cr_top_true n β)

/-- Formula (2) of the note: the averages for `A²` and `B²` add up to twice the average for `A`. -/
theorem two_lim {D : Set (R × R)} (h : Fd m D) {φ : ℕ → ℕ} (hφ : StrictMono φ) {a : ℝ}
    (t : Tendsto (fun j => av (p1 false D) (φ j)) atTop (𝓝 a)) :
    Tendsto (fun j => av (p2 false D) (φ j) + av (p2 true D) (φ j)) atTop (𝓝 (2 * a)) := by
  have f := hφ.tendsto_atTop
  have s (c) := (av_shift (g := p1 c D) (fun _ => measureReal_nonneg) fun _ => measureReal_le_one).comp f
  have e1 := (av_ev (g := fun n => 2 * p1 false D (n + 1)) (h := fun n => p1 false D n + p1 true D n)
    fun n hn => p1_step h hn).comp f
  have e2 := (av_ev (g := fun n => 2 * p1 true D (n + 1)) (h := fun n => p2 false D n + p2 true D n)
    fun n hn => p2_step h hn).comp f
  have t1 := (((s false).const_mul 2).sub e1).add t
  have t2 := (((s true).const_mul 2).sub e2).add (t1.const_mul 2)
  rw [show 2 * 0 - 0 + 2 * (2 * 0 - 0 + a) = 2 * a by ring] at t2
  refine t2.congr fun j => ?_
  simp only [Function.comp_apply, av_mul, av_add]
  ring

end Kol.Aer
