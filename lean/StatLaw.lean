import StatCycle
import Mathlib.Probability.StrongLaw
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! stationary-lifts: stationary path laws and periodic paths
(results/returns/stationary-lifts). -/
namespace Kol.Stat
open Filter Topology MeasureTheory
open scoped ENNReal
open Kol.TT (wd)
open Kol.OM (cpl)
open Kol.Band (XR)
variable {p q R n i j : ℕ} {ω : ℕ → ℤ → Bool}

/-- Drop the first row. -/
def drop (ω : ℕ → ℤ → Bool) : ℕ → ℤ → Bool := fun i => ω (i+1)

lemma drop_iter (ω) (n i : ℕ) : drop^[n] ω i = ω (i+n) := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply,ih]; rfl

lemma IsPath.drop (h : IsPath ω) (n : ℕ) : IsPath (drop^[n] ω) := by
  refine ⟨fun i => by rw [drop_iter]; exact h.1 _,fun i => ?_⟩
  rw [drop_iter,drop_iter,Nat.add_right_comm]
  exact h.2 _

/-- A stationary path law: a Borel probability, carried by paths, invariant under `drop`. -/
structure Law (μ : Measure (ℕ → ℤ → Bool)) : Prop where
  prob : IsProbabilityMeasure μ
  path : ∀ᵐ ω ∂μ, IsPath ω
  inv : MeasurePreserving drop μ μ

/-- The logarithm of a threshold, infinite at infinity. -/
noncomputable def lg (r : ℕ∞) : ℝ≥0∞ := if r = ⊤ then ⊤ else ENNReal.ofReal (Real.log r.toNat)

lemma lg_top_iff {r : ℕ∞} : lg r = ⊤ ↔ r = ⊤ := by
  unfold lg
  split <;> simp_all

lemma lg_mono {r s : ℕ∞} (h : r ≤ s) : lg r ≤ lg s := by
  by_cases hs : s = ⊤
  · rw [lg_top_iff.mpr hs]; exact le_top
  · have hr : r ≠ ⊤ := ne_top_of_le_ne_top hs h
    rw [lg,lg,ite_eq_right hr,ite_eq_right hs]
    apply ENNReal.ofReal_le_ofReal
    have g := ENat.toNat_le_toNat h hs
    rcases Nat.eq_zero_or_pos r.toNat with z | z
    · rw [z,Nat.cast_zero,Real.log_zero]; exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast z) (by exact_mod_cast g)

lemma meas_lg {α : Type*} [MeasurableSpace α] {F : α → ℕ∞}
    (h : ∀ n : ℕ, MeasurableSet {a | F a ≤ n}) : Measurable fun a => lg (F a) := by
  have one (r : ℕ∞) : MeasurableSet (F ⁻¹' {r}) := by
    induction r using ENat.recTopCoe with
    | top =>
      have : F ⁻¹' {⊤} = (⋃ n : ℕ, {a | F a ≤ n})ᶜ := by
        ext a
        simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_compl_iff,Set.mem_iUnion,
          Set.mem_ofPred_eq]
        constructor
        · rintro e ⟨n,hn⟩
          rw [e,top_le_iff] at hn
          exact ENat.natCast_ne_top n hn
        · intro e
          by_contra t
          exact e ⟨(F a).toNat,(ENat.natCast_toNat t).ge⟩
      rw [this]
      exact (MeasurableSet.iUnion h).compl
    | coe n =>
      have : F ⁻¹' {(n:ℕ∞)} = {a | F a ≤ n} \ ⋃ m ∈ Set.Iio n, {a | F a ≤ (m:ℕ)} := by
        ext a
        simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_sdiff,Set.mem_iUnion,
          Set.mem_ofPred_eq,Set.mem_Iio,not_exists]
        constructor
        · intro e
          rw [e]
          exact ⟨le_rfl,fun m hm g => absurd (Nat.cast_le.mp g) (by omega)⟩
        · rintro ⟨e,g⟩
          obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top n) e)
          rw [← hm] at e g ⊢
          have := Nat.cast_le.mp e
          by_contra o
          exact g m (lt_of_le_of_ne this fun t => o (by rw [t])) le_rfl
      rw [this]
      exact (h n).diff (MeasurableSet.biUnion (Set.to_countable _) fun m _ => h m)
  have : Countable ℕ∞ := inferInstanceAs (Countable (Option ℕ))
  intro s _
  have : (fun a => lg (F a)) ⁻¹' s = ⋃ r ∈ lg ⁻¹' s, F ⁻¹' {r} := by
    ext a
    simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun r _ => one r

/-- A finite patch test is measurable. -/
lemma meas_patch (Q : List Bool → Prop) (n : ℕ) :
    MeasurableSet {ω : ℕ → ℤ → Bool | Q (patch n (cpl (ω 0)))} := by
  let g : (ℕ → ℤ → Bool) → Fin (2*n) → Bool := fun ω i => ω 0 (-(n:ℤ)+i)
  have hg : Measurable g := Measurable.of_eval fun i =>
    (measurable_pi_apply _).comp (measurable_pi_apply 0)
  exact hg (MeasurableSet.of_discrete (s := {v | Q (List.ofFn fun i => !(v i))}))

lemma meas_rX : Measurable fun ω : ℕ → ℤ → Bool => lg (rX (ω 0)) := by
  refine meas_lg fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e : {ω : ℕ → ℤ → Bool | rX (ω 0) ≤ ((0:ℕ):ℕ∞)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω h => ?_
      obtain ⟨r,h1,h2,_⟩ := (inf_le _ 0).mp h
      omega
    rw [e]
    exact MeasurableSet.empty
  · simp only [rX_le hn]
    exact meas_patch (fun V => ¬ Band.Rec V) n

lemma meas_drop : Measurable drop := Measurable.of_eval fun i => measurable_pi_apply (i+1)

lemma rad_pow (hR : 3 ≤ R) (i : ℕ) : (R:ℝ)*(6/5)^i ≤ rad R i := by
  induction i with
  | zero => rw [pow_zero,mul_one]; exact le_rfl
  | succ i ih =>
    have g : 6*rad R i ≤ 5*rad R (i+1) := by
      have := rad_ge hR i
      rw [rad]; omega
    have g : 6*(rad R i:ℝ) ≤ 5*rad R (i+1) := by exact_mod_cast g
    rw [pow_succ]
    linarith

/-- Almost every path obeys the threshold bound for some radius. -/
theorem bounded {μ : Measure (ℕ → ℤ → Bool)} (L : Law μ)
    (hf : ∫⁻ ω, lg (rX (ω 0)) ∂μ ≠ ⊤) :
    ∀ᵐ ω ∂μ, ∃ R ≥ 3, ∀ i, rX (ω i) ≤ rad R i := by
  have := L.prob
  have c0 : 0 < Real.log (6/5) := Real.log_pos (by norm_num)
  let X : (ℕ → ℤ → Bool) → ℝ := fun ω => (lg (rX (ω 0))).toReal/Real.log (6/5)
  have mX : Measurable X := meas_rX.ennreal_toReal.div_const _
  have iX : Integrable X μ :=
    (integrable_toReal_of_lintegral_ne_top meas_rX.aemeasurable hf).div_const _
  have pX : 0 ≤ X := fun ω => div_nonneg ENNReal.toReal_nonneg c0.le
  have sm := @ProbabilityTheory.tsum_prob_mem_Ioi_lt_top _ { toMeasurableSpace := inferInstance, volume := μ } L.prob X iX pX
  have mv (j : ℕ) : μ {ω | X (drop^[j] ω) ∈ Set.Ioi (j:ℝ)} = μ {ω | X ω ∈ Set.Ioi (j:ℝ)} :=
    (L.inv.iterate j).measure_preimage (s := X ⁻¹' Set.Ioi (j:ℝ))
      (mX measurableSet_Ioi).nullMeasurableSet
  have bc := ae_eventually_notMem (μ := μ) (s := fun j => {ω | X (drop^[j] ω) ∈ Set.Ioi (j:ℝ)})
    (by simp only [mv]; exact sm.ne)
  have fin : ∀ᵐ ω ∂μ, ∀ j, lg (rX (drop^[j] ω 0)) < ⊤ := ae_all_iff.mpr fun j =>
    (L.inv.iterate j).quasiMeasurePreserving.ae (ae_lt_top meas_rX hf)
  filter_upwards [bc,fin] with ω h1 h2
  obtain ⟨J,hJ⟩ := eventually_atTop.mp h1
  have h3 (j : ℕ) : ∃ r : ℕ, rX (ω j) = r := by
    have := h2 j
    rw [drop_iter,zero_add,lt_top_iff_ne_top,Ne,lg_top_iff] at this
    obtain ⟨r,hr⟩ := ENat.ne_top_iff_exists.mp this
    exact ⟨r,hr.symm⟩
  choose r hr using h3
  refine ⟨(Finset.range J).sup r+3,by omega,fun i => ?_⟩
  rw [hr,Nat.cast_le]
  have hR : 3 ≤ (Finset.range J).sup r+3 := by omega
  by_cases hi : i < J
  · have := Finset.le_sup (f := r) (Finset.mem_range.mpr hi)
    have := rad_ge hR i
    omega
  · have g := hJ i (by omega)
    change ¬ ((i:ℝ) < X (drop^[i] ω)) at g
    have e : lg (rX (drop^[i] ω 0)) = ENNReal.ofReal (Real.log (r i)) := by
      rw [drop_iter,zero_add,hr,lg,ite_eq_right (ENat.natCast_ne_top _),ENat.toNat_natCast]
    change ¬ ((i:ℝ) < (lg (rX (drop^[i] ω 0))).toReal/Real.log (6/5)) at g
    rw [e,ENNReal.toReal_ofReal (Real.log_natCast_nonneg _),not_lt,div_le_iff₀ c0,
      ← Real.log_pow] at g
    rcases Nat.eq_zero_or_pos (r i) with z | z
    · omega
    · have g := (Real.log_le_log_iff (by exact_mod_cast z) (by positivity)).mp g
      have w := rad_pow hR i
      have one : (1:ℝ) ≤ (((Finset.range J).sup r+3:ℕ):ℝ) := by exact_mod_cast (by omega)
      have : (r i:ℝ) ≤ rad ((Finset.range J).sup r+3) i :=
        g.trans ((le_mul_of_one_le_left (by positivity) one).trans w)
      exact_mod_cast this

/-- A recurrent path with the threshold bound is periodic. -/
theorem periodic_of (h : IsPath ω) (hR : 3 ≤ R) (t : ∀ i, rX (ω i) ≤ rad R i)
    (rec : ∀ s ∈ 𝓝 ω, ∃ᶠ n in atTop, drop^[n] ω ∈ s) : ∃ p, Periodic p ω := by
  obtain ⟨p,hp,e⟩ := frequently_atTop.mp (rec _ (near_nhds ω 0 R)) 1
  have e := e 0 le_rfl
  have f := follow h (h.drop p) hR t e
  refine ⟨p,hp,h,fun i => funext fun j => ?_⟩
  obtain ⟨n,hn,g⟩ := frequently_atTop.mp (rec _ (near_nhds ω (i+p) (j.natAbs+1))) (j.natAbs+1)
  have g1 := g i (by omega) j (by omega) (by omega)
  have g2 := g (i+p) le_rfl j (by omega) (by omega)
  have ge := rad_ge hR (i+n)
  have g3 := f (i+n) j (by omega) (by omega)
  rw [drop_iter] at g1 g2 g3
  rw [g1,g2,g3,Nat.add_right_comm]

/-- Every law as in 1 is carried by periodic paths with all exchanged rows outside the hull. -/
theorem law_periodic {μ : Measure (ℕ → ℤ → Bool)} (L : Law μ)
    (hf : ∫⁻ ω, lg (rX (ω 0)) ∂μ ≠ ⊤) :
    ∀ᵐ ω ∂μ, ∃ p, Periodic p ω ∧ ∀ i, cpl (ω i) ∉ XR := by
  have := L.prob
  filter_upwards [L.path,bounded L hf,L.inv.conservative.ae_frequently_mem_of_mem_nhds]
    with ω h ⟨R,hR,t⟩ r
  obtain ⟨p,hp⟩ := periodic_of h hR t r
  exact ⟨p,hp,fun i => rX_out (t i)⟩

lemma sum_shift {M : Type*} [AddCommMonoid M] {f : ℕ → M} (hp : 1 ≤ p) (h : f p = f 0) :
    ∑ i ∈ Finset.range p, f (i+1) = ∑ i ∈ Finset.range p, f i := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [Finset.sum_range_succ,Finset.sum_range_succ' f,h]

/-- The uniform law on the phases of a path. -/
noncomputable def phaseLaw (p : ℕ) (ω : ℕ → ℤ → Bool) : Measure (ℕ → ℤ → Bool) :=
  (p:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range p, Measure.dirac (drop^[i] ω)

theorem phase_law (h : Periodic p ω) : Law (phaseLaw p ω) := by
  have p0 : (p:ℝ≥0∞) ≠ 0 := by have := h.1; exact_mod_cast (by omega)
  refine ⟨⟨?_⟩,?_,meas_drop,?_⟩
  · rw [phaseLaw,smul_apply,sum_apply]
    simp only [measure_univ,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,smul_eq_mul]
    exact ENNReal.inv_mul_cancel p0 (ENNReal.natCast_ne_top p)
  · refine Measure.ae_smul_measure ?_ _
    rw [ae_finsetSum_measure_iff]
    intro i _
    rw [ae_dirac_eq]
    exact h.2.1.drop i
  · ext s hs
    rw [Measure.map_apply meas_drop hs,phaseLaw,smul_apply,smul_apply,
      sum_apply,sum_apply]
    congr 1
    simp only [Measure.dirac_apply]
    have e (i : ℕ) : (drop ⁻¹' s).indicator (1 : (ℕ → ℤ → Bool) → ℝ≥0∞) (drop^[i] ω) =
        s.indicator 1 (drop^[i+1] ω) := by
      rw [Function.iterate_succ_apply']; rfl
    simp only [e]
    refine sum_shift (f := fun i => s.indicator (1 : (ℕ → ℤ → Bool) → ℝ≥0∞) (drop^[i] ω)) h.1 ?_
    have : drop^[p] ω = ω := funext fun i => by rw [drop_iter,h.2.2]
    rw [this]; rfl

/-- Condition 1. -/
def LawX := ∃ μ, Law μ ∧ ∫⁻ ω, lg (rX (ω 0)) ∂μ ≠ ⊤
/-- Condition 2. -/
def LawK := ∃ μ, Law μ ∧ ∫⁻ ω, lg (rK (ω 0)) ∂μ ≠ ⊤

theorem lawK_of_path (h : Periodic p ω) (o : ∀ i, cpl (ω i) ∉ XR) : LawK := by
  refine ⟨_,phase_law h,?_⟩
  rw [phaseLaw,lintegral_smul_measure,lintegral_finsetSum_measure,smul_eq_mul]
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by have := h.1; exact_mod_cast (by omega)))
    (ENNReal.sum_ne_top.mpr fun i _ => ?_)
  rw [lintegral_dirac,Ne,lg_top_iff,drop_iter]
  obtain ⟨r,_,hr⟩ := rK_fin (o (0+i))
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top r) hr

/-- The four existence statements are equivalent. -/
theorem criterion : List.TFAE [LawX, LawK,
    ∃ p ω, Periodic p ω ∧ ∀ i, cpl (ω i) ∉ XR, ∃ R p W, Cycle R p W] := by
  tfae_have 2 → 1 := fun ⟨μ,L,h⟩ =>
    ⟨μ,L,ne_top_of_le_ne_top h (lintegral_mono fun _ => lg_mono rX_le_rK)⟩
  tfae_have 1 → 3 := fun ⟨μ,L,h⟩ => by
    have := L.prob
    obtain ⟨ω,p,g⟩ := (law_periodic L h).exists
    exact ⟨p,ω,g⟩
  tfae_have 3 → 2 := fun ⟨_,_,h,o⟩ => lawK_of_path h o
  tfae_have 3 → 4 := fun ⟨p,_,h,o⟩ => (cycle_of_path h o).imp fun _ C => ⟨p,_,C⟩
  tfae_have 4 → 3 := fun ⟨_,p,_,C⟩ => by
    obtain ⟨ω,h⟩ := path_of_cycle C
    exact ⟨p,ω,h.1,h.2.2⟩
  tfae_finish

end Kol.Stat
