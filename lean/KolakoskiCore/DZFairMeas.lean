import KolakoskiCore.DZTable
import Foundations.Dynamics.SymbolicDynamics.Measure

/-!
# dekking-zero-one §10.9: Theorem 16, the fair measure and the length measure

* `Cy n v`: the cylinder of the first `n` letters of `v`; `ext_Cy`.
* `Sys p μ`: one step of the random system on rays: prepend `1^j 2` with weight `2 p j`, then
  symmetrise under `ρ`. `Sys_unique`: at most one stationary probability.
* `fm`: the fair measure `𝔪̃`; `nm`: the tower-length measure `ν̃`, (10.9).
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology
open scoped ENNReal NNReal

lemma continuous_of_agr {f : R → R} (h : ∀ n, ∃ m, ∀ v w, Agr m v w → Agr n (f v) (f w)) :
    Continuous f := by
  refine continuous_pi fun i => continuous_iff_continuousAt.2 fun v => ?_
  obtain ⟨m, hm⟩ := h (i + 1)
  have : ∀ᶠ w in 𝓝 v, Agr m w v := by
    have : ∀ k ∈ Finset.range m, ∀ᶠ w : R in 𝓝 v, w k = v k := fun k _ =>
      ((isOpen_discrete {v k}).preimage (continuous_apply (A := fun _ : ℕ => Bool) k)).mem_nhds rfl
    filter_upwards [(Filter.eventually_all_finset _).2 this] with w hw k hk
    exact hw k (Finset.mem_range.2 hk)
  exact tendsto_nhds_of_eventually_eq (this.mono fun w hw => hm _ _ hw i (by omega))

lemma continuous_rho : Continuous rho := continuous_of_agr fun n => ⟨n, fun _ _ => rho_congr⟩
lemma continuous_put (j : ℕ) : Continuous (put j) :=
  continuous_of_agr fun n => ⟨n, fun _ _ h => (put_congr j h).mono (by omega)⟩
lemma continuous_can : Continuous can :=
  continuous_of_agr fun n => ⟨n + 2, fun _ _ h => (can_congr h).mono (by omega)⟩
lemma continuous_ci (i : Bool) : Continuous (ci i) := by
  cases i
  exacts [continuous_can, continuous_rho.comp continuous_can]
lemma continuous_chi (a : ℕ × Bool) : Continuous (chi a) :=
  continuous_can.comp ((continuous_put _).comp (continuous_ci _))

@[fun_prop] lemma measurable_rho : Measurable rho := continuous_rho.measurable
@[fun_prop] lemma measurable_put (j : ℕ) : Measurable (put j) := (continuous_put j).measurable
@[fun_prop] lemma measurable_can : Measurable can := continuous_can.measurable
@[fun_prop] lemma measurable_ci (i : Bool) : Measurable (ci i) := (continuous_ci i).measurable
@[fun_prop] lemma measurable_chi (a : ℕ × Bool) : Measurable (chi a) :=
  (continuous_chi a).measurable

/-! ### Cylinders -/

/-- The cylinder of the first `n` letters of `v`. -/
def Cy (n : ℕ) (v : R) : Set R := {w | Agr n w v}

lemma mem_Cy {n : ℕ} {v w : R} : w ∈ Cy n v ↔ Agr n w v := Iff.rfl

lemma Cy_eq (n : ℕ) (v : R) :
    Cy n v = SymbolicDynamics.OneSided.wordCylinder (fun i : Fin n => v i) := by
  ext w; rw [SymbolicDynamics.OneSided.mem_wordCylinder]
  exact ⟨fun h i => h i i.2, fun h k hk => h ⟨k, hk⟩⟩

lemma measurableSet_Cy (n : ℕ) (v : R) : MeasurableSet (Cy n v) := by
  rw [Cy_eq]; exact SymbolicDynamics.OneSided.measurableSet_wordCylinder _

@[simp] lemma Cy_zero (v : R) : Cy 0 v = univ := eq_univ_of_forall fun _ k hk => absurd hk (by omega)

lemma Cy_congr {n : ℕ} {v w : R} (h : Agr n v w) : Cy n v = Cy n w := by
  ext u; exact ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

/-- A word extended by `1`s. -/
def exw {n : ℕ} (w : Fin n → Bool) : R := fun i => if h : i < n then w ⟨i, h⟩ else false

lemma exw_apply {n : ℕ} (w : Fin n → Bool) (i : Fin n) : exw w i = w i := by simp [exw]

lemma Cy_exw {n : ℕ} (w : Fin n → Bool) :
    Cy n (exw w) = SymbolicDynamics.OneSided.wordCylinder w := by
  rw [Cy_eq]; congr 1; funext i; exact exw_apply w i

lemma ext_Cy {μ ν : Measure R} [IsFiniteMeasure μ] (h : ∀ n v, μ (Cy n v) = ν (Cy n v)) :
    μ = ν :=
  SymbolicDynamics.OneSided.ext_of_wordCylinder fun n w => by rw [← Cy_exw]; exact h _ _

lemma rho_preimage_Cy (n : ℕ) (v : R) : rho ⁻¹' Cy n v = Cy n (rho v) := by
  ext w
  rw [mem_preimage, mem_Cy, mem_Cy, ← rho_agr_iff (v := w), rho_rho]

/-- Consistent cylinder values come from a law. -/
lemma exists_law (F : ℕ → R → ℝ≥0) (hc : ∀ n v w, Agr n v w → F n v = F n w)
    (h0 : ∀ v, F 0 v = 1)
    (hs : ∀ n v v₀ v₁, Agr n v₀ v → Agr n v₁ v → v₀ n = false → v₁ n = true →
      F (n + 1) v₀ + F (n + 1) v₁ = F n v) :
    ∃ μ : Measure R, IsProbabilityMeasure μ ∧ ∀ n v, μ (Cy n v) = F n v := by
  obtain ⟨μ, hμ, h⟩ := SymbolicDynamics.OneSided.exists_isProbabilityMeasure_wordCylinder
    (fun n w => F n (exw w)) (fun n w => by
      have ha : ∀ a : Bool, Agr n (exw (Fin.snoc w a : Fin (n + 1) → Bool)) (exw w) :=
        fun a k hk => by
          have := exw_apply (Fin.snoc w a : Fin (n + 1) → Bool) (Fin.castSucc ⟨k, hk⟩)
          rw [Fin.snoc_castSucc] at this
          rw [show k = ((Fin.castSucc ⟨k, hk⟩ : Fin (n + 1)) : ℕ) from rfl, this]
          exact (exw_apply w ⟨k, hk⟩).symm
      have hl : ∀ a : Bool, exw (Fin.snoc w a : Fin (n + 1) → Bool) n = a := fun a => by
        have := exw_apply (Fin.snoc w a : Fin (n + 1) → Bool) (Fin.last n)
        rwa [Fin.snoc_last] at this
      rw [Fintype.sum_bool, add_comm]
      exact hs n _ _ _ (ha false) (ha true) (hl false) (hl true)) (h0 _)
  refine ⟨μ, hμ, fun n v => ?_⟩
  rw [Cy_eq, h, hc n _ v fun k hk => exw_apply (fun i : Fin n => v i) ⟨k, hk⟩]

/-! ### Prepending `1^j 2` -/

lemma agr_put {m : ℕ} (j : ℕ) {y z : R} : Agr (m + (j + 1)) (put j y) (put j z) ↔ Agr m y z := by
  induction j with
  | zero => exact agr_succ.trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  | succ j ih => exact (agr_succ (n := m + (j + 1))).trans ⟨fun h => ih.1 h.2, fun h => ⟨rfl, ih.2 h⟩⟩

lemma put_injective (j : ℕ) : Function.Injective (put j) := fun y z h => by
  rw [← tl_put j y, h, tl_put]

lemma put_preimage_self {j n : ℕ} {v : R} (h : Beg j v) (hn : j + 1 ≤ n) :
    put j ⁻¹' Cy n v = Cy (n - (j + 1)) (tl^[j + 1] v) := by
  ext y
  obtain ⟨m, rfl⟩ : ∃ m, n = m + (j + 1) := ⟨n - (j + 1), by omega⟩
  rw [mem_preimage, mem_Cy, mem_Cy, Nat.add_sub_cancel]
  conv_lhs => rw [← put_tl h]
  exact agr_put j

lemma put_preimage_ne {i j n : ℕ} {v : R} (h : Beg j v) (hn : j + 1 ≤ n) (hi : i ≠ j) :
    put i ⁻¹' Cy n v = ∅ := by
  ext y
  refine ⟨fun (hy : Agr n (put i y) v) => ?_, fun h => h.elim⟩
  have hb := beg_put i y
  rcases lt_or_gt_of_ne hi with h1 | h1
  · have := hy i (by omega); rw [hb.2, h.1 i h1] at this; cases this
  · have := hy j (by omega); rw [hb.1 j h1, h.2] at this; cases this

lemma put_preimage_none {i n : ℕ} {v : R} (h : ∀ k < n, v k = false) :
    put i ⁻¹' Cy n v = if n ≤ i then univ else ∅ := by
  ext y
  have hb := beg_put i y
  split_ifs with hi
  · exact ⟨fun _ => mem_univ _, fun _ k hk => by rw [hb.1 k (by omega), h k hk]⟩
  · refine ⟨fun (hy : Agr n (put i y) v) => ?_, fun h => h.elim⟩
    have := hy i (by omega); rw [hb.2, h i (by omega)] at this; cases this

lemma beg_or (n : ℕ) (v : R) : (∃ j, j + 1 ≤ n ∧ Beg j v) ∨ ∀ k < n, v k = false := by
  rcases beg_cases v with ⟨j, hj⟩ | h
  · rcases Nat.lt_or_ge j n with h1 | h1
    · exact .inl ⟨j, h1, hj⟩
    · exact .inr fun k hk => hj.1 k (by omega)
  · exact .inr fun k _ => h k

/-! ### The random system -/

/-- One step of the system on rays. -/
noncomputable def Sys (p : ℕ → ℝ≥0∞) (μ : Measure R) : Measure R :=
  Measure.sum fun j => p j • (μ.map (put j) + μ.map (fun y => rho (put j y)))

/-- The part of a cylinder value that comes from one member. -/
noncomputable def pc (p : ℕ → ℝ≥0∞) (μ : Measure R) (n : ℕ) (v : R) : ℝ≥0∞ :=
  ∑' j, p j * μ (put j ⁻¹' Cy n v)

lemma Sys_apply (p : ℕ → ℝ≥0∞) (μ : Measure R) {S : Set R} (hS : MeasurableSet S) :
    Sys p μ S = ∑' j, p j * μ (put j ⁻¹' S) + ∑' j, p j * μ (put j ⁻¹' (rho ⁻¹' S)) := by
  rw [Sys, Measure.sum_apply _ hS, ← tsum_add]
  refine tsum_congr fun j => ?_
  rw [smul_apply, add_apply, Measure.map_apply (measurable_put j) hS,
    Measure.map_apply (f := fun y => rho (put j y)) (measurable_rho.comp (measurable_put j)) hS,
    smul_eq_mul, mul_add]
  rfl

lemma Sys_Cy (p : ℕ → ℝ≥0∞) (μ : Measure R) (n : ℕ) (v : R) :
    Sys p μ (Cy n v) = pc p μ n v + pc p μ n (rho v) := by
  rw [Sys_apply p μ (measurableSet_Cy n v), rho_preimage_Cy]; rfl

lemma pc_beg (p : ℕ → ℝ≥0∞) (μ : Measure R) {j n : ℕ} {v : R} (h : Beg j v) (hn : j + 1 ≤ n) :
    pc p μ n v = p j * μ (Cy (n - (j + 1)) (tl^[j + 1] v)) := by
  rw [pc, tsum_eq_single j fun i hi => by rw [put_preimage_ne h hn hi, measure_empty, mul_zero],
    put_preimage_self h hn]

lemma pc_none (p : ℕ → ℝ≥0∞) (μ : Measure R) [IsProbabilityMeasure μ] {n : ℕ} {v : R}
    (h : ∀ k < n, v k = false) : pc p μ n v = ∑' j, p (j + n) := by
  rw [pc, ← (CompleteLattice.summable (f := fun j => _)).sum_add_tsum_nat_add' (k := n), Finset.sum_eq_zero, zero_add]
  · refine tsum_congr fun j => ?_
    rw [put_preimage_none h, ite_eq_left (by omega), measure_univ, mul_one]
  · intro i hi
    rw [put_preimage_none h, ite_eq_right (by have := Finset.mem_range.1 hi; omega), measure_empty,
      mul_zero]

/-- **At most one stationary probability**, for any weights. -/
theorem Sys_unique {p : ℕ → ℝ≥0∞} {μ ν : Measure R} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Sys p μ = μ) (hν : Sys p ν = ν) : μ = ν := by
  refine ext_Cy fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v
    have key : ∀ w, pc p μ n w = pc p ν n w := fun w => by
      rcases beg_or n w with ⟨j, hn, h⟩ | h
      · rw [pc_beg p μ h hn, pc_beg p ν h hn, ih _ (by omega)]
      · rw [pc_none p μ h, pc_none p ν h]
    rw [← hμ, ← hν, Sys_Cy, Sys_Cy, key, key]

/-! ### The two measures -/

/-- The weights `c q^{j+1}`. -/
noncomputable def wq (c q : ℝ) (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal (c * q ^ (j + 1))

lemma wq_tail {c q : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ q) (h1 : q < 1) (n : ℕ) :
    ∑' j, wq c q (j + n) = ENNReal.ofReal (c * q ^ (n + 1) / (1 - q)) := by
  have hs : HasSum (fun j : ℕ => c * q ^ (j + n + 1)) (c * q ^ (n + 1) / (1 - q)) := by
    have := (hasSum_geometric_of_lt_one h0 h1).mul_left (c * q ^ (n + 1))
    rw [div_eq_mul_inv]
    convert this using 2 with j
    ring
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs.summable]
  rfl

/-- The weights of the fair system: probability `2^{-k-1}` for each `(k, i)`, `k = j + 1`. -/
noncomputable def pF : ℕ → ℝ≥0∞ := wq (1 / 2) (1 / 2)
/-- The weights of the length system: probability `3^{-k}` for each `(k, i)`, `k = j + 1`. -/
noncomputable def pL : ℕ → ℝ≥0∞ := wq 1 (1 / 3)

lemma exists_fm : ∃ μ : Measure R, IsProbabilityMeasure μ ∧
    ∀ n v, μ (Cy n v) = ((1 / 2 : ℝ≥0) ^ n : ℝ≥0) :=
  exists_law (fun n _ => (1 / 2 : ℝ≥0) ^ n) (fun _ _ _ _ => rfl) (fun _ => pow_zero _)
    fun n _ _ _ _ _ _ _ => by
      rw [pow_succ, ← mul_add]; norm_num

/-- `𝔪̃`: the uniform Bernoulli measure on rays. -/
noncomputable def fm : Measure R := exists_fm.choose
instance : IsProbabilityMeasure fm := exists_fm.choose_spec.1

lemma fm_Cy (n : ℕ) (v : R) : fm (Cy n v) = ENNReal.ofReal ((1 / 2) ^ n) := by
  rw [fm, exists_fm.choose_spec.2, ENNReal.ofReal]; congr 1
  apply NNReal.eq; rw [Real.coe_toNNReal _ (by positivity)]; push_cast; rfl

/-- The two continuations give complementary rows. -/
lemma LL_two {n : ℕ} {v v₀ v₁ : R} (h0 : Agr n v₀ v) (h1 : Agr n v₁ v) (e0 : v₀ n = false)
    (e1 : v₁ n = true) : LL (n + 2) v₀ + LL (n + 2) v₁ = 3 * LL (n + 1) v := by
  have a0 : Wt v₀ (n + 1) = (E true (Wt v n)).map (!·) := by
    rw [← E_not_map, Wt, e0, DZ.Wt_congr h0]; rfl
  have a1 : Wt v₁ (n + 1) = E true (Wt v n) := by rw [Wt, e1, DZ.Wt_congr h1]
  have a2 : (Wt v (n + 1)).length = (E true (Wt v n)).length := by
    rw [Wt, length_E', length_E']
  have a3 := count_add (E true (Wt v n))
  have a4 : ((E true (Wt v n)).map (!·)).count true = (E true (Wt v n)).count false := by
    generalize E true (Wt v n) = w
    induction w with
    | nil => rfl
    | cons x w ih => cases x <;> simp [ih]
  have b : ∀ u : R, LL (n + 2) u = (Wt u (n + 1)).length + (Wt u (n + 1)).count true := fun u => by
    rw [LL, Wt, length_E']
  rw [b, b, LL, a0, a1, a2, length_map, a4]
  omega

lemma LL_one (v : R) : LL 1 v = 2 := by rw [LL, Wt, length_E']; rfl

lemma exists_nm : ∃ μ : Measure R, IsProbabilityMeasure μ ∧
    ∀ n v, μ (Cy n v) = ((LL (n + 1) v : ℝ≥0) / (2 * 3 ^ n) : ℝ≥0) :=
  exists_law (fun n v => (LL (n + 1) v : ℝ≥0) / (2 * 3 ^ n))
    (fun n v w h => by
      have : LL (n + 1) v = LL (n + 1) w := by
        rw [LL, LL, Wt, Wt, length_E', length_E', DZ.Wt_congr h]
      rw [this])
    (fun v => by simp [LL_one])
    fun n v v₀ v₁ h0 h1 e0 e1 => by
      change (LL (n + 2) v₀ : ℝ≥0) / (2 * 3 ^ (n + 1)) + (LL (n + 2) v₁ : ℝ≥0) / (2 * 3 ^ (n + 1)) = _
      rw [← add_div, ← Nat.cast_add, LL_two h0 h1 e0 e1]
      push_cast; rw [pow_succ]; field_simp

/-- `ν̃`: the length measure on rays. -/
noncomputable def nm : Measure R := exists_nm.choose
instance : IsProbabilityMeasure nm := exists_nm.choose_spec.1

/-- **(10.9)** `ν̃[p] = L_{r+1}(p)/(2·3^r)`. -/
theorem nm_Cy (n : ℕ) (v : R) : nm (Cy n v) = ENNReal.ofReal (LL (n + 1) v / (2 * 3 ^ n)) := by
  rw [nm, exists_nm.choose_spec.2, ENNReal.ofReal]; congr 1
  apply NNReal.eq; rw [Real.coe_toNNReal _ (by positivity)]; push_cast; rfl

lemma map_rho_eq {μ : Measure R} [IsProbabilityMeasure μ] (h : ∀ n v, μ (Cy n (rho v)) = μ (Cy n v)) :
    μ.map rho = μ := by
  have : IsProbabilityMeasure (μ.map rho) :=
    (Measure.isProbabilityMeasure_map_iff measurable_rho.aemeasurable).2 inferInstance
  refine ext_Cy fun n v => ?_
  rw [Measure.map_apply measurable_rho (measurableSet_Cy n v), rho_preimage_Cy, h]

theorem fm_rho : fm.map rho = fm := map_rho_eq fun n v => by rw [fm_Cy, fm_Cy]
theorem nm_rho : nm.map rho = nm := map_rho_eq fun n v => by rw [nm_Cy, nm_Cy, LL_rho]

lemma Sys_prob {c q : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ q) (h1 : q < 1) (h2 : c * q / (1 - q) = 1 / 2)
    (μ : Measure R) [IsProbabilityMeasure μ] : IsProbabilityMeasure (Sys (wq c q) μ) := by
  constructor
  have := wq_tail hc h0 h1 0
  simp only [add_zero, zero_add, pow_one, h2] at this
  rw [Sys_apply _ _ MeasurableSet.univ]
  simp only [preimage_univ, measure_univ, mul_one, this]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- **Theorem 16(b), stationarity of the fair measure.** -/
theorem fm_stat : Sys pF fm = fm := by
  have : IsProbabilityMeasure (Sys pF fm) := Sys_prob (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _
  refine ext_Cy fun n v => ?_
  have key : ∀ w, pc pF fm n w = ENNReal.ofReal (1 / 2 * (1 / 2) ^ n) := fun w => by
    rcases beg_or n w with ⟨j, hn, h⟩ | h
    · rw [pc_beg _ _ h hn, fm_Cy, pF, wq, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← pow_add]
      congr 3; omega
    · rw [pc_none _ _ h, pF, wq_tail (by norm_num) (by norm_num) (by norm_num)]
      congr 1; rw [pow_succ]; ring
  rw [Sys_Cy, key, key, fm_Cy, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- **Theorem 16(b), stationarity of the length measure.** -/
theorem nm_stat : Sys pL nm = nm := by
  have : IsProbabilityMeasure (Sys pL nm) := Sys_prob (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _
  refine ext_Cy fun n v => ?_
  have key : ∀ w, pc pL nm n w = ENNReal.ofReal (SS (n + 1) w / (2 * 3 ^ n)) := fun w => by
    rcases beg_or n w with ⟨j, hn, h⟩ | h
    · rw [pc_beg _ _ h hn, nm_Cy, pL, wq, ← ENNReal.ofReal_mul (by positivity),
        SS_beg h (by omega), show n + 1 - (j + 1) = n - (j + 1) + 1 by omega]
      congr 1
      have : (3 : ℝ) ^ n = 3 ^ (n - (j + 1)) * 3 ^ (j + 1) := by rw [← pow_add]; congr 1; omega
      rw [this, one_div, inv_pow]; field_simp
    · rw [pc_none _ _ h, pL, wq_tail (by norm_num) (by norm_num) (by norm_num)]
      have h1 : SS (n + 1) w = 1 := by
        rcases beg_or (n + 1) w with ⟨j, hj, hb⟩ | h'
        · rw [SS_beg hb hj]
          have : j = n := by
            by_contra hne
            have := h j (by omega); rw [hb.2] at this; cases this
          subst this; rw [Nat.sub_self, LL_zero]
        · exact SS_none h'
      rw [h1]; congr 1; rw [one_div, inv_pow, pow_succ]; field_simp; norm_num
  rw [Sys_Cy, key, key, nm_Cy, ← ENNReal.ofReal_add (by positivity) (by positivity), LL_succ]
  congr 1; push_cast; ring

/-! ### States -/

/-- The symmetric lift `½ Σ_i (c_i)_* ν` of a law on states. -/
noncomputable def lft (ν : Measure R) : Measure R :=
  (2⁻¹ : ℝ≥0∞) • (ν.map (ci false) + ν.map (ci true))

/-- One step of the random iterated function system that applies `χ_{k,i}`, `k = j + 1`, with
probability `p j`. -/
noncomputable def Sst (p : ℕ → ℝ≥0∞) (ν : Measure R) : Measure R :=
  Measure.sum fun j => p j • (ν.map (chi (j, false)) + ν.map (chi (j, true)))

lemma Sst_apply (p : ℕ → ℝ≥0∞) (ν : Measure R) {S : Set R} (hS : MeasurableSet S) :
    Sst p ν S = ∑' j, p j * (ν (chi (j, false) ⁻¹' S) + ν (chi (j, true) ⁻¹' S)) := by
  rw [Sst, Measure.sum_apply _ hS]
  refine tsum_congr fun j => ?_
  rw [smul_apply, add_apply, Measure.map_apply (measurable_chi _) hS,
    Measure.map_apply (measurable_chi _) hS, smul_eq_mul]

lemma lft_apply (ν : Measure R) {S : Set R} (hS : MeasurableSet S) :
    lft ν S = 2⁻¹ * (ν (ci false ⁻¹' S) + ν (ci true ⁻¹' S)) := by
  rw [lft, smul_apply, add_apply, Measure.map_apply (measurable_ci _) hS,
    Measure.map_apply (measurable_ci _) hS, smul_eq_mul]

/-- `1_S(c₀ w) + 1_S(c₁ w) = 1_S(w) + 1_S(ρ w)`. -/
lemma two_ci (μ : Measure R) {S : Set R} (hS : MeasurableSet S) :
    μ (ci false ⁻¹' S) + μ (ci true ⁻¹' S) = μ S + μ (rho ⁻¹' S) := by
  have hA : MeasurableSet {w : R | w 1 = false} :=
    ((isOpen_discrete {false}).preimage (continuous_apply (A := fun _ : ℕ => Bool) 1)).measurableSet
  have h : ∀ T : Set R, MeasurableSet T → μ T = μ (T ∩ {w | w 1 = false}) + μ (T \ {w | w 1 = false}) :=
    fun T _ => (measure_inter_add_sdiff T hA).symm
  have hr := measurable_rho hS
  rw [h _ (measurable_ci false hS), h _ (measurable_ci true hS), h S hS, h _ hr]
  have e1 : ci false ⁻¹' S ∩ {w | w 1 = false} = S ∩ {w | w 1 = false} := by
    ext w
    refine and_congr_left fun (hw : w 1 = false) => ?_
    simp [ci, can_of_one hw]
  have e2 : ci true ⁻¹' S ∩ {w | w 1 = false} = rho ⁻¹' S ∩ {w | w 1 = false} := by
    ext w
    refine and_congr_left fun (hw : w 1 = false) => ?_
    simp [ci, can_of_one hw]
  have e3 : ci false ⁻¹' S \ {w | w 1 = false} = rho ⁻¹' S \ {w | w 1 = false} := by
    ext w
    refine and_congr_left fun (hw : ¬ w 1 = false) => ?_
    simp [ci, can, hw]
  have e4 : ci true ⁻¹' S \ {w | w 1 = false} = S \ {w | w 1 = false} := by
    ext w
    refine and_congr_left fun (hw : ¬ w 1 = false) => ?_
    simp [ci, can, hw]
  rw [e1, e2, e3, e4]; ring

/-- A stationary law on states lifts to a stationary law on rays. -/
theorem lft_stat {p : ℕ → ℝ≥0∞} {ν : Measure R} (h : Sst p ν = ν) : Sys p (lft ν) = lft ν := by
  ext S hS
  have hr := measurable_rho hS
  have key : ∀ j, lft ν (put j ⁻¹' S) + lft ν (put j ⁻¹' (rho ⁻¹' S)) =
      2⁻¹ * ((ν (chi (j, false) ⁻¹' (ci false ⁻¹' S)) + ν (chi (j, true) ⁻¹' (ci false ⁻¹' S))) +
        (ν (chi (j, false) ⁻¹' (ci true ⁻¹' S)) + ν (chi (j, true) ⁻¹' (ci true ⁻¹' S)))) := fun j => by
    have hc : ∀ i i', ν (chi (j, i) ⁻¹' (ci i' ⁻¹' S)) =
        (ν.map (fun y => put j (ci i y))) (ci i' ⁻¹' S) := fun i i' => by
      rw [Measure.map_apply (f := fun y => put j (ci i y))
        ((measurable_put j).comp (measurable_ci i)) (measurable_ci i' hS)]
      congr 1; ext y; simp only [mem_preimage, chi, ci_can]
    have hm : ∀ i (T : Set R), MeasurableSet T → (ν.map (fun y => put j (ci i y))) T =
        ν (ci i ⁻¹' (put j ⁻¹' T)) := fun i T hT => by
      rw [Measure.map_apply (f := fun y => put j (ci i y))
        ((measurable_put j).comp (measurable_ci i)) hT]; rfl
    have t0 := two_ci (ν.map (fun y => put j (ci false y))) hS
    have t1 := two_ci (ν.map (fun y => put j (ci true y))) hS
    rw [hm _ _ hS, hm _ _ hr] at t0 t1
    rw [lft_apply _ (measurable_put j hS), lft_apply _ (measurable_put j hr), ← mul_add]
    congr 1
    rw [add_add_add_comm (ν (chi (j, false) ⁻¹' (ci false ⁻¹' S))), hc, hc, hc, hc, t0, t1]
    ring
  rw [Sys_apply _ _ hS, ← tsum_add]
  simp only [← mul_add, key]
  rw [lft_apply _ hS]
  conv_rhs => rw [← h, Sst_apply _ _ (measurable_ci false hS), Sst_apply _ _ (measurable_ci true hS),
    ← tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  ring

lemma lft_prob (ν : Measure R) [IsProbabilityMeasure ν] : IsProbabilityMeasure (lft ν) := ⟨by
  rw [lft_apply _ MeasurableSet.univ]; simp only [preimage_univ, measure_univ]
  rw [one_add_one_eq_two]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

lemma map_can_lft {ν : Measure R} (h : ν.map can = ν) : (lft ν).map can = ν := by
  ext S hS
  rw [Measure.map_apply measurable_can hS, lft_apply _ (measurable_can hS)]
  have : ∀ i, ci i ⁻¹' (can ⁻¹' S) = can ⁻¹' S := fun i => by ext w; simp [can_ci]
  rw [this, this, ← Measure.map_apply measurable_can hS, h, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

lemma lft_can {μ : Measure R} (h : μ.map rho = μ) : lft (μ.map can) = μ := by
  ext S hS
  have e : ∀ i, μ.map can (ci i ⁻¹' S) = μ (ci i ⁻¹' S) := fun i => by
    rw [Measure.map_apply measurable_can (measurable_ci i hS)]
    congr 1; ext w; simp [ci_can]
  have hr : μ (rho ⁻¹' S) = μ S := by rw [← Measure.map_apply measurable_rho hS, h]
  rw [lft_apply _ hS, e, e, two_ci μ hS, hr, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

lemma Sst_can {p : ℕ → ℝ≥0∞} {μ : Measure R} (hr : μ.map rho = μ) (h : Sys p μ = μ) :
    Sst p (μ.map can) = μ.map can := by
  ext S hS
  have hc := measurable_can hS
  have hrc : rho ⁻¹' (can ⁻¹' S) = can ⁻¹' S := by ext w; simp
  rw [Sst_apply _ _ hS, Measure.map_apply measurable_can hS]
  conv_rhs => rw [← h, Sys_apply _ _ hc, hrc, ← tsum_add]
  refine tsum_congr fun j => ?_
  rw [← mul_add]; congr 1
  have e : ∀ i, μ.map can (chi (j, i) ⁻¹' S) = μ (ci i ⁻¹' (put j ⁻¹' (can ⁻¹' S))) := fun i => by
    rw [Measure.map_apply measurable_can (measurable_chi _ hS)]
    congr 1; ext w; simp [chi, ci_can]
  have hm := measurable_put j hc
  rw [e, e, two_ci μ hm, ← Measure.map_apply measurable_rho hm, hr]

/-- `𝔪`: the fair measure on states. -/
noncomputable def fms : Measure R := fm.map can
/-- `ν`: the length measure on states. -/
noncomputable def nms : Measure R := nm.map can

instance : IsProbabilityMeasure fms :=
  (Measure.isProbabilityMeasure_map_iff measurable_can.aemeasurable).2 inferInstance
instance : IsProbabilityMeasure nms :=
  (Measure.isProbabilityMeasure_map_iff measurable_can.aemeasurable).2 inferInstance

lemma map_can_can (μ : Measure R) : (μ.map can).map can = μ.map can := by
  rw [Measure.map_map measurable_can measurable_can]
  congr 1; funext v; exact can_can v

theorem lft_fms : lft fms = fm := lft_can fm_rho
theorem lft_nms : lft nms = nm := lft_can nm_rho

/-- **Theorem 16(b).** Among the probabilities on states (the laws `ν` with `c₀_* ν = ν`), the
system with probabilities `3^{-k}` has exactly one stationary one, `nms`, whose lift has the cylinder
values (10.9); the system with probabilities `2^{-k-1}` has exactly one, the fair measure. -/
theorem theorem16b :
    (∀ ν : Measure R, IsProbabilityMeasure ν → ν.map can = ν → (Sst pL ν = ν ↔ ν = nms)) ∧
    (∀ n v, lft nms (Cy n v) = ENNReal.ofReal (LL (n + 1) v / (2 * 3 ^ n))) ∧
    (∀ ν : Measure R, IsProbabilityMeasure ν → ν.map can = ν → (Sst pF ν = ν ↔ ν = fms)) := by
  refine ⟨fun ν hp hc => ⟨fun h => ?_, ?_⟩, fun n v => by rw [lft_nms, nm_Cy],
    fun ν hp hc => ⟨fun h => ?_, ?_⟩⟩
  · have := lft_prob ν
    rw [← map_can_lft hc, Sys_unique (lft_stat h) nm_stat]; rfl
  · rintro rfl; exact Sst_can nm_rho nm_stat
  · have := lft_prob ν
    rw [← map_can_lft hc, Sys_unique (lft_stat h) fm_stat]; rfl
  · rintro rfl; exact Sst_can fm_rho fm_stat

/-! ### Theorem 16(a): duality -/

/-- The first `2` of a fair ray: `𝔪̃ = Σ_j 2^{-(j+1)} (put j)_* 𝔪̃`. -/
theorem fm_split : Measure.sum (fun j => wq 1 (1 / 2) j • fm.map (put j)) = fm := by
  have hS : ∀ S : Set R, MeasurableSet S → Measure.sum (fun j => wq 1 (1 / 2) j • fm.map (put j)) S =
      ∑' j, wq 1 (1 / 2) j * fm (put j ⁻¹' S) := fun S hS => by
    rw [Measure.sum_apply _ hS]
    refine tsum_congr fun j => ?_
    rw [smul_apply, Measure.map_apply (measurable_put j) hS, smul_eq_mul]
  have hp : IsProbabilityMeasure (Measure.sum fun j => wq 1 (1 / 2) j • fm.map (put j)) := by
    constructor
    rw [hS _ MeasurableSet.univ]
    simp only [preimage_univ, measure_univ, mul_one]
    have := wq_tail (c := 1) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num) 0
    simp only [add_zero] at this
    rw [this]; norm_num
  refine ext_Cy fun n v => ?_
  rw [hS _ (measurableSet_Cy n v)]
  change pc _ fm n v = _
  rcases beg_or n v with ⟨j, hn, h⟩ | h
  · rw [pc_beg _ _ h hn, fm_Cy, fm_Cy, wq, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
      ← pow_add, one_mul]
    congr 3; omega
  · rw [pc_none _ _ h, wq_tail (by norm_num) (by norm_num) (by norm_num), fm_Cy]
    congr 1; rw [pow_succ]; ring

lemma lintegral_split {F : R → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v, F v ∂fm = ∑' j, wq 1 (1 / 2) j * ∫⁻ y, F (put j y) ∂fm := by
  conv_lhs => rw [← fm_split, lintegral_sum_measure]
  refine tsum_congr fun j => ?_
  rw [lintegral_smul_measure, lintegral_map hF (measurable_put j), smul_eq_mul]

lemma lintegral_rho {F : R → ℝ≥0∞} (hF : Measurable F) : ∫⁻ v, F (rho v) ∂fm = ∫⁻ v, F v ∂fm := by
  conv_rhs => rw [← fm_rho, lintegral_map hF measurable_rho]

/-- Integrals over states are integrals over rays. -/
lemma lintegral_fms {F : R → ℝ≥0∞} (hF : Measurable F) (h : IsSt F) :
    ∫⁻ x, F x ∂fms = ∫⁻ v, F v ∂fm := by
  rw [fms, lintegral_map hF measurable_can]
  exact lintegral_congr fun v => h.can v

lemma tl_iter_apply (m : ℕ) (v : R) (n : ℕ) : (tl^[m] v) n = v (n + m) := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ih]; exact congrArg v (by omega)

lemma measurable_tl_iter (m : ℕ) : Measurable (tl^[m] : R → R) :=
  Measurable.of_eval fun n => by
    simp only [tl_iter_apply]; exact measurable_pi_apply (X := fun _ : ℕ => Bool) (n + m)

lemma measurableSet_Beg (j : ℕ) : MeasurableSet {w : R | Beg j w} := by
  have : {w : R | Beg j w} = Cy (j + 1) (put j fun _ => false) := by
    ext w
    refine ⟨fun h => ?_, fun h => (beg_put j _).congr h.symm⟩
    rw [mem_Cy]
    have h : Beg j w := h
    conv_lhs => rw [← put_tl h]
    exact (put_congr (n := 0) j fun k hk => absurd hk (by omega)).mono (by omega)
  rw [this]; exact measurableSet_Cy _ _

lemma Tm_tsum (t : ℝ) (f : R → ℝ) (w : R) :
    Tm t f w = ∑' j, {w | Beg j w}.indicator (fun w => f (tl^[j + 1] w) / t ^ (j + 1)) w := by
  rcases beg_cases w with ⟨j, h⟩ | h
  · rw [Tm_beg h, tsum_eq_single j fun i hi =>
      indicator_of_notMem (show w ∉ {w | Beg i w} from fun h' => hi (h'.unique h)) _,
      indicator_of_mem (show w ∈ {w | Beg j w} from h)]
  · rw [Tm_none h]
    refine Eq.symm ((tsum_congr fun j => indicator_of_notMem (fun h' => ?_) _).trans tsum_zero)
    have := (show Beg j w from h').2
    rw [h] at this; cases this

lemma measurable_Tm {t : ℝ} {f : R → ℝ} (hf : Measurable f) : Measurable (Tm t f) := by
  refine measurable_of_tendsto_metrizable (f := fun n w => ∑ j ∈ Finset.range n,
    {w | Beg j w}.indicator (fun w => f (tl^[j + 1] w) / t ^ (j + 1)) w)
    (fun n => Finset.measurable_sum _ fun j _ =>
      ((hf.comp (measurable_tl_iter _)).div_const _).indicator (measurableSet_Beg j)) ?_
  refine tendsto_pi_nhds.2 fun w => ?_
  rw [Tm_tsum]
  refine Summable.tendsto_sum_tsum_nat ?_
  rcases beg_cases w with ⟨j, h⟩ | h
  · exact summable_of_ne_finset_zero (s := {j}) fun i hi =>
      indicator_of_notMem (show w ∉ {w | Beg i w} from fun h' => hi (by simp [h'.unique h])) _
  · refine summable_zero.congr fun j => (indicator_of_notMem (fun h' => ?_) _).symm
    have := (show Beg j w from h').2
    rw [h] at this; cases this

lemma measurable_Ac {t : ℝ} {f : R → ℝ} (hf : Measurable f) : Measurable (Ac t f) :=
  (measurable_Tm hf).add ((measurable_Tm hf).comp measurable_rho)

/-- `ℒ_t g(y) = Σ_{k ≥ 1, i} (2t)^{-k} g(χ_{k,i} y)`. -/
noncomputable def Lc (t : ℝ) (g : R → ℝ≥0∞) (y : R) : ℝ≥0∞ :=
  ∑' j, wq 1 (1 / (2 * t)) j * (g (chi (j, false) y) + g (chi (j, true) y))

lemma sum_ci {g : R → ℝ≥0∞} (y : R) : g (ci false y) + g (ci true y) = g y + g (rho y) := by
  cases h : y 1
  · simp [ci, can_of_one h]
  · simp [ci, can, h, add_comm]

/-- **Theorem 16(a), duality.** For `t > 0` and measurable `f, g ≥ 0` on states,
`∫ g · 𝒜_t f d𝔪 = ∫ f · ℒ_t g d𝔪`. -/
theorem duality {t : ℝ} (ht : 0 < t) {f : R → ℝ} (h0 : ∀ v, 0 ≤ f v) (hf : Measurable f)
    (hfs : IsSt f) {g : R → ℝ≥0∞} (hg : Measurable g) (hgs : IsSt g) :
    ∫⁻ x, g x * ENNReal.ofReal (Ac t f x) ∂fms = ∫⁻ y, ENNReal.ofReal (f y) * Lc t g y ∂fms := by
  have hT := measurable_Tm (t := t) hf
  have hTn : ∀ w, 0 ≤ Tm t f w := Tm_nonneg ht.le h0
  have hLm : Measurable (Lc t g) := by
    have : Lc t g = fun y => ⨆ n, ∑ j ∈ Finset.range n,
        wq 1 (1 / (2 * t)) j * (g (chi (j, false) y) + g (chi (j, true) y)) :=
      funext fun y => ENNReal.tsum_eq_iSup_nat
    rw [this]
    exact Measurable.iSup fun n => Finset.measurable_sum _ fun j _ =>
      ((hg.comp (measurable_chi _)).add (hg.comp (measurable_chi _))).const_mul _
  have hLs : IsSt (Lc t g) := fun v => by
    rw [Lc, Lc]; refine tsum_congr fun j => ?_
    rw [← chi_can _ (rho v), ← chi_can _ (rho v), can_rho, chi_can, chi_can]
  rw [lintegral_fms (F := fun x => g x * ENNReal.ofReal (Ac t f x))
      (hg.mul (measurable_Ac hf).ennreal_ofReal) fun v => by simp only [hgs v, Ac_rho],
    lintegral_fms (F := fun y => ENNReal.ofReal (f y) * Lc t g y)
      (hf.ennreal_ofReal.mul hLm) fun v => by simp only [hfs v, hLs v]]
  have hG : Measurable fun v => g v * ENNReal.ofReal (Tm t f v) := hg.mul hT.ennreal_ofReal
  have hP : ∀ j, Measurable fun y => ENNReal.ofReal (f y) * g (put j y) := fun j =>
    hf.ennreal_ofReal.mul (hg.comp (measurable_put j))
  have L : ∫⁻ v, g v * ENNReal.ofReal (Ac t f v) ∂fm =
      2 * ∫⁻ v, g v * ENNReal.ofReal (Tm t f v) ∂fm := by
    rw [two_mul]
    nth_rw 2 [← lintegral_rho hG]
    rw [← lintegral_add_left hG]
    refine lintegral_congr fun v => ?_
    simp only [Ac]
    rw [ENNReal.ofReal_add (hTn _) (hTn _), mul_add, hgs]
  have M : ∫⁻ y, ENNReal.ofReal (f y) * Lc t g y ∂fm =
      ∑' j, wq 1 (1 / (2 * t)) j * (2 * ∫⁻ y, ENNReal.ofReal (f y) * g (put j y) ∂fm) := by
    have : ∀ y, ENNReal.ofReal (f y) * Lc t g y = ∑' j, wq 1 (1 / (2 * t)) j *
        (ENNReal.ofReal (f y) * g (put j y) + ENNReal.ofReal (f (rho y)) * g (put j (rho y))) := fun y => by
      rw [Lc, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun j => ?_
      have e : ∀ i, g (chi (j, i) y) = g (put j (ci i y)) := fun i => hgs.can _
      rw [e, e, sum_ci (g := fun u => g (put j u)), hfs]; ring
    simp only [this]
    have hQ : ∀ j, Measurable fun y => ENNReal.ofReal (f y) * g (put j y) +
        ENNReal.ofReal (f (rho y)) * g (put j (rho y)) := fun j =>
      (hP j).add ((hP j).comp measurable_rho)
    rw [lintegral_tsum fun j => ((hQ j).const_mul _).aemeasurable]
    refine tsum_congr fun j => ?_
    rw [lintegral_const_mul _ (hQ j),
      lintegral_add_left (hP j), lintegral_rho (hP j), ← two_mul]
  rw [L, M, lintegral_split hG, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  have : ∀ y, g (put j y) * ENNReal.ofReal (Tm t f (put j y)) =
      ENNReal.ofReal (1 / t ^ (j + 1)) * (ENNReal.ofReal (f y) * g (put j y)) := fun y => by
    rw [Tm_beg (beg_put j y), tl_put, div_eq_mul_one_div, ENNReal.ofReal_mul (h0 y)]; ring
  simp only [this]
  rw [lintegral_const_mul _ (hP j)]
  have hw : wq 1 (1 / (2 * t)) j = wq 1 (1 / 2) j * ENNReal.ofReal (1 / t ^ (j + 1)) := by
    rw [wq, wq, ← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [one_mul, one_mul, div_pow, div_pow, mul_pow]; field_simp
  rw [hw]; ring

/-- `∫ 𝒜_t f d𝔪 = (2/(2t − 1)) ∫ f d𝔪` for `t > 1/2`. -/
theorem integral_Ac {t : ℝ} (ht : 1 / 2 < t) {f : R → ℝ} (h0 : ∀ v, 0 ≤ f v) (hf : Measurable f)
    (hfs : IsSt f) : ∫⁻ x, ENNReal.ofReal (Ac t f x) ∂fms =
      ENNReal.ofReal (2 / (2 * t - 1)) * ∫⁻ x, ENNReal.ofReal (f x) ∂fms := by
  have h1 := duality (by linarith) h0 hf hfs (g := fun _ => 1) measurable_const fun _ => rfl
  simp only [one_mul] at h1
  have hq : 1 / (2 * t) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h2 := wq_tail (c := 1) (q := 1 / (2 * t)) (by norm_num) (by positivity) hq 0
  simp only [add_zero, zero_add, pow_one, one_mul] at h2
  have h3 : ∀ y, Lc t (fun _ => 1) y = ENNReal.ofReal (2 / (2 * t - 1)) := fun y => by
    rw [Lc, ENNReal.tsum_mul_right, h2, one_add_one_eq_two,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by
        exact div_nonneg (by positivity) (by linarith))]
    congr 1
    have : 2 * t - 1 ≠ 0 := by linarith
    have h' : t ≠ 0 := by linarith
    have h'' : 1 - 1 / (2 * t) ≠ 0 := by linarith
    field_simp
  rw [h1]; simp only [h3]
  rw [lintegral_mul_const _ hf.ennreal_ofReal, mul_comm]

/-- A nonnegative integrable solution of `𝒜_t f = f`, not almost everywhere zero, exists only for
`t = 3/2`. -/
theorem solution_only {t : ℝ} (ht : 1 / 2 < t) {f : R → ℝ} (h0 : ∀ v, 0 ≤ f v) (hf : Measurable f)
    (hfs : IsSt f) (hi : Integrable f fms) (hpos : ¬ f =ᵐ[fms] 0) (h : Ac t f =ᵐ[fms] f) :
    t = 3 / 2 := by
  have h1 := integral_Ac ht h0 hf hfs
  have h2 : ∫⁻ x, ENNReal.ofReal (Ac t f x) ∂fms = ∫⁻ x, ENNReal.ofReal (f x) ∂fms :=
    lintegral_congr_ae (h.mono fun x hx => by simp only [hx])
  rw [h2, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)] at h1
  have h3 : 0 < ∫ x, f x ∂fms := lt_of_le_of_ne (integral_nonneg h0) fun e =>
    hpos ((integral_eq_zero_iff_of_nonneg h0 hi).1 e.symm)
  have h4 : 0 < 2 / (2 * t - 1) := div_pos (by norm_num) (by linarith)
  rw [← ENNReal.ofReal_mul h4.le, ENNReal.ofReal_eq_ofReal_iff h3.le (by positivity)] at h1
  have h5 : 2 / (2 * t - 1) = 1 := by
    have : (2 / (2 * t - 1) - 1) * ∫ x, f x ∂fms = 0 := by linarith
    rcases mul_eq_zero.1 this with e | e <;> linarith
  rw [div_eq_one_iff_eq (by linarith)] at h5; linarith

/-! ### Injectivity and the Jacobian -/

lemma rho_true_one (y : R) : rho (cons true y) 2 = !y 1 := by
  change (!(g true (g true y) 1)) = !y 1
  have h : ∀ u : R, g true u 1 = tl (g true u) 0 ∧ tl (g true u) 0 = u 1 := fun u => by
    refine ⟨rfl, ?_⟩
    rw [tl_g]; simp only [ite_true, g_zero, Bool.not_not]; rfl
  rw [(h _).1, (h _).2, (h _).1, (h _).2]

/-- The words `1^j 2 c_i(y)` and their reflections are distinct. -/
lemma put_ne_rho (j : ℕ) (i : Bool) (y y' : R) : put j (ci i y') ≠ rho (put j (ci i y)) := fun h => by
  cases j with
  | zero =>
    have := congrFun h 2
    rw [put, put, rho_true_one] at this
    change ci i y' 1 = _ at this
    rw [ci_one, ci_one] at this; cases i <;> simp at this
  | succ j =>
    have := congrFun h 1
    rw [rho_one] at this
    change put j (ci i y') 0 = !put j (ci i y) 0 at this
    rw [put_zero j _ (ci i y)] at this
    cases h : put j (ci i y) 0 <;> simp [h] at this

/-- **Each `χ_{k,i}` is injective on states.** -/
theorem chi_inj {a : ℕ × Bool} {y y' : R} (h : chi a y = chi a y') : can y = can y' := by
  rcases can_eq_iff.1 h with e | e
  · have := put_injective _ e
    rw [← can_ci a.2 y, this, can_ci]
  · exact absurd e (put_ne_rho _ _ _ _)

/-- **The Jacobian** `𝔪(χ_{k,i} E) = 2^{-k} 𝔪(E)`, `k = j + 1`, for a measurable set `E` of states. -/
theorem fms_image (j : ℕ) (i : Bool) {E : Set R} (hE : MeasurableSet E) (hc : ∀ y ∈ E, can y = y) :
    fms (chi (j, i) '' E) = ENNReal.ofReal ((1 / 2) ^ (j + 1)) * fms E := by
  let S : Set R := {w | w 1 = i ∧ can w ∈ E}
  have hS : MeasurableSet S :=
    ((isOpen_discrete {i}).preimage (continuous_apply (A := fun _ : ℕ => Bool) 1)).measurableSet.inter
      (measurable_can hE)
  have hP : MeasurableSet (put j '' S) :=
    ((continuous_put j).isClosedEmbedding (put_injective j)).measurableEmbedding.measurableSet_image.2 hS
  have e1 : ∀ w : R, w ∈ put j '' S ↔ ∃ y ∈ E, w = put j (ci i y) := fun w => by
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      exact ⟨can u, h2, by rw [ci_can, ← h1, ci_self]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨ci_one i y, by rw [can_ci, hc y hy]; exact hy⟩, rfl⟩
  have e2 : can ⁻¹' (chi (j, i) '' E) = put j '' S ∪ rho ⁻¹' (put j '' S) := by
    ext w
    rw [mem_union, mem_preimage, mem_preimage, e1, e1]
    constructor
    · rintro ⟨y, hy, h⟩
      rcases can_eq_iff.1 h with e | e
      · exact .inl ⟨y, hy, e.symm⟩
      · exact .inr ⟨y, hy, e.symm⟩
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, hy, by rw [h]; rfl⟩
      · exact ⟨y, hy, by rw [← can_rho w, h]; rfl⟩
  have e3 : Disjoint (put j '' S) (rho ⁻¹' (put j '' S)) := by
    rw [Set.disjoint_left]; intro w h1 h2
    rw [mem_preimage] at h2
    obtain ⟨y, -, h1⟩ := (e1 _).1 h1; obtain ⟨y', -, h2⟩ := (e1 _).1 h2
    rw [h1] at h2; exact put_ne_rho j i y y' h2.symm
  have hr : ∀ T : Set R, MeasurableSet T → fm (rho ⁻¹' T) = fm T := fun T hT => by
    rw [← Measure.map_apply measurable_rho hT, fm_rho]
  have e4 : fm (put j '' S) = ENNReal.ofReal ((1 / 2) ^ (j + 1)) * fm S := by
    have hch : ∀ l, fm.map (put l) (put j '' S) = fm (put l ⁻¹' (put j '' S)) := fun l =>
      Measure.map_apply (measurable_put l) hP
    conv_lhs => rw [← fm_split, Measure.sum_apply _ hP]
    rw [tsum_eq_single j]
    · rw [smul_apply, hch, preimage_image_eq _ (put_injective j), wq, one_mul, smul_eq_mul]
    · intro l hl
      have : put l ⁻¹' (put j '' S) = ∅ := by
        ext y
        refine ⟨fun ⟨u, _, hu⟩ => ?_, fun h => h.elim⟩
        have := beg_put l y; rw [← hu] at this
        exact hl (this.unique (beg_put j u))
      rw [smul_apply, hch, this, measure_empty, smul_zero]
  have e5 : can ⁻¹' E = S ∪ rho ⁻¹' S := by
    ext w
    simp only [S, mem_union, mem_preimage, mem_ofPred_eq, rho_one, can_rho]
    cases h : w 1 <;> cases i <;> simp
  have e6 : Disjoint S (rho ⁻¹' S) := by
    rw [Set.disjoint_left]; rintro w ⟨h1, -⟩ ⟨h2, -⟩
    rw [rho_one, h1] at h2; cases i <;> simp at h2
  have hIm : MeasurableSet (chi (j, i) '' E) := by
    have : chi (j, i) '' E = can ⁻¹' (chi (j, i) '' E) ∩ {x | can x = x} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy, by simp⟩, can_chi _ _⟩
      · rintro ⟨h1, h2⟩; rw [mem_preimage, show can x = x from h2] at h1; exact h1
    rw [this, e2]
    exact (hP.union (measurable_rho hP)).inter (measurableSet_eq_fun measurable_can measurable_id)
  rw [fms, Measure.map_apply measurable_can hIm, Measure.map_apply measurable_can hE, e2, e5,
    measure_union e3 (measurable_rho hP), measure_union e6 (measurable_rho hS), hr _ hP, hr _ hS, e4,
    mul_add]

/-- A state equals `χ_{k,i}(y)` for at most two pairs `((k, i), y)`. -/
theorem overlaps (x : R) :
    {q : (ℕ × Bool) × R | can q.2 = q.2 ∧ chi q.1 q.2 = x}.encard ≤ 2 := by
  let φ : (ℕ × Bool) × R → R := fun q => put q.1.1 (ci q.1.2 q.2)
  have hinj : InjOn φ {q : (ℕ × Bool) × R | can q.2 = q.2 ∧ chi q.1 q.2 = x} := by
    rintro ⟨⟨j, i⟩, y⟩ ⟨hy, -⟩ ⟨⟨j', i'⟩, y'⟩ ⟨hy', -⟩ h
    change put j (ci i y) = put j' (ci i' y') at h
    have hj : j = j' := (beg_put j (ci i y)).unique (h ▸ beg_put j' _)
    subst hj
    have h1 := put_injective j h
    have h2 : i = i' := by rw [← ci_one i y, h1, ci_one]
    subst h2
    have h3 : y = y' := by
      rw [← show can y = y from hy, ← can_ci i y, h1, can_ci]; exact hy'
    rw [h3]
  rw [← hinj.encard_image]
  refine (encard_le_encard (t := {x, rho x}) ?_).trans (encard_insert_le _ _ |>.trans ?_)
  · rintro _ ⟨q, ⟨-, h⟩, rfl⟩
    rcases can_eq_or (φ q) with e | e
    · left; rw [← h]; exact e.symm
    · right; rw [mem_singleton_iff, ← h]
      change φ q = rho (can (φ q)); rw [e, rho_rho]
  · rw [encard_singleton]; norm_num

end Ray
end DZ
end Kol
