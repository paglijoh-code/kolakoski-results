import KolakoskiCore.HellingerMarkovPath

/-!
# hellinger-markov, the Theorem: the maximal inequality (1), first for positive densities

`terminal`: the event at the horizon `N` has probability tending to `0`.
`maximal_pos`: inequality (1) for everywhere positive measurable densities.
-/

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Kol.HM

/-- `|h − 1| < δ/2` gives `|log h| ≤ δ`, for `δ ≤ 1`. -/
lemma abs_log_le_of_near {h δ : ℝ} (hh : 0 < h) (hδ : δ ≤ 1) (hn : |h - 1| < δ / 2) :
    |Real.log h| ≤ δ := by
  have h1 := Real.log_le_sub_one_of_pos hh
  have h2 := Real.one_sub_inv_le_log_of_pos hh
  rw [abs_lt] at hn
  have h3 : -δ ≤ 1 - h⁻¹ := by
    have : h⁻¹ ≤ 1 + δ := by
      rw [inv_le_comm₀ hh (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith
  rw [abs_le]; constructor <;> linarith

variable {D : ℕ → ℝ}

lemma tendsto_D (hD : ∀ r, 0 ≤ D r) (hs : Summable fun r : ℕ => (r : ℝ) * D r) :
    Tendsto D atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall hD) ?_ hs.tendsto_atTop_zero
  filter_upwards [eventually_ge_atTop 1] with r hr
  have : (1 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith [hD r]

lemma tendsto_En (hs : Summable fun r : ℕ => (r : ℝ) * D r) : Tendsto (En D) atTop (𝓝 0) := by
  have h1 := tendsto_sum_nat_add fun r : ℕ => (r : ℝ) * D r
  have h2 : Tendsto (fun n : ℕ => max 1 (n / 2)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2 * b)] with n hn
    omega
  refine (h1.comp h2).congr fun n => ?_
  simp only [Function.comp, En]
  set m := max 1 (n / 2)
  have h3 : Summable fun r : ℕ => if m ≤ r then (r : ℝ) * D r else 0 := by
    refine (hs.indicator {r | m ≤ r}).congr fun r => ?_
    simp [Set.indicator_apply]
  rw [← h3.sum_add_tsum_nat_add m, sum_eq_zero, zero_add]
  · refine tsum_congr fun i => ?_
    rw [ite_eq_left (Nat.le_add_left _ _)]
  · intro i hi
    rw [ite_eq_right (by simpa using hi)]

lemma En_nonneg (hD : ∀ r, 0 ≤ D r) (n : ℕ) : 0 ≤ En D n := tsum_nonneg fun r => by
  split_ifs
  exacts [mul_nonneg r.cast_nonneg (hD r), le_rfl]

section horizon
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝓕 : ℕ → MeasurableSpace Ω} {h : ℕ → ℕ → Ω → ℝ} {N : ℕ}

/-- At the horizon: `P(∃ j ≤ k, |log h_{N,j}| > δ) ≤ 4 δ⁻² Σ_{j ≤ k} (Σ_{i<j} √D_{N+i})²`. -/
lemma RatioChain.terminal (H : RatioChain μ 𝓕 h D N) (hD : ∀ r, 0 ≤ D r) (k : ℕ) {δ : ℝ}
    (h0 : 0 < δ) (h1 : δ ≤ 1) :
    μ.real {ω | ∃ j ≤ k, δ < |Real.log (h N j ω)|} ≤
      4 / δ ^ 2 * ∑ j ∈ range (k + 1), (∑ i ∈ range j, √(D (N + i))) ^ 2 := by
  have hj : ∀ j, μ.real {ω | (δ / 2) ^ 2 ≤ (h N j ω - 1) ^ 2} ≤
      4 / δ ^ 2 * (∑ i ∈ range j, √(D (N + i))) ^ 2 := by
    intro j
    have L : ∀ i, MemLp (fun ω => h N (i + 1) ω - h N i ω) 2 μ := fun i =>
      (H.memLp_h le_rfl _).sub (H.memLp_h le_rfl _)
    have a := integral_sum_sq_le (μ := μ) (range j)
      (f := fun i ω => h N (i + 1) ω - h N i ω) (b := fun i => √(D (N + i)))
      (fun i _ => L i) (fun i _ => Real.sqrt_nonneg _)
      (fun i _ => by rw [H.incr N le_rfl i, Real.sq_sqrt (hD _)])
    have e : ∀ ω, ∑ i ∈ range j, (h N (i + 1) ω - h N i ω) = h N j ω - 1 := fun ω => by
      rw [sum_range_sub (fun i => h N i ω), H.zero]
    simp only [e] at a
    have i2 : Integrable (fun ω => (h N j ω - 1) ^ 2) μ :=
      ((H.memLp_h le_rfl j).sub (memLp_const 1)).integrable_sq
    have m := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) i2 ((δ / 2) ^ 2)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hsub : {ω | ∃ j ≤ k, δ < |Real.log (h N j ω)|} ⊆
      ⋃ j ∈ range (k + 1), {ω | (δ / 2) ^ 2 ≤ (h N j ω - 1) ^ 2} := by
    rintro ω ⟨j, hjk, hlt⟩
    simp only [Set.mem_iUnion]
    refine ⟨j, mem_range.2 (by omega), ?_⟩
    by_contra hc
    have hc' : (h N j ω - 1) ^ 2 < (δ / 2) ^ 2 := not_le.1 hc
    have := abs_log_le_of_near (H.pos N j ω) h1 (abs_lt_of_sq_lt_sq hc' (by linarith))
    linarith
  calc _ ≤ μ.real (⋃ j ∈ range (k + 1), {ω | (δ / 2) ^ 2 ≤ (h N j ω - 1) ^ 2}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ j ∈ range (k + 1), μ.real {ω | (δ / 2) ^ 2 ≤ (h N j ω - 1) ^ 2} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ _ := by rw [mul_sum]; exact sum_le_sum fun j _ => hj j

end horizon

section main
variable {α : Type*} [MeasurableSpace α] (P : Kernel α α) [IsMarkovKernel P]
  {ν : Measure α} {p : ℕ → Measure α} {f : ℕ → α → ℝ}
  (hp : ∀ s, p (s + 1) = (p s).bind P)
  (hf : ∀ s, Measurable (f s)) (h0 : ∀ s x, 0 < f s x)
  (hd : ∀ s, p s = ν.withDensity fun x => ENNReal.ofReal (f s x))

lemma DD_nonneg (ν : Measure α) (f : ℕ → α → ℝ) (r : ℕ) : 0 ≤ DD ν f r :=
  integral_nonneg fun _ => sq_nonneg _

include hp hf h0 hd

lemma DD_antitone [∀ s, IsProbabilityMeasure (p s)] : Antitone (DD ν f) :=
  antitone_nat_of_succ_le fun s => by
    have : IsProbabilityMeasure ((p 0).bind (path P (s + 1))) := inferInstance
    have := (ratioChain P hp hf h0 hd (s + 1)).d_nonneg (Nat.lt_succ_self s) 0
    simp only [add_zero] at this
    linarith

/-- **Inequality (1)** for everywhere positive densities; the constant is `3·10⁶`. -/
theorem maximal_pos [∀ s, IsProbabilityMeasure (p s)]
    (hs : Summable fun r : ℕ => (r : ℝ) * DD ν f r) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) :
    (p n).real {x | ∃ j, ε < |Real.log (f (n + j) x / f n x)|} ≤
      3000000 / ε ^ 2 * En (DD ν f) n := by
  have hD := DD_nonneg ν f
  have hlog : ∀ j x, Real.log (√(f (n + j) x / f n x)) = Real.log (f (n + j) x / f n x) / 2 :=
    fun j x => Real.log_sqrt (div_pos (h0 _ _) (h0 _ _)).le
  have mA : ∀ k, MeasurableSet {x | ∃ j ≤ k, ε / 4 < |Real.log (√(f (n + j) x / f n x))|} := by
    intro k
    have : {x | ∃ j ≤ k, ε / 4 < |Real.log (√(f (n + j) x / f n x))|} =
        ⋃ j ∈ range (k + 1), {x | ε / 4 < |Real.log (√(f (n + j) x / f n x))|} := by
      ext x; simp
    rw [this]
    refine Finset.measurableSet_biUnion _ fun j _ => measurableSet_lt measurable_const ?_
    exact (((hf _).div (hf _)).sqrt.log).abs
  have fin : ∀ k, (p n).real {x | ∃ j ≤ k, ε / 4 < |Real.log (√(f (n + j) x / f n x))|} ≤
      3000000 / ε ^ 2 * En (DD ν f) n := by
    intro k
    have hN : ∀ N, n ≤ N → (p n).real {x | ∃ j ≤ k, ε / 4 < |Real.log (√(f (n + j) x / f n x))|} ≤
        3000000 / ε ^ 2 * En (DD ν f) n +
        4 / (ε / 16) ^ 2 * ∑ j ∈ range (k + 1), (∑ i ∈ range j, √(DD ν f (N + i))) ^ 2 := by
      intro N hnN
      have : IsProbabilityMeasure ((p 0).bind (path P N)) := inferInstance
      have H := ratioChain P hp hf h0 hd N
      have a := H.mask_bound hD (DD_antitone P hp hf h0 hd) hs k hn hnN hε hε2
      have b := H.terminal hD k (δ := ε / 16) (by positivity) (by linarith)
      have c : (p n).real {x | ∃ j ≤ k, ε / 4 < |Real.log (√(f (n + j) x / f n x))|} =
          ((p 0).bind (path P N)).real {ω | ∃ j ≤ k, ε / 4 < |Real.log (hr f n j ω)|} := by
        rw [← map_eval P hp hnN, map_measureReal_apply (measurable_pi_apply n) (mA k)]
        rfl
      rw [c]; linarith
    have lim : Tendsto (fun N => 3000000 / ε ^ 2 * En (DD ν f) n +
        4 / (ε / 16) ^ 2 * ∑ j ∈ range (k + 1), (∑ i ∈ range j, √(DD ν f (N + i))) ^ 2) atTop
        (𝓝 (3000000 / ε ^ 2 * En (DD ν f) n +
          4 / (ε / 16) ^ 2 * ∑ j ∈ range (k + 1), (∑ i ∈ range j, √0) ^ 2)) := by
      refine tendsto_const_nhds.add (Tendsto.const_mul _ (tendsto_finsetSum _ fun j _ =>
        (tendsto_finsetSum _ fun i _ => ?_).pow 2))
      exact ((tendsto_D hD hs).comp (tendsto_add_atTop_nat i)).sqrt
    have := ge_of_tendsto lim ((eventually_ge_atTop n).mono hN)
    simpa using this
  have mono : Monotone fun k => {x | ∃ j ≤ k, ε / 4 < |Real.log (√(f (n + j) x / f n x))|} :=
    fun k l hkl x ⟨j, hj, hx⟩ => ⟨j, hj.trans hkl, hx⟩
  have t := (ENNReal.tendsto_toReal (measure_ne_top (p n) _)).comp
    (tendsto_measure_iUnion_atTop (μ := p n) mono)
  refine le_trans (measureReal_mono ?_) (le_of_tendsto' t fin)
  rintro x ⟨j, hx⟩
  refine Set.mem_iUnion.2 ⟨j, j, le_rfl, ?_⟩
  rw [hlog, abs_div, abs_two]
  linarith

end main

end Kol.HM
