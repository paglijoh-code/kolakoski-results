import Foundations
import KolakoskiCore.HellingerMarkov

/-!
# hellinger-markov §3: Bernoulli products by Kakutani's dichotomy

The left shift on `ℕ → Bool`, started from independent bits with `P(bit i = true) = 1/2 + c_i`,
has time-`s` law `p_s = ⨂ Bernoulli(1/2 + c_{i+s})`. With `|c_i| ≤ 1/8`:

* `hellinger_bern_le`, `le_hellinger_bern`: `(a - b)²/4 ≤ 1 - ρ(a, b) ≤ 2 (a - b)²`;
* `equiv_of_summable`: if `Σ (c_{i+1} - c_i)² < ∞`, every `p_s` is equivalent to `p_0`;
* `singular_fair`: if `Σ c_i² = ∞`, every `p_s` is singular to the fair product;
* `no_tv_limit`: if moreover `c → 0`, `p_s` has no total-variation limit;
* `tail_sq_le`: for `c_i = κ/√(i+1)` and `s ≥ 1`, `Σ_{i ≥ s} (c_i − c_{i+1})² ≤ κ²/(4 s²)`.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology Kakutani
open scoped Classical

namespace Kol.HM

/-- `Bernoulli(1/2 + c)` on `Bool`. -/
noncomputable def bern (c : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 / 2 + c) • Measure.dirac true + ENNReal.ofReal (1 / 2 - c) • Measure.dirac false

lemma bern_apply (c : ℝ) (t : Set Bool) :
    bern c t = (if true ∈ t then ENNReal.ofReal (1 / 2 + c) else 0) +
      (if false ∈ t then ENNReal.ofReal (1 / 2 - c) else 0) := by
  simp only [bern, add_apply, smul_apply, Measure.dirac_apply', MeasurableSet.of_discrete,
    Set.indicator, Pi.one_apply, smul_eq_mul]
  split_ifs <;> simp

lemma bern_real_apply {c : ℝ} (hc : |c| ≤ 1 / 2) (t : Set Bool) :
    (bern c).real t =
      (if true ∈ t then 1 / 2 + c else 0) + (if false ∈ t then 1 / 2 - c else 0) := by
  have h1 : 0 ≤ 1 / 2 + c := by linarith [neg_abs_le c]
  have h2 : 0 ≤ 1 / 2 - c := by linarith [le_abs_self c]
  rw [Measure.real, bern_apply]
  split_ifs <;> simp only [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2, add_zero, zero_add, ENNReal.toReal_zero]

lemma isProbabilityMeasure_bern {c : ℝ} (hc : |c| ≤ 1 / 2) : IsProbabilityMeasure (bern c) := by
  constructor
  have h1 : 0 ≤ 1 / 2 + c := by linarith [neg_abs_le c]
  have h2 : 0 ≤ 1 / 2 - c := by linarith [le_abs_self c]
  rw [bern_apply]
  simp only [Set.mem_univ, ↓reduceIte]
  rw [← ENNReal.ofReal_add h1 h2]
  norm_num

lemma mass_bern {c : ℝ} (hc : |c| ≤ 1 / 2) (b : Bool) :
    mass (bern c) b = if b then 1 / 2 + c else 1 / 2 - c := by
  unfold mass
  rw [← Measure.real, bern_real_apply hc]
  cases b <;> simp

lemma bern_singleton_ne_zero {c : ℝ} (hc : |c| < 1 / 2) (b : Bool) : bern c {b} ≠ 0 := by
  have h1 : 0 < 1 / 2 + c := by linarith [neg_abs_le c]
  have h2 : 0 < 1 / 2 - c := by linarith [le_abs_self c]
  rw [bern_apply]
  cases b <;> simp <;> linarith

/-- `(√x - √y)² (x + y) ≤ (x - y)² ≤ 2 (√x - √y)² (x + y)` for `x, y ≥ 0`. -/
lemma sqrt_sub_sq_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (√x - √y) ^ 2 * (x + y) ≤ (x - y) ^ 2 ∧ (x - y) ^ 2 ≤ 2 * (√x - √y) ^ 2 * (x + y) := by
  have ex := Real.sq_sqrt hx
  have ey := Real.sq_sqrt hy
  have hsx := Real.sqrt_nonneg x
  have hsy := Real.sqrt_nonneg y
  have key : (x - y) ^ 2 = (√x - √y) ^ 2 * (√x + √y) ^ 2 := by
    rw [show (√x - √y) ^ 2 * (√x + √y) ^ 2 = (√x ^ 2 - √y ^ 2) ^ 2 by ring, ex, ey]
  have hlo : x + y ≤ (√x + √y) ^ 2 := by nlinarith [mul_nonneg hsx hsy]
  have hhi : (√x + √y) ^ 2 ≤ 2 * (x + y) := by nlinarith [sq_nonneg (√x - √y)]
  have hd := sq_nonneg (√x - √y)
  constructor
  · rw [key]; exact mul_le_mul_of_nonneg_left hlo hd
  · rw [key]; nlinarith [mul_le_mul_of_nonneg_left hhi hd]

/-- `1 - ρ = ((√p - √q)² + (√p' - √q')²)/2` for two Bernoulli laws. -/
lemma one_sub_hellinger_bern {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    1 - hellinger (bern a) (bern b) =
      ((√(1 / 2 + a) - √(1 / 2 + b)) ^ 2 + (√(1 / 2 - a) - √(1 / 2 - b)) ^ 2) / 2 := by
  have h1 : 0 ≤ 1 / 2 + a := by linarith [neg_abs_le a]
  have h2 : 0 ≤ 1 / 2 - a := by linarith [le_abs_self a]
  have h3 : 0 ≤ 1 / 2 + b := by linarith [neg_abs_le b]
  have h4 : 0 ≤ 1 / 2 - b := by linarith [le_abs_self b]
  simp only [hellinger, affinity, Fintype.sum_bool, mass_bern ha, mass_bern hb, ite_true,
    Bool.false_eq_true, ite_false, Real.sqrt_mul h1, Real.sqrt_mul h2]
  have := Real.sq_sqrt h1; have := Real.sq_sqrt h2; have := Real.sq_sqrt h3
  have := Real.sq_sqrt h4
  nlinarith

/-- Upper bound: `1 - ρ(a, b) ≤ 2 (a - b)²` for `|a|, |b| ≤ 1/8`. -/
theorem hellinger_bern_le {a b : ℝ} (ha : |a| ≤ 1 / 8) (hb : |b| ≤ 1 / 8) :
    1 - hellinger (bern a) (bern b) ≤ 2 * (a - b) ^ 2 := by
  have ha' : |a| ≤ 1 / 2 := by linarith
  have hb' : |b| ≤ 1 / 2 := by linarith
  rw [one_sub_hellinger_bern ha' hb']
  have la := neg_abs_le a; have ua := le_abs_self a
  have lb := neg_abs_le b; have ub := le_abs_self b
  obtain ⟨p1, -⟩ := sqrt_sub_sq_bounds (x := 1 / 2 + a) (y := 1 / 2 + b) (by linarith) (by linarith)
  obtain ⟨p2, -⟩ := sqrt_sub_sq_bounds (x := 1 / 2 - a) (y := 1 / 2 - b) (by linarith) (by linarith)
  have q1 := sq_nonneg (√(1 / 2 + a) - √(1 / 2 + b))
  have q2 := sq_nonneg (√(1 / 2 - a) - √(1 / 2 - b))
  nlinarith

/-- Lower bound: `(a - b)²/4 ≤ 1 - ρ(a, b)` for `|a|, |b| ≤ 1/2`. -/
theorem le_hellinger_bern {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    (a - b) ^ 2 / 4 ≤ 1 - hellinger (bern a) (bern b) := by
  rw [one_sub_hellinger_bern ha hb]
  have la := neg_abs_le a; have ua := le_abs_self a
  have lb := neg_abs_le b; have ub := le_abs_self b
  obtain ⟨-, p1⟩ := sqrt_sub_sq_bounds (x := 1 / 2 + a) (y := 1 / 2 + b) (by linarith) (by linarith)
  obtain ⟨-, p2⟩ := sqrt_sub_sq_bounds (x := 1 / 2 - a) (y := 1 / 2 - b) (by linarith) (by linarith)
  have q1 := sq_nonneg (√(1 / 2 + a) - √(1 / 2 + b))
  have q2 := sq_nonneg (√(1 / 2 - a) - √(1 / 2 - b))
  nlinarith

/-- The time-`s` law `⨂ Bernoulli(1/2 + c_{i+s})`. -/
noncomputable def law (c : ℕ → ℝ) (s : ℕ) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun i => bern (c (i + s))

/-- The fair product. -/
noncomputable def fair : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => bern 0

/-- `(c_{i+s} - c_i)²` is summable when `(c_{i+1} - c_i)²` is. -/
lemma summable_shift_sq {c : ℕ → ℝ} (h : Summable fun i => (c (i + 1) - c i) ^ 2) (s : ℕ) :
    Summable fun i => (c (i + s) - c i) ^ 2 := by
  have hb : ∀ i, (c (i + s) - c i) ^ 2 ≤ s * ∑ j ∈ range s, (c (i + j + 1) - c (i + j)) ^ 2 := by
    intro i
    have e : c (i + s) - c i = ∑ j ∈ range s, (c (i + j + 1) - c (i + j)) := by
      have := Finset.sum_range_sub (fun j => c (i + j)) s
      simp only [add_zero, ← add_assoc] at this
      exact this.symm
    rw [e]
    simpa using sq_sum_le_card_mul_sum_sq (s := range s) (f := fun j => c (i + j + 1) - c (i + j))
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) hb ?_
  refine Summable.mul_left _ (summable_sum fun j _ => ?_)
  have := (summable_nat_add_iff j).2 h
  simpa [add_assoc, add_comm, add_left_comm] using this

/-- **§3, equivalence.** If `|c_i| ≤ 1/8` and `Σ (c_{i+1} - c_i)² < ∞`, then `p_s ≪ p_0` and
`p_0 ≪ p_s` for every `s`. -/
theorem equiv_of_summable {c : ℕ → ℝ} (hc : ∀ i, |c i| ≤ 1 / 8)
    (h : Summable fun i => (c (i + 1) - c i) ^ 2) (s : ℕ) :
    law c s ≪ law c 0 ∧ law c 0 ≪ law c s := by
  have hc2 : ∀ i, |c i| ≤ 1 / 2 := fun i => (hc i).trans (by norm_num)
  have hpos : ∀ i, |c i| < 1 / 2 := fun i => (hc i).trans_lt (by norm_num)
  have : ∀ i, IsProbabilityMeasure (bern (c (i + s))) := fun i => isProbabilityMeasure_bern (hc2 _)
  have : ∀ i, IsProbabilityMeasure (bern (c (i + 0))) := fun i => isProbabilityMeasure_bern (hc2 _)
  have hS := (summable_shift_sq h s).mul_left 2
  constructor
  · refine absolutelyContinuous_of_summable _ _ (fun i a => bern_singleton_ne_zero (hpos _) a) ?_
    refine Summable.of_nonneg_of_le (fun i => sub_nonneg.2 (hellinger_le_one _ _))
      (fun i => ?_) hS
    have := hellinger_bern_le (hc (i + 0)) (hc (i + s))
    simpa [sq_abs, abs_sub_comm, sub_sq', mul_comm] using
      this.trans_eq (by rw [add_zero]; ring :
        2 * (c (i + 0) - c (i + s)) ^ 2 = 2 * (c (i + s) - c i) ^ 2)
  · refine absolutelyContinuous_of_summable _ _ (fun i a => bern_singleton_ne_zero (hpos _) a) ?_
    refine Summable.of_nonneg_of_le (fun i => sub_nonneg.2 (hellinger_le_one _ _))
      (fun i => ?_) hS
    exact hellinger_bern_le (hc (i + s)) (hc (i + 0)) |>.trans_eq (by simp)

/-- **§3, singularity.** If `|c_i| ≤ 1/8` and `Σ c_i² = ∞`, every `p_s` is singular to the fair
product. -/
theorem singular_fair {c : ℕ → ℝ} (hc : ∀ i, |c i| ≤ 1 / 8)
    (h : ¬ Summable fun i => c i ^ 2) (s : ℕ) : law c s ⟂ₘ fair := by
  have hc2 : ∀ i, |c i| ≤ 1 / 2 := fun i => (hc i).trans (by norm_num)
  have h0 : |(0 : ℝ)| ≤ 1 / 2 := by norm_num
  have : ∀ i, IsProbabilityMeasure (bern (c (i + s))) := fun i => isProbabilityMeasure_bern (hc2 _)
  have : IsProbabilityMeasure (bern 0) := isProbabilityMeasure_bern h0
  refine mutuallySingular_of_not_summable _ (fun _ => bern 0)
    (fun i a => bern_singleton_ne_zero ((hc _).trans_lt (by norm_num)) a) fun hs => h ?_
  have h4 : Summable fun i => c (i + s) ^ 2 := by
    refine (hs.mul_left 4).of_nonneg_of_le (fun i => sq_nonneg _) fun i => ?_
    have := le_hellinger_bern (hc2 (i + s)) h0
    rw [sub_zero] at this
    linarith
  exact (summable_nat_add_iff s).1 h4

lemma tendsto_bern_real {c : ℕ → ℝ} (hc : ∀ i, |c i| ≤ 1 / 2) (h0 : Tendsto c atTop (𝓝 0))
    (t : Set Bool) (i : ℕ) :
    Tendsto (fun s => (bern (c (i + s))).real t) atTop (𝓝 ((bern 0).real t)) := by
  simp only [bern_real_apply (hc _), bern_real_apply (by norm_num : |(0 : ℝ)| ≤ 1 / 2)]
  have hci : Tendsto (fun s => c (i + s)) atTop (𝓝 0) :=
    h0.comp (tendsto_atTop_mono (fun s => Nat.le_add_left s i) tendsto_id)
  refine Tendsto.add ?_ ?_ <;> split_ifs
  · have := hci.const_add (1 / 2 : ℝ)
    norm_num at this ⊢
    exact this
  · exact tendsto_const_nhds
  · have := hci.const_sub (1 / 2 : ℝ)
    norm_num at this ⊢
    exact this
  · exact tendsto_const_nhds

/-- **§3, no limit.** If `|c_i| ≤ 1/8`, `c → 0` and `Σ c_i² = ∞`, then `p_s` has no limit in total
variation: there is no probability measure `L` with `sup_A |p_s(A) - L(A)| → 0`. -/
theorem no_tv_limit {c : ℕ → ℝ} (hc : ∀ i, |c i| ≤ 1 / 8) (h0 : Tendsto c atTop (𝓝 0))
    (h : ¬ Summable fun i => c i ^ 2) :
    ¬ ∃ L : Measure (ℕ → Bool), IsProbabilityMeasure L ∧ ∀ ε > 0, ∀ᶠ s in atTop,
      ∀ A, MeasurableSet A → |(law c s).real A - L.real A| ≤ ε := by
  rintro ⟨L, hL, hconv⟩
  have hc2 : ∀ i, |c i| ≤ 1 / 2 := fun i => (hc i).trans (by norm_num)
  have h0' : |(0 : ℝ)| ≤ 1 / 2 := by norm_num
  have : ∀ s i, IsProbabilityMeasure (bern (c (i + s))) := fun s i =>
    isProbabilityMeasure_bern (hc2 _)
  have : IsProbabilityMeasure (bern 0) := isProbabilityMeasure_bern h0'
  -- `p_s(A) → L(A)` for every measurable `A`
  have hlim : ∀ A, MeasurableSet A → Tendsto (fun s => (law c s).real A) atTop (𝓝 (L.real A)) := by
    intro A hA
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hconv (ε / 2) (by positivity))
    exact ⟨N, fun s hs => by
      rw [Real.dist_eq]; exact (hN s hs A hA).trans_lt (by linarith)⟩
  -- so `L` is the fair product
  have hLfair : L = fair := by
    refine Measure.eq_infinitePi _ fun S t ht => ?_
    have hA : MeasurableSet (Set.pi (S : Set ℕ) t) :=
      MeasurableSet.pi S.countable_toSet fun i _ => ht i
    have h1 : Tendsto (fun s => (law c s).real (Set.pi (S : Set ℕ) t)) atTop
        (𝓝 (∏ i ∈ S, (bern 0).real (t i))) := by
      have e : ∀ s, (law c s).real (Set.pi (S : Set ℕ) t) =
          ∏ i ∈ S, (bern (c (i + s))).real (t i) :=
        fun s => by
          rw [Measure.real, law, Measure.infinitePi_pi _ fun i _ => ht i, ENNReal.toReal_prod]
          rfl
      simp_rw [e]
      exact tendsto_finsetProd _ fun i _ => tendsto_bern_real hc2 h0 (t i) i
    have h2 := tendsto_nhds_unique (hlim _ hA) h1
    rw [← ENNReal.ofReal_toReal (measure_ne_top L _), ← Measure.real, h2,
      ENNReal.ofReal_prod_of_nonneg fun i _ => measureReal_nonneg]
    exact prod_congr rfl fun i _ => ENNReal.ofReal_toReal (measure_ne_top _ _)
  subst hLfair
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hconv (1 / 2) (by norm_num))
  have hsing := singular_fair hc h N
  have hm := hsing.measurableSet_nullSet
  have := hN N le_rfl _ hm
  have h1 : fair hsing.nullSet = 1 := (prob_compl_eq_zero_iff hm).1 hsing.measure_compl_nullSet
  rw [Measure.real, hsing.measure_nullSet, Measure.real, h1] at this
  norm_num at this

/-- `(1/√n - 1/√(n+1))² ≤ 1/(4 n³)` for `n > 0`. -/
lemma inv_sqrt_sub_sq_le {n : ℝ} (hn : 0 < n) :
    (1 / √n - 1 / √(n + 1)) ^ 2 ≤ 1 / (4 * n ^ 3) := by
  set u := √n
  set w := √(n + 1)
  have hu : 0 < u := Real.sqrt_pos.2 hn
  have hw : 0 < w := Real.sqrt_pos.2 (by linarith)
  have eu : u ^ 2 = n := Real.sq_sqrt hn.le
  have ew : w ^ 2 = n + 1 := Real.sq_sqrt (by linarith)
  have huw : u < w := Real.sqrt_lt_sqrt hn.le (by linarith)
  have hd : (w - u) * (w + u) = 1 := by nlinarith
  have hd' : w - u ≤ 1 / (2 * u) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have e : 1 / u - 1 / w = (w - u) / (u * w) := by field_simp
  rw [e, div_pow, ← eu]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (w - u) ^ 2 ≤ (1 / (2 * u)) ^ 2 := pow_le_pow_left₀ (by linarith) hd' 2
  have h2 : (1 / (2 * u)) ^ 2 * (4 * (u ^ 2) ^ 3) = u ^ 4 := by field_simp; ring
  have h3 : u ^ 4 ≤ (u * w) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * (u ^ 2) ^ 3)]

/-- **§3, the example's tail.** For `c_i = κ/√(i+1)` and `s ≥ 1`, every partial sum of
`Σ_{i ≥ s} (c_i − c_{i+1})²` is at most `κ²/(4 s²)`. -/
theorem tail_sq_le (κ : ℝ) {s : ℕ} (hs : 1 ≤ s) (N : ℕ) :
    ∑ i ∈ range N, (κ / √((i + s : ℕ) + 1) - κ / √((i + s + 1 : ℕ) + 1)) ^ 2 ≤
      κ ^ 2 / (4 * s ^ 2) := by
  have hterm : ∀ i : ℕ, (κ / √((i + s : ℕ) + 1) - κ / √((i + s + 1 : ℕ) + 1)) ^ 2 ≤
      κ ^ 2 / 4 * (1 / ((i + s : ℕ) : ℝ) ^ 2 - 1 / ((i + s + 1 : ℕ) : ℝ) ^ 2) := by
    intro i
    set n : ℝ := ((i + s : ℕ) : ℝ) + 1
    have hn1 : (2 : ℝ) ≤ n := by
      have : (1 : ℝ) ≤ ((i + s : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i + s)
      linarith
    have e1 : ((i + s + 1 : ℕ) : ℝ) + 1 = n + 1 := by simp [n]
    have e2 : ((i + s : ℕ) : ℝ) = n - 1 := by simp [n]
    have e3 : ((i + s + 1 : ℕ) : ℝ) = n := by simp [n]
    rw [e1, e2, e3]
    have hk : κ / √n - κ / √(n + 1) = κ * (1 / √n - 1 / √(n + 1)) := by ring
    rw [hk, mul_pow]
    have hb := inv_sqrt_sub_sq_le (by linarith : 0 < n)
    have ht : 1 / (4 * n ^ 3) ≤ 1 / 4 * (1 / (n - 1) ^ 2 - 1 / n ^ 2) := by
      have hn0 : 0 < n - 1 := by linarith
      rw [div_sub_div _ _ (by positivity) (by positivity), mul_div_assoc', one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hn0 hn0, sq_nonneg (n - 1)]
    have := mul_le_mul_of_nonneg_left (hb.trans ht) (sq_nonneg κ)
    linarith
  calc _ ≤ ∑ i ∈ range N, κ ^ 2 / 4 * (1 / ((i + s : ℕ) : ℝ) ^ 2 - 1 / ((i + s + 1 : ℕ) : ℝ) ^ 2) :=
        sum_le_sum fun i _ => hterm i
    _ = κ ^ 2 / 4 * (1 / (s : ℝ) ^ 2 - 1 / ((N + s : ℕ) : ℝ) ^ 2) := by
        rw [← mul_sum]
        congr 1
        have := sum_range_sub' (fun i => 1 / ((i + s : ℕ) : ℝ) ^ 2) N
        simpa [add_assoc, add_comm 1 s, add_left_comm] using this
    _ ≤ κ ^ 2 / 4 * (1 / (s : ℝ) ^ 2) := by
        have : 0 ≤ 1 / ((N + s : ℕ) : ℝ) ^ 2 := by positivity
        gcongr
        linarith
    _ = κ ^ 2 / (4 * s ^ 2) := by rw [div_mul_div_comm, mul_one]

end Kol.HM
