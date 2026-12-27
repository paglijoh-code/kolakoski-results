/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.InformationGap
import KolakoskiCore.AddressSpectrum
import KolakoskiCore.Parity
import Foundations

/-!
# The barrier theorem U ⇔ Z: the finite and arithmetic content

Published note `results/structure/barrier-theorem/NOTE.md`.

* §3.1 (`noTriple_E`, `length_E_growth`): alternating run expansions have no run longer than `2`,
  and `|T_{j+1}| ≥ |T_j| + ⌊|T_j|/3⌋` once `T_j` has no triple.
* §3.3 (`complement_choice`): of the two expansions `E₁(T)`, `E₂(T)` one has mean `≤ 3/2`.
* §3.3 (`edit_step`): the deterministic `⌊εm⌋` edit gives `m' ≤ (3/2 − ε)m + 1`.
* §3.3 (3) (`background_bound`): `m_h ≤ (m₂ + 3) ρ^{h−2}`, and `m₂ ≤ 4M₀`.
* §3.3 (`row_growth`): `M_{i+1} ≥ (29/24) M_i − 2i − 8` and `M₀ ≥ 1000` give `M_{i+1} ≥ 1.1 M_i`.
* §3.3 (`kac_select`): from an averaged bias some single triple carries it.
* §3.2/§3.3 (`row_mean_tendsto`): if prefix means converge, the means of rows that are a fixed
  fraction of their prefix converge to the same limit; so biased rows rule out convergence
  (`not_tendsto_of_biased_rows`).
* §2 (`prefix_means_tendsto`): if every prefix limit of `W` has mean letter `3/2`, the prefix
  means of `W` tend to `3/2` (compactness of the space of probability measures on `ℕ → Bool`,
  via `Foundations`).
-/

open Filter Topology

namespace Kol.BT

open Kol Kol.IG

lemma noTriple_cons {x : Bool} {l : List Bool} (hl : NoTriple l) (hx : l.head? ≠ some x) :
    NoTriple (x :: l) := by
  match l, hl, hx with
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | y :: z :: m, hl, hx => exact ⟨fun h => hx (by simp [h.1]), hl⟩

/-- **§3.1.** `E_c(T)` has no run of length `> 2` (and starts with colour `c` when nonempty). -/
theorem noTriple_E : ∀ (w : List Bool) (b : Bool), NoTriple (E b w) ∧ (E b w).head? ≠ some (!b)
  | [], b => by simp [E]; trivial
  | x :: w, b => by
    obtain ⟨h1, h2⟩ := noTriple_E w (!b)
    simp only [Bool.not_not] at h2
    cases x
    · simp only [E, val, Bool.false_eq_true, ↓reduceIte, List.replicate, List.cons_append,
        List.nil_append]
      exact ⟨noTriple_cons h1 h2, by simp⟩
    · simp only [E, val, ↓reduceIte, List.replicate, List.cons_append, List.nil_append]
      refine ⟨?_, by simp⟩
      have h3 := noTriple_cons h1 h2
      match hE : E (!b) w, h1, h2, h3 with
      | [], _, _, _ => trivial
      | y :: m, _, h2, h3 => exact ⟨fun h => h2 (by simp [h.2]), h3⟩

/-- **§3.1, core growth.** `|E_c(T)| = Σ T`, and if `T` has no triple then
`|E_c(T)| ≥ |T| + ⌊|T|/3⌋`. In a history every `T_j` with `j ≥ 1` is an expansion, so has no triple
(`noTriple_E`), and cores grow by a factor `≥ 4/3` up to rounding. -/
theorem length_E_growth (b : Bool) (T : List Bool) (h : NoTriple T) :
    T.length + T.length / 3 ≤ (E b T).length := by
  rw [length_E, valsum_eq]
  have := count_ge true T h
  omega

/-- **§3.3, choosing the expansion.** `E₁(T)` and `E₂(T)` are complements; their letter sums add to
`3|E(T)|`, so one of them has mean at most `3/2`. -/
theorem complement_choice (T : List Bool) :
    ∃ c : Bool, 2 * valsum (E c T) ≤ 3 * (E c T).length := by
  have h := valsum_comp (E false T)
  rw [← E_not, Bool.not_false] at h
  have hl : (E true T).length = (E false T).length := by
    rw [length_E, length_E]
  by_cases h1 : 2 * valsum (E false T) ≤ 3 * (E false T).length
  · exact ⟨false, h1⟩
  · exact ⟨true, by omega⟩

/-- **§3.3, the background edit.** A background of size `m` with `t` twos and mean `≤ 3/2`
(`2t ≤ m`), from which `min(⌊εm⌋, t)` twos are changed to ones (`0 ≤ ε ≤ 1/2`), has next size
`m + t − min(⌊εm⌋, t) ≤ (3/2 − ε) m + 1`. -/
theorem edit_step {ε : ℝ} (hε : ε ≤ 1 / 2) (m t : ℕ) (ht : 2 * t ≤ m) :
    ((m + t - min ⌊ε * m⌋₊ t : ℕ) : ℝ) ≤ (3 / 2 - ε) * m + 1 := by
  have hfl := Nat.lt_floor_add_one (ε * m)
  have hm : (2 : ℝ) * t ≤ m := by exact_mod_cast ht
  rcases le_total ⌊ε * m⌋₊ t with h | h
  · rw [min_eq_left h, Nat.cast_sub (by omega), Nat.cast_add]
    linarith
  · rw [min_eq_right h, Nat.add_sub_cancel]
    have : 0 ≤ (1 / 2 - ε) * (m : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith

/-- **§3.3 (3).** If `m_{j+1} ≤ ρ m_j + 1` for `j ≥ 2` with `ρ ≥ 11/8` (i.e. `ε ≤ 1/8`), then
`m_h ≤ (m₂ + 3) ρ^{h−2}`; with `m₂ ≤ 4M₀` this is `(4M₀ + 3) ρ^{h−2}`. -/
theorem background_bound {ρ : ℝ} (hρ : 11 / 8 ≤ ρ) (m : ℕ → ℝ)
    (hstep : ∀ j, 2 ≤ j → m (j + 1) ≤ ρ * m j + 1) :
    ∀ h, 2 ≤ h → m h ≤ (m 2 + 3) * ρ ^ (h - 2) := by
  -- stronger: m h + 8/3 ≤ (m 2 + 8/3) ρ^{h-2}
  have key : ∀ h, 2 ≤ h → m h + 8 / 3 ≤ (m 2 + 8 / 3) * ρ ^ (h - 2) := by
    intro h hh
    induction h, hh using Nat.le_induction with
    | base => simp
    | succ h hh ih =>
      rw [show h + 1 - 2 = (h - 2) + 1 by omega, pow_succ]
      have := hstep h hh
      have hp : (1 : ℝ) ≤ ρ ^ (h - 2) := one_le_pow₀ (by linarith)
      nlinarith
  intro h hh
  have := key h hh
  have hp : (1 : ℝ) ≤ ρ ^ (h - 2) := one_le_pow₀ (by linarith)
  nlinarith

/-- **§3.3, row size.** A word of length `M` with no triple has letter sum `≥ (4M − 2)/3`. -/
theorem row_sum_lower (w : List Bool) (h : NoTriple w) : 4 * (w.length : ℝ) - 2 ≤ 3 * valsum w := by
  have := (Kol.AS.mean_letter_bounds w h).1
  have : ((4 * w.length : ℕ) : ℝ) ≤ ((3 * valsum w + 2 : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at this; linarith

/-- **§3.3, row growth.** If `M₀ ≥ 1000` and `M_{i+1} ≥ (4/3 − 1/8) M_i − 2i − 8` for all `i`, then
`M_{i+1} ≥ 1.1 M_i` for all `i` (and `M_i ≥ 1000 + 100 i`). -/
theorem row_growth (M : ℕ → ℝ) (h0 : 1000 ≤ M 0)
    (hstep : ∀ i, (4 / 3 - 1 / 8) * M i - 2 * i - 8 ≤ M (i + 1)) :
    ∀ i : ℕ, 1000 + 100 * (i : ℝ) ≤ M i ∧ 11 / 10 * M i ≤ M (i + 1) := by
  have key : ∀ i : ℕ, 1000 + 100 * (i : ℝ) ≤ M i := by
    intro i
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      have := hstep i
      push_cast
      nlinarith
  intro i
  refine ⟨key i, ?_⟩
  have := hstep i; have := key i
  nlinarith

/-- **§3.3, epoch parameters.** `ε_e = 1/(8+e)` satisfies `0 < ε_e ≤ 1/8`, `ε_e → 0`; with
`ρ = 3/2 − ε` and `a = 3/2 − ε/2` one has `ρ − 1 ≥ 3/8`, `1 < ρ < a < 3/2`. -/
theorem epoch_params (e : ℕ) :
    let ε : ℝ := 1 / (8 + e)
    0 < ε ∧ ε ≤ 1 / 8 ∧ 3 / 8 ≤ (3 / 2 - ε) - 1 ∧ (3 / 2 - ε) < 3 / 2 - ε / 2 ∧
      3 / 2 - ε / 2 < 3 / 2 := by
  intro ε
  have h1 : 0 < ε := by positivity
  have h2 : ε ≤ 1 / 8 := by
    simp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; simp
  exact ⟨h1, h2, by linarith, by linarith, by linarith⟩

theorem epoch_eps_tendsto : Tendsto (fun e : ℕ => (1 : ℝ) / (8 + e)) atTop (𝓝 0) := by
  have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h := (tendsto_add_atTop_iff_nat 7).2 this
  refine h.congr fun e => ?_
  push_cast; ring_nf

/-- **§3.3, biased finite histories (Kac step, finite form).** If the weighted bottom sums carry
mean at least `β` (`Σ p_k S_k ≥ β Σ p_k L_k`, `p ≥ 0`, `L > 0`, total weight positive), then some
single triple `k` with `p_k > 0` has `S_k ≥ β L_k`. (The note asks only for half the bias.) -/
theorem kac_select {ι : Type*} (s : Finset ι) (p S L : ι → ℝ) (β : ℝ) (hp : ∀ k ∈ s, 0 ≤ p k)
    (hpos : 0 < ∑ k ∈ s, p k) (h : β * ∑ k ∈ s, p k * L k ≤ ∑ k ∈ s, p k * S k) :
    ∃ k ∈ s, 0 < p k ∧ β * L k ≤ S k := by
  by_contra hne
  push Not at hne
  have : ∑ k ∈ s, p k * S k < ∑ k ∈ s, p k * (β * L k) := by
    obtain ⟨k0, hk0, hk0p⟩ : ∃ k ∈ s, 0 < p k := by
      by_contra hc; push Not at hc
      have : ∑ k ∈ s, p k ≤ 0 := Finset.sum_nonpos fun k hk => hc k hk
      linarith
    apply Finset.sum_lt_sum
    · intro k hk
      rcases (hp k hk).lt_or_eq with hk' | hk'
      · exact mul_le_mul_of_nonneg_left (hne k hk hk').le hk'.le
      · rw [← hk']; simp
    · exact ⟨k0, hk0, mul_lt_mul_of_pos_left (hne k0 hk0 hk0p) hk0p⟩
  rw [Finset.mul_sum] at h
  have e : ∑ k ∈ s, p k * (β * L k) = ∑ k ∈ s, β * (p k * L k) :=
    Finset.sum_congr rfl fun k _ => by ring
  linarith

/-- **§3.2/§3.3, rows of a converging prefix mean.** Let `S n` be prefix sums with `S n / n → L`.
If `0 < a_i < b_i`, `a_i → ∞` and the rows `[a_i, b_i)` are a fixed fraction of their prefix
(`θ b_i ≤ b_i − a_i`, `θ > 0`), then the row means `(S b_i − S a_i)/(b_i − a_i) → L`. -/
theorem row_mean_tendsto (S : ℕ → ℝ) {L θ : ℝ} (hθ : 0 < θ)
    (hS : Tendsto (fun n : ℕ => S n / n) atTop (𝓝 L)) (a b : ℕ → ℕ) (ha0 : ∀ i, 0 < a i)
    (hab : ∀ i, a i < b i) (ha : Tendsto a atTop atTop)
    (hrow : ∀ i, θ * b i ≤ (b i : ℝ) - a i) :
    Tendsto (fun i => (S (b i) - S (a i)) / ((b i : ℝ) - a i)) atTop (𝓝 L) := by
  have hb : Tendsto b atTop atTop :=
    tendsto_atTop_mono (fun i => (hab i).le) ha
  have hxa := (hS.comp ha).sub_const L
  have hxb := (hS.comp hb).sub_const L
  simp only [sub_self] at hxa hxb
  have hlim : Tendsto (fun i => (|S (b i) / b i - L| + |S (a i) / a i - L|) / θ) atTop (𝓝 0) := by
    have := ((hxb.abs).add (hxa.abs)).div_const θ
    simpa using this
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (fun i => ?_) hlim
  have ha' : (0 : ℝ) < a i := by exact_mod_cast ha0 i
  have hb' : (0 : ℝ) < b i := by have := hab i; have := ha0 i; exact_mod_cast (by omega : 0 < b i)
  have hd : (0 : ℝ) < (b i : ℝ) - a i := by have := hab i; have : (a i : ℝ) < b i := by exact_mod_cast this
                                            linarith
  set xa := S (a i) / a i; set xb := S (b i) / b i
  have hSa : S (a i) = a i * xa := by simp only [xa]; field_simp
  have hSb : S (b i) = b i * xb := by simp only [xb]; field_simp
  have e : (S (b i) - S (a i)) / ((b i : ℝ) - a i) - L =
      ((b i : ℝ) * (xb - L) - a i * (xa - L)) / ((b i : ℝ) - a i) := by
    rw [hSa, hSb]; field_simp; ring
  rw [Real.norm_eq_abs, e, abs_div, abs_of_pos hd, div_le_div_iff₀ hd hθ]
  have h1 : |(b i : ℝ) * (xb - L) - a i * (xa - L)| ≤ b i * |xb - L| + b i * |xa - L| := by
    have hab' : (a i : ℝ) ≤ b i := by exact_mod_cast (hab i).le
    calc |(b i : ℝ) * (xb - L) - a i * (xa - L)| ≤ |(b i : ℝ) * (xb - L)| + |a i * (xa - L)| :=
          abs_sub _ _
      _ = b i * |xb - L| + a i * |xa - L| := by rw [abs_mul, abs_mul, abs_of_pos hb', abs_of_pos ha']
      _ ≤ b i * |xb - L| + b i * |xa - L| := by gcongr
  have h2 := hrow i
  have h3 : 0 ≤ |xb - L| + |xa - L| := by positivity
  nlinarith

/-- **§3.2/§3.3, conclusion.** With rows as in `row_mean_tendsto`, if infinitely many row means are
at distance `≥ δ > 0` from `L`, the prefix means do not converge to `L`. -/
theorem not_tendsto_of_biased_rows (S : ℕ → ℝ) {L θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (a b : ℕ → ℕ) (ha0 : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) (ha : Tendsto a atTop atTop)
    (hrow : ∀ i, θ * b i ≤ (b i : ℝ) - a i)
    (hbias : ∃ᶠ i in atTop, δ ≤ |(S (b i) - S (a i)) / ((b i : ℝ) - a i) - L|) :
    ¬ Tendsto (fun n : ℕ => S n / n) atTop (𝓝 L) := by
  intro hS
  have := row_mean_tendsto S hθ hS a b ha0 hab ha hrow
  have hev := (Metric.tendsto_nhds.1 this) δ hδ
  obtain ⟨i, hi1, hi2⟩ := (hbias.and_eventually hev).exists
  rw [Real.dist_eq] at hi2
  linarith

/-! ### §2: prefix limits and prefix means -/

section PrefixLimits

open MeasureTheory SymbolicDynamics.OneSided
open scoped BoundedContinuousFunction

/-- Letter value: `false = 1`, `true = 2`. -/
def bval (b : Bool) : ℝ := if b then 2 else 1

/-- Iterating the shift `k` times moves every index by `k`. -/
lemma iterate_shift_apply {α : Type*} (k : ℕ) (x : ℕ → α) (i : ℕ) :
    (shift^[k] x) i = x (i + k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [shift, Nat.add_assoc]

/-- The observable "value of the letter at position 0" on `ℕ → Bool`. -/
noncomputable def letter0 : (ℕ → Bool) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => bval (x 0), (continuous_of_discreteTopology (f := bval)).comp (continuous_apply 0)⟩

/-- **§2 (U ⇒ Z), the compactness step.** If every prefix limit of `W` (weak limit point of its
empirical measures) has mean letter `3/2`, the prefix means of `W` tend to `3/2`. -/
theorem prefix_means_tendsto (W : ℕ → Bool)
    (h : ∀ μ : ProbabilityMeasure (ℕ → Bool),
      MapClusterPt μ atTop (fun n => (empiricalMeasure shift W n).toProbabilityMeasure) →
        ∫ x, bval (x 0) ∂(μ : Measure (ℕ → Bool)) = 3 / 2) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, bval (W i)) / N) atTop (𝓝 (3 / 2)) := by
  have := tendsto_birkhoffAverage_of_forall_mapClusterPt shift W letter0 (3 / 2) (fun μ hμ => by
    simpa [letter0] using h μ hμ)
  refine this.congr fun N => ?_
  have e : ∀ k, letter0 (shift^[k] W) = bval (W k) := fun k => by
    simp [letter0, iterate_shift_apply]
  simp [birkhoffAverage, birkhoffSum, e, div_eq_inv_mul]

end PrefixLimits

end Kol.BT
