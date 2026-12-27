import KolakoskiCore.DZBdd

/-!
# dekking-zero-one §10.10: laws with a summable memory

`ws μ v` is the mass of the words that begin with `v`. A law is `Far β n₀ ε δ` when, after every
positive prefix of length at least `n₀`, both letters have probability at least `ε`, and the
prediction depends on the letters before the last `d` by at most `δ d`.

* `Reg.fair`: (10.22) and a zero of the portrait make the predictor nearly fair.
* `JSineq_of_fair`: a nearly fair predictor gives (10.8).
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology
open scoped ENNReal

/-- The mass of a word. -/
noncomputable def ws (μ : Measure R) (v : List Bool) : ℝ := μ.real {w | pre v.length w = v}

lemma pre_eq_iff {n : ℕ} {v : R} {w : R} : pre n w = pre n v ↔ w ∈ Cy n v := by
  rw [mem_Cy]; exact ⟨fun h k hk => by
    have := congrArg (fun l => l[k]?) h
    simpa [pre, List.getElem?_ofFn, hk] using this, fun h => by
    unfold pre; exact congrArg List.ofFn (funext fun i => h i i.2)⟩

lemma ws_set (v : List Bool) : ∃ r, pre v.length r = v ∧ {w | pre v.length w = v} = Cy v.length r := by
  obtain ⟨r, hr⟩ := exists_ray v
  refine ⟨r, hr, Set.ext fun w => ?_⟩
  rw [← pre_eq_iff, hr]; rfl

lemma measurableSet_ws (v : List Bool) : MeasurableSet {w : R | pre v.length w = v} := by
  obtain ⟨r, -, h⟩ := ws_set v
  rw [h]; exact measurableSet_Cy _ _

lemma ws_pre (μ : Measure R) (n : ℕ) (r : R) : ws μ (pre n r) = μ.real (Cy n r) := by
  unfold ws; rw [length_pre]; congr 1; ext w; exact pre_eq_iff

lemma ws_nonneg (μ : Measure R) (v : List Bool) : 0 ≤ ws μ v := measureReal_nonneg

lemma ws_nil (μ : Measure R) [IsProbabilityMeasure μ] : ws μ [] = 1 := by
  simp [ws, pre]

lemma pre_snoc_iff {v : List Bool} {b : Bool} {w : R} :
    pre (v ++ [b]).length w = v ++ [b] ↔ pre v.length w = v ∧ w v.length = b := by
  rw [List.length_append, List.length_singleton, pre_succ]
  constructor
  · intro h
    have := List.append_inj h (by simp [length_pre])
    exact ⟨this.1, by simpa using this.2⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

lemma ws_add (μ : Measure R) [IsFiniteMeasure μ] (v : List Bool) :
    ws μ v = ws μ (v ++ [false]) + ws μ (v ++ [true]) := by
  unfold ws
  rw [← measureReal_union _ (measurableSet_ws _)]
  · congr 1; ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq, pre_snoc_iff]
    cases w v.length <;> simp
  · refine Set.disjoint_left.2 fun w h1 h2 => ?_
    rw [Set.mem_ofPred_eq, pre_snoc_iff] at h1 h2
    exact absurd (h1.2.symm.trans h2.2) (by simp)

/-- A mass function whose predictor is within `δ d / 2` of `q`. -/
structure Reg (n₀ : ℕ) (ε : ℝ) (δ : ℕ → ℝ) (q : List Bool → ℝ) (M : List Bool → ℝ) : Prop where
  nn : ∀ v, 0 ≤ M v
  add : ∀ v, M v = M (v ++ [false]) + M (v ++ [true])
  low : ∀ v b, n₀ ≤ v.length → ε * M v ≤ M (v ++ [b])
  reg : ∀ u z, n₀ ≤ u.length →
    |M (u ++ z ++ [true]) - q z * M (u ++ z)| ≤ δ z.length / 2 * M (u ++ z)

/-- The predictor. -/
noncomputable def psi (μ : Measure R) (v : List Bool) : ℝ := 2 * (ws μ (v ++ [true]) / ws μ v) - 1

/-- The hypotheses of Theorem 19 on the memory. -/
structure Far (β : Measure R) (n₀ : ℕ) (ε : ℝ) (δ : ℕ → ℝ) : Prop where
  low : ∀ v b, n₀ ≤ v.length → 0 < ws β v → ε * ws β v ≤ ws β (v ++ [b])
  close : ∀ u u' z, n₀ ≤ u.length → n₀ ≤ u'.length → 0 < ws β (u ++ z) → 0 < ws β (u' ++ z) →
    |psi β (u ++ z) - psi β (u' ++ z)| ≤ δ z.length

section basic
variable {β : Measure R} [IsProbabilityMeasure β] {n₀ : ℕ} {ε : ℝ} {δ : ℕ → ℝ}

omit [IsProbabilityMeasure β] in
lemma Far.pos_app (h : Far β n₀ ε δ) (hε : 0 < ε) {u : List Bool} (hu : n₀ ≤ u.length)
    (h0 : 0 < ws β u) (z : List Bool) : 0 < ws β (u ++ z) := by
  induction z using List.reverseRecOn with
  | nil => simpa using h0
  | append_singleton z b ih =>
    rw [← List.append_assoc]
    exact (mul_pos hε ih).trans_le (h.low _ b (by simp; omega) ih)

lemma exists_pos (β : Measure R) [IsProbabilityMeasure β] (n : ℕ) :
    ∃ u : List Bool, u.length = n ∧ 0 < ws β u := by
  induction n with
  | zero => exact ⟨[], rfl, by rw [ws_nil]; exact one_pos⟩
  | succ n ih =>
    obtain ⟨u, hu, h⟩ := ih
    rw [ws_add] at h
    rcases (ws_nonneg β (u ++ [false])).eq_or_lt with h0 | h0
    · exact ⟨u ++ [true], by simp [hu], by linarith⟩
    · exact ⟨u ++ [false], by simp [hu], h0⟩

/-- A law with a memory has a predictor `q`. -/
theorem Far.exists_reg (h : Far β n₀ ε δ) (hε : 0 < ε) :
    ∃ q : List Bool → ℝ, Reg n₀ ε δ q (ws β) ∧ (∀ d, 0 ≤ δ d) ∧ (∀ z, ε ≤ q z ∧ q z ≤ 1 - ε) ∧
      ∀ y z, |q (y ++ z) - q z| ≤ δ z.length / 2 := by
  obtain ⟨u, hu, h0⟩ := exists_pos β n₀
  have hp := h.pos_app hε hu.ge h0
  have e : ∀ v, psi β v = 2 * (ws β (v ++ [true]) / ws β v) - 1 := fun _ => rfl
  refine ⟨fun z => ws β (u ++ z ++ [true]) / ws β (u ++ z), ⟨ws_nonneg β, ws_add β, ?_, ?_⟩, ?_, ?_,
    ?_⟩
  · intro v b hv
    rcases (ws_nonneg β v).eq_or_lt with h1 | h1
    · rw [← h1, mul_zero]; exact ws_nonneg _ _
    · exact h.low v b hv h1
  · intro u' z hu'
    rcases (ws_nonneg β (u' ++ z)).eq_or_lt with h1 | h1
    · have := ws_add β (u' ++ z)
      have h2 := ws_nonneg β (u' ++ z ++ [false])
      have h3 := ws_nonneg β (u' ++ z ++ [true])
      rw [← h1] at this ⊢
      rw [show ws β (u' ++ z ++ [true]) = 0 by linarith]; simp
    · have := h.close u' u z hu' hu.ge h1 (hp z)
      rw [e, e] at this
      have h2 : |ws β (u' ++ z ++ [true]) / ws β (u' ++ z) - ws β (u ++ z ++ [true]) / ws β (u ++ z)|
          ≤ δ z.length / 2 := by rw [abs_le] at this ⊢; constructor <;> linarith
      calc _ = |ws β (u' ++ z ++ [true]) / ws β (u' ++ z)
              - ws β (u ++ z ++ [true]) / ws β (u ++ z)| * ws β (u' ++ z) := by
            rw [← abs_of_pos h1, ← abs_mul, abs_of_pos h1, sub_mul, div_mul_cancel₀ _ h1.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 h1.le
  · intro d
    have := h.close u u (List.replicate d true) hu.ge hu.ge (hp _) (hp _)
    simpa using this
  · intro z
    have h1 := hp z
    have hl : n₀ ≤ (u ++ z).length := by simp; omega
    have h2 := h.low _ true hl h1
    have h3 := h.low _ false hl h1
    have h4 := ws_add β (u ++ z)
    exact ⟨(le_div_iff₀ h1).2 h2, (div_le_iff₀ h1).2 (by linarith)⟩
  · intro y z
    have := h.close (u ++ y) u z (by simp; omega) hu.ge (by simpa using hp (y ++ z)) (hp z)
    rw [e, e, List.append_assoc u y z] at this
    simp only [abs_le] at this ⊢
    constructor <;> linarith [this.1, this.2]

end basic

/-- **(10.22) and a zero give a fair predictor.** -/
theorem fair {e : Por} (he : Sec true e) {v : List Bool} (hv : v ≠ []) (h0 : e v = false)
    {f : List Bool → ℝ} {c : ℕ → ℝ}
    (hA : ∀ u z, |f (act (fun y => e (u ++ y)) z) - (if e (u ++ z) then - f z else f z)|
      ≤ c z.length) (z : List Bool) : |f z| ≤ 2 ^ z.length * c z.length := by
  let X : List Bool → ℝ := fun w => if w.getLastD false then f w.dropLast else - f w.dropLast
  have X1 : ∀ z b, X (z ++ [b]) = if b then f z else - f z := fun z b => by simp [X]
  have := level_bound he hv h0 (n := z.length + 1) (X := X) (c := c z.length) ?_
    (w := z ++ [true]) (w' := z ++ [false]) (by simp) (by simp)
  · rw [X1, X1] at this
    simp only [ite_true, Bool.false_eq_true, ite_false, sub_neg_eq_add] at this
    rw [← two_mul, abs_mul, abs_two, pow_succ] at this
    linarith
  · intro u w hw
    obtain ⟨y, b, rfl⟩ : ∃ y b, w = y ++ [b] :=
      ⟨_, _, (List.dropLast_append_getLast (by rintro rfl; simp at hw)).symm⟩
    have hy : y.length = z.length := by simpa using hw
    rw [act_snoc, X1, X1, ← hy]
    have := hA u y
    cases b <;> cases hh : e (u ++ y) <;> simp [hh] at this ⊢ <;>
      rw [abs_le] at this ⊢ <;> constructor <;> linarith [this.1, this.2]

/-- **A nearly fair predictor gives (10.8).** -/
theorem JSineq_of_fair {β : Measure R} (hβ : Adm β) {n₀ : ℕ} {ε : ℝ} {δ : ℕ → ℝ}
    {q : List Bool → ℝ} (hq : Reg n₀ ε δ q (ws β)) (hδ : ∀ d, 0 ≤ δ d) (hs : Summable δ)
    (h : ∀ z, |2 * q z - 1| ≤ δ z.length) : JSineq β := by
  have := hβ.prob
  -- after a prefix of length `n₀`
  have step : ∀ u z b, n₀ ≤ u.length →
      ws β (u ++ z ++ [b]) ≤ 1 / 2 * (1 + 2 * δ z.length) * ws β (u ++ z) := fun u z b hu => by
    have h1 := abs_le.1 (hq.reg u z hu)
    have h2 := abs_le.1 (h z)
    have h3 := hq.add (u ++ z)
    have h4 := hq.nn (u ++ z)
    have h5 : (q z - 1/2) * ws β (u ++ z) ≤ δ z.length / 2 * ws β (u ++ z) :=
      mul_le_mul_of_nonneg_right (by linarith) h4
    have h6 : (1/2 - q z) * ws β (u ++ z) ≤ δ z.length / 2 * ws β (u ++ z) :=
      mul_le_mul_of_nonneg_right (by linarith) h4
    cases b <;> nlinarith
  have hexp : ∀ u z, n₀ ≤ u.length → ws β (u ++ z)
      ≤ (1 / 2) ^ z.length * Real.exp (2 * ∑ i ∈ Finset.range z.length, δ i) := fun u z hu => by
    induction z using List.reverseRecOn with
    | nil =>
      simp only [List.append_nil, List.length_nil, pow_zero, Finset.range_zero, Finset.sum_empty,
        mul_zero, Real.exp_zero, mul_one]
      exact measureReal_le_one
    | append_singleton z b ih =>
      rw [← List.append_assoc]
      refine (step u z b hu).trans ?_
      rw [List.length_append, List.length_singleton, Finset.sum_range_succ, mul_add 2, Real.exp_add,
        pow_succ]
      have h1 : 1 + 2 * δ z.length ≤ Real.exp (2 * δ z.length) := by
        linarith [Real.add_one_le_exp (2 * δ z.length)]
      calc 1 / 2 * (1 + 2 * δ z.length) * ws β (u ++ z)
          ≤ 1 / 2 * Real.exp (2 * δ z.length) *
            ((1 / 2) ^ z.length * Real.exp (2 * ∑ i ∈ Finset.range z.length, δ i)) := by
            refine mul_le_mul (by linarith) ih (hq.nn _) (by positivity)
        _ = _ := by ring
  set C : ℝ := 2 ^ n₀ * Real.exp (2 * ∑' i, δ i) with hC
  have hC0 : 0 ≤ C := by positivity
  have hall : ∀ v, ws β v ≤ C * (1 / 2) ^ v.length := fun v => by
    have hE : ∀ n, Real.exp (2 * ∑ i ∈ Finset.range n, δ i) ≤ Real.exp (2 * ∑' i, δ i) := fun n =>
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun i _ => hδ i) two_pos.le)
    have h1 : (1:ℝ) ≤ Real.exp (2 * ∑' i, δ i) := by simpa using hE 0
    have h2 : (2:ℝ) ^ n₀ * (1 / 2) ^ n₀ = 1 := by rw [← mul_pow]; norm_num
    by_cases hv : n₀ ≤ v.length
    · have h3 := hexp (v.take n₀) (v.drop n₀) (by simp [hv])
      rw [List.take_append_drop, List.length_drop] at h3
      refine h3.trans ((mul_le_mul_of_nonneg_left (hE _) (by positivity)).trans (le_of_eq ?_))
      have h4 : (1/2:ℝ) ^ v.length = (1 / 2) ^ (v.length - n₀) * (1 / 2) ^ n₀ := by
        rw [← pow_add, Nat.sub_add_cancel hv]
      rw [hC, h4]; linear_combination
        (-(1/2:ℝ) ^ (v.length - n₀) * Real.exp (2 * ∑' i, δ i)) * h2
    · refine measureReal_le_one.trans ?_
      have h4 : (1/2:ℝ) ^ n₀ ≤ (1 / 2) ^ v.length :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      calc (1:ℝ) = (2 ^ n₀ * 1) * (1 / 2) ^ n₀ := by rw [mul_one, h2]
        _ ≤ C * (1 / 2) ^ v.length := by
          rw [hC]; gcongr
  refine JSineq_of_le hβ (C := ENNReal.ofReal C) ENNReal.ofReal_ne_top ?_
  have : IsFiniteMeasure (ENNReal.ofReal C • fm) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine cyl_le fun n r => ?_
  have h1 := hall (pre n r)
  rw [ws_pre, length_pre] at h1
  rw [smul_apply, fm_Cy, smul_eq_mul, ← ENNReal.ofReal_mul hC0, ← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h1

end Ray
end DZ
end Kol
