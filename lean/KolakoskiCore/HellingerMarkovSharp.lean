import KolakoskiCore.HellingerMarkovKakutani
import KolakoskiCore.HellingerMarkovLog
import KolakoskiCore.HellingerMarkovLimit
import Foundations.Probability.HellingerProduct

/-!
# hellinger-markov, §3: the weight cannot be lowered

`law c s = ⨂ᵢ Bernoulli(1/2 + c_{i+s})` is the law at time `s` of the deterministic left shift.
Here the squared Hellinger increments `HD (law c) s` of the Theorem are bounded on both sides by
the tails of `Σ (c_{i+1} − c_i)²`, and the two examples of the note are completed.
-/

open Finset MeasureTheory ProbabilityTheory Filter Kakutani
open scoped Topology ENNReal

namespace Kol.HM

variable {c : ℕ → ℝ}

/-- The left shift on binary sequences. -/
def shift (x : ℕ → Bool) : ℕ → Bool := fun i => x (i + 1)

lemma measurable_shift : Measurable shift := .of_eval fun _ => measurable_pi_apply _

/-- The shift as a Markov kernel. -/
noncomputable def shiftK : Kernel (ℕ → Bool) (ℕ → Bool) := Kernel.deterministic shift measurable_shift

instance : IsMarkovKernel shiftK := by unfold shiftK; infer_instance

lemma prob_bern (hc : ∀ i, |c i| ≤ 1 / 8) (s : ℕ) :
    ∀ i, IsProbabilityMeasure (bern (c (i + s))) :=
  fun i => isProbabilityMeasure_bern ((hc _).trans (by norm_num))

lemma prob_law (hc : ∀ i, |c i| ≤ 1 / 8) (s : ℕ) : IsProbabilityMeasure (law c s) := by
  have := prob_bern hc s
  unfold law; infer_instance

/-- `p_{s+1} = p_s P` for the shift kernel. -/
theorem law_succ (hc : ∀ i, |c i| ≤ 1 / 8) (s : ℕ) : law c (s + 1) = (law c s).bind shiftK := by
  have := prob_bern hc s
  have := prob_bern hc (s + 1)
  rw [shiftK, Measure.deterministic_comp_eq_map]
  symm
  refine Measure.eq_infinitePi _ fun S t ht => ?_
  rw [Measure.map_apply measurable_shift (MeasurableSet.pi S.countable_toSet fun i _ => ht i)]
  have e : shift ⁻¹' Set.pi (S : Set ℕ) t =
      Set.pi ((S.map (addRightEmbedding 1) : Finset ℕ) : Set ℕ) (fun i => t (i - 1)) := by
    ext x; simp [shift, Set.mem_pi]
  rw [e, law, Measure.infinitePi_pi _ fun i _ => ht _, prod_map]
  refine prod_congr rfl fun i _ => ?_
  simp [add_assoc, add_comm 1 s]

lemma loss_le (hc : ∀ i, |c i| ≤ 1 / 8) (i j : ℕ) :
    1 - hellinger (bern (c i)) (bern (c j)) ≤ 2 * (c i - c j) ^ 2 := hellinger_bern_le (hc i) (hc j)

/-- **§3, second bullet.** `D_s ≤ 4 Σ_{i ≥ s} (c_i − c_{i+1})²`. -/
theorem HD_law_le (hc : ∀ i, |c i| ≤ 1 / 8) (h : Summable fun i => (c (i + 1) - c i) ^ 2) (s : ℕ)
    {B : ℝ} (hB : ∀ n, ∑ i ∈ range n, (c (i + s) - c (i + s + 1)) ^ 2 ≤ B) :
    HD (law c) s ≤ 4 * B := by
  have := prob_bern hc s
  have := prob_bern hc (s + 1)
  have := prob_bern hc 0
  have key := integral_sq_sub_le (fun i => bern (c (i + 0))) (fun i => bern (c (i + (s + 1))))
    (fun i => bern (c (i + s)))
    (fun i a => bern_singleton_ne_zero ((hc _).trans_lt (by norm_num)) a)
    (equiv_of_summable hc h (s + 1)).1 (equiv_of_summable hc h s).1 (B := 2 * B) (fun n => ?_)
  · exact key.trans_eq (by ring)
  · refine (sum_le_sum fun i _ => loss_le hc (i + (s + 1)) (i + s)).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (hB n))
      two_pos.le
    rw [← add_assoc]; ring

lemma sum_diff_sq_le (hc : ∀ i, |c i| ≤ 1 / 8) (ha : Antitone c) (h0 : ∀ i, 0 ≤ c i) (s n : ℕ) :
    ∑ i ∈ range n, (c (i + s) - c (i + s + 1)) ^ 2 ≤ 1 / 8 := by
  have h1 : ∀ i, (c (i + s) - c (i + s + 1)) ^ 2 ≤ c (i + s) - c (i + 1 + s) := fun i => by
    have a1 := ha (Nat.le_succ (i + s))
    have a2 := h0 (i + s + 1)
    have a3 := (le_abs_self _).trans (hc (i + s))
    rw [show i + 1 + s = i + s + 1 by ring]
    simp only [Nat.succ_eq_add_one] at a1
    nlinarith
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [sum_range_sub' (fun i => c (i + s))]
  have a2 := h0 (n + s)
  have a3 := (le_abs_self _).trans (hc (0 + s))
  linarith

/-- The matching lower bound, for `c` nonincreasing and nonnegative:
`Σ_{i ≥ s} (c_i − c_{i+1})² ≤ 4 D_s`. -/
theorem le_HD_law (hc : ∀ i, |c i| ≤ 1 / 8) (ha : Antitone c) (h0 : ∀ i, 0 ≤ c i)
    (h : Summable fun i => (c (i + 1) - c i) ^ 2) (s n : ℕ) :
    ∑ i ∈ range n, (c (i + s) - c (i + s + 1)) ^ 2 ≤ 4 * HD (law c) s := by
  have := prob_bern hc s
  have := prob_bern hc (s + 1)
  have := prob_bern hc 0
  have key := le_integral_sq_sub (fun i => bern (c (i + 0))) (fun i => bern (c (i + (s + 1))))
    (fun i => bern (c (i + s)))
    (fun i a => bern_singleton_ne_zero ((hc _).trans_lt (by norm_num)) a)
    (equiv_of_summable hc h (s + 1)).1 (equiv_of_summable hc h s).1 n
  set S := ∑ i ∈ range n, (1 - hellinger (bern (c (i + (s + 1)))) (bern (c (i + s)))) with hS
  set T := ∑ i ∈ range n, (c (i + s) - c (i + s + 1)) ^ 2 with hT
  have hc2 : ∀ i, |c i| ≤ 1 / 2 := fun i => (hc i).trans (by norm_num)
  have T0 : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have T1 : T ≤ 1 / 8 := sum_diff_sq_le hc ha h0 s n
  have S1 : S ≤ 2 * T := by
    rw [hT, mul_sum]
    refine sum_le_sum fun i _ => (loss_le hc _ _).trans_eq ?_
    rw [← add_assoc]; ring
  have S2 : T / 4 ≤ S := by
    rw [hT, sum_div]
    refine sum_le_sum fun i _ => le_trans (le_of_eq ?_) (le_hellinger_bern (hc2 _) (hc2 _))
    rw [← add_assoc]; ring
  have E : Real.exp (-S) ≤ 1 - S / 2 := by
    have e1 := Real.add_one_le_exp S
    have e2 : Real.exp (-S) * Real.exp S = 1 := by rw [← Real.exp_add]; simp
    have e3 := Real.exp_pos (-S)
    nlinarith
  have key' : 2 * (1 - Real.exp (-S)) ≤ HD (law c) s := key
  linarith

/-- `Σ_i g(i+s) = Σ_{k ≥ s} g k`. -/
lemma tsum_shift (g : ℕ → ℝ≥0∞) (s : ℕ) : ∑' i, g (i + s) = ∑' k, if s ≤ k then g k else 0 := by
  have h := (add_left_injective s).tsum_eq (f := fun k => if s ≤ k then g k else 0) (by
    intro k hk
    by_cases h : s ≤ k
    · exact ⟨k - s, by simp [h]⟩
    · simp [h] at hk)
  rw [← h]
  simp

lemma tsum_weight (g : ℕ → ℝ≥0∞) :
    ∑' s : ℕ, (s : ℝ≥0∞) * ∑' i, g (i + s) = ∑' k, ((∑ s ∈ range (k + 1), s : ℕ) : ℝ≥0∞) * g k := by
  simp only [tsum_shift, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun k => ?_
  rw [tsum_eq_sum (s := range (k + 1))]
  · push_cast
    rw [sum_mul]
    exact sum_congr rfl fun s hs => by rw [ite_eq_left (by simpa [Nat.lt_succ_iff] using hs)]
  · intro s hs
    rw [ite_eq_right (by simpa [Nat.lt_succ_iff] using hs), mul_zero]

lemma gauss_bounds (k : ℕ) : k ^ 2 ≤ 2 * ∑ s ∈ range (k + 1), s ∧ ∑ s ∈ range (k + 1), s ≤ k ^ 2 := by
  have h := Finset.sum_range_id_mul_two (k + 1)
  simp only [Nat.add_sub_cancel] at h
  constructor
  · nlinarith
  · nlinarith [Nat.le_mul_self k]

/-- **§3, last paragraph.** For `c` nonincreasing and nonnegative, `Σ s D_s` is comparable to
`Σ i² (c_{i+1} − c_i)²` (as sums in `[0, ∞]`), with constants `8` and `4`. -/
theorem weighted_sum_comparable (hc : ∀ i, |c i| ≤ 1 / 8) (ha : Antitone c) (h0 : ∀ i, 0 ≤ c i)
    (h : Summable fun i => (c (i + 1) - c i) ^ 2) :
    ∑' i : ℕ, ENNReal.ofReal ((i : ℝ) ^ 2 * (c (i + 1) - c i) ^ 2) ≤
        8 * ∑' s : ℕ, ENNReal.ofReal ((s : ℝ) * HD (law c) s) ∧
      ∑' s : ℕ, ENNReal.ofReal ((s : ℝ) * HD (law c) s) ≤
        4 * ∑' i : ℕ, ENNReal.ofReal ((i : ℝ) ^ 2 * (c (i + 1) - c i) ^ 2) := by
  set g : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal ((c (i + 1) - c i) ^ 2) with hg
  have hsum : ∀ s n, ∑ i ∈ range n, (c (i + s) - c (i + s + 1)) ^ 2 ≤
      ∑' i, (c (i + s + 1) - c (i + s)) ^ 2 := fun s n => by
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => by ring))
      (((summable_nat_add_iff s).2 h).sum_le_tsum (range n) fun _ _ => sq_nonneg _)
  have ht : ∀ s, ∑' i, g (i + s) = ENNReal.ofReal (∑' i, (c (i + s + 1) - c (i + s)) ^ 2) :=
    fun s => (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
      ((summable_nat_add_iff s).2 h)).symm
  have hH0 : ∀ s, 0 ≤ HD (law c) s := fun s => integral_nonneg fun _ => sq_nonneg _
  have up : ∀ s, ENNReal.ofReal (HD (law c) s) ≤ 4 * ∑' i, g (i + s) := fun s => by
    rw [ht, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (HD_law_le hc h s (hsum s))
  have lo : ∀ s, ∑' i, g (i + s) ≤ 4 * ENNReal.ofReal (HD (law c) s) := fun s => by
    rw [ht, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) fun n => ?_)
    exact le_trans (le_of_eq (sum_congr rfl fun i _ => by ring)) (le_HD_law hc ha h0 h s n)
  have e1 : ∀ s : ℕ, ENNReal.ofReal ((s : ℝ) * HD (law c) s) =
      s * ENNReal.ofReal (HD (law c) s) := fun s => by
    rw [ENNReal.ofReal_mul s.cast_nonneg, ENNReal.ofReal_natCast]
  have e2 : ∀ i : ℕ, ENNReal.ofReal ((i : ℝ) ^ 2 * (c (i + 1) - c i) ^ 2) =
      ((i ^ 2 : ℕ) : ℝ≥0∞) * g i := fun i => by
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]; push_cast; rfl
  simp only [e1, e2]
  have W := tsum_weight g
  constructor
  · calc _ ≤ ∑' k, 2 * (((∑ s ∈ range (k + 1), s : ℕ) : ℝ≥0∞) * g k) := by
          refine tsum_le_tsum fun k => ?_
          rw [← mul_assoc]
          gcongr
          exact_mod_cast (gauss_bounds k).1
      _ = 2 * ∑' s : ℕ, (s : ℝ≥0∞) * ∑' i, g (i + s) := by rw [ENNReal.tsum_mul_left, W]
      _ ≤ 2 * ∑' s : ℕ, 4 * ((s : ℝ≥0∞) * ENNReal.ofReal (HD (law c) s)) := by
          refine mul_le_mul_right (tsum_le_tsum fun s => ?_) 2
          rw [mul_left_comm]
          gcongr
          exact lo s
      _ = _ := by rw [ENNReal.tsum_mul_left, ← mul_assoc]; norm_num
  · calc _ ≤ ∑' s : ℕ, 4 * ((s : ℝ≥0∞) * ∑' i, g (i + s)) := by
          refine tsum_le_tsum fun s => ?_
          rw [mul_left_comm]
          gcongr
          exact up s
      _ = 4 * ∑' k, ((∑ s ∈ range (k + 1), s : ℕ) : ℝ≥0∞) * g k := by rw [ENNReal.tsum_mul_left, W]
      _ ≤ _ := by
          gcongr with k
          exact_mod_cast (gauss_bounds k).2

/-- **§3: convergence holds exactly when `Σ c_i² < ∞`.** -/
theorem tvLim_iff (hc : ∀ i, |c i| ≤ 1 / 8) (h0 : Tendsto c atTop (𝓝 0)) :
    (∃ π : Measure (ℕ → Bool), IsProbabilityMeasure π ∧ TVLim (law c) π) ↔
      Summable fun i => c i ^ 2 := by
  constructor
  · rintro ⟨π, h1, h2⟩
    by_contra hs
    exact no_tv_limit hc h0 hs ⟨π, h1, h2⟩
  · intro hs
    have z8 : |(0 : ℝ)| ≤ 1 / 8 := by norm_num
    have pb0 : IsProbabilityMeasure (bern 0) := isProbabilityMeasure_bern (by norm_num)
    have ne0 : ∀ (_ : ℕ) (a : Bool), bern 0 {a} ≠ 0 := fun _ a =>
      bern_singleton_ne_zero (by norm_num) a
    refine ⟨fair, by unfold fair; infer_instance, ?_⟩
    have sh : ∀ s, Summable fun i => c (i + s) ^ 2 := fun s => (summable_nat_add_iff s).2 hs
    have lim : Tendsto (fun s => 2 * √(4 * ∑' i, c (i + s) ^ 2)) atTop (𝓝 0) := by
      have := (((tendsto_sum_nat_add fun i => c i ^ 2).const_mul 4).sqrt).const_mul 2
      simpa using this
    intro η hη
    filter_upwards [lim.eventually_le_const hη] with s hs1 A _
    refine le_trans ?_ hs1
    have := prob_bern hc s
    have ac : law c s ≪ fair := by
      refine absolutelyContinuous_of_summable (fun _ => bern 0) (fun i => bern (c (i + s))) ne0 ?_
      refine Summable.of_nonneg_of_le (fun i => sub_nonneg.2 (hellinger_le_one _ _))
        (fun i => (hellinger_bern_le z8 (hc (i + s))).trans_eq ?_) ((sh s).mul_left 2)
      ring
    refine (abs_real_sub_le (fun _ => bern 0) (fun i => bern (c (i + s))) (fun _ => bern 0) ac
      Measure.AbsolutelyContinuous.rfl A).trans ?_
    gcongr
    refine (integral_sq_sub_le (fun _ => bern 0) (fun i => bern (c (i + s))) (fun _ => bern 0) ne0
      ac Measure.AbsolutelyContinuous.rfl (B := 2 * ∑' i, c (i + s) ^ 2) fun n => ?_).trans_eq
      (by ring)
    calc _ ≤ ∑ i ∈ range n, 2 * c (i + s) ^ 2 :=
          sum_le_sum fun i _ => (hellinger_bern_le (hc (i + s)) z8).trans_eq (by ring)
      _ ≤ _ := by
          rw [← mul_sum]
          gcongr
          exact (sh s).sum_le_tsum _ fun _ _ => sq_nonneg _

/-- **§3, third bullet: the overlap of `p_s` with `p_0` tends to 0** if `Σ c_i² = ∞`. The overlap
is `∫ min(dp_s/dp_0, 1) dp_0`. -/
theorem overlap_tendsto_zero (hc : ∀ i, |c i| ≤ 1 / 8) (h0 : Tendsto c atTop (𝓝 0))
    (h : Summable fun i => (c (i + 1) - c i) ^ 2) (hs : ¬ Summable fun i => c i ^ 2) :
    Tendsto (fun s => ∫ x, min (dens (law c) s x) 1 ∂(law c 0)) atTop (𝓝 0) := by
  have hc2 : ∀ i, |c i| ≤ 1 / 2 := fun i => (hc i).trans (by norm_num)
  have z2 : |(0 : ℝ)| ≤ 1 / 2 := by norm_num
  have pb0 : IsProbabilityMeasure (bern 0) := isProbabilityMeasure_bern z2
  have pb := prob_bern hc 0
  have bd : ∀ s n, ∫ x, min (dens (law c) s x) 1 ∂(law c 0) ≤
      ∏ i ∈ range n, hellinger (bern (c (i + s))) (bern (c (i + 0))) := fun s n => by
    have := prob_bern hc s
    exact integral_min_le_prod (fun i => bern (c (i + 0))) (fun i => bern (c (i + s)))
      (fun i a => bern_singleton_ne_zero ((hc _).trans_lt (by norm_num)) a)
      (equiv_of_summable hc h s).1 n
  have cont : ∀ i, Tendsto (fun s => hellinger (bern (c (i + s))) (bern (c (i + 0)))) atTop
      (𝓝 (hellinger (bern 0) (bern (c (i + 0))))) := fun i => by
    have hci : Tendsto (fun s => c (i + s)) atTop (𝓝 0) :=
      h0.comp (tendsto_atTop_mono (fun s => Nat.le_add_left s i) tendsto_id)
    have e : ∀ {a b : ℝ}, |a| ≤ 1 / 2 → |b| ≤ 1 / 2 → hellinger (bern a) (bern b) =
        1 - ((√(1 / 2 + a) - √(1 / 2 + b)) ^ 2 + (√(1 / 2 - a) - √(1 / 2 - b)) ^ 2) / 2 :=
      fun ha hb => by linarith [one_sub_hellinger_bern ha hb]
    simp only [e (hc2 _) (hc2 _), e z2 (hc2 _)]
    exact ((((hci.const_add _).sqrt.sub_const _).pow 2).add
      (((hci.const_sub _).sqrt.sub_const _).pow 2)).div_const 2 |>.const_sub 1
  have small := tendsto_prod_hellinger (fun _ => bern 0) (fun i => bern (c (i + 0))) (fun hS => hs ?_)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n, hn⟩ := (small.eventually_lt_const hε).exists
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((tendsto_finsetProd (range n) fun i _ => cont i).eventually_lt_const hn)
    refine ⟨N, fun s hs => ?_⟩
    have nn : 0 ≤ ∫ x, min (dens (law c) s x) 1 ∂(law c 0) :=
      integral_nonneg fun _ => le_min ENNReal.toReal_nonneg zero_le_one
    rw [Real.dist_eq, sub_zero, abs_of_nonneg nn]
    exact (bd s n).trans_lt (hN s hs)
  · refine (hS.mul_left 4).of_nonneg_of_le (fun i => sq_nonneg _) fun i => ?_
    have := le_hellinger_bern z2 (hc2 (i + 0))
    rw [zero_sub, neg_sq] at this
    simp only [add_zero] at this ⊢
    linarith

/-- `c/√(i+1)`. -/
noncomputable def cr (κ : ℝ) (i : ℕ) : ℝ := κ / √((i : ℝ) + 1)

lemma abs_div_sqrt_le {κ x : ℝ} (hκ : |κ| ≤ 1 / 8) (hx : 1 ≤ x) : |κ / √x| ≤ 1 / 8 := by
  have : 1 ≤ √x := Real.one_le_sqrt.2 hx
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg x), div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg κ]

lemma summable_of_tail {B : ℝ} (s : ℕ)
    (hB : ∀ n, ∑ i ∈ range n, (c (i + s) - c (i + s + 1)) ^ 2 ≤ B) :
    Summable fun i => (c (i + 1) - c i) ^ 2 := by
  refine (summable_nat_add_iff s).1 (summable_of_sum_range_le (c := B) (fun _ => sq_nonneg _)
    fun n => ?_)
  exact le_trans (le_of_eq (sum_congr rfl fun i _ => by ring)) (hB n)

/-- **§3, first example.** For `c_i = κ/√(i+1)`, `0 < |κ| ≤ 1/8`: the laws are the marginals of a
Markov chain, all equivalent, `D_s ≤ κ²/s²`, so `Σ s^a D_s < ∞` for every `a < 1`, and `p_s` has no
limit in total variation. -/
theorem example_sqrt {κ : ℝ} (h0 : κ ≠ 0) (hκ : |κ| ≤ 1 / 8) :
    (∀ s, law (cr κ) (s + 1) = (law (cr κ) s).bind shiftK) ∧
    (∀ s, law (cr κ) s ≪ law (cr κ) 0 ∧ law (cr κ) 0 ≪ law (cr κ) s) ∧
    (∀ s, 1 ≤ s → HD (law (cr κ)) s ≤ κ ^ 2 / s ^ 2) ∧
    (∀ a : ℝ, a < 1 → Summable fun s : ℕ => (s : ℝ) ^ a * HD (law (cr κ)) s) ∧
    ¬ ∃ π : Measure (ℕ → Bool), IsProbabilityMeasure π ∧ TVLim (law (cr κ)) π := by
  have hc : ∀ i, |cr κ i| ≤ 1 / 8 := fun i =>
    abs_div_sqrt_le hκ (by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])
  have tail : ∀ s, 1 ≤ s → ∀ n, ∑ i ∈ range n, (cr κ (i + s) - cr κ (i + s + 1)) ^ 2 ≤
      κ ^ 2 / (4 * s ^ 2) := fun s hs n => tail_sq_le κ hs n
  have hS := summable_of_tail 1 (tail 1 le_rfl)
  have hD : ∀ s, 1 ≤ s → HD (law (cr κ)) s ≤ κ ^ 2 / s ^ 2 := fun s hs =>
    (HD_law_le hc hS s (tail s hs)).trans_eq (by
      have : (s : ℝ) ≠ 0 := by positivity
      field_simp)
  refine ⟨law_succ hc, equiv_of_summable hc hS, hD, fun a ha => ?_, ?_⟩
  · have h2 : Summable fun s : ℕ => κ ^ 2 * (s : ℝ) ^ (a - 2) :=
      (Real.summable_nat_rpow.2 (by linarith)).mul_left _
    refine (summable_nat_add_iff 1).1 (Summable.of_nonneg_of_le (fun s => ?_) (fun s => ?_)
      ((summable_nat_add_iff 1).2 h2))
    · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (integral_nonneg fun _ => sq_nonneg _)
    · have p : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
      refine (mul_le_mul_of_nonneg_left (hD (s + 1) (by omega)) (Real.rpow_nonneg p.le _)).trans_eq ?_
      rw [Real.rpow_sub p, Real.rpow_two]; ring
  · have t0 : Tendsto (cr κ) atTop (𝓝 0) :=
      ((Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1
        tendsto_natCast_atTop_atTop)).const_div_atTop κ)
    rw [tvLim_iff hc t0]
    exact not_summable_sq h0

/-- **§3, the example.** For `c_i = κ/√((i+2) log(i+2))`, `0 < |κ| ≤ 1/8`: again a Markov
chain with equivalent marginals, `D_s ≤ 8κ²/((s+1)² log(s+2))`, `Σ (s/log s) D_s < ∞`, and `p_s` has
no limit in total variation. -/
theorem example_log {κ : ℝ} (h0 : κ ≠ 0) (hκ : |κ| ≤ 1 / 8) :
    (∀ s, law (cl κ) (s + 1) = (law (cl κ) s).bind shiftK) ∧
    (∀ s, law (cl κ) s ≪ law (cl κ) 0 ∧ law (cl κ) 0 ≪ law (cl κ) s) ∧
    (∀ s : ℕ, HD (law (cl κ)) s ≤ 8 * κ ^ 2 / (((s : ℝ) + 1) ^ 2 * Real.log ((s : ℝ) + 2))) ∧
    (Summable fun s : ℕ => (s : ℝ) / Real.log s * HD (law (cl κ)) s) ∧
    ¬ ∃ π : Measure (ℕ → Bool), IsProbabilityMeasure π ∧ TVLim (law (cl κ)) π := by
  have l2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ll : ∀ i : ℕ, Real.log 2 ≤ Real.log ((i : ℝ) + 2) := fun i =>
    Real.log_le_log (by norm_num) (by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])
  have big : ∀ i : ℕ, 1 ≤ ((i : ℝ) + 2) * Real.log ((i : ℝ) + 2) := fun i => by
    nlinarith [ll i, (i.cast_nonneg : (0 : ℝ) ≤ i)]
  have hc : ∀ i, |cl κ i| ≤ 1 / 8 := fun i => abs_div_sqrt_le hκ (big i)
  have hS := summable_of_tail 0 (tail_log_le κ 0)
  have hD : ∀ s : ℕ, HD (law (cl κ)) s ≤
      8 * κ ^ 2 / (((s : ℝ) + 1) ^ 2 * Real.log ((s : ℝ) + 2)) := fun s =>
    (HD_law_le hc hS s (tail_log_le κ s)).trans_eq (by ring)
  refine ⟨law_succ hc, equiv_of_summable hc hS, hD, ?_, ?_⟩
  · refine (summable_nat_add_iff 2).1 (Summable.of_nonneg_of_le (fun s => ?_) (fun s => ?_)
      ((summable_nat_add_iff 2).2 (summable_fl2.mul_left (8 * κ ^ 2))))
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
        (integral_nonneg fun _ => sq_nonneg _)
    · obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((s + 2 : ℕ) : ℝ) := ⟨_, rfl⟩
      have x2 : 2 ≤ x := by rw [hx]; push_cast; linarith [(s.cast_nonneg : (0 : ℝ) ≤ s)]
      have d := hD (s + 2)
      unfold fl2
      rw [← hx] at d ⊢
      have Lx : 0 < Real.log x := Real.log_pos (by linarith)
      have Lm : Real.log x ≤ Real.log (x + 2) := Real.log_le_log (by linarith) (by linarith)
      have d2 : HD (law (cl κ)) (s + 2) ≤ 8 * κ ^ 2 / (x ^ 2 * Real.log x) := by
        refine d.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
        gcongr
        linarith
      refine (mul_le_mul_of_nonneg_left d2 (by positivity)).trans_eq ?_
      field_simp
  · have t0 : Tendsto (cl κ) atTop (𝓝 0) := by
      refine (Real.tendsto_sqrt_atTop.comp ?_).const_div_atTop κ
      have t1 : Tendsto (fun i : ℕ => (i : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      exact t1.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp t1)
    rw [tvLim_iff hc t0]
    exact not_summable_log_sq h0

end Kol.HM
