import KolakoskiCore.HellingerMarkovAssembly
import Foundations.Probability.ReverseMaximal

/-!
# hellinger-markov, §2.3: one maximal bound for all shifts, (6)

`ζ s i` (`s < N`) are reverse martingale differences in `s` with `∫ ζ(s,i)² ≤ 4 d_{s+i}`,
`d_r = D_r − D_{r+1}`; in the note `ζ s i = Z_{s,i+1} − Z_{s,i}`. Then
`E max_{n ≤ a ≤ N, j ≤ k} |Σ_{a ≤ s < N} Σ_{i<j} ζ s i|² ≤ 11520 E_n` (`exists_W`).
-/

open Finset MeasureTheory MeasureTheory.ReverseMaximal

namespace Kol.HM

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- Cauchy–Schwarz for square integrable functions. -/
lemma integral_mul_sq_le {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * ∫ ω, g ω ^ 2 ∂μ := by
  have i1 := hf.integrable_sq
  have i2 := hg.integrable_sq
  have i3 : Integrable (fun ω => f ω * g ω) μ := hf.integrable_mul hg
  have h : ∀ t : ℝ, 0 ≤ (∫ ω, f ω ^ 2 ∂μ) * (t * t) + (2 * ∫ ω, f ω * g ω ∂μ) * t +
      ∫ ω, g ω ^ 2 ∂μ := by
    intro t
    have e : ∫ ω, (t * f ω + g ω) ^ 2 ∂μ = (∫ ω, f ω ^ 2 ∂μ) * (t * t) +
        (2 * ∫ ω, f ω * g ω ∂μ) * t + ∫ ω, g ω ^ 2 ∂μ := by
      have : ∀ ω, (t * f ω + g ω) ^ 2 = (t * t) * f ω ^ 2 + (2 * t) * (f ω * g ω) + g ω ^ 2 :=
        fun ω => by ring
      simp_rw [this]
      rw [integral_add (f := fun ω => (t * t) * f ω ^ 2 + (2 * t) * (f ω * g ω))
        ((i1.const_mul _).add (i3.const_mul _)) i2,
        integral_add (i1.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul]
      ring
    rw [← e]; exact integral_nonneg fun ω => sq_nonneg _
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

/-- Minkowski's inequality for finite sums, in second-moment form. -/
lemma integral_sum_sq_le {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} {b : ι → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) (hb : ∀ i ∈ s, 0 ≤ b i)
    (h : ∀ i ∈ s, ∫ ω, f i ω ^ 2 ∂μ ≤ b i ^ 2) :
    ∫ ω, (∑ i ∈ s, f i ω) ^ 2 ∂μ ≤ (∑ i ∈ s, b i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ih := ih (fun i hi => hf i (mem_insert_of_mem hi))
        (fun i hi => hb i (mem_insert_of_mem hi)) (fun i hi => h i (mem_insert_of_mem hi))
      have L1 := hf a (mem_insert_self a s)
      have L2 : MemLp (fun ω => ∑ i ∈ s, f i ω) 2 μ :=
        memLp_finsetSum _ fun i hi => hf i (mem_insert_of_mem hi)
      have h1 := h a (mem_insert_self a s)
      have b1 := hb a (mem_insert_self a s)
      have b2 : 0 ≤ ∑ i ∈ s, b i := sum_nonneg fun i hi => hb i (mem_insert_of_mem hi)
      have cs := integral_mul_sq_le L1 L2
      have i3 : Integrable (fun ω => f a ω * ∑ i ∈ s, f i ω) μ := L1.integrable_mul L2
      have e : ∀ ω, (∑ i ∈ insert a s, f i ω) ^ 2 =
          f a ω ^ 2 + 2 * (f a ω * ∑ i ∈ s, f i ω) + (∑ i ∈ s, f i ω) ^ 2 := fun ω => by
        rw [sum_insert ha]; ring
      simp_rw [e]
      rw [integral_add (f := fun ω => f a ω ^ 2 + 2 * (f a ω * ∑ i ∈ s, f i ω))
        (L1.integrable_sq.add (i3.const_mul 2)) L2.integrable_sq,
        integral_add L1.integrable_sq (i3.const_mul 2), integral_const_mul, sum_insert ha]
      have hc : ∫ ω, f a ω * ∑ i ∈ s, f i ω ∂μ ≤ b a * ∑ i ∈ s, b i := by
        refine abs_le_of_sq_le_sq' ?_ (mul_nonneg b1 b2) |>.2
        rw [mul_pow]
        exact cs.trans (mul_le_mul h1 ih (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))
      nlinarith

variable [IsProbabilityMeasure μ] {𝓕 : ℕ → MeasurableSpace Ω}

/-- The maximal function of the tail sums on `[m, M)`, without the restriction `m ≤ M`. -/
lemma exists_max {ξ : ℕ → Ω → ℝ} {M : ℕ} (h : IsReverseDiff μ 𝓕 ξ M) (m : ℕ) :
    ∃ X : Ω → ℝ, MemLp X 2 μ ∧ (∀ ω, 0 ≤ X ω) ∧
      (∀ a, m ≤ a → ∀ ω, |∑ t ∈ Ico a M, ξ t ω| ≤ X ω) ∧
      ∫ ω, X ω ^ 2 ∂μ ≤ 4 * ∑ t ∈ Ico m M, ∫ ω, ξ t ω ^ 2 ∂μ := by
  rcases le_total m M with hm | hm
  · obtain ⟨X, h1, h2, h3, h4⟩ := h.exists_max_bound hm
    refine ⟨X, h1, h2, fun a ha ω => ?_, h4⟩
    rcases le_total a M with haM | haM
    · exact h3 a (mem_Icc.2 ⟨ha, haM⟩) ω
    · rw [Ico_eq_empty_of_le haM]; simpa using h2 ω
  · refine ⟨fun _ => 0, MemLp.zero, fun _ => le_rfl, fun a ha ω => ?_, ?_⟩
    · rw [Ico_eq_empty_of_le (hm.trans ha)]; simp
    · rw [Ico_eq_empty_of_le hm]; simp

/-- **(5), assembled.** `Σ_{n ≤ s < N} (Σ_{i<k} √d_{s+i})² ≤ 36 E_n`. -/
theorem sum_sq_sqrt_le (D : ℕ → ℝ) (hD : ∀ r, 0 ≤ D r) (hmono : Antitone D)
    (hs : Summable fun r : ℕ => (r : ℝ) * D r) (n N k : ℕ) (hn : 1 ≤ n) :
    ∑ s ∈ Ico n N, (∑ i ∈ range k, √(D (s + i) - D (s + i + 1))) ^ 2 ≤ 36 * En D n := by
  have hd : ∀ r, 0 ≤ D r - D (r + 1) := fun r => sub_nonneg.2 (hmono r.le_succ)
  rcases le_total N n with h | h
  · rw [Ico_eq_empty_of_le h, sum_empty]
    refine mul_nonneg (by norm_num) (tsum_nonneg fun r => ?_)
    split_ifs
    exacts [mul_nonneg r.cast_nonneg (hD r), le_rfl]
  have h1 := cs_weighted (fun r => D r - D (r + 1)) hd n (N + k) hn
  have h2 := abel_bound D hD n (N + k + 1) (by omega)
  have h3 := sq_mul_le_band D hD hmono n
  have h4 := sum_Ioc_le_En D hD hs (le_refl (n / 2)) n
  have h5 := sum_Ioc_le_En D hD hs (Nat.div_le_self n 2) (N + k + 1)
  have h6 : ∑ s ∈ Ico n N, (∑ i ∈ range k, √(D (s + i) - D (s + i + 1))) ^ 2 ≤
      ∑ s ∈ Icc n (N + k), (∑ r ∈ Icc s (N + k), √(D r - D (r + 1))) ^ 2 := by
    refine (sum_le_sum fun s hs => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (fun s hs => ?_) fun _ _ _ => sq_nonneg _)
    · refine pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) ?_ 2
      have := sum_Ico_eq_sum_range (fun r => √(D r - D (r + 1))) s (s + k)
      rw [Nat.add_sub_cancel_left] at this
      rw [← this]
      rw [mem_Ico] at hs
      exact sum_le_sum_of_subset_of_nonneg (fun r hr => by
        rw [mem_Ico] at hr; rw [mem_Icc]; omega) fun _ _ _ => Real.sqrt_nonneg _
    · rw [mem_Ico] at hs; rw [mem_Icc]; omega
  have h7 : Icc n (N + k) = Ico n (N + k + 1) := by ext; simp
  rw [h7] at h1
  rw [h7] at h6
  linarith

/-- **(6).** One maximal bound for all shifts. -/
theorem exists_W (D : ℕ → ℝ) (hD : ∀ r, 0 ≤ D r) (hmono : Antitone D)
    (hs : Summable fun r : ℕ => (r : ℝ) * D r) {ζ : ℕ → ℕ → Ω → ℝ} {N : ℕ}
    (hζ : ∀ i, IsReverseDiff μ 𝓕 (fun s => ζ s i) N)
    (hb : ∀ i, ∀ s < N, ∫ ω, ζ s i ω ^ 2 ∂μ ≤ 4 * (D (s + i) - D (s + i + 1)))
    (n k : ℕ) (hn : 1 ≤ n) :
    ∃ W : Ω → ℝ, Integrable W μ ∧ (∀ ω, 0 ≤ W ω) ∧
      (∀ a, n ≤ a → ∀ j ≤ k, ∀ ω, (∑ s ∈ Ico a N, ∑ i ∈ range j, ζ s i ω) ^ 2 ≤ W ω) ∧
      ∫ ω, W ω ∂μ ≤ 11520 * En D n := by
  have hd : ∀ r, 0 ≤ D r - D (r + 1) := fun r => sub_nonneg.2 (hmono r.le_succ)
  -- restriction to times below `M ≤ N`
  have hres : ∀ i M, M ≤ N → IsReverseDiff μ 𝓕 (fun s => ζ s i) M := fun i M hM =>
    ⟨(hζ i).anti, (hζ i).le, fun t ht => (hζ i).meas t (ht.trans_le hM),
      fun t ht => (hζ i).memLp t (ht.trans_le hM),
      fun t ht => (hζ i).condExp_eq t (ht.trans_le hM)⟩
  -- the maximal function of one increment on a block of times
  have hX : ∀ m M i, ∃ X : Ω → ℝ, MemLp X 2 μ ∧ (∀ ω, 0 ≤ X ω) ∧
      (∀ a, m ≤ a → ∀ ω, |∑ s ∈ Ico a (min M N), ζ s i ω| ≤ X ω) ∧
      ∫ ω, X ω ^ 2 ∂μ ≤ (4 * √(∑ s ∈ Ico m M, (D (s + i) - D (s + i + 1)))) ^ 2 := by
    intro m M i
    obtain ⟨X, h1, h2, h3, h4⟩ := exists_max (hres i (min M N) (min_le_right _ _)) m
    refine ⟨X, h1, h2, h3, h4.trans ?_⟩
    rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => hd _)]
    have : ∑ s ∈ Ico m (min M N), ∫ ω, ζ s i ω ^ 2 ∂μ ≤
        ∑ s ∈ Ico m M, 4 * (D (s + i) - D (s + i + 1)) := by
      refine (sum_le_sum fun s hs => hb i s ?_).trans (sum_le_sum_of_subset_of_nonneg
        (Ico_subset_Ico_right (min_le_left _ _)) fun _ _ _ => mul_nonneg (by norm_num) (hd _))
      exact (mem_Ico.1 hs).2.trans_le (min_le_right _ _)
    rw [← mul_sum] at this
    linarith
  choose X X2 X0 Xb Xi using hX
  -- the full sums at shift `k`
  have hT : IsReverseDiff μ 𝓕 (fun s ω => ∑ i ∈ range k, ζ s i ω) N := by
    refine ⟨(hζ 0).anti, (hζ 0).le, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · exact Finset.stronglyMeasurable_fun_sum _ fun i _ => (hζ i).meas t ht
    · exact memLp_finsetSum _ fun i _ => (hζ i).memLp t ht
    · have e : (fun ω => ∑ i ∈ range k, ζ t i ω) = ∑ i ∈ range k, ζ t i := by
        ext ω; simp
      rw [e]
      refine (condExp_finsetSum (fun i _ => ((hζ i).memLp t ht).integrable one_le_two) _).trans ?_
      have : ∀ᵐ ω ∂μ, ∀ i ∈ range k, (μ[ζ t i | 𝓕 (t + 1)]) ω = 0 :=
        (ae_ball_iff (range k).countable_toSet).2 fun i _ => (hζ i).condExp_eq t ht
      filter_upwards [this] with ω h
      rw [Finset.sum_apply]
      exact sum_eq_zero h
  obtain ⟨T, T2, T0, Tb, Ti⟩ := exists_max hT n
  have hTi : ∫ ω, T ω ^ 2 ∂μ ≤ 576 * En D n := by
    refine Ti.trans ?_
    have h1 := sum_sq_sqrt_le D hD hmono hs n N k hn
    have h2 : ∑ s ∈ Ico n N, ∫ ω, (∑ i ∈ range k, ζ s i ω) ^ 2 ∂μ ≤
        ∑ s ∈ Ico n N, 4 * (∑ i ∈ range k, √(D (s + i) - D (s + i + 1))) ^ 2 := by
      refine sum_le_sum fun s hs => ?_
      have hsN := (mem_Ico.1 hs).2
      have := integral_sum_sq_le (μ := μ) (range k) (f := fun i => ζ s i)
        (b := fun i => 2 * √(D (s + i) - D (s + i + 1)))
        (fun i _ => (hζ i).memLp s hsN) (fun i _ => by positivity) (fun i _ => by
          rw [mul_pow, Real.sq_sqrt (hd _)]; linarith [hb i s hsN])
      rw [← mul_sum, mul_pow] at this
      linarith
    rw [← mul_sum] at h2
    linarith
  -- the late and early parts for the dyadic range `J = 2^l`
  set L : ℕ → Ω → ℝ := fun l ω => ∑ i ∈ range (2 * 2 ^ l), X (max (2 ^ l) n) N i ω with hL
  set R : ℕ → Ω → ℝ := fun l ω => ∑ i ∈ Ico (2 ^ l) k, X n (2 ^ l) i ω with hR
  have L2 : ∀ l, MemLp (L l) 2 μ := fun l => memLp_finsetSum _ fun i _ => X2 _ _ _
  have R2 : ∀ l, MemLp (R l) 2 μ := fun l => memLp_finsetSum _ fun i _ => X2 _ _ _
  have Li : ∀ l, ∫ ω, L l ω ^ 2 ∂μ ≤ 64 * (((2 ^ l : ℕ) : ℝ) ^ 2 * D (max (2 ^ l) n)) := by
    intro l
    refine (integral_sum_sq_le (μ := μ) _ (fun i _ => X2 _ _ _) (fun i _ => by positivity)
      (fun i _ => Xi _ _ i)).trans ?_
    rw [← mul_sum]
    have h1 := band_late D hD hmono (2 * 2 ^ l) (max (2 ^ l) n) N
    have h2 : (4 * ∑ i ∈ range (2 * 2 ^ l), √(∑ s ∈ Ico (max (2 ^ l) n) N,
        (D (s + i) - D (s + i + 1)))) ^ 2 ≤
        (4 * (((2 * 2 ^ l : ℕ) : ℝ) * √(D (max (2 ^ l) n)))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Real.sqrt_nonneg _))
        (by linarith) 2
    refine h2.trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (hD _)]
    push_cast; ring
  have Ri : ∀ l, ∫ ω, R l ω ^ 2 ∂μ ≤ 16 * (∑ i ∈ Ico (2 ^ l) k,
      √(∑ s ∈ Ico n (2 ^ l), (D (s + i) - D (s + i + 1)))) ^ 2 := by
    intro l
    refine (integral_sum_sq_le (μ := μ) _ (fun i _ => X2 _ _ _) (fun i _ => by positivity)
      (fun i _ => Xi _ _ i)).trans (le_of_eq ?_)
    rw [← mul_sum, mul_pow]; norm_num
  set k0 := Nat.clog 2 n with hk0
  have hk0n : n ≤ 2 ^ k0 := Nat.le_pow_clog one_lt_two n
  have iL : Integrable (fun ω => ∑ l ∈ range k, L l ω ^ 2) μ :=
    integrable_finsetSum _ fun l _ => (L2 l).integrable_sq
  have iR : Integrable (fun ω => ∑ m ∈ range k, R (k0 + m) ω ^ 2) μ :=
    integrable_finsetSum _ fun l _ => (R2 _).integrable_sq
  have iT := T2.integrable_sq
  refine ⟨fun ω => 3 * (∑ l ∈ range k, L l ω ^ 2 + 4 * T ω ^ 2 +
      ∑ m ∈ range k, R (k0 + m) ω ^ 2), ((iL.add (iT.const_mul 4)).add iR).const_mul 3,
      fun ω => by positivity, ?_, ?_⟩
  · intro a ha j hj ω
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [range_zero, sum_empty, sum_const_zero]; rw [zero_pow two_ne_zero]; positivity
    set l := Nat.log 2 j with hl
    have hl1 : 2 ^ l ≤ j := Nat.pow_log_le_self 2 hj0.ne'
    have hl2 : j < 2 * 2 ^ l := by
      have := Nat.lt_pow_succ_log_self one_lt_two j
      rw [Nat.succ_eq_add_one, pow_succ, ← hl] at this; omega
    have hlk : l < k := (Nat.lt_two_pow_self).trans_le (hl1.trans hj)
    have hLl : L l ω ^ 2 ≤ ∑ l ∈ range k, L l ω ^ 2 :=
      single_le_sum (f := fun l => L l ω ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hlk)
    have hR0 : 0 ≤ ∑ m ∈ range k, R (k0 + m) ω ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    -- late part
    have late : ∀ b, max (2 ^ l) n ≤ b →
        |∑ s ∈ Ico b N, ∑ i ∈ range j, ζ s i ω| ≤ L l ω := by
      intro b hb
      rw [sum_comm]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun i _ => (?_ : _ ≤ X (max (2 ^ l) n) N i ω)).trans
        (sum_le_sum_of_subset_of_nonneg (range_mono hl2.le) fun _ _ _ => X0 _ _ _ _)
      have := Xb (max (2 ^ l) n) N i b hb ω
      rwa [min_self] at this
    by_cases hJ : 2 ^ l ≤ a
    · have h1 := late a (max_le hJ ha)
      have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
      nlinarith [sq_nonneg (T ω), sq_nonneg (L l ω)]
    rw [not_le] at hJ
    rcases le_total N a with hNa | haN
    · rw [Ico_eq_empty_of_le hNa, sum_empty, zero_pow two_ne_zero]; positivity
    -- the split at `J' = min J N`
    have haJ : a ≤ min (2 ^ l) N := le_min hJ.le haN
    have hsplit := sum_Ico_consecutive (fun s => ∑ i ∈ range j, ζ s i ω) haJ (min_le_right _ _)
    have hTsplit := sum_Ico_consecutive (fun s => ∑ i ∈ range k, ζ s i ω) haJ (min_le_right _ _)
    have h1 : |∑ s ∈ Ico (min (2 ^ l) N) N, ∑ i ∈ range j, ζ s i ω| ≤ L l ω := by
      rcases le_total (2 ^ l) N with h | h
      · rw [min_eq_left h]; exact late _ (by rw [max_eq_left (ha.trans hJ.le)])
      · rw [min_eq_right h, Ico_self, sum_empty, abs_zero]
        exact sum_nonneg fun _ _ => X0 _ _ _ _
    have h2 := Tb a ha ω
    have h3 := Tb (min (2 ^ l) N) (ha.trans haJ) ω
    have h4 : |∑ s ∈ Ico a (min (2 ^ l) N), ∑ i ∈ Ico j k, ζ s i ω| ≤ R l ω := by
      rw [sum_comm]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      exact (sum_le_sum fun i _ => Xb n (2 ^ l) i a ha ω).trans
        (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left hl1) fun _ _ _ => X0 _ _ _ _)
    have h5 : ∑ s ∈ Ico a (min (2 ^ l) N), ∑ i ∈ range j, ζ s i ω +
        ∑ s ∈ Ico a (min (2 ^ l) N), ∑ i ∈ Ico j k, ζ s i ω =
        ∑ s ∈ Ico a (min (2 ^ l) N), ∑ i ∈ range k, ζ s i ω := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun s _ => sum_range_add_sum_Ico _ hj
    have hRl : R l ω ^ 2 ≤ ∑ m ∈ range k, R (k0 + m) ω ^ 2 := by
      have hk0l : k0 ≤ l := Nat.clog_le_of_le_pow (ha.trans hJ.le)
      have := single_le_sum (f := fun m => R (k0 + m) ω ^ 2) (s := range k)
        (fun _ _ => sq_nonneg _) (mem_range.2 (show l - k0 < k by omega))
      simpa only [Nat.add_sub_cancel' hk0l] using this
    set A := ∑ s ∈ Ico a N, ∑ i ∈ range j, ζ s i ω
    have hA : |A| ≤ L l ω + 2 * T ω + R l ω := by
      rw [abs_le] at *
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
    have h6 := sq_le_sq' (abs_le.1 hA).1 (abs_le.1 hA).2
    nlinarith [sq_nonneg (L l ω - 2 * T ω), sq_nonneg (L l ω - R l ω), sq_nonneg (2 * T ω - R l ω)]
  · rw [integral_const_mul, integral_add (f := fun ω => ∑ l ∈ range k, L l ω ^ 2 + 4 * T ω ^ 2)
      (iL.add (iT.const_mul 4)) iR, integral_add iL (iT.const_mul 4), integral_const_mul,
      integral_finsetSum _ fun l _ => (L2 l).integrable_sq,
      integral_finsetSum _ fun l _ => (R2 _).integrable_sq]
    have h1 := late_le_En D hD hmono hs n k hn
    have h2 := early_le_En D hD hmono hs n k0 k k hk0n
    have h3 := sum_le_sum fun l (_ : l ∈ range k) => Li l
    have h4 := sum_le_sum fun m (_ : m ∈ range k) => Ri (k0 + m)
    rw [← mul_sum] at h3 h4
    linarith

end Kol.HM
