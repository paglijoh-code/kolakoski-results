import KolakoskiCore.HellingerMarkovDyadic

/-!
# hellinger-markov: the dyadic assembly of (6)

The note's (6) bounds `E max |Σ Z_{s,j}|²` by `C E_n`, where
`E_n = Σ_{r ≥ max(1, ⌊n/2⌋)} r D_r`. Its probabilistic input is Doob's inequality. Its
deterministic content is the bookkeeping below, for `D ≥ 0` nonincreasing and `d_r = D_r − D_{r+1}`:

* **times `s ≥ J`**: `Σ_{dyadic J} J² D_{max(J,n)} ≤ 12 E_n` (`late_le_E`). This covers both
  cases of the note: `J < n` by a geometric sum and the bound `n² D_n ≤ 4 Σ_{n/2 < r ≤ n} r D_r`,
  and `J ≥ n` by the half-bands `(J/2, J]`, which are disjoint.
* **times `s < J`**: for dyadic `J ≥ n`, group `i ≥ J` into the bands `[2^l J, 2^{l+1} J)` and
  apply `band_early` (`early_at`). Young's inequality for the kernel `2^{−l/2}` then gives
  `Σ_{dyadic J ≥ n} (Σ_{J ≤ i < k} √(Σ_{n ≤ s < J} d_{s+i}))² ≤ 48 E_n` (`early_le_E`).

With the factors of Doob (`4`, squared `16`) and of the late band (`8J`, squared `64`), this is
(6) with an explicit constant. Nothing depends on `k` or `N`.
-/

open Finset

namespace Kol.HM

/-- `E_n = Σ_{r ≥ max(1, ⌊n/2⌋)} r D_r`. -/
noncomputable def En (D : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' r : ℕ, if max 1 (n / 2) ≤ r then (r : ℝ) * D r else 0

/-- `m² ≤ 4 Σ_{m/2 < r ≤ m} r`. -/
lemma sq_le_four_sum_Ioc (m : ℕ) : (m : ℝ) ^ 2 ≤ 4 * ∑ r ∈ Ioc (m / 2) m, (r : ℝ) := by
  have h1 : ((m - m / 2 : ℕ) : ℝ) * ((m / 2 + 1 : ℕ) : ℝ) ≤ ∑ r ∈ Ioc (m / 2) m, (r : ℝ) := by
    have := card_nsmul_le_sum (Ioc (m / 2) m) (fun r : ℕ => (r : ℝ)) ((m / 2 + 1 : ℕ) : ℝ)
      (fun r hr => by rw [mem_Ioc] at hr; exact_mod_cast hr.1)
    rwa [Nat.card_Ioc, nsmul_eq_mul] at this
  have h2 : m ^ 2 ≤ 4 * ((m - m / 2) * (m / 2 + 1)) := by
    rcases Nat.even_or_odd' m with ⟨h, rfl | rfl⟩
    · rw [show 2 * h / 2 = h by omega, show 2 * h - h = h by omega]; nlinarith
    · rw [show (2 * h + 1) / 2 = h by omega, show 2 * h + 1 - h = h + 1 by omega]; nlinarith
  have h3 : ((m : ℝ)) ^ 2 ≤ 4 * (((m - m / 2 : ℕ) : ℝ) * ((m / 2 + 1 : ℕ) : ℝ)) := by
    exact_mod_cast h2
  linarith

section
variable (D : ℕ → ℝ) (hD : ∀ r, 0 ≤ D r) (hmono : Antitone D)
include hD hmono

/-- **The half-band bound.** `m² D_m ≤ 4 Σ_{m/2 < r ≤ m} r D_r`. -/
lemma sq_mul_le_band (m : ℕ) :
    (m : ℝ) ^ 2 * D m ≤ 4 * ∑ r ∈ Ioc (m / 2) m, (r : ℝ) * D r := by
  calc (m : ℝ) ^ 2 * D m ≤ (4 * ∑ r ∈ Ioc (m / 2) m, (r : ℝ)) * D m :=
        mul_le_mul_of_nonneg_right (sq_le_four_sum_Ioc m) (hD m)
    _ = 4 * ∑ r ∈ Ioc (m / 2) m, (r : ℝ) * D m := by rw [mul_assoc, sum_mul]
    _ ≤ 4 * ∑ r ∈ Ioc (m / 2) m, (r : ℝ) * D r := by
        gcongr with r hr
        exact hmono (mem_Ioc.1 hr).2

omit hmono in
/-- A finite sum over `r > a ≥ n/2` is at most `E_n`. -/
lemma sum_Ioc_le_En (hs : Summable fun r : ℕ => (r : ℝ) * D r) {n a : ℕ} (ha : n / 2 ≤ a)
    (b : ℕ) : ∑ r ∈ Ioc a b, (r : ℝ) * D r ≤ En D n := by
  have hnn : ∀ r : ℕ, 0 ≤ (r : ℝ) * D r := fun r => mul_nonneg r.cast_nonneg (hD r)
  have hs' : Summable fun r : ℕ => if max 1 (n / 2) ≤ r then (r : ℝ) * D r else 0 :=
    hs.of_nonneg_of_le (fun r => by split_ifs <;> simp [hnn r]) (fun r => by
      split_ifs <;> simp [hnn r])
  calc ∑ r ∈ Ioc a b, (r : ℝ) * D r
      = ∑ r ∈ Ioc a b, if max 1 (n / 2) ≤ r then (r : ℝ) * D r else 0 := by
        refine sum_congr rfl fun r hr => ?_
        rw [mem_Ioc] at hr
        rw [ite_eq_left (by omega)]
    _ ≤ En D n := hs'.sum_le_tsum _ fun r _ => by split_ifs <;> simp [hnn r]

/-- The dyadic half-bands `(2^l/2, 2^l]` for `l ≥ k₀` are disjoint, so
`Σ_{m<N} 4^{k₀+m} D_{2^{k₀+m}} ≤ 4 Σ_{2^{k₀}/2 < r ≤ 2^{k₀+N}/2} r D_r`. -/
lemma sum_dyadic_shift_le (k0 N : ℕ) :
    ∑ m ∈ range N, ((2 ^ (k0 + m) : ℕ) : ℝ) ^ 2 * D (2 ^ (k0 + m)) ≤
      4 * ∑ r ∈ Ioc (2 ^ k0 / 2) (2 ^ (k0 + N) / 2), ((r : ℕ) : ℝ) * D r := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [sum_range_succ, show 2 ^ (k0 + (N + 1)) / 2 = 2 ^ (k0 + N) by
        rw [← add_assoc, pow_succ]; omega]
      have hb := sq_mul_le_band D hD hmono (2 ^ (k0 + N))
      rw [← sum_Ioc_consecutive _ (Nat.div_le_div_right (Nat.pow_le_pow_right two_pos
        (Nat.le_add_right k0 N))) (Nat.div_le_self _ 2)]
      linarith

/-- The same over the `l < L` with `n ≤ 2^l`. -/
lemma sum_dyadic_filter_le (n L : ℕ) :
    ∑ l ∈ range L, (if n ≤ 2 ^ l then ((2 ^ l : ℕ) : ℝ) ^ 2 * D (2 ^ l) else 0) ≤
      4 * ∑ r ∈ Ioc (n / 2) (2 ^ L / 2), (r : ℝ) * D r := by
  have hnn : ∀ r : ℕ, 0 ≤ (r : ℝ) * D r := fun r => mul_nonneg r.cast_nonneg (hD r)
  induction L with
  | zero => simp
  | succ L ih =>
      rw [sum_range_succ, show 2 ^ (L + 1) / 2 = 2 ^ L by rw [pow_succ]; omega]
      split_ifs with h
      · have hb := sq_mul_le_band D hD hmono (2 ^ L)
        rw [← sum_Ioc_consecutive _ (Nat.div_le_div_right h) (Nat.div_le_self _ 2)]
        linarith
      · have : ∑ r ∈ Ioc (n / 2) (2 ^ L / 2), (r : ℝ) * D r ≤
            ∑ r ∈ Ioc (n / 2) (2 ^ L), (r : ℝ) * D r :=
          sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.div_le_self _ 2))
            fun r _ _ => hnn r
        linarith

end

/-- Distinct powers of two below `n` sum to less than `2n`. -/
lemma sum_pow_lt (n L : ℕ) :
    (∑ l ∈ range L, if 2 ^ l < n then 2 ^ l else 0) + 1 ≤ min (2 ^ L) (2 * n) ∨ n = 0 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · exact Or.inr h
  left
  induction L with
  | zero => simp; omega
  | succ L ih =>
      rw [sum_range_succ, pow_succ]
      split_ifs with h' <;> omega

/-- **(6), times `s ≥ J`.** `Σ_{l<L} (2^l)² D_{max(2^l, n)} ≤ 12 E_n`; the note's
`(8 J √D_{max(J,n)})²` summed over dyadic `J`. -/
theorem late_le_En (D : ℕ → ℝ) (hD : ∀ r, 0 ≤ D r) (hmono : Antitone D)
    (hs : Summable fun r : ℕ => (r : ℝ) * D r) (n L : ℕ) (hn : 1 ≤ n) :
    ∑ l ∈ range L, ((2 ^ l : ℕ) : ℝ) ^ 2 * D (max (2 ^ l) n) ≤ 12 * En D n := by
  have split : ∀ l ∈ range L, ((2 ^ l : ℕ) : ℝ) ^ 2 * D (max (2 ^ l) n) =
      (if 2 ^ l < n then ((2 ^ l : ℕ) : ℝ) ^ 2 * D n else 0) +
        (if n ≤ 2 ^ l then ((2 ^ l : ℕ) : ℝ) ^ 2 * D (2 ^ l) else 0) := by
    intro l _
    by_cases h : 2 ^ l < n
    · rw [ite_eq_left h, ite_eq_right (by omega), max_eq_right h.le, add_zero]
    · rw [ite_eq_right h, ite_eq_left (by omega), max_eq_left (by omega), zero_add]
  rw [sum_congr rfl split, sum_add_distrib]
  -- the part `J < n`
  have hA : ∑ l ∈ range L, (if 2 ^ l < n then ((2 ^ l : ℕ) : ℝ) ^ 2 * D n else 0) ≤
      2 * (n : ℝ) ^ 2 * D n := by
    have hpt : ∀ l ∈ range L, (if 2 ^ l < n then ((2 ^ l : ℕ) : ℝ) ^ 2 * D n else 0) ≤
        (n : ℝ) * D n * ((if 2 ^ l < n then 2 ^ l else 0 : ℕ) : ℝ) := by
      intro l _
      split_ifs with h
      · have : ((2 ^ l : ℕ) : ℝ) ≤ n := by exact_mod_cast h.le
        have h0 : (0 : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [sq]; nlinarith [hD n, mul_le_mul_of_nonneg_left this (mul_nonneg h0 (hD n))]
      · simp
    have hsum : (∑ l ∈ range L, (if 2 ^ l < n then 2 ^ l else 0 : ℕ) : ℝ) ≤ 2 * n := by
      rcases sum_pow_lt n L with h | h
      · exact_mod_cast (by omega : ∑ l ∈ range L, (if 2 ^ l < n then 2 ^ l else 0) ≤ 2 * n)
      · omega
    calc _ ≤ ∑ l ∈ range L, (n : ℝ) * D n * ((if 2 ^ l < n then 2 ^ l else 0 : ℕ) : ℝ) :=
          sum_le_sum hpt
      _ = (n : ℝ) * D n * (∑ l ∈ range L, (if 2 ^ l < n then 2 ^ l else 0 : ℕ) : ℝ) := by
          rw [mul_sum]
      _ ≤ (n : ℝ) * D n * (2 * n) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg n.cast_nonneg (hD n))
      _ = 2 * (n : ℝ) ^ 2 * D n := by ring
  have hA' := sq_mul_le_band D hD hmono n
  have hA'' := sum_Ioc_le_En D hD hs (le_refl (n / 2)) n
  -- the part `J ≥ n`
  have hB := sum_dyadic_filter_le D hD hmono n L
  have hB' := sum_Ioc_le_En D hD hs (le_refl (n / 2)) (2 ^ L / 2)
  linarith

/-- **(6), times `s < J`, one `J`.** Grouping `i ≥ J` into the bands `[2^l J, 2^{l+1} J)`:
`Σ_{J ≤ i < 2^L J} √(Σ_{n ≤ s < J} d_{s+i}) ≤ Σ_{l<L} 2^{−l/2} A_{2^l J}`, `A_I = I √D_I`. -/
theorem early_at (D : ℕ → ℝ) (hD : ∀ r, 0 ≤ D r) (hmono : Antitone D) (n J L : ℕ) :
    ∑ i ∈ Ico J (2 ^ L * J), √(∑ s ∈ Ico n J, (D (s + i) - D (s + i + 1))) ≤
      ∑ l ∈ range L, (1 / √2) ^ l * (((2 ^ l * J : ℕ) : ℝ) * √(D (2 ^ l * J))) := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [sum_range_succ, ← sum_Ico_consecutive _ (Nat.le_mul_of_pos_left J (by positivity))
        (Nat.mul_le_mul_right J (Nat.pow_le_pow_right two_pos (Nat.le_succ L))),
        show 2 ^ (L + 1) * J = 2 * (2 ^ L * J) by ring]
      have hb := band_early D hD hmono (2 ^ L * J) n J
      rw [sqrt_band_eq] at hb
      linarith

/-- **(6), times `s < J`, summed.** For dyadic `J = 2^{k₀+k} ≥ n` and any upper limit `M`
(the note's `k`), `Σ_k (Σ_{J ≤ i < M} √(Σ_{n ≤ s < J} d_{s+i}))² ≤ 48 E_n`. -/
theorem early_le_En (D : ℕ → ℝ) (hD : ∀ r, 0 ≤ D r) (hmono : Antitone D)
    (hs : Summable fun r : ℕ => (r : ℝ) * D r) (n k0 K M : ℕ) (hn : n ≤ 2 ^ k0) :
    ∑ k ∈ range K, (∑ i ∈ Ico (2 ^ (k0 + k)) M,
      √(∑ s ∈ Ico n (2 ^ (k0 + k)), (D (s + i) - D (s + i + 1)))) ^ 2 ≤ 48 * En D n := by
  set A : ℕ → ℝ := fun m => ((2 ^ (k0 + m) : ℕ) : ℝ) * √(D (2 ^ (k0 + m))) with hAdef
  have hpt : ∀ k, (∑ i ∈ Ico (2 ^ (k0 + k)) M,
      √(∑ s ∈ Ico n (2 ^ (k0 + k)), (D (s + i) - D (s + i + 1)))) ≤
        ∑ l ∈ range M, (1 / √2) ^ l * A (k + l) := by
    intro k
    calc _ ≤ ∑ i ∈ Ico (2 ^ (k0 + k)) (2 ^ M * 2 ^ (k0 + k)),
          √(∑ s ∈ Ico n (2 ^ (k0 + k)), (D (s + i) - D (s + i + 1))) := by
          refine sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right ?_)
            fun _ _ _ => Real.sqrt_nonneg _
          exact (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ (by positivity))
      _ ≤ _ := early_at D hD hmono n _ M
      _ = ∑ l ∈ range M, (1 / √2) ^ l * A (k + l) := by
          refine sum_congr rfl fun l _ => ?_
          simp only [hAdef, show 2 ^ l * 2 ^ (k0 + k) = 2 ^ (k0 + (k + l)) by
            rw [← pow_add]; ring_nf]
  have hsq : ∀ k ∈ range K, (∑ i ∈ Ico (2 ^ (k0 + k)) M,
      √(∑ s ∈ Ico n (2 ^ (k0 + k)), (D (s + i) - D (s + i + 1)))) ^ 2 ≤
        (∑ l ∈ range M, (1 / √2) ^ l * A (k + l)) ^ 2 := fun k _ =>
    pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (hpt k) 2
  have hY := young_dyadic A K M
  have hA2 : ∑ m ∈ range (K + M), A m ^ 2 =
      ∑ m ∈ range (K + M), ((2 ^ (k0 + m) : ℕ) : ℝ) ^ 2 * D (2 ^ (k0 + m)) := by
    refine sum_congr rfl fun m _ => ?_
    simp only [hAdef, mul_pow, Real.sq_sqrt (hD _)]
  have hD2 := sum_dyadic_shift_le D hD hmono k0 (K + M)
  have hE := sum_Ioc_le_En D hD hs (Nat.div_le_div_right hn) (2 ^ (k0 + (K + M)) / 2)
  calc _ ≤ ∑ k ∈ range K, (∑ l ∈ range M, (1 / √2) ^ l * A (k + l)) ^ 2 := sum_le_sum hsq
    _ ≤ 12 * ∑ m ∈ range (K + M), A m ^ 2 := hY
    _ ≤ 48 * En D n := by rw [hA2]; linarith

end Kol.HM
