import KolakoskiCore.HellingerMarkovSharp

/-!
# hellinger-markov v2, §3.1: which weights `w(s)` suffice

For a nonnegative weight `w` let `W(n) = Σ_{1 ≤ s ≤ n} w(s)`. The hypothesis `Σ w(s) D_s < ∞`
yields convergence in total variation for every Markov chain with equivalent marginals exactly
when `liminf W(n)/n² > 0`:

* `HD_antitone`: `D_s` is nonincreasing (the defect identity);
* `summable_of_weights`: `W(n) ≥ κ n²` eventually gives `Σ s D_s < ∞` (summation by parts);
* `theorem2`: if `liminf W(n)/n² = 0`, a deterministic shift with equivalent marginals,
  `Σ w(s) D_s < ∞` and no total-variation limit;
* `weights_iff`: the corollary combining the two.
-/

open Finset MeasureTheory ProbabilityTheory Filter Kakutani
open scoped ENNReal Topology

namespace Kol.HM

section antitone

variable {α : Type*} [MeasurableSpace α] (P : Kernel α α) [IsMarkovKernel P] {p : ℕ → Measure α}

/-- `D_s = HD p s` is nonincreasing (hellinger-markov v2, §3.1). -/
theorem HD_antitone [IsProbabilityMeasure (p 0)] (hp : ∀ s, p (s + 1) = (p s).bind P)
    (hac : ∀ s, p s ≪ p 0) (hac' : ∀ s, p 0 ≪ p s) : Antitone (HD p) := by
  classical
  have pr : ∀ s, IsProbabilityMeasure (p s) := fun s => by
    induction s with
    | zero => infer_instance
    | succ s ih => rw [hp]; infer_instance
  set g : ℕ → α → ℝ := fun s x => if 0 < dens p s x then dens p s x else 1 with hg
  have md : ∀ s, Measurable (dens p s) := fun s => (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have mg : ∀ s, Measurable (g s) := fun s =>
    Measurable.ite (measurableSet_lt measurable_const (md s)) (md s) measurable_const
  have g0 : ∀ s x, 0 < g s x := fun s x => by
    simp only [hg]; split_ifs with h
    exacts [h, one_pos]
  have ge : ∀ᵐ x ∂(p 0), ∀ s, g s x = dens p s x := by
    refine ae_all_iff.2 fun s => ?_
    filter_upwards [Measure.rnDeriv_pos' (hac' s), Measure.rnDeriv_lt_top (p s) (p 0)] with x h1 h2
    exact ite_eq_left (ENNReal.toReal_pos h1.ne' h2.ne)
  have hd : ∀ s, p s = (p 0).withDensity fun x => ENNReal.ofReal (g s x) := fun s => by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ (hac s)]
    refine withDensity_congr_ae ?_
    filter_upwards [ge, Measure.rnDeriv_lt_top (p s) (p 0)] with x h1 h2
    rw [h1 s, dens, ENNReal.ofReal_toReal h2.ne]
  have hD : DD (p 0) g = HD p := by
    ext s
    refine integral_congr_ae ?_
    filter_upwards [ge] with x h1
    rw [h1, h1]
  rw [← hD]
  exact DD_antitone P hp mg g0 hd

end antitone

section abel

/-- Summation by parts: `Σ_{s<n} a_s E_s = Σ_{s<n} A_{s+1} (E_s − E_{s+1}) + A_n E_n`, `A = Σ a`. -/
lemma abel_weights (a E A : ℕ → ℝ) (hA0 : A 0 = 0) (hA : ∀ s, A (s + 1) = A s + a s) (n : ℕ) :
    ∑ s ∈ range n, a s * E s =
      ∑ s ∈ range n, A (s + 1) * (E s - E (s + 1)) + A n * E n := by
  induction n with
  | zero => simp [hA0]
  | succ n ih => rw [sum_range_succ, sum_range_succ, ih, hA n]; ring

/-- `W(n) ≥ κ n²` eventually and `Σ w(s) D_s < ∞` give `Σ s D_s < ∞`, for nonincreasing `D ≥ 0`. -/
theorem summable_of_weights {D w : ℕ → ℝ} (hD0 : ∀ r, 0 ≤ D r) (hDa : Antitone D)
    (hw : ∀ s, 0 ≤ w s) {κ : ℝ} (hκ : 0 < κ) {N : ℕ}
    (hN : ∀ n ≥ N, κ * (n : ℝ) ^ 2 ≤ ∑ s ∈ range n, w (s + 1))
    (hs : Summable fun s : ℕ => w (s + 1) * D (s + 1)) :
    Summable fun r : ℕ => (r : ℝ) * D r := by
  set E : ℕ → ℝ := fun s => D (s + 1) with hE
  set W : ℕ → ℝ := fun n => ∑ s ∈ range n, w (s + 1) with hWdef
  have E0 : ∀ s, 0 ≤ E s := fun s => hD0 _
  have Ea : ∀ s, E (s + 1) ≤ E s := fun s => hDa (Nat.le_succ _)
  have W0 : ∀ n, 0 ≤ W n := fun n => sum_nonneg fun s _ => hw _
  have WA : ∀ s, W (s + 1) = W s + w (s + 1) := fun s => sum_range_succ _ _
  set M := ∑' s, w (s + 1) * D (s + 1) with hM
  have hM1 : ∀ n, ∑ s ∈ range n, w (s + 1) * E s ≤ M := fun n =>
    hs.sum_le_tsum _ fun s _ => mul_nonneg (hw _) (E0 s)
  have ab := fun n => abel_weights (fun s => w (s + 1)) E W (by simp [hWdef]) WA n
  have P0 : ∀ n, 0 ≤ ∑ s ∈ range n, W (s + 1) * (E s - E (s + 1)) := fun n =>
    sum_nonneg fun s _ => mul_nonneg (W0 _) (sub_nonneg.2 (Ea s))
  have k1 : ∀ n, W n * E n ≤ M := fun n => by
    have := ab n; have := hM1 n; have := P0 n; linarith
  have k2 : ∀ n, ∑ s ∈ range n, W (s + 1) * (E s - E (s + 1)) ≤ M := fun n => by
    have := ab n; have := hM1 n; have := mul_nonneg (W0 n) (E0 n); linarith
  -- weights `s + 1`, partial sums `T n = n (n + 1) / 2`
  set T : ℕ → ℝ := fun n => (n : ℝ) * (n + 1) / 2 with hT
  have abT := fun n => abel_weights (fun s => (s : ℝ) + 1) E T (by simp [hT])
    (fun s => by simp only [hT]; push_cast; ring) n
  have tele : ∀ n, ∑ s ∈ range n, (E s - E (s + 1)) = E 0 - E n := fun n => by
    rw [sum_range_sub']
  have step : ∀ s, κ * (T (s + 1) * (E s - E (s + 1))) ≤
      κ * T N * (E s - E (s + 1)) + W (s + 1) * (E s - E (s + 1)) := by
    intro s
    have hd := sub_nonneg.2 (Ea s)
    have T0 : 0 ≤ T (s + 1) := by simp only [hT]; positivity
    rcases lt_or_ge s N with h | h
    · have : T (s + 1) ≤ T N := by
        simp only [hT]
        have : ((s + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast h
        push_cast at this ⊢
        nlinarith [(s.cast_nonneg : (0 : ℝ) ≤ s)]
      have h1 : κ * T (s + 1) ≤ κ * T N := by gcongr
      have h2 := mul_nonneg (W0 (s + 1)) hd
      nlinarith
    · have h1 := hN (s + 1) (by omega)
      have : T (s + 1) ≤ ((s + 1 : ℕ) : ℝ) ^ 2 := by
        simp only [hT]; push_cast
        nlinarith [(s.cast_nonneg : (0 : ℝ) ≤ s)]
      have h2 : κ * T (s + 1) ≤ W (s + 1) := by
        have := mul_le_mul_of_nonneg_left this hκ.le
        exact this.trans h1
      have h3 : 0 ≤ κ * T N * (E s - E (s + 1)) := by
        have : 0 ≤ T N := by simp only [hT]; positivity
        positivity
      nlinarith [mul_le_mul_of_nonneg_right h2 hd]
  have hT0 : 0 ≤ T N := by simp only [hT]; positivity
  have bound : ∀ n, ∑ s ∈ range (n + N), ((s : ℝ) + 1) * E s ≤
      (κ * T N * E 0 + 2 * M) / κ := by
    intro n
    set n' := n + N with hn'
    rw [le_div_iff₀ hκ]
    have e1 := abT n'
    have e2 : κ * ∑ s ∈ range n', T (s + 1) * (E s - E (s + 1)) ≤
        κ * T N * E 0 + M := by
      rw [mul_sum]
      calc _ ≤ ∑ s ∈ range n', (κ * T N * (E s - E (s + 1)) + W (s + 1) * (E s - E (s + 1))) :=
            sum_le_sum fun s _ => step s
        _ = κ * T N * (E 0 - E n') + ∑ s ∈ range n', W (s + 1) * (E s - E (s + 1)) := by
            rw [sum_add_distrib, ← mul_sum, tele]
        _ ≤ κ * T N * E 0 + M := by
            have := k2 n'
            have := mul_nonneg (mul_nonneg hκ.le hT0) (E0 n')
            nlinarith
    have e3 : κ * (T n' * E n') ≤ M := by
      have h1 := hN n' (by omega)
      have : T n' ≤ (n' : ℝ) ^ 2 := by
        simp only [hT]
        have : (n' : ℝ) ≤ (n' : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n'
        nlinarith
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hκ.le) (E0 n')
      have h3 := mul_le_mul_of_nonneg_right h1 (E0 n')
      have := k1 n'
      nlinarith
    nlinarith
  have hsum : Summable fun s : ℕ => ((s : ℝ) + 1) * E s :=
    summable_of_sum_range_le (c := (κ * T N * E 0 + 2 * M) / κ)
      (fun s => mul_nonneg (by positivity) (E0 s)) fun n => by
        refine le_trans ?_ (bound n)
        exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right n N))
          fun s _ _ => mul_nonneg (by positivity) (E0 s)
  refine (summable_nat_add_iff 1).1 ?_
  refine hsum.congr fun s => ?_
  push_cast
  rfl

end abel


section blocks

/-- `Σ_j 1[k ∈ [2 Q_j², 3 Q_j²)] r_j`: the function equal to `r_j` on the `j`-th block. -/
noncomputable def bsum (Q : ℕ → ℕ) (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' j, if k ∈ Ico (2 * Q j ^ 2) (3 * Q j ^ 2) then r j else 0

lemma blk_disj {Q : ℕ → ℕ} (h2 : ∀ j, 3 * Q j ≤ Q (j + 1)) {j j' k : ℕ}
    (hj : k ∈ Ico (2 * Q j ^ 2) (3 * Q j ^ 2)) (hj' : k ∈ Ico (2 * Q j' ^ 2) (3 * Q j' ^ 2)) :
    j = j' := by
  have mono : Monotone Q := monotone_nat_of_le_succ fun j => by have := h2 j; omega
  have key : ∀ {j j' : ℕ}, j < j' → k ∈ Ico (2 * Q j ^ 2) (3 * Q j ^ 2) →
      k ∈ Ico (2 * Q j' ^ 2) (3 * Q j' ^ 2) → False := by
    intro j j' hlt hj hj'
    have h3 : 3 * Q j ≤ Q j' := (h2 j).trans (mono hlt)
    have h4 : (3 * Q j) ^ 2 ≤ Q j' ^ 2 := Nat.pow_le_pow_left h3 2
    rw [mem_Ico] at hj hj'
    nlinarith
  rcases lt_trichotomy j j' with h | h | h
  · exact (key h hj hj').elim
  · exact h
  · exact (key h hj' hj).elim

lemma bsum_of_mem {Q : ℕ → ℕ} {r : ℕ → ℝ} (h2 : ∀ j, 3 * Q j ≤ Q (j + 1)) {j k : ℕ}
    (hk : k ∈ Ico (2 * Q j ^ 2) (3 * Q j ^ 2)) : bsum Q r k = r j := by
  unfold bsum
  rw [tsum_eq_single j]
  · exact if_pos hk
  · intro j' hj'
    rw [if_neg]
    intro h
    exact hj' (blk_disj h2 hk h).symm

lemma bsum_of_not_mem {Q : ℕ → ℕ} {r : ℕ → ℝ} {k : ℕ}
    (h : ∀ j, k ∉ Ico (2 * Q j ^ 2) (3 * Q j ^ 2)) : bsum Q r k = 0 := by
  unfold bsum; simp [h]

lemma bsum_nonneg {Q : ℕ → ℕ} {r : ℕ → ℝ} (hr : ∀ j, 0 ≤ r j) (k : ℕ) : 0 ≤ bsum Q r k :=
  tsum_nonneg fun j => by split_ifs; exacts [hr j, le_rfl]

lemma row_sum (Q : ℕ → ℕ) (x : ℝ) (j : ℕ) :
    HasSum (fun k => if k ∈ Ico (2 * Q j ^ 2) (3 * Q j ^ 2) then x else 0)
      ((Q j : ℝ) ^ 2 * x) := by
  have : HasSum (fun k => if k ∈ Ico (2 * Q j ^ 2) (3 * Q j ^ 2) then x else 0)
      (∑ k ∈ Ico (2 * Q j ^ 2) (3 * Q j ^ 2), if k ∈ Ico (2 * Q j ^ 2) (3 * Q j ^ 2) then x
        else 0) :=
    hasSum_sum_of_ne_finset_zero fun k hk => if_neg hk
  convert this using 1
  rw [sum_congr rfl fun k hk => if_pos hk, sum_const, Nat.card_Ico, nsmul_eq_mul]
  have : 3 * Q j ^ 2 - 2 * Q j ^ 2 = Q j ^ 2 := by generalize Q j ^ 2 = u; omega
  rw [this]; push_cast; ring

lemma bsum_summable {Q : ℕ → ℕ} {r : ℕ → ℝ} (hr : ∀ j, 0 ≤ r j)
    (hs : Summable fun j => (Q j : ℝ) ^ 2 * r j) :
    Summable (bsum Q r) ∧ ∑' k, bsum Q r k = ∑' j, (Q j : ℝ) ^ 2 * r j := by
  set F : ℕ × ℕ → ℝ := fun p => if p.2 ∈ Ico (2 * Q p.1 ^ 2) (3 * Q p.1 ^ 2) then r p.1 else 0
    with hF
  have F0 : ∀ p, 0 ≤ F p := fun p => by simp only [hF]; split_ifs; exacts [hr _, le_rfl]
  have rows : ∀ j, HasSum (fun k => F (j, k)) ((Q j : ℝ) ^ 2 * r j) := fun j => row_sum Q (r j) j
  have hFs : Summable F := by
    rw [summable_prod_of_nonneg F0]
    exact ⟨fun j => (rows j).summable, by simpa [(rows _).tsum_eq] using hs⟩
  have h1 : Summable fun k => ∑' j, F (j, k) := hFs.prod_symm.prod
  refine ⟨h1, ?_⟩
  have h2 := hFs.tsum_prod
  have h3 := hFs.prod_symm.tsum_prod
  rw [tsum_congr fun j => (rows j).tsum_eq] at h2
  have h4 : ∑' p : ℕ × ℕ, F p.swap = ∑' p : ℕ × ℕ, F p := (Equiv.prodComm ℕ ℕ).tsum_eq F
  rw [h4, h2] at h3
  exact h3.symm

end blocks


section choose

/-- The block radii: `Q_j ≥ 2^j`, `Q_{j+1} ≥ 3 Q_j` and `W(3 Q_j²) ≤ 2^{-j} Q_j⁴`. -/
lemma exists_Q {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s)
    (hW : ∀ ε > 0, ∀ m : ℕ, ∃ n ≥ m, ∑ s ∈ range n, w (s + 1) ≤ ε * (n : ℝ) ^ 2) :
    ∃ Q : ℕ → ℕ, (∀ j, 2 ^ j ≤ Q j) ∧ (∀ j, 3 * Q j ≤ Q (j + 1)) ∧
      ∀ j, ∑ s ∈ range (3 * Q j ^ 2), w (s + 1) ≤ (1 / 2) ^ j * (Q j : ℝ) ^ 4 := by
  have step : ∀ j m : ℕ, ∃ q : ℕ, max (2 ^ j) m ≤ q ∧
      ∑ s ∈ range (3 * q ^ 2), w (s + 1) ≤ (1 / 2) ^ j * (q : ℝ) ^ 4 := by
    intro j m
    set K := max (2 ^ j) m with hK
    have K1 : 1 ≤ K := (Nat.one_le_two_pow).trans (le_max_left _ _)
    have hε : (0 : ℝ) < (1 / 2) ^ j / 144 := by positivity
    obtain ⟨n, hn, hWn⟩ := hW _ hε (3 * K ^ 2)
    set q := Nat.sqrt (n / 3) with hq
    have hKq : K ≤ q := by
      rw [hq, Nat.le_sqrt, Nat.le_div_iff_mul_le (by norm_num)]
      nlinarith
    have hq1 : 1 ≤ q := K1.trans hKq
    have h1 : 3 * q ^ 2 ≤ n := by
      have := Nat.sqrt_le (n / 3)
      rw [← hq] at this
      have h3 : n / 3 * 3 ≤ n := Nat.div_mul_le_self n 3
      nlinarith
    have h2 : n ≤ 12 * q ^ 2 := by
      have := Nat.lt_succ_sqrt (n / 3)
      rw [← hq] at this
      have h3 : n < n / 3 * 3 + 3 := by omega
      nlinarith
    refine ⟨q, hKq, ?_⟩
    have h4 : ∑ s ∈ range (3 * q ^ 2), w (s + 1) ≤ ∑ s ∈ range n, w (s + 1) :=
      sum_le_sum_of_subset_of_nonneg (range_mono h1) fun i _ _ => hw _
    have h5 : (n : ℝ) ≤ 12 * (q : ℝ) ^ 2 := by exact_mod_cast h2
    have h6 : (n : ℝ) ^ 2 ≤ 144 * (q : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg n) h5 2
      nlinarith
    calc _ ≤ _ := h4
      _ ≤ _ := hWn
      _ ≤ (1 / 2) ^ j / 144 * (144 * (q : ℝ) ^ 4) := by gcongr
      _ = _ := by ring
  choose N hN1 hN2 using step
  let Q : ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ) (N 0 0) (fun j q => N (j + 1) (3 * q)) j
  have hQs : ∀ j, Q (j + 1) = N (j + 1) (3 * Q j) := fun j => rfl
  have hQ0 : Q 0 = N 0 0 := rfl
  have a1 : ∀ j, 2 ^ j ≤ Q j := fun j => by
    cases j with
    | zero => rw [hQ0]; exact (le_max_left _ _).trans (hN1 0 0)
    | succ j => rw [hQs]; exact (le_max_left _ _).trans (hN1 _ _)
  refine ⟨Q, a1, fun j => ?_, fun j => ?_⟩
  · rw [hQs]; exact (le_max_right _ _).trans (hN1 _ _)
  · cases j with
    | zero => rw [hQ0]; exact hN2 0 0
    | succ j => rw [hQs]; exact hN2 _ _

end choose


section construction

/-- Block heights `t_j = (1/16) / Q_j³`. -/
noncomputable def tq (Q : ℕ → ℕ) (j : ℕ) : ℝ := (1 / 16) / (Q j : ℝ) ^ 3

/-- The drops `δ_k = t_j` on the block `[2 Q_j², 3 Q_j²)`, `0` elsewhere. -/
noncomputable def dl (Q : ℕ → ℕ) : ℕ → ℝ := bsum Q (tq Q)

/-- The sequence `c_i = Σ_{k ≥ i} δ_k`. -/
noncomputable def cc (Q : ℕ → ℕ) (i : ℕ) : ℝ := ∑' k, dl Q (k + i)

lemma tsum_shift_real (f : ℕ → ℝ) (s : ℕ) : ∑' i, f (i + s) = ∑' k, if s ≤ k then f k else 0 := by
  have h := (add_left_injective s).tsum_eq (f := fun k => if s ≤ k then f k else 0) (by
    intro k hk
    by_cases h : s ≤ k
    · exact ⟨k - s, by simp [h]⟩
    · simp [h] at hk)
  rw [← h]
  simp

variable {Q : ℕ → ℕ} (h1 : ∀ j, 2 ^ j ≤ Q j) (h2 : ∀ j, 3 * Q j ≤ Q (j + 1))
include h1

lemma Qpos (j : ℕ) : (1 : ℝ) ≤ Q j := by
  exact_mod_cast (Nat.one_le_two_pow).trans (h1 j)

lemma tq_nonneg (j : ℕ) : 0 ≤ tq Q j := by unfold tq; positivity

lemma tq_le (j : ℕ) : tq Q j ≤ 1 / 16 := by
  unfold tq
  exact div_le_self (by norm_num) (one_le_pow₀ (Qpos h1 j))

lemma sq_mul_tq (j : ℕ) : (Q j : ℝ) ^ 2 * tq Q j = (1 / 16) / Q j := by
  have : (Q j : ℝ) ≠ 0 := by have := Qpos h1 j; positivity
  unfold tq; field_simp

lemma sq_tq_summable : Summable (fun j => (Q j : ℝ) ^ 2 * tq Q j) ∧
    ∑' j, (Q j : ℝ) ^ 2 * tq Q j ≤ 1 / 8 := by
  have hb : ∀ j, (Q j : ℝ) ^ 2 * tq Q j ≤ 1 / 16 * (1 / 2) ^ j := fun j => by
    rw [sq_mul_tq h1, div_eq_mul_one_div (1 / 16 : ℝ)]
    gcongr
    have : (2 : ℝ) ^ j ≤ Q j := by exact_mod_cast h1 j
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) this
  have hg : Summable fun j : ℕ => (1 / 16 : ℝ) * (1 / 2) ^ j := summable_geometric_two.mul_left _
  have hs : Summable (fun j => (Q j : ℝ) ^ 2 * tq Q j) :=
    hg.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (tq_nonneg h1 j)) hb
  refine ⟨hs, ?_⟩
  refine (hs.tsum_le_tsum hb hg).trans ?_
  rw [tsum_mul_left, tsum_geometric_two]; norm_num

include h2

lemma dl_nonneg (k : ℕ) : 0 ≤ dl Q k := bsum_nonneg (tq_nonneg h1) k

lemma dl_le (k : ℕ) : dl Q k ≤ 1 / 16 := by
  by_cases h : ∃ j, k ∈ Ico (2 * Q j ^ 2) (3 * Q j ^ 2)
  · obtain ⟨j, hj⟩ := h
    unfold dl; rw [bsum_of_mem h2 hj]; exact tq_le h1 j
  · push_neg at h
    unfold dl; rw [bsum_of_not_mem h]; norm_num

lemma dl_summable : Summable (dl Q) ∧ ∑' k, dl Q k ≤ 1 / 8 := by
  obtain ⟨a, b⟩ := bsum_summable (tq_nonneg h1) (sq_tq_summable h1).1
  exact ⟨a, b.trans_le (sq_tq_summable h1).2⟩

lemma cc_rec (i : ℕ) : cc Q i = dl Q i + cc Q (i + 1) := by
  have := ((summable_nat_add_iff i).2 (dl_summable h1 h2).1).tsum_eq_zero_add
  unfold cc
  rw [this, zero_add]
  congr 1
  exact tsum_congr fun b => by congr 1; omega

lemma cc_nonneg (i : ℕ) : 0 ≤ cc Q i := tsum_nonneg fun k => dl_nonneg h1 h2 _

lemma cc_anti : Antitone (cc Q) :=
  antitone_nat_of_succ_le fun i => by
    have := cc_rec h1 h2 i; have := dl_nonneg h1 h2 i; linarith

lemma cc_abs (i : ℕ) : |cc Q i| ≤ 1 / 8 := by
  rw [abs_of_nonneg (cc_nonneg h1 h2 i)]
  refine (cc_anti h1 h2 (Nat.zero_le i)).trans ?_
  have : cc Q 0 = ∑' k, dl Q k := by simp [cc]
  rw [this]; exact (dl_summable h1 h2).2

lemma cc_tendsto : Tendsto (cc Q) atTop (𝓝 0) := tendsto_sum_nat_add (dl Q)

lemma cc_sub (i : ℕ) : cc Q i - cc Q (i + 1) = dl Q i := by
  have := cc_rec h1 h2 i; linarith

lemma dl_sq_summable : Summable fun k => dl Q k ^ 2 :=
  ((dl_summable h1 h2).1.mul_left (1 / 16)).of_nonneg_of_le (fun k => sq_nonneg _) fun k => by
    have := dl_nonneg h1 h2 k; have := dl_le h1 h2 k; nlinarith

lemma cc_sq_summable : Summable fun i => (cc Q (i + 1) - cc Q i) ^ 2 := by
  refine (dl_sq_summable h1 h2).congr fun i => ?_
  have := cc_sub h1 h2 i
  rw [show cc Q (i + 1) - cc Q i = -(dl Q i) by linarith, neg_sq]

lemma cc_lower (j : ℕ) : (1 / 16) / (Q j : ℝ) ≤ cc Q (2 * Q j ^ 2) := by
  have hs := (summable_nat_add_iff (2 * Q j ^ 2)).2 (dl_summable h1 h2).1
  have := hs.sum_le_tsum (range (Q j ^ 2)) fun k _ => dl_nonneg h1 h2 _
  have e1 : ∀ k ∈ range (Q j ^ 2), dl Q (k + 2 * Q j ^ 2) = tq Q j := fun k hk => by
    have hk' := mem_range.1 hk
    exact bsum_of_mem h2 (mem_Ico.2 ⟨by linarith, by linarith⟩)
  have e : ∑ k ∈ range (Q j ^ 2), dl Q (k + 2 * Q j ^ 2) = (Q j : ℝ) ^ 2 * tq Q j := by
    rw [sum_congr rfl e1, sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  rw [← sq_mul_tq h1, ← e]
  exact this

lemma cc_not_summable : ¬ Summable fun i => cc Q i ^ 2 := by
  intro hs
  have tail := tendsto_sum_nat_add (fun i => cc Q i ^ 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tail.eventually (gt_mem_nhds
    (by positivity : (0 : ℝ) < (1 / 16) ^ 2)))
  set n := Q N ^ 2 with hn
  have hQN : N ≤ Q N := by
    have := h1 N
    have := Nat.lt_two_pow_self (n := N)
    omega
  have hnN : N ≤ n := hQN.trans (Nat.le_self_pow two_ne_zero _)
  have up := hN n hnN
  have hQ := Qpos h1 N
  have hlow : ∀ i ∈ range n, (1 / 16 : ℝ) / Q N ≤ cc Q (i + n) := fun i hi => by
    refine (cc_lower h1 h2 N).trans (cc_anti h1 h2 ?_)
    have := mem_range.1 hi
    rw [hn] at this ⊢
    omega
  have hsum := ((summable_nat_add_iff n).2 hs).sum_le_tsum (range n) fun i _ => sq_nonneg _
  have : ∑ i ∈ range n, ((1 / 16 : ℝ) / Q N) ^ 2 ≤ ∑ i ∈ range n, cc Q (i + n) ^ 2 :=
    sum_le_sum fun i hi => pow_le_pow_left₀ (by positivity) (hlow i hi) 2
  rw [sum_const, card_range, nsmul_eq_mul, hn] at this
  have e : ((Q N ^ 2 : ℕ) : ℝ) * ((1 / 16 : ℝ) / Q N) ^ 2 = (1 / 16) ^ 2 := by
    push_cast; field_simp
  rw [e] at this
  linarith


/-- `Σ_k δ_k² W(k)` is at most `2 (1/16)²`. -/
lemma dl_weighted {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s)
    (h3 : ∀ j, ∑ s ∈ range (3 * Q j ^ 2), w (s + 1) ≤ (1 / 2) ^ j * (Q j : ℝ) ^ 4) :
    Summable (fun k => dl Q k ^ 2 * ∑ s ∈ range k, w (s + 1)) ∧
      ∑' k, dl Q k ^ 2 * ∑ s ∈ range k, w (s + 1) ≤ 2 * (1 / 16) ^ 2 := by
  set Wf : ℕ → ℝ := fun n => ∑ s ∈ range n, w (s + 1) with hWf
  have Wf0 : ∀ n, 0 ≤ Wf n := fun n => sum_nonneg fun s _ => hw _
  set r : ℕ → ℝ := fun j => tq Q j ^ 2 * Wf (3 * Q j ^ 2) with hr
  have r0 : ∀ j, 0 ≤ r j := fun j => mul_nonneg (sq_nonneg _) (Wf0 _)
  have rb : ∀ j, (Q j : ℝ) ^ 2 * r j ≤ (1 / 16) ^ 2 * (1 / 2) ^ j := fun j => by
    have hQ := Qpos h1 j
    have : (Q j : ℝ) ≠ 0 := by positivity
    have e : (Q j : ℝ) ^ 2 * (tq Q j ^ 2 * ((1 / 2) ^ j * (Q j : ℝ) ^ 4)) =
        (1 / 16) ^ 2 * (1 / 2) ^ j := by unfold tq; field_simp
    rw [← e, hr]
    have := h3 j
    have := mul_le_mul_of_nonneg_left (h3 j) (sq_nonneg (tq Q j))
    simp only [hWf]
    gcongr
  have hg : Summable fun j : ℕ => (1 / 16 : ℝ) ^ 2 * (1 / 2) ^ j :=
    summable_geometric_two.mul_left _
  have hs : Summable fun j => (Q j : ℝ) ^ 2 * r j :=
    hg.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (r0 j)) rb
  obtain ⟨hGs, hGt⟩ := bsum_summable r0 hs
  have pt : ∀ k, dl Q k ^ 2 * Wf k ≤ bsum Q r k := fun k => by
    by_cases h : ∃ j, k ∈ Ico (2 * Q j ^ 2) (3 * Q j ^ 2)
    · obtain ⟨j, hj⟩ := h
      have : dl Q k = tq Q j := bsum_of_mem h2 hj
      rw [this, bsum_of_mem h2 hj, hr]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg (range_mono (mem_Ico.1 hj).2.le)
        fun i _ _ => hw _
    · push_neg at h
      have : dl Q k = 0 := bsum_of_not_mem h
      rw [this]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      exact bsum_nonneg r0 k
  have hsum : Summable fun k => dl Q k ^ 2 * Wf k :=
    hGs.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (Wf0 k)) pt
  refine ⟨hsum, (hsum.tsum_le_tsum pt hGs).trans ?_⟩
  rw [hGt]
  refine (hs.tsum_le_tsum rb hg).trans ?_
  rw [tsum_mul_left, tsum_geometric_two]; norm_num

lemma weighted_bound {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s)
    (h3 : ∀ j, ∑ s ∈ range (3 * Q j ^ 2), w (s + 1) ≤ (1 / 2) ^ j * (Q j : ℝ) ^ 4) (S : ℕ) :
    ∑ s ∈ range S, w (s + 1) * HD (law (cc Q)) (s + 1) ≤ 4 * (2 * (1 / 16) ^ 2) := by
  have hc := cc_abs h1 h2
  have hsq := cc_sq_summable h1 h2
  set e : ℕ → ℝ := fun k => dl Q k ^ 2 with he
  have e0 : ∀ k, 0 ≤ e k := fun k => sq_nonneg _
  have hes : Summable e := dl_sq_summable h1 h2
  have hD : ∀ s, HD (law (cc Q)) s ≤ 4 * ∑' i, e (i + s) := fun s => by
    refine HD_law_le hc hsq s fun n => ?_
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_))
      (((summable_nat_add_iff s).2 hes).sum_le_tsum (range n) fun _ _ => e0 _)
    rw [show i + s + 1 = (i + s) + 1 from rfl, cc_sub h1 h2]
  obtain ⟨hEWs, hEW⟩ := dl_weighted h1 h2 hw h3
  have step : ∀ s ∈ range S, w (s + 1) * HD (law (cc Q)) (s + 1) ≤
      4 * ∑' k, w (s + 1) * (if s + 1 ≤ k then e k else 0) := fun s _ => by
    rw [tsum_mul_left, ← tsum_shift_real e (s + 1)]
    have := mul_le_mul_of_nonneg_left (hD (s + 1)) (hw (s + 1))
    linarith
  have sm : ∀ s, Summable fun k => w (s + 1) * (if s + 1 ≤ k then e k else 0) := fun s =>
    (hes.of_nonneg_of_le (fun k => by split_ifs; exacts [e0 k, le_rfl])
      (fun k => by split_ifs; exacts [le_rfl, e0 k])).mul_left _
  calc _ ≤ ∑ s ∈ range S, 4 * ∑' k, w (s + 1) * (if s + 1 ≤ k then e k else 0) :=
        sum_le_sum step
    _ = 4 * ∑' k, ∑ s ∈ range S, w (s + 1) * (if s + 1 ≤ k then e k else 0) := by
        rw [← mul_sum, Summable.tsum_finsetSum fun s _ => sm s]
    _ ≤ 4 * ∑' k, e k * ∑ s ∈ range k, w (s + 1) := by
        refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun k => ?_)
          (summable_sum fun s _ => sm s) hEWs) (by norm_num)
        calc ∑ s ∈ range S, w (s + 1) * (if s + 1 ≤ k then e k else 0)
            = ∑ s ∈ (range S).filter (fun s => s + 1 ≤ k), w (s + 1) * e k := by
              rw [sum_filter]
              exact sum_congr rfl fun s _ => by split_ifs <;> simp
          _ ≤ ∑ s ∈ range k, w (s + 1) * e k :=
              sum_le_sum_of_subset_of_nonneg (fun s hs => by simp at hs ⊢; omega)
                fun _ _ _ => mul_nonneg (hw _) (e0 k)
          _ = e k * ∑ s ∈ range k, w (s + 1) := by rw [← sum_mul]; ring
    _ ≤ _ := by gcongr

end construction

/-- **hellinger-markov v2, §3.1, Theorem 2.** If `w ≥ 0` and `liminf W(n)/n² = 0`, there is a
deterministic shift (a Markov chain on `ℕ → Bool`) whose time-`s` laws are all equivalent and
satisfy `Σ w(s) D_s < ∞`, yet have no total-variation limit. -/
theorem theorem2 {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s)
    (hW : ∀ ε > 0, ∀ m : ℕ, ∃ n ≥ m, ∑ s ∈ range n, w (s + 1) ≤ ε * (n : ℝ) ^ 2) :
    ∃ c : ℕ → ℝ, (∀ i, |c i| ≤ 1 / 8) ∧ (∀ s, law c (s + 1) = (law c s).bind shiftK) ∧
      (∀ s, law c s ≪ law c 0 ∧ law c 0 ≪ law c s) ∧
      Summable (fun s : ℕ => w (s + 1) * HD (law c) (s + 1)) ∧
      ¬ ∃ π : Measure (ℕ → Bool), IsProbabilityMeasure π ∧ TVLim (law c) π := by
  obtain ⟨Q, h1, h2, h3⟩ := exists_Q hw hW
  have hc := cc_abs h1 h2
  refine ⟨cc Q, hc, law_succ hc, equiv_of_summable hc (cc_sq_summable h1 h2), ?_, ?_⟩
  · refine summable_of_sum_range_le (c := 4 * (2 * (1 / 16) ^ 2))
      (fun s => mul_nonneg (hw _) (integral_nonneg fun _ => sq_nonneg _)) fun n => ?_
    exact weighted_bound h1 h2 hw h3 n
  · rintro hπ
    exact cc_not_summable h1 h2 ((tvLim_iff hc (cc_tendsto h1 h2)).1 hπ)

/-- **hellinger-markov v2, §3.1, Corollary.** For `w ≥ 0`, `Σ w(s) D_s < ∞` forces convergence in
total variation for every Markov chain with equivalent marginals if and only if
`liminf W(n)/n² > 0`, `W(n) = Σ_{1 ≤ s ≤ n} w(s)`. -/
theorem weights_iff {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s) :
    (∀ (α : Type) [MeasurableSpace α] (P : Kernel α α) [IsMarkovKernel P] (p : ℕ → Measure α)
        [IsProbabilityMeasure (p 0)], (∀ s, p (s + 1) = (p s).bind P) → (∀ s, p s ≪ p 0) →
        (∀ s, p 0 ≪ p s) → Summable (fun s : ℕ => w (s + 1) * HD p (s + 1)) →
        ∃ π : Measure α, IsProbabilityMeasure π ∧ TVLim p π) ↔
      ∃ κ > 0, ∀ᶠ n : ℕ in atTop, κ * (n : ℝ) ^ 2 ≤ ∑ s ∈ range n, w (s + 1) := by
  constructor
  · intro H
    by_contra hno
    push_neg at hno
    have hW : ∀ ε > 0, ∀ m : ℕ, ∃ n ≥ m, ∑ s ∈ range n, w (s + 1) ≤ ε * (n : ℝ) ^ 2 := by
      intro ε hε m
      obtain ⟨n, hn, h⟩ := frequently_atTop.1 (hno ε hε) m
      exact ⟨n, hn, h.le⟩
    obtain ⟨c, hc, hsucc, hequiv, hsum, hnot⟩ := theorem2 hw hW
    have := prob_law hc 0
    obtain ⟨π, h1, h2⟩ := H (ℕ → Bool) shiftK (law c) hsucc (fun s => (hequiv s).1)
      (fun s => (hequiv s).2) hsum
    exact hnot ⟨π, h1, h2⟩
  · rintro ⟨κ, hκ, hev⟩ α _ P _ p _ hp hac hac' hs
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have hS : Summable fun r : ℕ => (r : ℝ) * HD p r :=
      summable_of_weights (fun r => integral_nonneg fun _ => sq_nonneg _)
        (HD_antitone P hp hac hac') hw hκ hN hs
    obtain ⟨π, h1, -, -, h4, -⟩ := (hellinger_markov P hp hac hac' hS).2
    exact ⟨π, h1, h4⟩

#print axioms theorem2
#print axioms weights_iff

end Kol.HM
