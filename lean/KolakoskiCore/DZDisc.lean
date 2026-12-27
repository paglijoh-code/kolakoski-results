import KolakoskiCore.DZCycle
import Mathlib.Analysis.PSeries

/-!
# dekking-zero-one §10.6: Proposition 10.1(a), discrepancies near the extremes

* `uu`, `vu`: the numbers `u_i`, `v_i`, with `isGreatest_uu`, `isGreatest_vu` (the maxima of the
  note), `lp_succ_eq`, `lm_succ_eq` (the exact recursions), `uu_mem`, `vu_mem`.
* `sig_iff`: (10.3).
* `sig_of_uv`, `sig_of_disc`: the two sufficient conditions.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

lemma count_two (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons x u ih => cases x <;> simp <;> omega

lemma count_not (u : List Bool) (b : Bool) : (u.map (!·)).count b = u.count (!b) := by
  induction u with
  | nil => rfl
  | cons x u ih => cases x <;> cases b <;> simp_all

lemma E_not' (b : Bool) (w : List Bool) : E (!b) w = (E b w).map (!·) := by
  induction w generalizing b with
  | nil => rfl
  | cons x w ih => simp only [E, map_append, map_replicate, ih]

lemma d_not (u : List Bool) : d (u.map (!·)) = - d u := by
  rw [d, d, count_not, count_not]; simp

lemma two_len_E (b : Bool) (w : List Bool) : 2 * ((E b w).length : ℤ) = 3 * w.length + d w := by
  have := count_two w; rw [length_E', d]; push_cast; omega

lemma abs_d_le (w : List Bool) : |d w| ≤ w.length := by
  have := count_two w; rw [d, abs_le]; omega

lemma W_snoc (c : Bool) (ts : List Bool) (b : Bool) : W c (ts ++ [b]) = E b (W c ts) := by
  rw [W, W, Wf_snoc]

/-- The complementary expansion. -/
lemma exists_compl {ts : List Bool} (h : 1 ≤ ts.length) : ∃ ts' : List Bool,
    ts'.length = ts.length ∧ (W true ts').length = (W true ts).length ∧
      d (W true ts') = - d (W true ts) := by
  obtain ⟨ts, b, rfl⟩ := (List.eq_nil_or_concat' ts).resolve_left (by rintro rfl; simp at h)
  refine ⟨ts ++ [!b], by simp, ?_, ?_⟩
  · rw [W_snoc, W_snoc, E_not', length_map]
  · rw [W_snoc, W_snoc, E_not', d_not]

/-- The next lengths of `W` and `CW` lie in `[2ℓ₋(i+1), 2ℓ₊(i+1)]`. -/
lemma next_mem {ts : List Bool} (h : 1 ≤ ts.length) :
    3 * ((W true ts).length : ℤ) + |d (W true ts)| ≤ 2 * lp (ts.length + 1) ∧
      2 * (lm (ts.length + 1) : ℤ) ≤ 3 * (W true ts).length - |d (W true ts)| := by
  have key : ∀ ts' : List Bool, ts'.length = ts.length →
      3 * ((W true ts').length : ℤ) + d (W true ts') ≤ 2 * lp (ts.length + 1) ∧
        2 * (lm (ts.length + 1) : ℤ) ≤ 3 * (W true ts').length + d (W true ts') := fun ts' e => by
    have h1 := le_lp (ts' ++ [true])
    have h2 := lm_le (ts' ++ [true])
    rw [length_append, length_singleton, e, W_snoc] at h1 h2
    have := two_len_E true (W true ts')
    constructor <;> omega
  obtain ⟨ts', e1, e2, e3⟩ := exists_compl h
  have a := key ts rfl
  have b := key ts' e1
  rw [e2, e3] at b
  constructor
  · rcases abs_cases (d (W true ts)) with h | h <;> rw [h.1] <;> omega
  · rcases abs_cases (d (W true ts)) with h | h <;> rw [h.1] <;> omega

/-- The extremes at `i + 1` are attained above some expansion at `i`. -/
lemma attain (i : ℕ) :
    (∃ ts : List Bool, ts.length = i ∧
      2 * (lp (i + 1) : ℤ) ≤ 3 * (W true ts).length + |d (W true ts)|) ∧
    ∃ ts : List Bool, ts.length = i ∧
      3 * ((W true ts).length : ℤ) - |d (W true ts)| ≤ 2 * lm (i + 1) := by
  constructor
  · obtain ⟨ts, h1, h2⟩ := lp_mem (i + 1)
    obtain ⟨ts, b, rfl⟩ := (List.eq_nil_or_concat' ts).resolve_left (by rintro rfl; simp at h1)
    rw [W_snoc] at h2
    have := two_len_E b (W true ts)
    exact ⟨ts, by simpa using h1, by have := le_abs_self (d (W true ts)); omega⟩
  · obtain ⟨ts, h1, h2⟩ := lm_mem (i + 1)
    obtain ⟨ts, b, rfl⟩ := (List.eq_nil_or_concat' ts).resolve_left (by rintro rfl; simp at h1)
    rw [W_snoc] at h2
    have := two_len_E b (W true ts)
    exact ⟨ts, by simpa using h1, by have := neg_abs_le (d (W true ts)); omega⟩

/-- `u_i`. -/
noncomputable def uu (i : ℕ) : ℝ := 2 * lp (i + 1) / lp i - 3
/-- `v_i`. -/
noncomputable def vu (i : ℕ) : ℝ := 3 - 2 * lm (i + 1) / lm i

lemma lp_pos (n : ℕ) : (0 : ℝ) < lp n := by exact_mod_cast one_le_lp n
lemma lm_pos (n : ℕ) : (0 : ℝ) < lm n := by exact_mod_cast one_le_lm n

/-- `ℓ₊(i+1) = ℓ₊(i)(3+u_i)/2`. -/
lemma lp_succ_eq (i : ℕ) : (lp (i + 1) : ℝ) = lp i * (3 + uu i) / 2 := by
  have := (lp_pos i).ne'; rw [uu]; field_simp; ring
/-- `ℓ₋(i+1) = ℓ₋(i)(3-v_i)/2`. -/
lemma lm_succ_eq (i : ℕ) : (lm (i + 1) : ℝ) = lm i * (3 - vu i) / 2 := by
  have := (lm_pos i).ne'; rw [vu]; field_simp; ring

/-- `u_i = max_W (|ω(W)| - 3(ℓ₊(i) - |W|))/ℓ₊(i)`. -/
theorem isGreatest_uu {i : ℕ} (hi : 1 ≤ i) : IsGreatest {r : ℝ | ∃ ts : List Bool, ts.length = i ∧
    r = ((|d (W true ts)| : ℤ) - 3 * ((lp i : ℝ) - (W true ts).length)) / lp i} (uu i) := by
  have h0 := lp_pos i
  have hub : ∀ ts : List Bool, ts.length = i →
      ((|d (W true ts)| : ℤ) - 3 * ((lp i : ℝ) - (W true ts).length)) / lp i ≤ uu i := fun ts h => by
    have := (next_mem (ts := ts) (by omega)).1
    rw [h] at this
    have h1 : (3 * (W true ts).length + ((|d (W true ts)| : ℤ) : ℝ)) ≤ 2 * lp (i + 1) := by
      exact_mod_cast this
    rw [div_le_iff₀ h0, uu, sub_mul, div_mul_cancel₀ _ h0.ne']; linarith
  refine ⟨?_, by rintro _ ⟨ts, h, rfl⟩; exact hub ts h⟩
  obtain ⟨ts, h1, h2⟩ := (attain i).1
  refine ⟨ts, h1, le_antisymm ?_ (hub ts h1)⟩
  have h3 : (2 * lp (i + 1) : ℝ) ≤ 3 * (W true ts).length + ((|d (W true ts)| : ℤ) : ℝ) := by
    exact_mod_cast h2
  rw [le_div_iff₀ h0, uu, sub_mul, div_mul_cancel₀ _ h0.ne']; linarith

/-- `v_i = max_W (|ω(W)| - 3(|W| - ℓ₋(i)))/ℓ₋(i)`. -/
theorem isGreatest_vu {i : ℕ} (hi : 1 ≤ i) : IsGreatest {r : ℝ | ∃ ts : List Bool, ts.length = i ∧
    r = ((|d (W true ts)| : ℤ) - 3 * (((W true ts).length : ℝ) - lm i)) / lm i} (vu i) := by
  have h0 := lm_pos i
  have hub : ∀ ts : List Bool, ts.length = i →
      ((|d (W true ts)| : ℤ) - 3 * (((W true ts).length : ℝ) - lm i)) / lm i ≤ vu i := fun ts h => by
    have := (next_mem (ts := ts) (by omega)).2
    rw [h] at this
    have h1 : (2 * lm (i + 1) : ℝ) ≤ 3 * (W true ts).length - ((|d (W true ts)| : ℤ) : ℝ) := by
      exact_mod_cast this
    rw [div_le_iff₀ h0, vu, sub_mul, div_mul_cancel₀ _ h0.ne']; linarith
  refine ⟨?_, by rintro _ ⟨ts, h, rfl⟩; exact hub ts h⟩
  obtain ⟨ts, h1, h2⟩ := (attain i).2
  refine ⟨ts, h1, le_antisymm ?_ (hub ts h1)⟩
  have h3 : (3 * (W true ts).length - ((|d (W true ts)| : ℤ) : ℝ)) ≤ 2 * lm (i + 1) := by
    exact_mod_cast h2
  rw [le_div_iff₀ h0, vu, sub_mul, div_mul_cancel₀ _ h0.ne']; linarith

theorem uu_mem {i : ℕ} (hi : 1 ≤ i) : 0 ≤ uu i ∧ uu i ≤ 1 := by
  have h0 := lp_pos i
  have h1 : (3 * lp i : ℝ) ≤ 2 * lp (i + 1) := by exact_mod_cast three_lp hi
  have h2 : (lp (i + 1) : ℝ) ≤ lp i * 2 := by
    have := lp_mul i 1; rw [lp_one] at this; exact_mod_cast this
  rw [uu]
  constructor
  · rw [sub_nonneg, le_div_iff₀ h0]; exact h1
  · rw [sub_le_iff_le_add, div_le_iff₀ h0]; linarith

theorem vu_mem {i : ℕ} (hi : 1 ≤ i) : 0 ≤ vu i ∧ vu i ≤ 1 := by
  have h0 := lm_pos i
  have h1 : (2 * lm (i + 1) : ℝ) ≤ 3 * lm i := by exact_mod_cast three_lm hi
  have h2 : (lm i : ℝ) ≤ lm (i + 1) := by exact_mod_cast lm_mono (Nat.le_succ i)
  rw [vu]
  constructor
  · rw [sub_nonneg, div_le_iff₀ h0]; exact h1
  · rw [sub_le_comm, le_div_iff₀ h0]; linarith

/-- Only expansions within `|ω|/3` of an extreme can make `u_i` or `v_i` positive. -/
lemma near_extreme {i : ℕ} {ts : List Bool} (_ : ts.length = i) :
    (0 < ((|d (W true ts)| : ℤ) - 3 * ((lp i : ℝ) - (W true ts).length)) / lp i ↔
      (lp i : ℝ) - (W true ts).length < ((|d (W true ts)| : ℤ) : ℝ) / 3) ∧
    (0 < ((|d (W true ts)| : ℤ) - 3 * (((W true ts).length : ℝ) - lm i)) / lm i ↔
      ((W true ts).length : ℝ) - lm i < ((|d (W true ts)| : ℤ) : ℝ) / 3) := by
  rw [div_pos_iff_of_pos_right (lp_pos i), div_pos_iff_of_pos_right (lm_pos i)]
  constructor <;> constructor <;> intro h <;> linarith

/-- `A_n = ∑_{1≤i<n} log((3+u_i)/(3-v_i))`. -/
noncomputable def An (n : ℕ) : ℝ := ∑ i ∈ Finset.Ico 1 n, Real.log ((3 + uu i) / (3 - vu i))

theorem An_eq {n : ℕ} (hn : 1 ≤ n) : An n = Real.log ((lp n : ℝ) / lm n) := by
  induction n, hn using Nat.le_induction with
  | base => simp [An, lp_one, lm_one]
  | succ n hn ih =>
    have h1 := uu_mem hn
    have h2 := vu_mem hn
    rw [An, Finset.sum_Ico_succ_top hn, ← An, ih, lp_succ_eq, lm_succ_eq,
      ← Real.log_mul (div_pos (lp_pos n) (lm_pos n)).ne'
        (div_pos (by linarith) (by linarith)).ne']
    congr 1
    have := (lm_pos n).ne'
    have : 3 - vu n ≠ 0 := by linarith
    field_simp

lemma exp_An {n : ℕ} (hn : 1 ≤ n) : Real.exp (-An n) = (lm n : ℝ) / lp n := by
  rw [An_eq hn, ← Real.log_inv, inv_div, Real.exp_log (div_pos (lm_pos n) (lp_pos n))]

/-- **(10.3).** -/
theorem sig_iff : Sig ↔ ¬ Summable fun k : ℕ => (2 : ℝ) ^ k * Real.exp (-An (2 ^ k)) := by
  rw [Sig, ← summable_condensed_iff_of_nonneg (fun n => by positivity)]
  · simp only [exp_An Nat.one_le_two_pow]
  · intro m n h0 hmn
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      refine le_trans ?_ ih
      have h1 : (2 * lm (n + 1) : ℝ) ≤ 3 * lm n := by exact_mod_cast three_lm (n := n) (by omega)
      have h2 : (3 * lp n : ℝ) ≤ 2 * lp (n + 1) := by exact_mod_cast three_lp (n := n) (by omega)
      rw [div_le_div_iff₀ (lp_pos _) (lp_pos _)]
      nlinarith [lp_pos n, lm_pos n, lp_pos (n + 1), lm_pos (n + 1)]

/-- `1/i + 1/(i log i)` is at most the increment of `log + log log`. -/
lemma incr {i : ℕ} (hi : 3 ≤ i) : 1 / (i : ℝ) + 1 / (i * Real.log i) ≤
    (Real.log i + Real.log (Real.log i)) -
      (Real.log ((i - 1 : ℕ) : ℝ) + Real.log (Real.log ((i - 1 : ℕ) : ℝ))) := by
  have h3 : (3 : ℝ) ≤ i := by exact_mod_cast hi
  have e : ((i - 1 : ℕ) : ℝ) = i - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [e]
  have a1 : 0 < Real.log ((i : ℝ) - 1) := Real.log_pos (by linarith)
  have a2 : 0 < Real.log i := Real.log_pos (by linarith)
  have b1 : 1 / (i : ℝ) ≤ Real.log i - Real.log ((i : ℝ) - 1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < ((i : ℝ) - 1) / i by
      apply div_pos <;> linarith)
    rw [Real.log_div (by linarith) (by linarith), sub_div, div_self (by linarith)] at this
    linarith
  have b2 : 1 / (i * Real.log i) ≤ Real.log (Real.log i) - Real.log (Real.log ((i : ℝ) - 1)) := by
    have := Real.log_le_sub_one_of_pos (div_pos a1 a2)
    rw [Real.log_div a1.ne' a2.ne'] at this
    have h4 : 1 / (i * Real.log i) ≤ 1 - Real.log ((i : ℝ) - 1) / Real.log i := by
      rw [one_sub_div a2.ne', ← div_div]
      exact div_le_div_of_nonneg_right b1 a2.le
    linarith
  linarith

/-- **Proposition 10.1(a), first sufficient condition.** -/
theorem sig_of_uv (h : ∀ᶠ i : ℕ in atTop, uu i + vu i ≤ 3 / i + 3 / (i * Real.log i)) : Sig := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 3))
  have hN3 : 3 ≤ N := (hN N le_rfl).2
  set G : ℕ → ℝ := fun n => Real.log n + Real.log (Real.log n)
  have hsq : Summable fun i : ℕ => 1 / (i : ℝ) ^ 2 := Real.summable_one_div_nat_pow.2 (by norm_num)
  have hterm : ∀ i ≥ N, Real.log ((3 + uu i) / (3 - vu i)) ≤ (G i - G (i - 1)) + 6 * (1 / (i : ℝ) ^ 2) := by
    intro i hi
    obtain ⟨h1, h2⟩ := hN i hi
    have u := uu_mem (i := i) (by omega)
    have v := vu_mem (i := i) (by omega)
    have h3 : (3 : ℝ) ≤ i := by exact_mod_cast h2
    have h5 : 1 ≤ Real.log i := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
    have h6 : 1 / ((i : ℝ) * Real.log i) ≤ 1 / i :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)
    have h7 : vu i ≤ 6 * (1 / i) := by
      have e1 : 3 / (i : ℝ) = 3 * (1 / i) := by ring
      have e2 : 3 / ((i : ℝ) * Real.log i) = 3 * (1 / (i * Real.log i)) := by ring
      rw [e1, e2] at h1; linarith
    have l1 : Real.log (1 + uu i / 3) ≤ uu i / 3 := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + uu i / 3 by linarith); linarith
    have l2 : -Real.log (1 - vu i / 3) ≤ vu i / 3 + (vu i / 3) ^ 2 * (3 / 2) := by
      have h8 : 0 < 1 - vu i / 3 := by linarith
      have := Real.log_le_sub_one_of_pos (inv_pos.2 h8)
      rw [Real.log_inv] at this
      refine this.trans ?_
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h8]
      nlinarith [mul_nonneg (sq_nonneg (vu i)) (by linarith : 0 ≤ 1 - vu i), sq_nonneg (vu i)]
    have l3 : Real.log ((3 + uu i) / (3 - vu i)) = Real.log (1 + uu i / 3) - Real.log (1 - vu i / 3) := by
      rw [← Real.log_div (by linarith) (by linarith)]; congr 1
      have : 3 - vu i ≠ 0 := by linarith
      have : 1 - vu i / 3 ≠ 0 := by linarith
      field_simp
    have l4 : (vu i / 3) ^ 2 * (3 / 2) ≤ 6 * (1 / (i : ℝ) ^ 2) := by
      have h9 : (vu i) ^ 2 ≤ (6 * (1 / (i : ℝ))) ^ 2 := pow_le_pow_left₀ v.1 h7 2
      have : (6 * (1 / (i : ℝ))) ^ 2 = 36 * (1 / (i : ℝ) ^ 2) := by ring
      nlinarith
    have l5 := incr h2
    have e1 : 3 / (i : ℝ) = 3 * (1 / i) := by ring
    have e2 : 3 / ((i : ℝ) * Real.log i) = 3 * (1 / (i * Real.log i)) := by ring
    rw [e1, e2] at h1
    simp only [G]
    rw [l3]
    linarith
  obtain ⟨S, hS⟩ : ∃ S, ∀ n, ∑ i ∈ Finset.range n, 6 * (1 / (i : ℝ) ^ 2) ≤ S :=
    ⟨_, fun n => (hsq.mul_left 6).sum_le_tsum _ fun i _ => by positivity⟩
  have hA : ∀ n ≥ N, An n ≤ An N + (G (n - 1) - G (N - 1)) + S := by
    intro n hn
    have : An n ≤ An N + (G (n - 1) - G (N - 1)) + ∑ i ∈ Finset.Ico N n, 6 * (1 / (i : ℝ) ^ 2) := by
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [An, Finset.sum_Ico_succ_top (by omega), ← An, Finset.sum_Ico_succ_top hn,
          Nat.add_sub_cancel]
        linarith [hterm n hn]
    have h2 : ∑ i ∈ Finset.Ico N n, 6 * (1 / (i : ℝ) ^ 2) ≤ ∑ i ∈ Finset.range n, 6 * (1 / (i : ℝ) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_range.2 (Finset.mem_Ico.1 hi).2)
        fun i _ _ => by positivity
    linarith [hS n]
  rw [sig_iff]
  intro hsum
  set K := An N - G (N - 1) + S with hK
  have hlow : ∀ k ≥ N, Real.exp (-K) / Real.log 2 * (1 / (k : ℝ)) ≤
      (2 : ℝ) ^ k * Real.exp (-An (2 ^ k)) := by
    intro k hk
    have h1 : N ≤ 2 ^ k := hk.trans Nat.lt_two_pow_self.le
    have h2 := hA _ h1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : G (2 ^ k - 1) ≤ Real.log (2 ^ k) + Real.log (k * Real.log 2) := by
      have a0 : (((2 ^ k - 1 : ℕ)) : ℝ) = 2 ^ k - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
      have a1 : (3 : ℝ) ≤ 2 ^ k := by exact_mod_cast hN3.trans h1
      have a2 : Real.log ((2 : ℝ) ^ k - 1) ≤ Real.log (2 ^ k) := Real.log_le_log (by linarith) (by linarith)
      simp only [G]
      rw [a0]
      refine add_le_add a2 (Real.log_le_log (Real.log_pos (by linarith)) ?_)
      rwa [← Real.log_pow]
    have h4 : -K - (Real.log (2 ^ k) + Real.log (k * Real.log 2)) ≤ -An (2 ^ k) := by
      rw [hK]; linarith
    calc _ = (2 : ℝ) ^ k * Real.exp (-K - (Real.log (2 ^ k) + Real.log (k * Real.log 2))) := by
          rw [Real.exp_sub, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
          field_simp
      _ ≤ _ := by gcongr
  have h1 : Summable fun k : ℕ => Real.exp (-K) / Real.log 2 * (1 / (k : ℝ)) := by
    refine Summable.of_norm_bounded_eventually_nat hsum ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.norm_of_nonneg (by positivity)]; exact hlow k hk
  have hne : Real.exp (-K) / Real.log 2 ≠ 0 :=
    (div_pos (Real.exp_pos _) (Real.log_pos (by norm_num))).ne'
  exact Real.not_summable_one_div_natCast ((summable_mul_left_iff hne).1 h1)

/-- **Proposition 10.1(a), second sufficient condition**: a discrepancy bound for all expansions. -/
theorem sig_of_disc (h : ∀ᶠ i : ℕ in atTop, ∀ ts : List Bool, ts.length = i →
    ((|d (W true ts)| : ℤ) : ℝ) / (W true ts).length ≤ 3 / (2 * i) + 3 / (2 * i * Real.log i)) :
    Sig := by
  refine sig_of_uv ?_
  filter_upwards [h, eventually_ge_atTop 3] with i hi h3
  have h3' : (3 : ℝ) ≤ i := by exact_mod_cast h3
  have h5 : 1 ≤ Real.log i := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  set ε := 3 / (2 * (i : ℝ)) + 3 / (2 * i * Real.log i) with hε
  have hε3 : ε ≤ 3 := by
    have a1 : 3 / (2 * (i : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have a2 : 3 / (2 * (i : ℝ) * Real.log i) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hd : ∀ ts : List Bool, ts.length = i →
      ((|d (W true ts)| : ℤ) : ℝ) ≤ ε * (W true ts).length := fun ts e => by
    have hpos : (0 : ℝ) < (W true ts).length := by
      exact_mod_cast (one_le_lm _).trans (lm_le ts)
    exact (div_le_iff₀ hpos).1 (hi ts e)
  have hu : uu i ≤ ε := by
    obtain ⟨ts, e, h1⟩ := (isGreatest_uu (i := i) (by omega)).1
    have h2 : ((W true ts).length : ℝ) ≤ lp i := by exact_mod_cast e ▸ le_lp ts
    have hε0 : 0 ≤ ε := by positivity
    rw [h1, div_le_iff₀ (lp_pos i)]
    nlinarith [hd ts e, mul_nonneg (sub_nonneg.2 h2) (by linarith : 0 ≤ ε + 3)]
  have hv : vu i ≤ ε := by
    obtain ⟨ts, e, h1⟩ := (isGreatest_vu (i := i) (by omega)).1
    have h2 : (lm i : ℝ) ≤ (W true ts).length := by exact_mod_cast e ▸ lm_le ts
    rw [h1, div_le_iff₀ (lm_pos i)]
    nlinarith [hd ts e, mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hε3)]
  have : 3 / (i : ℝ) + 3 / (i * Real.log i) = ε + ε := by rw [hε]; field_simp; ring
  linarith

end Ray
end DZ
end Kol
