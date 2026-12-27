import ParityLoss
import KolakoskiCore.BlockDiscLemma2

/-! parity-trimming, the growth gap from a block discrepancy bound. -/
namespace Kol.Pairs
open Kol.RO Kol.FC Kol.MR Filter

lemma sum_diff {u v : ℕ} (h : u ≤ v) :
    2*((P v : ℝ)-P u) = 3*((v : ℝ)-u)+((d (seg u v) : ℤ) : ℝ) := by
  have e := P_eq_add h
  rw [valsum_eq,length_seg] at e
  have f := BD.d_eq (seg u v)
  rw [length_seg] at f
  have e : (P v : ℝ) = P u+((v-u : ℕ)+(seg u v).count true) := by exact_mod_cast e
  have f : ((d (seg u v) : ℤ) : ℝ) = 2*((seg u v).count true : ℝ)-((v-u : ℕ) : ℝ) := by
    exact_mod_cast f
  rw [Nat.cast_sub h] at e f
  linarith

/-- A discrepancy bound with slope s and constant C gives the band 3/2 ± t for t > s/2. -/
theorem sums_of_disc {s C t : ℝ} (st : s < 2*t)
    (h : ∀ u v : ℕ, u ≤ v → |((d (seg u v) : ℤ) : ℝ)| ≤ s*((v : ℝ)-u)+C)
    {N : ℕ} (hN : C ≤ (2*t-s)*N) : Sums (3/2-t) (3/2+t) := by
  refine ⟨N,fun x n hn => ?_⟩
  have a := h x (x+n) (Nat.le_add_right x n)
  have e := sum_diff (Nat.le_add_right x n)
  rw [abs_le] at a
  push_cast at a e
  have : (2*t-s)*N ≤ (2*t-s)*n :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by linarith)
  constructor <;> nlinarith [a.1,a.2]

/-- The logarithmic ratio exceeds 1 - 2t/((3/2-t)·(2/5)). -/
lemma log_ratio {t e : ℝ} (t0 : 0 < t) (t1 : t < 1/100) (he : 2*t ≤ e*(3/2-t)*(2/5)) :
    1-e < Real.log (3/2-t)/Real.log (3/2+t) := by
  have a0 : 0 < 3/2-t := by linarith
  have b0 : 0 < 3/2+t := by linarith
  have lb : 2/5 < Real.log (3/2+t) := by
    have h1 : Real.log (3/2+t) ≥ Real.log (3/2) := Real.log_le_log (by norm_num) (by linarith)
    have h2 : (2/5 : ℝ) < Real.log (3/2) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have e1 := Real.exp_one_lt_d9
      have p : (Real.exp (2/5))^5 < (3/2 : ℝ)^5 := by
        rw [← Real.exp_nat_mul,show ((5 : ℕ) : ℝ)*(2/5) = 1+1 by norm_num,Real.exp_add]
        have := Real.exp_pos 1
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) p
    linarith
  have r : Real.log (3/2+t)-Real.log (3/2-t) < 2*t/(3/2-t) := by
    rw [← Real.log_div b0.ne' a0.ne']
    have := Real.log_lt_sub_one_of_pos (div_pos b0 a0) (by
      intro h; rw [div_eq_one_iff_eq a0.ne'] at h; linarith)
    have e : (3/2+t)/(3/2-t)-1 = 2*t/(3/2-t) := by
      rw [div_sub_one a0.ne']; congr 1; ring
    linarith
  rw [lt_div_iff₀ (by linarith)]
  have h : 2*t/(3/2-t) ≤ e*(2/5) := by rw [div_le_iff₀ a0]; linarith
  have e0 : 0 < e := by
    by_contra! n
    have : e*(3/2-t)*(2/5) ≤ 0 := by nlinarith
    linarith
  nlinarith

/-- Either E vanishes eventually or E(n)/n^α is unbounded along large n. -/
theorem growth_gap {a b α : ℝ} (ha : 1 < a) (ab : a ≤ b) (hs : Sums a b) (h0 : 0 ≤ α)
    (hl : α < Real.log a/Real.log b) : (∃ n₀, ∀ n ≥ n₀, EP n = 0) ∨
      ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, C*(n : ℝ)^α < EP n := by
  by_contra! h
  obtain ⟨no,C,N,h⟩ := h
  have big : (fun n : ℕ => (EP n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)^α := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
    exact h n hn
  have q : PowerLaw ↔ ∃ n₀, ∀ n ≥ n₀, EP n = 0 := parity_equivalence.out 1 4
  obtain ⟨n₀,z⟩ := q.mp ⟨a,b,α,ha,ab,hs,h0,hl,big⟩
  obtain ⟨n,hn,g⟩ := no n₀
  exact g (z n hn)

/-- The published constants, from the smooth word bound. -/
theorem gap_of_disc (h : ∀ u v : ℕ, u ≤ v →
      |((d (seg u v) : ℤ) : ℝ)| ≤ 100/10^6*((v : ℝ)-u)+2769) :
    Sums 1.499945 1.500055 ∧ 0.9998 < Real.log 1.499945/Real.log 1.500055 ∧
    ((∃ n₀, ∀ n ≥ n₀, EP n = 0) ∨
      ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, C*(n : ℝ)^(0.9998 : ℝ) < EP n) := by
  have s := sums_of_disc (t := 0.000055) (by norm_num) h (N := 277000000) (by norm_num)
  have l := log_ratio (t := 0.000055) (e := 0.0002) (by norm_num) (by norm_num) (by norm_num)
  norm_num at s l
  have s' : Sums 1.499945 1.500055 := by norm_num; exact s
  have l' : (0.9998 : ℝ) < Real.log 1.499945/Real.log 1.500055 := by norm_num; exact l
  exact ⟨s',l',growth_gap (by norm_num) (by norm_num) s' (by norm_num) l'⟩

/-- The exponent 0.9997 follows from the weaker completed bound. -/
theorem gap_weak {C : ℝ} (h : ∀ u v : ℕ, u ≤ v →
      |((d (seg u v) : ℤ) : ℝ)| ≤ 150/10^6*((v : ℝ)-u)+C) :
    (∃ n₀, ∀ n ≥ n₀, EP n = 0) ∨
      ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, C*(n : ℝ)^(0.9997 : ℝ) < EP n := by
  obtain ⟨N,hN⟩ := exists_nat_ge (C/(2*0.00008-150/10^6))
  have s := sums_of_disc (t := 0.00008) (by norm_num) h (N := N)
    (by rw [div_le_iff₀ (by norm_num)] at hN; linarith)
  have l := log_ratio (t := 0.00008) (e := 0.0003) (by norm_num) (by norm_num) (by norm_num)
  exact growth_gap (by norm_num) (by norm_num) s (by norm_num) (by linarith)

#print axioms gap_of_disc
#print axioms gap_weak
end Kol.Pairs
