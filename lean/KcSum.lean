import Mathlib

/-! `results/measures/keane-criteria`, Appendix A.2, Step 1: the summation argument for a
nonincreasing sequence `G` with `G(km) ≤ q·G(⌈αm⌉) + error`, `q < α/k`. -/
namespace Kol.Kc
open Finset

lemma ceil_sum {G : ℕ → ℝ} (hG : Antitone G) {α : ℝ} (a0 : 0 < α) (a1 : α ≤ 1) (M : ℕ) :
    α*∑ m ∈ range M, G ⌈α*(m+1:ℕ)⌉₊ ≤
      ∑ j ∈ range ⌈α*M⌉₊, G (j+1)-(⌈α*M⌉₊-α*M)*G ⌈α*M⌉₊ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ,mul_add]
    have e : α*((M+1:ℕ):ℝ) = α*M+α := by push_cast; ring
    have x0 : 0 ≤ α*M := by positivity
    rw [e]
    have l1 : ⌈α*M⌉₊ ≤ ⌈α*M+α⌉₊ := Nat.ceil_mono (by linarith)
    have l2 : ⌈α*M+α⌉₊ ≤ ⌈α*M⌉₊+1 := by
      rw [← Nat.ceil_add_one x0]; exact Nat.ceil_mono (by linarith)
    have l3 := Nat.le_ceil (α*M)
    generalize ⌈α*M⌉₊ = J at *
    generalize ⌈α*M+α⌉₊ = J' at *
    obtain rfl | rfl : J' = J ∨ J' = J+1 := by omega
    · linarith
    · have cJ : ((J+1:ℕ):ℝ) = J+1 := Nat.cast_succ J
      rw [sum_range_succ,cJ]
      have := mul_le_mul_of_nonneg_left (hG (Nat.le_succ J)) (sub_nonneg.2 l3)
      simp only [Nat.succ_eq_add_one] at this
      have r : ∑ j ∈ range J, G (j+1)+G (J+1)-((J:ℝ)+1-(α*M+α))*G (J+1) =
          ∑ j ∈ range J, G (j+1)-(J-α*M)*G (J+1)+α*G (J+1) := by ring
      rw [r]; linarith

lemma block_sum {G : ℕ → ℝ} (hG : Antitone G) (k M : ℕ) :
    ∑ n ∈ range (k*M), G n ≤ ∑ m ∈ range M, k*G (k*m) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [mul_add,mul_one,sum_range_add,sum_range_succ]
    refine add_le_add ih ?_
    calc _ ≤ ∑ _i ∈ range k, G (k*M) := sum_le_sum fun i _ => hG (Nat.le_add_right _ _)
      _ = _ := by simp

/-- **Step 1**, with an error term and a bound which depends only on the constants. -/
theorem sum_bound {k m₀ : ℕ} {α q A B ρ : ℝ} (hk : 2 ≤ k) (a0 : 0 < α) (a1 : α ≤ 1) (q0 : 0 ≤ q)
    (hq : q < α/k) (hA : 0 ≤ A) (hB : 0 ≤ B) (r0 : 0 ≤ ρ) (r1 : ρ < 1) :
    ∃ C : ℝ, ∀ G : ℕ → ℝ, Antitone G → (∀ n, 0 ≤ G n) → G 0 ≤ A →
      (∀ m ≥ m₀, G (k*m) ≤ q*G ⌈α*m⌉₊+B*ρ^m) → ∀ N, ∑ n ∈ range N, G n ≤ C := by
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have t : k*q/α < 1 := by
    rw [lt_div_iff₀ k0] at hq
    rw [div_lt_one a0]; linarith
  refine ⟨(k*q*A+k*(B*(1-ρ)⁻¹)+k*(m₀*A))/(1-k*q/α),fun G hG p g0 h N => ?_⟩
  have ex N : ∑ n ∈ range N, G n ≤ ∑ n ∈ range (k*N), G n :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_mul_of_pos_left _ (by omega)))
      fun _ _ _ => p _
  refine (ex N).trans ?_
  rw [le_div_iff₀ (by linarith)]
  set Y := ∑ n ∈ range (k*N), G n
  have b1 : Y ≤ ∑ m ∈ range N, k*(q*G ⌈α*m⌉₊+B*ρ^m+if m < m₀ then A else 0) := by
    refine (block_sum hG k N).trans (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ k0.le)
    split_ifs with c
    · have : 0 ≤ q*G ⌈α*m⌉₊ := mul_nonneg q0 (p _)
      have : 0 ≤ B*ρ^m := by positivity
      linarith [hG (Nat.zero_le (k*m))]
    · linarith [h m (not_lt.1 c)]
  have b2 : ∑ m ∈ range N, ρ^m ≤ (1-ρ)⁻¹ := by
    rw [← tsum_geometric_of_lt_one r0 r1]
    exact (summable_geometric_of_lt_one r0 r1).sum_le_tsum _ fun _ _ => by positivity
  have b3 : ∑ m ∈ range N, (if m < m₀ then A else 0) ≤ m₀*A := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hA
    have : (range N).filter (· < m₀) ⊆ range m₀ := fun m hm => mem_range.2 (mem_filter.1 hm).2
    exact_mod_cast (card_le_card this).trans_eq (card_range _)
  have b4 : ∑ m ∈ range N, G ⌈α*m⌉₊ ≤ A+Y/α := by
    cases N with
    | zero => simp only [range_zero,sum_empty]; have : 0 ≤ Y := sum_nonneg fun _ _ => p _; positivity
    | succ N =>
      rw [sum_range_succ']
      have c := ceil_sum hG a0 a1 N
      have l3 := Nat.le_ceil (α*N)
      have l4 : ⌈α*N⌉₊ ≤ N := Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg _) a1)
      have d : ∑ j ∈ range ⌈α*N⌉₊, G (j+1) ≤ Y := by
        have := sum_range_succ' G ⌈α*N⌉₊
        have e : ∑ n ∈ range (⌈α*N⌉₊+1), G n ≤ Y := sum_le_sum_of_subset_of_nonneg
          (range_mono (by nlinarith)) fun _ _ _ => p _
        linarith [p 0]
      have e : 0 ≤ (⌈α*N⌉₊-α*N)*G ⌈α*N⌉₊ := mul_nonneg (by linarith) (p _)
      have f : ∑ m ∈ range N, G ⌈α*(m+1:ℕ)⌉₊ ≤ Y/α := by
        rw [le_div_iff₀ a0]; linarith
      simp only [Nat.cast_zero,mul_zero,Nat.ceil_zero]
      linarith
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at b1
  have b5 := mul_le_mul_of_nonneg_left b2 hB
  have b6 := mul_le_mul_of_nonneg_left b4 q0
  have b7 := b1.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add b6 b5) b3) k0.le)
  have : k*(q*(A+Y/α)+B*(1-ρ)⁻¹+m₀*A) = k*q*A+k*(B*(1-ρ)⁻¹)+k*(m₀*A)+Y*(k*q/α) := by ring
  rw [this] at b7
  linarith

end Kol.Kc
