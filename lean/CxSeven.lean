import CxSix
import FinStay

/-! complexity-exponent, Corollary 7, from the growth of the first differences in [PL]. -/
namespace Kol.CX
open Filter Topology Function
variable {c s : ℝ}

/-- First differences of order n^s add up to order n^{1+s}. -/
lemma add_up {f : ℕ → ℕ} (c0 : 0 < c) (s0 : 0 ≤ s)
    (h : ∀ᶠ n : ℕ in atTop, c*(n : ℝ)^s ≤ (f (n+1) : ℝ)-f n) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n : ℕ in atTop, c'*(n : ℝ)^(1+s) ≤ f n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨c/2*(1/4)^s,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*N+4)] with n hn
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have q1 : (n : ℝ)/4 ≤ (n/2 : ℕ) := by
    rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (show n ≤ n/2*4 by omega)
  have st : ∀ d : ℕ, d*(c*((n : ℝ)/4)^s) ≤ (f (n/2+d) : ℝ)-f (n/2) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := hN (n/2+d) (by omega)
      have h2 : c*((n : ℝ)/4)^s ≤ c*((n/2+d : ℕ) : ℝ)^s :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (q1.trans (Nat.cast_le.2 (Nat.le_add_right _ _))) s0) c0.le
      rw [Nat.add_assoc] at h1
      rw [Nat.cast_succ,add_one_mul]; linarith
  have h1 := st (n-n/2)
  rw [show n/2+(n-n/2) = n by omega] at h1
  have h2 : (n : ℝ)/2 ≤ (n-n/2 : ℕ) := by
    rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (show n ≤ (n-n/2)*2 by omega)
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ c*((n : ℝ)/4)^s by positivity)
  have h4 : (0 : ℝ) ≤ f (n/2) := Nat.cast_nonneg _
  have e : c/2*(1/4)^s*(n : ℝ)^(1+s) = (n : ℝ)/2*(c*((n : ℝ)/4)^s) := by
    rw [Real.rpow_add n0,Real.rpow_one,show (n : ℝ)/4 = 1/4*n by ring,
      Real.mul_rpow (by norm_num) n0.le]; ring
  rw [e]; linarith

/-- Corollary 7. The input (In8), [PL, Theorem A and §2(b)], is the hypothesis `inp`: if K is not
morphic, the first differences of p_K are at least c·n^{1/p}, with p the length of a cycle that
contains a complement-invariant member. -/
theorem corollary_seven (fin : Finite (FS.Ms FC.Yh))
    (inp : ¬ PL.Morphic k → ∃ A : FS.Ms FC.Yh, FS.flip A.1 = A.1 ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, c*(n : ℝ)^(1/(minimalPeriod (FS.step fin) A : ℝ)) ≤ (pc (n+1) : ℝ)-pc n) :
    PL.Morphic k ∨ ∃ A : FS.Ms FC.Yh, FS.flip A.1 = A.1 ∧
      0 < 1/(minimalPeriod (FS.step fin) A : ℝ) ∧ 1/(minimalPeriod (FS.step fin) A : ℝ) ≤ dK := by
  by_cases m : PL.Morphic k
  · exact Or.inl m
  obtain ⟨A,hA,c,c0,h⟩ := inp m
  have p : 0 < minimalPeriod (FS.step fin) A :=
    minimalPeriod_pos_of_mem_periodicPts
      ((FS.step fin).injective.mem_periodicPts A)
  have p' : (0 : ℝ) < 1/(minimalPeriod (FS.step fin) A : ℝ) := by positivity
  refine Or.inr ⟨A,hA,p',?_⟩
  obtain ⟨c',c1,h'⟩ := add_up c0 p'.le h
  linarith [exponent_ge c1 h']
end Kol.CX
#print axioms Kol.CX.corollary_seven
