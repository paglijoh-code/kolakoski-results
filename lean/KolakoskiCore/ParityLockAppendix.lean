import Foundations

/-!
# parity-lock-morphicity, Appendix A (iii): the ratio-limit lemma

The note's lemma: if `A` is a nonnegative integer matrix, `u j = yᵀ A^j c > 0` for all `j` and
`u (j+1) / u j → L`, then `L` is an eigenvalue of `A`, hence an algebraic integer. The note proves
it with Cramer's rule, Cauchy–Hadamard and Vivanti–Pringsheim; here it follows from
Cayley–Hamilton (`Matrix.isIntegral_of_tendsto_ratio`, Foundations library). Nonnegativity is not
needed, only `u j ≠ 0`.

The note's conclusion: the limit `1 + ρ` with `ρ ∈ [1/3, 2/3]` is not an integer, so `ρ` is not
rational.
-/

open Filter Topology Matrix

namespace Kol.PL

/-- **Appendix A (iii), the lemma.** A ratio limit of `yᵀ A^j c` is a root of the characteristic
polynomial of `A`, hence an algebraic integer. -/
theorem appA_ratio_limit {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (y c : n → ℤ)
    {L : ℝ} (hu : ∀ j, y ⬝ᵥ (A ^ j) *ᵥ c ≠ 0)
    (hlim : Tendsto (fun j => ((y ⬝ᵥ (A ^ (j + 1)) *ᵥ c : ℤ) : ℝ) / (y ⬝ᵥ (A ^ j) *ᵥ c : ℤ))
      atTop (𝓝 L)) :
    Polynomial.aeval L A.charpoly = 0 ∧ IsIntegral ℤ L :=
  Matrix.isIntegral_of_tendsto_ratio A y c hu hlim

/-- **Appendix A (iii), the conclusion.** The ratios `L_{k+1}/L_k = 1 + ρ_k` of `L_k = yᵀ A^k c`
cannot converge to `1 + ρ` with `ρ` rational and `1/3 ≤ ρ ≤ 2/3`. -/
theorem appA_no_rational_density {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ)
    (y c : n → ℤ) (hu : ∀ j, y ⬝ᵥ (A ^ j) *ᵥ c ≠ 0) {ρ : ℚ} (h1 : 1 / 3 ≤ ρ) (h2 : ρ ≤ 2 / 3) :
    ¬ Tendsto (fun j => ((y ⬝ᵥ (A ^ (j + 1)) *ᵥ c : ℤ) : ℝ) / (y ⬝ᵥ (A ^ j) *ᵥ c : ℤ))
      atTop (𝓝 ((1 + ρ : ℚ) : ℝ)) := by
  refine Matrix.not_tendsto_ratio_rat A y c hu fun z hz => ?_
  have h3 : (1 : ℚ) < z := by linarith
  have h4 : (z : ℚ) < 2 := by linarith
  have h5 : (1 : ℤ) < z := by exact_mod_cast h3
  have h6 : z < 2 := by exact_mod_cast h4
  omega

end Kol.PL
