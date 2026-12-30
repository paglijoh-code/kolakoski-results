import CcCube
import KolakoskiCore.FitErrorThm2

/-!
# The fit error without the hypothesis that K has no cubes

`Kol.Cc.cubeFree` proves that hypothesis, so only the two inputs of Cassaigne and Henry remain.
-/

namespace Kol.FER

open Kol Kol.NAT Finset Filter Real Topology

/-- The finite lemma of Section 2, without a hypothesis from the literature. -/
theorem finite_lemma_K {n H : ℕ} (hn : 16 ≤ n)
    (hnc : ∀ a b, a < U n H → b < U n H → win n a = win n b → a.bodd = b.bodd) :
    OnePhase n ∨
      ((H - 2) * (n / 8) ≤ 2 * (Ew n (U n (H - 1))).card ∧
        (Ew n (U n (H - 1))).card ≤ (Ew n (U n H)).card) :=
  finite_lemma Kol.Cc.cubeFree hn hnc

/-- Theorem 1, (2). -/
theorem thm1_K (hCx : CHComplexity) (hCH : CHDensity) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : ℕ → ℝ, VN N f ≤ logb 2 N ^ (0.99 : ℝ) →
      (tN N : ℝ) * Metric.infDist (3 / 2) (Isec N (tN N) f) ≤ RN N f :=
  thm1 Kol.Cc.cubeFree hCx hCH

/-- Theorem 1 for the lines through 0. -/
theorem thm1_slope_K (hCx : CHComplexity) (hCH : CHDensity) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ b : ℝ, (tN N : ℝ) * |b - 3 / 2| ≤ RN N (fun x => b * x) :=
  thm1_slope Kol.Cc.cubeFree hCx hCH

/-- Theorem 2. -/
theorem thm2_K (hCx : CHComplexity) (hCH : CHDensity) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ b : ℝ,
      (∀ p ≤ tN N, ∀ q ≤ tN N, ((RG.D p - RG.D q : ℤ) : ℝ) / 4 ≤ RN N (fun x => b * x)) ∧
        logb 2 (logb 2 (tN N)) / 24600 < RN N (fun x => b * x) :=
  thm2 Kol.Cc.cubeFree hCx hCH

/-- The bounds for the balance. -/
theorem balance_K (hCx : CHComplexity) (hCH : CHDensity) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (tN N : ℝ) * |qN N - 1 / 2| / 2 ≤ AN N ∧
      ∀ p ≤ tN N, ∀ q ≤ tN N, ((RG.D p - RG.D q : ℤ) : ℝ) / 8 ≤ AN N :=
  balance Kol.Cc.cubeFree hCx hCH

end Kol.FER

#print axioms Kol.FER.finite_lemma_K
#print axioms Kol.FER.thm1_K
#print axioms Kol.FER.thm1_slope_K
#print axioms Kol.FER.thm2_K
#print axioms Kol.FER.balance_K
