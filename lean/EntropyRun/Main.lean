import KolakoskiCore.EntropyMain
import EntropyRun.Search
import DensityRun.Main

/-!
# `entropy/entropy-bound`, with no hypothesis

The density-bound search (`DensityRun`) gives Inputs A and B; the entropy search (`EntropyRun.Search`)
gives Lemma 1. Both use `native_decide`; like them, this is not a default target.

A `Sample k r n` is a residue class mod 18 of depths in `[k, 2k)`: the depths `dep r n j`, `j < n`.
`Y ob r n i` is the observation string of the site `i` and `law ob r n A` its law for a uniform site
of `A`. `ob j` is any function of the cut that determines its 18-bit label.
-/

namespace Kol.EK
open Kol Finset Filter Topology

local notation "J" => BDK.J

lemma hx_weighted : (9.87 : ℝ) ≤ EB.E 1.49997 1.50008 (3650 : ℕ) := by
  have := EB.E_main_bounds.1.le
  push_cast; refine le_trans ?_ this; norm_num

lemma hx_unweighted : (9.523 : ℝ) ≤ EB.E 1.49997 1.50008 (5926 : ℕ) := by
  have := EB.E_unweighted_bounds.1.le
  push_cast; refine le_trans ?_ this; norm_num

/-- **Theorem 1 of entropy-bound**: (1), (2) and the adaptive form (3). -/
theorem entropy_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (k N r n : ℕ), 4 ^ k ≤ N → Sample k r n →
    ∀ {β : Type} [Fintype β] [DecidableEq β] (ob : ℕ → ℕ → β),
    (∀ j < n, ∀ c c', ob j c = ob j c' → keyK 18 c = keyK 18 c') →
    (∑ y, law ob r n (range N) y ^ 3 ≤ C * (2 : ℝ) ^ (-(2 * 9.87 * n) : ℝ)) ∧
    (∀ (u : ℝ) (F : Finset (Fin n → β)), (F.card : ℝ) ≤ 2 ^ (u * n) →
      ∑ y ∈ F, law ob r n (range N) y ≤
        C ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3) * (9.87 - u) * n)) ∧
    (∀ (u : ℝ) (q : ℕ → ℕ → β → ℝ), (∀ j < n, ∀ e f, 0 ≤ q j e f) →
      (∀ j < n, ∀ e, ∑ f, q j e f ≤ 1) →
      (((range N).filter fun i =>
        (∀ j < n, 0 < q j (J^[dep r n j + 18] i) (ob j (J^[dep r n j] i))) ∧
        ∑ j ∈ range n, -Real.logb 2 (q j (J^[dep r n j + 18] i) (ob j (J^[dep r n j] i))) ≤
          u * n).card : ℝ) / N ≤ C ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3) * (9.87 - u) * n)) :=
  theorem1 DS.thmA_pos DS.thmA_neg (FL_weighted EN.weighted_run) hx_weighted

/-- **The entropy bound**, for all sites below `N` (`A = range N`, where the logarithm is `0`) and for
every selected subpopulation `A`. -/
theorem entropy_bound_shannon : ∃ C : ℝ, ∀ (k N r n : ℕ), 4 ^ k ≤ N → Sample k r n →
    ∀ {β : Type} [Fintype β] [DecidableEq β] (ob : ℕ → ℕ → β),
    (∀ j < n, ∀ c c', ob j c = ob j c' → keyK 18 c = keyK 18 c') →
    ∀ A ⊆ range N, A.Nonempty →
    9.87 * n - 3 / 2 * Real.logb 2 (1 / ((A.card : ℝ) / N)) - C ≤ renyi3 (law ob r n A) ∧
    renyi3 (law ob r n A) ≤ shannon (law ob r n A) :=
  entropy_ge DS.thmA_pos DS.thmA_neg (FL_weighted EN.weighted_run) hx_weighted

/-- **The empirical-histogram corollary.** -/
theorem entropy_bound_histogram : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k N r n : ℕ), 4 ^ k ≤ N → Sample k r n →
    ∀ {β : Type} [Fintype β] [DecidableEq β] (ob : ℕ → ℕ → β),
    (∀ j < n, ∀ c c', ob j c = ob j c' → keyK 18 c = keyK 18 c') → ∀ u : ℝ,
    (((range N).filter fun i => TypeClass.empEntropy (Y ob r n i) ≤ u).card : ℝ) / N ≤
      C * ((n : ℝ) + 1) ^ Fintype.card β * ((2 : ℝ) ^ ((2 / 3) * (u - 9.87))) ^ n :=
  histogram DS.thmA_pos DS.thmA_neg (FL_weighted EN.weighted_run) hx_weighted

/-- **§5.1**: the unweighted lemma (4a) alone gives `9.523` bits for 21-bit labels. -/
theorem entropy_bound_unweighted : ∃ C : ℝ, ∀ (k N r n : ℕ), 4 ^ k ≤ N → Sample k r n →
    ∀ {β : Type} [Fintype β] [DecidableEq β] (ob : ℕ → ℕ → β),
    (∀ j < n, ∀ c c', ob j c = ob j c' → keyK 21 c = keyK 21 c') →
    ∀ A ⊆ range N, A.Nonempty →
    9.523 * n - 3 / 2 * Real.logb 2 (1 / ((A.card : ℝ) / N)) - C ≤ renyi3 (law ob r n A) ∧
    renyi3 (law ob r n A) ≤ shannon (law ob r n A) :=
  entropy_ge DS.thmA_pos DS.thmA_neg (FL_unweighted EN.unweighted_run) hx_unweighted

end Kol.EK
