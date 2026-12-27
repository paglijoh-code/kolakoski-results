import KolakoskiCore.BlockDiscMain
import DensityRun.Main

/-!
# `density/block-discrepancy`, with no hypothesis

The two density-bound searches (`DensityRun`, `native_decide`, hours of CPU) discharge the
hypotheses of `KolakoskiCore/BlockDiscMain.lean`. Like `DensityRun`, this is not a default target.
-/

namespace Kol.BDK

open Filter Topology

/-- **Theorem A of block-discrepancy.** If `(0, N]` is cut into `m N = o(N)` consecutive blocks in
any way, `limsup_N (1/N) Σ_I |#₂(I) − #₁(I)| ≤ 84.81·10⁻⁶`. -/
theorem block_discrepancy (c : ℕ → ℕ → ℕ) (m : ℕ → ℕ) (hc : ∀ N, Monotone (c N))
    (hN : ∀ N, c N (m N) = N) (hm : Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0)) :
    limsup (fun N : ℕ => total (c N) (m N) / N) atTop ≤ 84.81 / 10 ^ 6 :=
  theoremA DS.thmA_pos DS.thmA_neg c m hc hN hm

/-- **Lemma 3 of block-discrepancy**, for every interval. -/
theorem every_block : ∃ C : ℝ, ∀ u v : ℕ, u ≤ v →
    |((d (seg u v) : ℤ) : ℝ)| ≤ 150 / 10 ^ 6 * ((v : ℝ) - u) + C :=
  lemma3 DS.thmA_pos DS.thmA_neg

end Kol.BDK
