import SrDelta
import SrMeanB
import DensityRun.Main

/-! short-returns, (6.1), with the density search of density-bound. -/
namespace Kol.Sr

/-- **(6.1)**: δ < 3.48·10⁻¹⁰. -/
theorem delta_small : dl < 348/1000000000000 :=
  delta_of_thmA DS.thmA_pos DS.thmA_neg

#print axioms delta_small
