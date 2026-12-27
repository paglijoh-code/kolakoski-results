import MorIff
import RunsLaw

/-! column-match-runs: e_t → 0 would exclude a morphic K. -/
namespace Kol.Mor
open Filter Topology

theorem runs_not_morphic (h : Tendsto Runs.e atTop (𝓝 0)) : ¬ PL.Morphic k :=
  fun m => Runs.finite_histories (columns_iff.1 m) h

end Kol.Mor
#print axioms Kol.Mor.runs_not_morphic
