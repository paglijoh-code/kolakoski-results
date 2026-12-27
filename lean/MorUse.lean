import MorIff
import LlOne
import SimMain

/-! "K is not morphic" in limit-laws, Proposition 6(a), and simultaneous-losses. -/
namespace Kol.Mor
open List Set Filter Topology Kol.TT Kol.TZ Kol.FG Kol.DZ
open Kol.OM (MinSub)
open Kol.FS (Ms der dc_base flip)

/-- limit-laws, Proposition 6(a), for growth constants with the stated relation to the exponent. -/
theorem ll_six_a {θ α : ℝ} (fin : Finite (Ms FC.Yh)) (t0 : 0 ≤ θ) (t1 : θ < 1)
    (rate : (3/2 : ℝ)^θ < α) (long : Ll.Long α) (law : FS.Law (1/2) θ) : ¬ PL.Morphic k :=
  fun m => (Ll.six_a fin t0 t1 rate long law).1 (morphic_iff.1 m)

/-- limit-laws, Proposition 6(a), with the exponent 0.906 and no computation. -/
theorem ll_six_a_hand (fin : Finite (Ms FC.Yh)) (law : FS.Law (1/2) 0.906) : ¬ PL.Morphic k :=
  fun m => (Ll.six_a_hand fin law).1 (morphic_iff.1 m)

/-- simultaneous-losses, closing remark: under the hypotheses of the note K is not morphic. -/
theorem sim_not_morphic {B : ℕ} {w m : List Bool} (R : Pairs.Rows Kol.EndsTest.Strong B)
    (hr : Pairs.Recur w m) (no : ¬ Pairs.Deep w m) : ¬ PL.Morphic k := fun h => by
  obtain ⟨n,hn⟩ := lock_of_morphic h
  exact Pairs.no_lock R hr no n hn

end Kol.Mor
#print axioms Kol.Mor.ll_six_a
#print axioms Kol.Mor.ll_six_a_hand
#print axioms Kol.Mor.sim_not_morphic
