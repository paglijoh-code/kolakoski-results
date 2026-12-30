import CycProgB
import CycSixTab

/-! different-means, Theorem 4: the checks of the table by the kernel, fifth part: the order of the
frequencies. -/
namespace Kol.Cy.Six
open Dat

set_option maxRecDepth 100000

instance ne3 : NeZero 641 := ⟨by decide⟩

theorem or50 : sepr 441 37 (Nat.pow 2 176) 36 5 0 Six.q Six.cp V50 W50 = true := by
  decide +kernel

theorem or03 : sepr 441 37 (Nat.pow 2 176) 36 0 3 Six.q Six.cp [1] [2] = true := by
  decide +kernel

theorem or32 : sepr 441 37 (Nat.pow 2 176) 36 3 2 Six.q Six.cp V32 W32 = true := by
  decide +kernel

#print axioms or03
end Kol.Cy.Six
