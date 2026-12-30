import CycProgB
import CycSixTab

/-! different-means, Theorem 4: the checks of the table by the kernel, fourth part: the order of the
frequencies. -/
namespace Kol.Cy.Six
open Dat

set_option maxRecDepth 100000

instance ne'' : NeZero 641 := ⟨by decide⟩

theorem sml : small 441 37 (Nat.pow 2 176) 36 Six.q = true := by decide +kernel

theorem or14 : sepr 441 37 (Nat.pow 2 176) 36 1 4 Six.q Six.cp V14 W14 = true := by
  decide +kernel

theorem or45 : sepr 441 37 (Nat.pow 2 176) 36 4 5 Six.q Six.cp V45 W45 = true := by
  decide +kernel

#print axioms or14
end Kol.Cy.Six
