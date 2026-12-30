import CycSixRunA

/-! different-means, Theorem 4: the checks of the table by the kernel, second part: every symbol
leads to every symbol of its phase, and the classes. -/
namespace Kol.Cy.Six
open Dat

set_option maxRecDepth 100000

theorem masks : ckM 641 d Six.ml = true := by decide +kernel

theorem hubs : ∀ i < d.c, hub 641 d Six.ml 12 24 i = true := by decide +kernel

theorem cls : okq 641 441 d Six.q Six.cl = true := by decide +kernel

theorem cph : allN (fun x => Nat.beq (Six.cp.get (Six.cl.get x)) (d.ph.get x)) 641 = true := by
  decide +kernel

#print axioms hubs
end Kol.Cy.Six
