import CycProgB
import CycSixTab

/-! different-means, Theorem 4: the checks of the table by the kernel, first part. -/
namespace Kol.Cy.Six
open Dat

set_option maxRecDepth 100000

instance : NeZero 641 := ⟨by decide⟩

theorem kA : ckA 641 d = true := by decide +kernel

theorem kB : ckB 641 d = true := by decide +kernel

theorem kC : ckC 641 d = true := by decide +kernel

theorem seed : ∀ i < d.c, d.ph.get (z 641 d i).val = i ∧
    (d.U (z 641 d i)).head? = some (z 641 d (i+1)) := by decide +kernel

theorem phlt : allN (fun x => Nat.blt (d.ph.get x) d.c) 641 = true := by decide +kernel

#print axioms kC
end Kol.Cy.Six
