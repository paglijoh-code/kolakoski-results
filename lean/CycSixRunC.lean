import CycProgB
import CycSixTab

/-! different-means, Theorem 4: the checks of the table by the kernel, third part: the columns. -/
namespace Kol.Cy.Six
open Dat

set_option maxRecDepth 100000

instance ne' : NeZero 641 := ⟨by decide⟩

theorem kF : ckF 641 d Six.cc = true := by decide +kernel

theorem kO : ckO 641 d Six.cc Six.qn Six.cl = true := by decide +kernel

/-- f^18 = f^12. -/
theorem fper : allN (fun x => itn d.hd 18 x fun y => itn d.hd 12 x fun w => Nat.beq y w) 641 = true := by
  decide +kernel

/-- The marked symbols have the letter b and the phase 1 or 4. -/
theorem mark : allN (fun x => bif Nat.beq (Six.qn.get (Six.cl.get x)) 0 then true else
    Nat.beq (Six.qn.get (Six.cl.get x)) 1 && (d.big x &&
      (Nat.beq (d.ph.get x) 1 || Nat.beq (d.ph.get x) 4))) 641 = true := by decide +kernel

theorem mark1 : Six.qn.get (Six.cl.get 194) = 1 ∧ d.ph.get 194 = 1 := by decide +kernel

theorem mark4 : Six.qn.get (Six.cl.get 495) = 1 ∧ d.ph.get 495 = 4 := by decide +kernel

#print axioms kO
end Kol.Cy.Six
