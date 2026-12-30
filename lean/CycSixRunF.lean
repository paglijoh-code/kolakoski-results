import CycProgB
import CycSixTab

/-! different-means, Theorem 4: the checks of the table by the kernel, sixth part: values for b = 16. -/
namespace Kol.Cy.Six
open Dat

set_option maxRecDepth 100000

instance ne4 : NeZero 641 := ⟨by decide⟩

/-- N·v/10⁸ < Z < N·w/10⁸. -/
def btw (N Z v w : Nat) : Bool := Nat.blt (Nat.mul v N) (Nat.mul Z 100000000) &&
  Nat.blt (Nat.mul Z 100000000) (Nat.mul w N)

/-- After 36 steps, for u = 0: the shares of the letter b. -/
theorem val : both 0 36 Six.q (fun N Z => allN (fun c =>
      (bif Nat.beq (Six.cp.get c) 1 then btw (N.get c) (Z.get c) 47805000 47806000 else true) &&
      (bif Nat.beq (Six.cp.get c) 4 then btw (N.get c) (Z.get c) 47908000 47909000 else true)) 441) =
    true := by decide +kernel

/-- After 36 steps, for u = 0: the shares of the marked symbols. -/
theorem valq : qgo 0 Six.q 36 (qone Six.q) (fun N => qgo 0 Six.q 36 Six.qn fun G => allN (fun c =>
      (bif Nat.beq (Six.cp.get c) 1 then btw (N.get c) (G.get c) 71258 71267 else true) &&
      (bif Nat.beq (Six.cp.get c) 4 then btw (N.get c) (G.get c) 16856 16869 else true)) 441) =
    true := by decide +kernel

#print axioms valq
end Kol.Cy.Six
