import CycLoopTab

/-! different-means, Theorem 3: runs of the program. -/
namespace Kol.Cy.Lp
set_option maxRecDepth 100000

theorem st0 : stl false 0 (rd false) = true := by decide +kernel

theorem st1 : stl true 0 (rd true) = true := by decide +kernel

theorem hd0 : hdl false 0 (rd false) = true := by decide +kernel

theorem hd1 : hdl true 0 (rd true) = true := by decide +kernel

theorem rc0 : rch (rd false) root = true := by decide +kernel

theorem rc1 : rch (rd true) root = true := by decide +kernel

end Kol.Cy.Lp
