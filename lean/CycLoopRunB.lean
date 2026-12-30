import CycLoopTab

/-! different-means, Theorem 3: runs of the program. -/
namespace Kol.Cy.Lp
set_option maxRecDepth 100000

theorem on0 : onq (2^80) (rd false) root = true := by decide +kernel

theorem on1 : onq (2^80) (rd true) root = true := by decide +kernel

theorem sp0 : spq false (2^80) 19 sV sW (rd false) root = true := by decide +kernel

theorem sp1 : spq true (2^80) 19 sV sW (rd true) root = true := by decide +kernel

end Kol.Cy.Lp
