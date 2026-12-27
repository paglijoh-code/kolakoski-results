import ColSupply
namespace Kol.Columns

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem reference : seedWord 12 = (pre 226).reverse ++ seg 1 340 := by decide +kernel
theorem longer : seedWord 14 = (pre 511).reverse ++ seg 1 768 := by decide +kernel

/-- The special case of Theorem A(b) stated with the public word B. -/
theorem fromB (h : ∀ w : Word, DB.Smooth w → 256869295 ≤ w.length →
    (pre 226).reverse ++ seg 1 340 <:+: w) : Supply12 := by
  intro w s l
  rw [reference]
  exact h w s l

#print axioms reference
#print axioms longer
end Kol.Columns
