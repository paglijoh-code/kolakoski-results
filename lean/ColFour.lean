import ColSeeds

namespace Kol.Columns
open Kol.HitPaths

/-- The decimal arguments of the public code use the opposite bit order. -/
theorem codes : code (three false).reverse = 7578 ∧ code (three true).reverse = 7579 ∧
    code (four true).reverse = 1389 ∧ code (four false).reverse = 1388 ∧
    code bits4.reverse = 11118 ∧ code (three false) = 2871 ∧ code (four true) = 5844 := by
  decide +kernel

/-- The two remaining checks use a 25-bit table and five free leading digits.
The assertions are inputs here. -/
theorem fourFromChecks (a : sweep 13 2871 12 12 5 = true) (b : sweep 13 5844 12 12 5 = true) :
    (Frequent (fun y => phs 13 y = phs 13 3) (2^103) ∧
     Frequent (fun y => phs 13 y = three true) (2^103) ∧
     Frequent (fun y => phs 13 y = phs 13 4) (2^103) ∧
     Frequent (fun y => phs 13 y = four false) (2^103)) ∧
    ∀ c : Bool, Frequent (fun z => Turn z true ∧ phs 11 z = phs 11 5 ∧
      (phs 12 z = phs 12 5 ↔ c = false)) (2^105) := by
  have u : Fixed (three false) := sweep_ok (three false) 12 12 5 a
  have v : Fixed (four true) := sweep_ok (four true) 12 12 5 b
  exact ⟨fourGaps lemma5 u v,changes lemma5 u⟩

#print axioms fourFromChecks
end Kol.Columns
