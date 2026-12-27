import ColGapA
import ColGapB

namespace Kol.Columns
open Kol.HitPaths Kol.Columns.Packed

theorem appendixGaps :
    (Frequent (fun y => phs 13 y = phs 13 3) (2^103) ∧
     Frequent (fun y => phs 13 y = three true) (2^103) ∧
     Frequent (fun y => phs 13 y = phs 13 4) (2^103) ∧
     Frequent (fun y => phs 13 y = four false) (2^103)) ∧
    ∀ c : Bool, Frequent (fun z => Turn z true ∧ phs 11 z = phs 11 5 ∧
      (phs 12 z = phs 12 5 ↔ c = false)) (2^105) :=
  ⟨fourGaps lemma5 fixedA fixedB,changes lemma5 fixedA⟩

#print axioms appendixGaps
end Kol.Columns
