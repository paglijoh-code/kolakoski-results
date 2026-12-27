import ColLower
import ColCert14
import ColCert16
import ColWord

namespace Kol.Columns
open Kol.Columns.Packed

theorem positive16 :
    (1.87/10^38 : ℝ) < density (fun y => phs 16 y = phs 16 4) ∧
    (4.04/10^39 : ℝ) < @density joint (Classical.decPred _) := by
  rw [target4]
  exact positiveBoth cert14 cert16

theorem quantitative (s : Supply12) :
    (∀ x, (P x-x)/D ≤ ((Finset.Ioo x (P^[45] x)).filter (fun y => phs 16 y = bits4)).card) ∧
    (1.34/10^19 : ℝ) < density (fun y => phs 16 y = bits4) :=
  ⟨count16 s cert14 cert16,lower16 s cert14 cert16⟩

theorem stronger {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂)
    (s : Supply12) :
    (2.31 / 10^17 : ℝ) < density (fun y => phs 16 y = bits4) ∧
    (1.499975-1 : ℝ)/(D*1.500025^48) ≤ @density joint (Classical.decPred _) :=
  improved h₁ h₂ s cert14 cert16

#print axioms positive16
#print axioms quantitative
#print axioms stronger
end Kol.Columns
