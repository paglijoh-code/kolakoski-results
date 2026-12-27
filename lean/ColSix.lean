import ColMask
import ColRun
namespace Kol.Columns

theorem six (t : Word) (h : t.length = 6) : Transfer [] 22 16 t := by
  intro w l
  change Path 16 w t
  rw [← masks_ok t w 16 (by omega), h]
  have b := bound w
  rw [l] at b
  have r : code w < (masks 6 16).size := by
    rw [masks,Array.size_ofFn]
    exact b
  have m := sixChecked
  rw [checkSix,Array.all_eq_true] at m
  rw [Array.getElem?_eq_getElem r,Option.getD_some]
  have eq : (masks 6 16)[code w] = 18446744073709551615 := by
    simpa using m _ r
  rw [eq]
  have ok : ∀ i : Fin 64, Nat.testBit 18446744073709551615 i = true := by decide +kernel
  exact ok ⟨code t,by simpa [h] using bound t⟩

#print axioms six
end Kol.Columns
