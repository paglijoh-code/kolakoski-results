import ColMask
import ColStats
namespace Kol.Columns
open Finset Kol.Strips
open scoped Classical
noncomputable section

lemma pop_eq (b n : ℕ) : pop b n = ((range n).filter (fun i => b.testBit i = true)).card := by
  induction n with
  | zero => simp [pop]
  | succ n ih =>
    rw [pop,ih,range_add_one,filter_insert]
    have l : n ∉ (range n).filter (fun i => b.testBit i = true) := by simp
    cases h : b.testBit n <;> simp [l]

lemma decode (n i : ℕ) (l : i < 2^n) : ∃ w : Word, w.length = n ∧ code w = i := by
  induction n generalizing i with
  | zero => exact ⟨[],rfl,by simp [code]; omega⟩
  | succ n ih =>
    rw [pow_succ] at l
    obtain ⟨w,h,e⟩ := ih (i/2) (by omega)
    by_cases b : i%2 = 0
    · exact ⟨false::w,by simp [h],by simp [code,e]; omega⟩
    · exact ⟨true::w,by simp [h],by simp [code,e]; omega⟩

def reached (d : ℕ) (w : Word) := (menu 6).filter (Path d w)

lemma represented (t : Word) : t ∈ menu 6 ↔ t.length = 6 := by
  constructor
  · intro e
    obtain ⟨⟨v,l⟩,_,rfl⟩ := mem_image.mp e
    exact l
  · intro l
    exact mem_image.mpr ⟨⟨t,l⟩,mem_univ _,rfl⟩

lemma counted (d : ℕ) (w : Word) (l : w.length = 6+d) :
    pop ((masks 6 d)[code w]?.getD 0) 64 = (reached d w).card := by
  let b := (masks 6 d)[code w]?.getD 0
  have eq : (range 64).filter (fun i => b.testBit i = true) = (reached d w).image code := by
    ext i
    rw [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨r,p⟩
      obtain ⟨t,e,rfl⟩ := decode 6 i r
      refine ⟨t,mem_filter.mpr ⟨(represented _).mpr e,?_⟩,rfl⟩
      rw [← masks_ok t w d (by omega),e]
      exact p
    · rintro ⟨t,h,rfl⟩
      obtain ⟨e,g⟩ := mem_filter.mp h
      have f := (represented _).mp e
      have z := (masks_ok t w d (by omega)).mpr g
      rw [f] at z
      exact ⟨by simpa [f] using bound t,z⟩
  rw [pop_eq,eq,card_image_of_injOn]
  intro u hu v hv
  have m (t) (p : t ∈ reached d w) := (represented _).mp (mem_filter.mp p).1
  exact uniqueCode ((m u hu).trans (m v hv).symm)

#print axioms counted
end
end Kol.Columns
