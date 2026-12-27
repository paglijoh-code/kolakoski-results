import HitSum

namespace Kol.HitPaths
open Kol.Ages Kol.Strips Kol.ReturnGaps Kol.Seeds
variable {a b c d e x y z h n : ℕ}


noncomputable section
variable {p : ℕ} {S : Set (ℕ × ℕ)}

def Valid (p : ℕ) (S : Set (ℕ × ℕ)) := ∀ z ∈ S,
    5 < z.1 ∧ z.1 < z.2 ∧ Hit p z.1 ∧ Hit p z.2
def Found (p : ℕ) (S : Set (ℕ × ℕ)) := ∃ z ∈ S, Next p z.1 ∨ Next p z.2
def vectors (p : ℕ) (S : Set (ℕ × ℕ)) : Set Aug :=
  (fun z : ℕ × ℕ => vec p z.1 z.2) '' S

lemma kernel (v : Valid p S) (f : ¬ Found p S) :
    Submodule.span F (vectors p S) ≤ LinearMap.ker (weight cost) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,l,rfl⟩
  obtain ⟨_,lt,a,b⟩ := v z l
  have u : bit (p+2) z.1 ≠ bit (p+2) 5 := fun e => f ⟨z,l,.inl ((nextBit a).mpr e)⟩
  have w : bit (p+2) z.2 ≠ bit (p+2) 5 := fun e => f ⟨z,l,.inr ((nextBit b).mpr e)⟩
  have eq := (show ∀ i j k : F, i ≠ k → j ≠ k → j = i by decide) _ _ _ u w
  have g := (loop lt.le a b).2.2
  rw [eq,left_eq_add] at g
  exact LinearMap.mem_ker.mpr g

theorem firstTest (v : Valid p S)
    (h : ((0,1) : Aug) ∈ Submodule.span F (vectors p S)) : Found p S := by
  by_contra f
  have e := LinearMap.mem_ker.mp (kernel v f h)
  change eval cost 0 + (1 : F) = 0 at e
  simp at e

theorem secondTest (v : Valid p S) (l : 5 < x) (a : Hit p x)
    (h : vec p 5 x ∈ Submodule.span F (vectors p S)) : Next p x ∨ Found p S := by
  by_cases f : Found p S
  · exact Or.inr f
  have e := LinearMap.mem_ker.mp (kernel v f h)
  have g := (loop l.le (show Hit p 5 from rfl) a).2.2
  rw [e,add_zero] at g
  exact Or.inl ((nextBit a).mpr g)

theorem collection {ι : Type} (T : Finset ι) (u v : ι → ℕ)
    (l : ∀ i ∈ T, 5 < u i ∧ u i < v i ∧ Hit p (u i) ∧ Hit p (v i))
    (c : ∑ i ∈ T, counts p (u i) (v i) = 0) (d : ∑ i ∈ T, area p (u i) (v i) = 1) :
    ∃ i ∈ T, Next p (u i) ∨ Next p (v i) := by
  let S : Set (ℕ × ℕ) := (fun i => (u i,v i)) '' (T : Set ι)
  have ok : Valid p S := by rintro _ ⟨i,h,rfl⟩; exact l i h
  have g : ∑ i ∈ T, vec p (u i) (v i) = ((0,1) : Aug) := by
    apply Prod.ext
    · rw [Prod.fst_sum]; exact c
    · rw [Prod.snd_sum]; exact d
  obtain ⟨z,⟨i,h,rfl⟩,e⟩ := firstTest ok (by
    rw [← g]
    exact Submodule.sum_mem _ fun i h => Submodule.subset_span ⟨_,⟨i,h,rfl⟩,rfl⟩)
  exact ⟨i,h,e⟩

#print axioms collection
#print axioms secondTest
end
end Kol.HitPaths
