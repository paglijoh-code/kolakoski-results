import ColGrowth

namespace Kol.Columns
open Kol.Strips Finset
noncomputable section

lemma fullMenu {d n : ℕ} (h : Universal d n) : V d = menu d := by
  classical
  apply Subset.antisymm (filter_subset _ _)
  intro t e
  obtain ⟨⟨w,l⟩,_,rfl⟩ := mem_image.mp e
  change w.length = d at l
  subst d
  exact transferOften w (h w rfl)

lemma fullCount {d n : ℕ} (h : Universal d n) : count d = 2^d := by
  rw [count,fullMenu h,menu,card_image_of_injective _ (show Function.Injective
    (fun w : List.Vector Bool d => w.val) from fun _ _ e => Subtype.ext e)]
  simp [card_vector]

theorem sixRecurring : count 6 = 64 := fullCount (n := 16) six

theorem twelveRecurring (h : FinalTwelve) : count 12 = 4096 := fullCount (universal12 h)

lemma repeatGrowth {d n : ℕ} (inf : InfiniteMarks) (h : Universal d n)
    (k : ℕ) (l : d ≤ k) : 2^d*(k-d+1) ≤ count k := by
  induction k, l using Nat.le_induction with
  | base => simp [fullCount h]
  | succ k l ih =>
    have t := growth inf l h
    have u : 0 < 2^d := by positivity
    rw [show k+1-d+1 = k-d+1+1 by omega,Nat.mul_succ]
    omega

theorem linear12 (inf : InfiniteMarks) (h : FinalTwelve) (k : ℕ) (l : 12 ≤ k) :
    4096*(k-11) ≤ (allAt k).card := by
  rw [all_count,show k-11 = k-12+1 by omega]
  exact (repeatGrowth inf (universal12 h) k l).trans (Nat.le_add_right _ _)

theorem from27 (inf : InfiniteMarks) (h : FinalTwelve) (p : 116051921 ≤ (allAt 27).card)
    (k : ℕ) (l : 27 ≤ k) : 116051921 + 4096*(k-27) ≤ (allAt k).card := by
  induction k, l using Nat.le_induction with
  | base => simpa
  | succ k l ih =>
    have t := (theoremOne inf k).2 h (by omega)
    omega

#print axioms sixRecurring
#print axioms from27
end
end Kol.Columns
