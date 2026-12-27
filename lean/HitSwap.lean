import HitLimit

namespace Kol.HitPaths
open Kol.Ages Kol.Strips Kol.ReturnGaps Kol.Seeds
variable {a b c d e x y z h n : ℕ}


noncomputable section

def cat (a b : Aug) : Aug := (a.1+b.1,a.2+b.2+eval len a.1 * eval mass b.1)
def det (a b : Aug) := eval len a.1 * eval mass b.1 - eval len b.1 * eval mass a.1

lemma catPath (p : ℕ) (l : x ≤ y) (r : y ≤ z) :
    vec p x z = cat (vec p x y) (vec p y z) := by
  have e := (total p (l.trans r)).2.2
  rw [(total p r).2.2,(total p l).2.2,(total p l).1] at e
  change _ + ((eval cost (counts p y z)) + area p y z) + _ =
    _ + (eval cost (counts p x z) + area p x z) + _ at e
  rw [joinCounts p l r,map_add,map_add] at e
  apply Prod.ext
  · exact joinCounts p l r
  change area p x z = area p x y + area p y z + eval len (counts p x y) * eval mass (counts p y z)
  change bit (p+2) x + (eval cost (counts p x y) + area p x y) + _ + _ + _ = _ at e
  linear_combination -e

theorem swap (u a b v : Aug) :
    let x := cat (cat (cat u a) b) v
    let y := cat (cat (cat u b) a) v
    x.1 = y.1 ∧ x.2 - y.2 = det a b := by
  simp only [cat,det,map_add]
  constructor
  · abel
  · ring

lemma oddSwap {p : ℕ} {S : Set (ℕ × ℕ)} (h : Valid p S) {u v : Aug}
    (a : u ∈ vectors p S) (b : v ∈ vectors p S) (e : u.1 = v.1) (d : u.2 - v.2 = 1) :
    Found p S := by
  apply firstTest h
  rw [show ((0,1) : Aug) = u-v from Prod.ext (by simp [e]) d.symm]
  exact Submodule.sub_mem _ (Submodule.subset_span a) (Submodule.subset_span b)

#print axioms catPath
#print axioms swap
#print axioms oddSwap
end
end Kol.HitPaths
