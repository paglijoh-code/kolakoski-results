import HitEdge

namespace Kol.HitPaths
open Kol.Ages Kol.Strips Kol.ReturnGaps Kol.Seeds
variable {a b c d e x y z h n : ℕ}


open Finset
noncomputable section
abbrev Counts := Edge →₀ F
abbrev Aug := Counts × F
def eval (w : Edge → F) : Counts →ₗ[F] F := Finsupp.linearCombination F w
def counts (p x y : ℕ) : Counts := ∑ i ∈ Ico x y, Finsupp.single (edge p i) 1
def area (p x y : ℕ) : F :=
  ∑ j ∈ Ico x y, eval len (counts p x j) * mass (edge p j)
def vec (p x y : ℕ) : Aug := (counts p x y,area p x y)
def weight (w : Edge → F) : Aug →ₗ[F] F := (eval w).coprod LinearMap.id

lemma evaluate (w : Edge → F) (p x y : ℕ) :
    eval w (counts p x y) = ∑ i ∈ Ico x y, w (edge p i) := by
  simp [eval,counts,map_sum,Finsupp.linearCombination_single]

lemma countNext (w : Edge → F) (p : ℕ) (l : x ≤ y) :
    eval w (counts p x (y+1)) = eval w (counts p x y) + w (edge p y) := by
  rw [evaluate,evaluate,sum_Ico_succ_top l]

theorem total (p : ℕ) (l : x ≤ y) :
    bit p y = bit p x + eval len (counts p x y) ∧
    bit (p+1) y = bit (p+1) x + eval mass (counts p x y) ∧
    bit (p+2) y = bit (p+2) x + weight cost (vec p x y) + bit p x * eval mass (counts p x y) := by
  change _ ∧ _ ∧ _ = bit (p+2) x + (eval cost (counts p x y) + area p x y) + _
  induction y,l using Nat.le_induction with
  | base => simp [area,counts]
  | succ y h ih =>
    obtain ⟨a,b,c⟩ := action p y
    have g : area p x (y+1) = area p x y + eval len (counts p x y) * mass (edge p y) :=
      sum_Ico_succ_top h _
    rw [a,b,c,ih.1,ih.2.1,ih.2.2,countNext len p h,countNext mass p h,countNext cost p h,g]
    refine ⟨by ring,by ring,by ring⟩

def Hit (p x : ℕ) := phs (p+2) x = phs (p+2) 5
def Next (p x : ℕ) := phs (p+3) x = phs (p+3) 5

lemma part {n p : ℕ} (h : Hit p x) (l : n < p+2) : bit n x = bit n 5 := by
  have e := truncBits (show n+1 ≤ p+2 from l) h
  rw [snoc,snoc,child,child,truncBits (by omega : n ≤ p+2) h] at e
  exact parityEq.mpr (List.cons.inj (List.append_cancel_left e)).1

lemma nextBit {p : ℕ} (h : Hit p x) : Next p x ↔ bit (p+2) x = bit (p+2) 5 := by
  unfold Next bit
  unfold Hit at h
  rw [snoc (p+2) x,snoc (p+2) 5,child,child,h,parityEq]
  simp

theorem loop {p : ℕ} (l : x ≤ y) (a : Hit p x) (b : Hit p y) :
    eval len (counts p x y) = 0 ∧ eval mass (counts p x y) = 0 ∧
    bit (p+2) y = bit (p+2) x + weight cost (vec p x y) := by
  obtain ⟨u,v,w⟩ := total p l
  rw [part b (by omega),part a (by omega)] at u v
  simp only [left_eq_add] at u v
  exact ⟨u,v,by simpa [v] using w⟩

#print axioms loop
end
end Kol.HitPaths
