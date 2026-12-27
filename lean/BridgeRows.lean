import BridgeTest

/-! The three tables of exact-ages, including the short walks used in close-ages. -/
namespace Kol.Bridge
open Kol.Seeds

def failures : List (ℕ × ℕ) :=
  [(7,9),(5,8),(4,6),(15,17),(27,29),(12,14),(32,34),(22,25),(993,995),(41,44),(70,73)]

def images := (List.range 8).map fun i => (i+4,P (i+4))

def ordered (l : List (ℕ × ℕ)) := l ++ l.map Prod.swap

def pairs (n radius : ℕ) (l : List (ℕ × ℕ)) :=
  (ordered l).all fun p => test n radius p.1 [p.2]

theorem row1 : (List.range 41).all (fun i => test 17 10 i (List.range 41)) := by native_decide
theorem row2 : pairs 17 12 failures := by native_decide
theorem row3 : pairs 14 10 images := by native_decide

theorem small {i j : ℕ} (a : i ≤ 40) (b : j ≤ 40) (w : Word)
    (l : w.length ≤ 10) (g : clean w) :
    walk 17 w (phs 17 i) = phs 17 j ↔ i ≤ j ∧ w = seg i j :=
  sound (List.all_eq_true.mp row1 i (List.mem_range.mpr (by omega)))
    (List.mem_range.mpr (by omega)) w l g

lemma row_sound {l : List (ℕ × ℕ)} {n r i j : ℕ} (t : pairs n r l)
    (a : (i,j) ∈ ordered l) (w : Word) (b : w.length ≤ r) (c : clean w) :
    walk n w (phs n i) = phs n j ↔ i ≤ j ∧ w = seg i j :=
  sound (List.all_eq_true.mp t (i,j) a) (by simp) w b c

theorem short_segment {i j a b : ℕ} (l : i ≤ 40) (r : j ≤ 40)
    (ab : a ≤ b) (len : b-a ≤ 10) (x : phs 17 a = phs 17 i) (y : phs 17 b = phs 17 j) :
    i ≤ j ∧ seg a b = seg i j := by
  apply (small l r _ (by rw [length_seg]; exact len) (actual_clean a b)).mp
  rw [← x,← y,on_seg _ _ _ ab]

def goodPairs (r : ℕ) (l : List (ℕ × ℕ)) :=
  l.filter fun p => decide (p.1 ≤ p.2 ∧ p.2-p.1 ≤ r)

def grid := (List.range 41).flatMap fun i => (List.range 41).map fun j => (i,j)

theorem counts :
    (words 10).length = 463 ∧ (words 12).length = 1217 ∧
    grid.length = 1681 ∧ (goodPairs 10 grid).length = 396 ∧
    (ordered failures).length = 22 ∧ (goodPairs 12 (ordered failures)).length = 11 ∧
    (ordered images).length = 16 ∧ (goodPairs 10 (ordered images)).length = 8 := by native_decide

#print axioms short_segment
#print axioms row2
#print axioms row3
#print axioms counts
end Kol.Bridge
