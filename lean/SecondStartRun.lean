import ReturnCounts
import DensityRun.Main

/-! Link the two depth-28 inputs to second-start and its endpoint application.
Use only the prechecked search modules. Do not rebuild the chunks in parallel. -/
namespace Kol.SecondStart

theorem verified :
    ∃ Y : ℕ, ∀ x y n : ℕ, Y ≤ y → x < y → seg x (x+n) = seg y (y+n) →
      100*n ≤ 46*y ∧ 100*(y+n) + 2*y ≤ 100*P y :=
  second_start DS.thmA_pos DS.thmA_neg

/-- Endpoint-profiles, the singleton implication for the two failure
thresholds. The no-later-copy conclusion of the supply argument is explicit. -/
theorem endpoint_singleton :
    ∃ X : ℕ, ∀ x n a j : ℕ, X ≤ x → (a = 7 ∨ a = 8) → 3 ≤ j →
      x < ReturnGaps.left^[j] a → ReturnGaps.right^[j] a < x+n →
      (∀ z, x < z → seg x (x+n) ≠ seg z (z+n)) →
      ∀ z, seg x (x+n) = seg z (z+n) → z = x := by
  obtain ⟨X,hX⟩ := verified
  refine ⟨X, fun x n a j large ha hj hx hn noLater z same => ?_⟩
  rcases lt_trichotomy z x with lt | eq | gt
  · have := (hX z x n large lt same.symm).2
    have := ReturnGaps.threshold ha hj hx
    omega
  · exact eq
  · exact (noLater z gt same).elim

open ReturnPads ReturnGaps

/-- All cuts covered by either threshold are singleton starts, including
early cuts. Only absence of marked supply at bare cut 5 is assumed. -/
theorem failure_singletons (lack : ¬ Supply 5 5) :
    ∃ J, ∀ j ≥ J, ∀ a : ℕ, a = 7 ∨ a = 8 → ∀ x n, x < left^[j] a →
      right^[j] a < x+n → UniqueAt x n := by
  obtain ⟨X,hX⟩ := endpoint_singleton
  obtain ⟨L,hL⟩ := no_later lack
  let m := X+L
  refine ⟨m+right^[m] 7+X+3, fun j hj a ha x n lo hi => ?_⟩
  have nl := hL j (by unfold m at *; omega) a ha x n lo hi
  by_cases late : X ≤ x
  · exact hX x n a j late ha (by omega) lo hi nl
  have size := (FirstStart.grows (show 3 ≤ a by omega) j).trans (iter_order (le_refl a) j)
  have early := FirstStart.grows (by decide : 3 ≤ 7) m
  intro y eq
  rcases lt_trichotomy x y with l | e | g
  · exact (nl y l eq).elim
  · exact e.symm
  exact (hL m (by unfold m; omega) 7 (Or.inl rfl) y n
    (by unfold m at *; omega) (by omega) x g eq.symm).elim

#print axioms failure_singletons

open ReturnPower

theorem moving_cut :
    ∃ Y : ℕ, ∀ x y n : ℕ, Y ≤ y → x < y → seg x (x+n) = seg y (y+n) →
      (y : ℝ)^alpha ≤ 1118 * ((P (y-n) : ℝ) - y) :=
  power DS.thmA_pos DS.thmA_neg

theorem nth_two :
    ∃ N : ℕ, ∀ x y n p : ℕ, N ≤ n → x < y → seg x (x+n) = seg y (y+n) →
      P p = p+n → (n : ℝ)^alpha ≤ 1118 * ((y : ℝ) - n - p) :=
  position DS.thmA_pos DS.thmA_neg

open ReturnDirection

theorem both_directions :
    ∃ Y : ℕ, ∀ x y n : ℕ, Y ≤ y → x < y → seg x (x+n) = seg y (y+n) →
      (∀ u, x ≤ u → u ≤ x+n → P u + x = u+y →
        5*(u-x) ≤ u ∧ 5*(x+n-u) ≤ u ∧ 1000*n < 309*y) ∧
      (P x ≤ y → 1000*n < 315*y) := by
  obtain ⟨B,h⟩ := tight_prefix DS.thmA_pos DS.thmA_neg
  exact ⟨4000*(B+1), fun _ _ _ late ord same =>
    ⟨fun _ => arms h late same, direction h late ord same⟩⟩

theorem prefix_either_way :
    ∃ V : ℕ, ∀ r v n, V ≤ v → placementV r v n → 1000*n ≤ 199*v := by
  obtain ⟨B,h⟩ := tight_prefix DS.thmA_pos DS.thmA_neg
  exact ⟨1000*(B+1),fun _ _ _ late matchV => prefix_V h late matchV⟩

open ReturnCounts

theorem supplied_samples (s : Supply 3 3) :
    ∃ I, ∀ i ≥ I, (U (sample i) ≤ F (sample i) ∧ F (sample i) ≤ A (i+1)-gain i) ∧
      ∀ x, A (i+1) ≤ x ∨ (A i ≤ x ∧ x < A i + gain i) →
        ∃ y > x, seg x (x+sample i) = seg y (y+sample i) := by
  obtain ⟨C,h⟩ := tight_prefix DS.thmA_pos DS.thmA_neg
  exact ⟨C+10,fun i hi => ⟨upper_counts h s i hi,sampled_upper h s hi⟩⟩

theorem count_tests :
    (Supply 3 3 ↔ ∀ I, ∃ i ≥ I, U (sample i) < A (i+1)) ∧
    (Supply 3 3 ↔ ∀ I, ∃ i ≥ I, F (sample i) < A (i+1)) := by
  obtain ⟨C,h⟩ := tight_prefix DS.thmA_pos DS.thmA_neg
  exact ⟨criterion h U (fun n => ⟨le_rfl,le_counts n⟩),
    criterion h F (fun n => ⟨le_counts n,le_rfl⟩)⟩

theorem start_test :
    Supply 3 3 ↔ ∀ I, ∃ i ≥ I, ∃ x < A (i+1), ¬ UniqueAt x (sample i) := by
  obtain ⟨C,h⟩ := tight_prefix DS.thmA_pos DS.thmA_neg
  exact nonsingleton_test h

#print axioms start_test
#print axioms supplied_samples
#print axioms count_tests
#print axioms both_directions
#print axioms prefix_either_way
#print axioms moving_cut
#print axioms nth_two
#print axioms endpoint_singleton
#print axioms verified
end Kol.SecondStart
