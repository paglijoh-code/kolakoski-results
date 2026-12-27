import HitSpan

namespace Kol.HitPaths
open Kol.Ages Kol.Strips Kol.ReturnGaps Kol.Seeds
variable {a b c d e x y z h n : ℕ}


noncomputable section
variable {p : ℕ}

lemma joinCounts (p : ℕ) (l : x ≤ y) (r : y ≤ z) :
    counts p x z = counts p x y + counts p y z := by
  unfold counts
  exact (Finset.sum_Ico_consecutive _ l r).symm

theorem join (l : x ≤ y) (r : y ≤ z) (a : Hit p x) (b : Hit p y) (c : Hit p z) :
    vec p x z = vec p x y + vec p y z := by
  have t := (loop (l.trans r) a c).2.2
  rw [(loop r b c).2.2,(loop l a b).2.2,add_assoc,add_right_inj,← map_add] at t
  apply Prod.ext
  · exact joinCounts _ l r
  · change eval cost (counts p x y + counts p y z) + (area p x y + area p y z) =
      eval cost (counts p x z) + area p x z at t
    rw [joinCounts p l r,add_right_inj] at t
    exact t.symm

def later (p : ℕ) : Set (ℕ × ℕ) :=
  {z | 5 < z.1 ∧ z.1 < z.2 ∧ Hit p z.1 ∧ Hit p z.2}
def gaps (p : ℕ) : Set (ℕ × ℕ) :=
  {z ∈ later p | ∀ i, z.1 < i → i < z.2 → ¬ Hit p i}

theorem generate (p : ℕ) :
    Submodule.span F (vectors p (later p)) = Submodule.span F (vectors p (gaps p)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (Set.image_mono
    (show gaps p ⊆ later p from fun _ h => h.1)))
  rintro _ ⟨⟨x,y⟩,h,rfl⟩
  change vec p x y ∈ _
  obtain ⟨l,r,a,b⟩ := (show 5 < x ∧ x < y ∧ Hit p x ∧ Hit p y from h)
  clear h
  induction n : y-x using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases e : ∃ i, x < i ∧ i < y ∧ Hit p i
    · obtain ⟨i,u,v,t⟩ := e
      rw [join u.le v.le a t b]
      exact Submodule.add_mem _ (ih (i-x) (by omega) x i l u a t rfl)
        (ih (y-i) (by omega) i y (l.trans u) v t b rfl)
    push Not at e
    exact Submodule.subset_span ⟨(x,y),⟨⟨l,r,a,b⟩,e⟩,rfl⟩

#print axioms generate
end
end Kol.HitPaths
