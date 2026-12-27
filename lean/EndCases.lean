import EndTwo

namespace Kol.EndsTest
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages
variable {a b c d e i j x y z r q n m N : ℕ}

def Want (late : Bool) (q a b : ℕ) := if late then Late q a b else Copy q a b

lemma Want.copy {t : Bool} (p : Want t q a b) : Copy q a b := by
  unfold Want at p
  split at p
  · obtain ⟨d,_,h⟩ := p 0
    exact ⟨d,h⟩
  exact p

lemma Late.want (p : Late q a b) (t : Bool) : Want t q a b := by
  cases t
  · obtain ⟨d,_,h⟩ := p 0
    exact ⟨d,h⟩
  · exact p

def Variant (S : ℕ → Prop) (l r t : Bool) := ∃ n ≥ 1, ∀ q ≥ n, ∀ x, S x →
    Want l q x x → Want r q (x+2) (x+2) → Want t q x (x+2)

lemma moveCut (p : Late q x x) (e : phs q x = phs q (x+d)) : Late q (x+d) (x+d) :=
  cut.mpr (by rw [← e]; exact cut.mp p)

lemma Variant.test {S : ℕ → Prop} {l r t : Bool} (p : Variant S l r t)
    (s : ∀ x d q, S x → Shift q x (x+2) d → S (x+d)) : Test S := by
  obtain ⟨n,h,v⟩ := p
  refine ⟨n,h,?_⟩
  intro q w x g a b
  apply escalate (v q w x g (a.want _) (b.want _)).copy
  intro d u
  have y := moveCut a u.bits
  have z := moveCut b (u.inner (by omega) le_rfl le_rfl).bits
  rw [show x+2+d = x+d+2 by omega] at z ⊢
  exact (v q w _ (s x d q g u) (y.want _) (z.want _)).copy

theorem variantD (l r t : Bool) :
    Variant (fun x => 5 ≤ x ∧ Double x) l r t ↔ B 4 := by
  refine ⟨fun p => D_iff.mp (p.test ?_),fun p =>
    ⟨1,le_rfl,fun q _ _ h _ _ => (allPairs p h.1 q).want _⟩⟩
  rintro x d q ⟨a,b⟩ s
  refine ⟨by omega,?_⟩
  unfold Double
  rw [show x+d+1 = x+1+d by omega,← s.letter le_rfl (by omega),
    ← s.letter (by omega : x ≤ x+1) (by omega)]
  exact b

theorem variantJ (l r t : Bool) (h : a = 3 ∨ a = 4 ∨ a = 5) :
    Variant (fun x => a ≤ x) l r t ↔ B (a-1) := by
  constructor
  · intro p
    have z : J a := p.test (fun _ _ _ g _ => by omega)
    rcases h with rfl|rfl|rfl
    · exact three.mp z
    · exact four.mp z
    · exact five.mp z
  intro p
  refine ⟨1,le_rfl,?_⟩
  intro q _ x g _ _
  rcases h with rfl|rfl|rfl
  · exact (allTail p (by omega) (by omega) q).want _
  · exact (fourPair p g q).want _
  · exact (allPairs p g q).want _

theorem forwardSiteThree : Supply 2 3 ↔ Hrec :=
  ⟨fun p => recurrence.mpr (forwardTwo.mp (supplySub p le_rfl le_rfl (by decide))),
    fun p => (allTail (recurrence.mp p) le_rfl (by decide)).forward⟩

#print axioms variantD
#print axioms variantJ
#print axioms forwardSiteThree
end Kol.EndsTest
