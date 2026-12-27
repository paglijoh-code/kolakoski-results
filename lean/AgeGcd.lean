import AgeDiff

namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z : ℕ}
variable {h g u v : ℕ}

/-- The universal property uses only the positive ages. -/
def AgeGcd (a d g : ℕ) :=
    (∀ i > 0, HasAge a d i → g ∣ i) ∧
    ∀ t, (∀ i > 0, HasAge a d i → t ∣ i) → t ∣ g

theorem generator (ha : 3 ≤ a) (unique : Unique a d) (gr : Growing a d)
    (pos : ∃ i > 0, HasAge a d i) :
    ∃ g > 0, HasAge a d g ∧ AgeGcd a d g ∧ ∀ i, HasAge a d i ↔ g ∣ i := by
  classical
  let g := Nat.find pos
  have spec : 0 < g ∧ HasAge a d g := Nat.find_spec pos
  have divides (i : ℕ) (p : HasAge a d i) : g ∣ i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases z : i = 0
      · rw [z]; exact dvd_zero _
      have le : g ≤ i := Nat.find_min' pos ⟨by omega,p⟩
      have q := difference (g := i-g) ha unique gr spec.2 (by rwa [Nat.add_sub_of_le le])
      have h := ih (i-g) (by have := spec.1; omega) q
      simpa only [Nat.add_sub_of_le le] using dvd_add (dvd_refl g) h
  refine ⟨g,spec.1,spec.2,⟨fun i _ => divides i,fun t ht => ht g spec.1 spec.2⟩,
    fun i => ⟨divides i,?_⟩⟩
  rintro ⟨k,rfl⟩
  rw [Nat.mul_comm]
  exact multiples ha spec.2 k

theorem allAges (ha : 3 ≤ a) (unique : Unique a d) (gr : Growing a d)
    (pos : ∃ i > 0, HasAge a d i) (gcd : AgeGcd a d g) :
    0 < g ∧ HasAge a d g ∧ ∀ i, HasAge a d i ↔ g ∣ i := by
  obtain ⟨t,ht,pt,z,k⟩ := generator ha unique gr pos
  have eq := Nat.dvd_antisymm (gcd.1 t ht pt) (gcd.2 t z.1)
  subst g
  exact ⟨ht,pt,k⟩

theorem lower (ha : 4 ≤ a) (hd : d ≤ 1) (unique : Unique a d) (gr : Growing a d)
    (pos : ∃ i > 0, HasAge a d i) (gcd : AgeGcd a d g) : 11 ≤ g := by
  obtain ⟨gp,⟨y,p⟩,_⟩ := allAges (by omega) unique gr pos gcd
  by_contra! h
  exact firstTen ha hd gr gp (by omega) p.lo (by have := p.hi; omega) (p.bits 17).symm

#print axioms allAges
#print axioms lower
end Kol.Ages
