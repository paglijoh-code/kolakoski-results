/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.GroupTheory.PGroup

/-!
# Iterated wreath products: recursion and `p`-group facts

Mathlib's `IteratedWreathProduct G n` is the `n`-fold iterated regular wreath product. For
`G = Multiplicative (ZMod 2)` it is the automorphism group of the rooted binary tree of depth `n`:
an element of level `n + 1` is a root flip together with two sections of level `n`, and the
multiplication of `RegularWreathProduct` is the usual composition rule for tree automorphisms.

## Main results

* `IteratedWreathProduct.succMulEquiv`: level `n + 1` is `(level n) ≀ᵣ G` as a group.
* `IteratedWreathProduct.isPGroup`: iterated wreath products of a finite `p`-group are
  `p`-groups.
* `IteratedWreathProduct.card_of_card_eq_two`: if `|G| = 2`, level `n` has order
  `2 ^ (2 ^ n - 1)`.
-/

@[expose] public section

namespace IteratedWreathProduct

variable (G : Type*) [Group G]

/-- Level `n + 1` of the iterated wreath product is the regular wreath product of level `n` by
`G`, as groups. The underlying map is the identity. -/
def succMulEquiv (n : ℕ) :
    IteratedWreathProduct G (n + 1) ≃* IteratedWreathProduct G n ≀ᵣ G :=
  { Equiv.refl _ with map_mul' := fun _ _ => rfl }

lemma succMulEquiv_apply (n : ℕ) (g : IteratedWreathProduct G (n + 1)) :
    succMulEquiv G n g = g := rfl

/-- Iterated wreath products of a finite `p`-group are `p`-groups. -/
theorem isPGroup {p : ℕ} [Fact p.Prime] [Finite G] (hG : IsPGroup p G) (n : ℕ) :
    IsPGroup p (IteratedWreathProduct G n) := by
  obtain ⟨m, hm⟩ := hG.exists_card_eq
  refine IsPGroup.of_card (n := m * ∑ i ∈ Finset.range n, Nat.card G ^ i) ?_
  rw [IteratedWreathProduct.card, hm, ← pow_mul]

omit [Group G] in
/-- The automorphism group of the binary tree of depth `n` has order `2 ^ (2 ^ n - 1)`. -/
theorem card_of_card_eq_two [Finite G] (hG : Nat.card G = 2) (n : ℕ) :
    Nat.card (IteratedWreathProduct G n) = 2 ^ (2 ^ n - 1) := by
  rw [IteratedWreathProduct.card, hG, Nat.geomSum_eq le_rfl]
  simp

/-- The iterated wreath product of a group of order `2` is a `2`-group. -/
theorem isPGroup_two [Finite G] (hG : Nat.card G = 2) (n : ℕ) :
    IsPGroup 2 (IteratedWreathProduct G n) :=
  IsPGroup.of_card (card_of_card_eq_two G hG n)

end IteratedWreathProduct
