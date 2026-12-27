/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Tactic.Ring

/-!
# Counting pairs constrained by a surjective homomorphism

Let `Δ : G →* H` be surjective and `Φ : H →* H` any homomorphism. The pairs `(a, b) ∈ G × G` with
`Δ a = Φ (Δ b)` form a subgroup, of order `|G|² / |H|`. This is the counting step of MacAulay's
order formula for the groups `J_n` (MacAulay 2026, Lemma 4).

## Main results

* `MonoidHom.card_pairLocus_mul_card`: `|{(a, b) | Δ a = Φ (Δ b)}| · |H| = |G|²`.
-/

@[expose] public section

namespace MonoidHom

variable {G H : Type*} [Group G] [Group H]

/-- The subgroup of pairs `(a, b)` with `Δ a = Φ (Δ b)`. -/
def pairLocus (Δ : G →* H) (Φ : H →* H) : Subgroup (G × G) :=
  MonoidHom.eqLocus (Δ.comp (MonoidHom.fst G G)) ((Φ.comp Δ).comp (MonoidHom.snd G G))

lemma mem_pairLocus {Δ : G →* H} {Φ : H →* H} {x : G × G} :
    x ∈ pairLocus Δ Φ ↔ Δ x.1 = Φ (Δ x.2) := Iff.rfl

/-- `|{(a, b) ∈ G × G | Δ a = Φ (Δ b)}| · |H| = |G|²` for surjective `Δ`. -/
theorem card_pairLocus_mul_card (Δ : G →* H) (hΔ : Function.Surjective Δ) (Φ : H →* H) :
    Nat.card (pairLocus Δ Φ) * Nat.card H = Nat.card G ^ 2 := by
  set S := pairLocus Δ Φ
  let π : S →* G := (MonoidHom.snd G G).comp S.subtype
  have hπ : Function.Surjective π := by
    intro b
    obtain ⟨a, ha⟩ := hΔ (Φ (Δ b))
    exact ⟨⟨(a, b), ha⟩, rfl⟩
  have e : π.ker ≃ Δ.ker :=
    { toFun := fun x => ⟨x.1.1.1, by
        have h1 : Δ x.1.1.1 = Φ (Δ x.1.1.2) := x.1.2
        have h2 : x.1.1.2 = 1 := x.2
        rw [MonoidHom.mem_ker, h1, h2, map_one, map_one]⟩
      invFun := fun k => ⟨⟨(k.1, 1), by
        show Δ k.1 = Φ (Δ 1)
        rw [k.2, map_one, map_one]⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨a, b⟩, hab⟩, hb⟩
        have hb' : b = 1 := hb
        subst hb'
        rfl
      right_inv := fun _ => rfl }
  have hS : Nat.card S = Nat.card G * Nat.card Δ.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv,
      Nat.card_congr e]
  have hG : Nat.card G = Nat.card H * Nat.card Δ.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup Δ.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective Δ hΔ).toEquiv]
  rw [hS, sq]
  nth_rw 2 [hG]
  ring

end MonoidHom
