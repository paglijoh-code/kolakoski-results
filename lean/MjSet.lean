/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.MacaulayJ

/-!
# macaulay-conjecture: `K_{n+1}` is given by MacAulay's condition

`mem_succ`: `g` is in `K_{n+1}` if and only if both sections are in `K_n` and
`Δ_n(g_L) = Φ(Δ_n(g_R))`. This is the recursion that defines `J_{n+1}`. The proof compares orders.
-/

namespace Kol.MJ

open BinaryTreeAut Kol.MC DihedralGroup

variable {p q : ℕ}

lemma card_succ_eq (hpq : Odd ((q : ℤ) - p)) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (KK p q (n + 1)) * Nat.card (DihedralGroup (2 ^ (n / 2))) =
      2 * Nat.card (KK p q n) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hr := jexp_rec (m + 2) (by omega)
  rw [show m + 2 - 1 = m + 1 by omega] at hr
  rw [DihedralGroup.nat_card]
  change Nat.card (K p q (m + 1)) * _ = 2 * Nat.card (K p q m) ^ 2
  rw [card_K p q hpq, card_K p q hpq, ← pow_mul', ← hr, pow_add]
  ring

/-- **The recursion of `J`, for `K`.** -/
theorem mem_succ (hpq : Odd ((q : ℤ) - p)) {n : ℕ} (hn : 1 ≤ n) (g : BinaryTreeAut (n + 1)) :
    g ∈ KK p q (n + 1) ↔ secL g ∈ KK p q n ∧ secR g ∈ KK p q n ∧
      Dl p q n (secL g) = Ph p q n (Dl p q n (secR g)) := by
  have hG := good hpq n
  have hD := hG.2.1
  have hJ := jcond hG
  refine ⟨fun h => ⟨(secs_mem h).1, (secs_mem h).2, hJ g h⟩, fun ⟨hL, hR, hΔ⟩ => ?_⟩
  let L := MonoidHom.pairLocus (DlHom hD) (Ph p q n)
  let F : KK p q (n + 1) → C2 × L := fun g =>
    (rootFlip g.1, ⟨(⟨secL g.1, (secs_mem g.2).1⟩, ⟨secR g.1, (secs_mem g.2).2⟩),
      MonoidHom.mem_pairLocus.2 (hJ g.1 g.2)⟩)
  have hF : Function.Injective F := by
    rintro ⟨g, hg⟩ ⟨h, hh⟩ e
    simp only [F, Prod.mk.injEq, Subtype.mk.injEq] at e
    exact Subtype.ext (ext_iff'.2 ⟨e.2.1, e.2.2, e.1⟩)
  have h2 := MonoidHom.card_pairLocus_mul_card (DlHom hD) (dl_surj hpq hn) (Ph p q n)
  have hC2 : Nat.card C2 = 2 := by simp [C2]
  have hle : Nat.card (C2 × L) ≤ Nat.card (KK p q (n + 1)) := by
    rw [Nat.card_prod, hC2]
    have h3 := card_succ_eq hpq hn
    rw [← h2, ← mul_assoc] at h3
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h3).ge
  obtain ⟨⟨k, hk⟩, e⟩ := (hF.bijective_of_nat_card_le hle).2
    (rootFlip g, ⟨(⟨secL g, hL⟩, ⟨secR g, hR⟩), MonoidHom.mem_pairLocus.2 hΔ⟩)
  simp only [F, Prod.mk.injEq, Subtype.mk.injEq] at e
  have : k = g := ext_iff'.2 ⟨e.2.1, e.2.2, e.1⟩
  exact this ▸ hk

/-- Every element of `Aut(T_2)` is in `K_1`. -/
lemma mem_one (g : BinaryTreeAut 1) : g ∈ KK p q 1 := by
  have h : KK p q 1 = ⊤ := by
    refine Subgroup.eq_top_of_card_eq _ ?_
    change Nat.card (K p q 0) = _
    rw [card_K_zero, card_one]
  rw [h]; exact Subgroup.mem_top _

end Kol.MJ
