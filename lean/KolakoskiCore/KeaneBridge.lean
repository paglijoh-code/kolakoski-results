/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.KeaneFlip
import KolakoskiCore.TargetsBridge

/-!
# Theorem 12 of keane-criteria for the statements of `TargetsCore.lean`

`TargetsCore.lean` states `F_{r,d,k}` as `Tgt.Frdk`, with the
parent signs as a list indexed from `u(r−d−k)` and the minimum taken by a fold, and the
hypothesis as `Tgt.FlipRobustDiverges` (`∃ k ≥ 1`). This file proves, on those statements:

* `Frdk_nonneg` and `Frdk_mul_le`: this `F_{r,d,k}` is `≥ 0` and satisfies (9) of `KeaneFlip.lean`
  (its minimum is at most the cost of the signs `g = a sign(b)` of `KeaneFlip.lean`);
* `Tgt.keane_of_flipRobustDiverges : Tgt.FlipRobustDiverges → Tgt.Keane`.

The two definitions of `F` are not identified (that would need the converse inequality); only
what the Keane step uses is proved.
-/

namespace Kol
namespace Keane

open Finset Filter Topology

lemma foldl_min_le {α : Type*} (f : α → ℚ) :
    ∀ (l : List α) (a : ℚ), l.foldl (fun b g => min b (f g)) a ≤ a ∧
      ∀ g ∈ l, l.foldl (fun b g => min b (f g)) a ≤ f g
  | [], a => ⟨le_rfl, fun g hg => absurd hg List.not_mem_nil⟩
  | x :: l, a => by
    obtain ⟨h1, h2⟩ := foldl_min_le f l (min a (f x))
    refine ⟨h1.trans (min_le_left _ _), fun g hg => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h1.trans (min_le_right _ _)
    · exact h2 g hg

lemma le_foldl_min {α : Type*} (f : α → ℚ) (c : ℚ) :
    ∀ (l : List α) (a : ℚ), c ≤ a → (∀ g ∈ l, c ≤ f g) → c ≤ l.foldl (fun b g => min b (f g)) a
  | [], _, ha, _ => ha
  | x :: l, _, ha, hl => le_foldl_min f c l _ (le_min ha (hl x (List.mem_cons_self ..)))
      (fun g hg => hl g (List.mem_cons_of_mem _ hg))

lemma flipCost_nonneg (r d k : ℕ) (g : List Bool) : 0 ≤ Tgt.flipCost r d k g :=
  Finset.sum_nonneg fun e _ => by split_ifs <;> [(unfold lw xt; positivity); exact le_rfl]

lemma WF_le {r d k : ℕ} {g : List Bool} (hg : g.length = N (r - d - k)) :
    Tgt.WF r d k ≤ Tgt.flipCost r d k g := by
  unfold Tgt.WF
  rw [← Tgt.costOf_edgeData]
  exact (foldl_min_le _ _ _).2 g ((mem_allLists _ _).2 hg)

lemma WF_nonneg (r d k : ℕ) : 0 ≤ Tgt.WF r d k := by
  unfold Tgt.WF
  refine le_foldl_min _ 0 _ _ ?_ fun g _ => ?_
  · rw [Tgt.costOf_edgeData]; exact flipCost_nonneg _ _ _ _
  · rw [Tgt.costOf_edgeData]; exact flipCost_nonneg _ _ _ _

/-- The signs of a set `S` of parents of `row q`, as the list of `TargetsCore.lean` (index `A − u q`). -/
def signList (q : ℕ) (S : Finset ℕ) : List Bool :=
  (List.range (N q)).map fun i => decide (u q + i ∈ S)

lemma signList_getD {q : ℕ} (S : Finset ℕ) {A : ℕ} (hA : A ∈ row q) :
    (signList q S).getD (A - u q) false = decide (A ∈ S) := by
  have h := Finset.mem_Ico.1 hA
  have hlt : A - u q < N q := by simp only [N]; omega
  rw [List.getD_eq_getElem _ _ (by simp [signList, hlt])]
  simp [signList, show u q + (A - u q) = A by omega]

/-- The cost of the list of `S` in `TargetsCore.lean` is this file's `cost` of `S`. -/
lemma flipCost_signList (n k q : ℕ) (S : Finset ℕ) :
    Tgt.flipCost (q + k + (n + 1)) (n + 1) k (signList q S) = cost (q + k) n k S := by
  have e1 : q + k + (n + 1) - (n + 1) - k = q := by omega
  have e2 : q + k + (n + 1) - (n + 1) = q + k := by omega
  unfold Tgt.flipCost cost
  rw [e1, e2, show n + 1 - 1 = n from rfl, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h1, h2, -⟩ := mem_redges.1 he
  have hs : ∀ x, Tgt.sigma (n + 1) k x = ofs n k x := fun x => by
    unfold Tgt.sigma ofs; rw [show n + 1 + k - 1 = n + k by omega]; rfl
  rw [signList_getD S (parent_mem_row h1), signList_getD S (parent_mem_row h2), hs, hs,
    lw_xt, ← tQ_succ]
  unfold guess
  congr 1
  cases decide (parent k e.1 ∈ S) <;> cases decide (parent k e.2 ∈ S) <;>
    cases ofs n k e.1 <;> cases ofs n k e.2 <;> simp

lemma Frdk_nonneg (r d k : ℕ) : 0 ≤ Tgt.Frdk r d k :=
  div_nonneg (WF_nonneg r d k) (Ent_nonneg _ _)

/-- **`Tgt.Frdk` satisfies (9).** -/
theorem Frdk_mul_le {r d k : ℕ} (hd : 1 ≤ d) (hk : d + k ≤ r) :
    Tgt.Frdk r d k * EV r d ≤ 2 * (EV r d - EV r (d + k)) := by
  have hW : Tgt.WF r d k ≤ 2 * (EV r d - EV r (d + k)) := by
    obtain ⟨n, q, rfl, rfl⟩ := split_rd hd hk
    have hlen : (signList q (Sb n k q)).length = N (q + k + (n + 1) - (n + 1) - k) := by
      simp only [signList, List.length_map, List.length_range]; congr 1; omega
    refine (WF_le hlen).trans ?_
    rw [flipCost_signList]
    refine (cost_Sb_le n k q).trans (le_of_eq ?_)
    unfold EV
    rw [show q + k + (n + 1) - (n + 1) = q + k by omega,
      show q + k + (n + 1) - (n + 1 + k) = q by omega]
  unfold Tgt.Frdk
  change Tgt.WF r d k / EV r d * EV r d ≤ _
  rcases (EV_nonneg r d).lt_or_eq with h | h
  · rw [div_mul_cancel₀ _ h.ne']; exact hW
  · have h0 : Tgt.WF r d k / EV r d * EV r d = 0 := by rw [← h, mul_zero]
    rw [h0]; exact (WF_nonneg r d k).trans hW

end Keane

namespace Tgt

/-- **keane-criteria (3.5)** for `Tgt.Frdk`: for some fixed `k ≥ 1`,
`Σ_{1 ≤ d ≤ ⌊r/4⌋ − k} F_{r,d,k} → ∞` implies Keane. -/
theorem keane_of_flipRobustDiverges (h : FlipRobustDiverges) : Keane := by
  obtain ⟨k, hk, hdiv⟩ := h
  exact keane_iff.2 (Keane.keane_of_window hk (fun r d => Frdk r d k)
    (fun r d => Keane.Frdk_nonneg r d k) (fun _ _ hd hk' => Keane.Frdk_mul_le hd hk') hdiv)

end Tgt
end Kol
