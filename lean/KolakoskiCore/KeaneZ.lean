/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.KeaneBridge

/-!
# keane-criteria, Theorem 13: `Z_r → ∞ ⇒ Keane`, given the second inequality of (3.6)

Public note `results/measures/keane-criteria`, Theorem 13. (G) stands for (3.6) and its consequence.
The statements are those of `TargetsWalk.lean`: `Tgt.Zr`, `Tgt.ZDiverges`, `Tgt.Dr`, and
(G)'s second inequality `Tgt.GSecond k : [D_r − 2^H/N_r]_+² Z_r ≤ 3k + 500`.

* `Tgt.keane_of_GSecond`: `GSecond k` and `Z_r → ∞` (same `k`) give Keane. This is the step
  "sum complete rows and the last partial row" through `Keane.keane_of_boundR`.
* `Tgt.keane_of_Z`: `(∀ k ≥ 1, GSecond k) → ZDiverges → Keane`.
* `Tgt.GSecond_of_comp`: `GSecond k` follows from the same bound for the competitor spins
  `p = sign(x)` (`Tgt.pComp`), the one the note's proof uses (`Z_r ≤ Zcost(pComp)`).

What is left of (G) is the finite inequality `Tgt.GComp k` for the competitor, whose proof in
the note has three parts: vertical cost and the variance part of the boundary cost (each at most
the variance loss, `≤ 3k N_r` after the window telescope) and the Gram/Schur bound
`Σ ρ m (b_A − b_B)² ≤ 500 N_r`. Everything is finite; no measure theory.
-/

namespace Kol
namespace Tgt

open Finset Filter Topology

lemma foldl_max_ge : ∀ (l : List ℚ) (a : ℚ), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], a => ⟨le_rfl, fun x hx => absurd hx List.not_mem_nil⟩
  | y :: l, a => by
    obtain ⟨h1, h2⟩ := foldl_max_ge l (max a y)
    refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx

lemma foldl_add_nonneg (g : ℕ → ℚ) (hg : ∀ z, 0 ≤ g z) :
    ∀ (l : List ℕ) (a : ℚ), 0 ≤ a → 0 ≤ l.foldl (fun s z => s + g z) a
  | [], _, ha => ha
  | z :: l, _, ha => foldl_add_nonneg g hg l _ (add_nonneg ha (hg z))

/-- Every initial part of `I_r` is within `D_r N_r` of balance. -/
lemma abs_le_Dr {r j : ℕ} (hj : j ≤ N r) : (|d (seg (u r) (u r + j))| : ℚ) ≤ N r * Dr r := by
  have hN : (0 : ℚ) < N r := by exact_mod_cast N_pos r
  have hmem : (|d (seg (u r) (u r + j))| : ℚ) ∈
      (List.range (N r + 1)).map fun j => (|d (seg (u r) (u r + j))| : ℚ) :=
    List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩
  have := (foldl_max_ge _ 0).2 _ hmem
  unfold Dr
  rw [mul_div_cancel₀ _ hN.ne']
  exact this

lemma Zterm_nonneg (r k : ℕ) (p : ℕ → List Bool → Bool) (d : ℕ) : 0 ≤ Zterm r k p d := by
  unfold Zterm
  refine div_nonneg (add_nonneg (Finset.sum_nonneg fun x _ => tQ_nonneg _ _)
    (foldl_add_nonneg _ (fun z => ?_) _ _ le_rfl)) (Keane.Ent_nonneg _ _)
  refine mul_nonneg ?_ (le_min (Finset.sum_nonneg fun x _ => tQ_nonneg _ _)
    (Finset.sum_nonneg fun x _ => tQ_nonneg _ _))
  simp only [rho]
  positivity

lemma Zcost_nonneg (r k : ℕ) (p : ℕ → List Bool → Bool) : 0 ≤ Zcost r k p :=
  Finset.sum_nonneg fun d _ => Zterm_nonneg r k p d

lemma Zr_nonneg (r k : ℕ) : 0 ≤ Zr r k :=
  le_ciInf fun p => by exact_mod_cast Zcost_nonneg r k p

lemma Zr_le (r k : ℕ) (p : ℕ → List Bool → Bool) : Zr r k ≤ Zcost r k p :=
  ciInf_le ⟨0, by
    rintro _ ⟨p, rfl⟩
    show (0 : ℝ) ≤ (Zcost r k p : ℝ)
    exact_mod_cast Zcost_nonneg r k p⟩ p

/-- **(G) ⇒ Keane.** If `[D_r − 2^H/N_r]_+² Z_r ≤ 3k + 500` for every `r` and `Z_r → ∞`
(the same `k`), then Keane holds. -/
theorem keane_of_GSecond {k : ℕ} (hG : GSecond k)
    (hZ : Tendsto (fun r => Zr r k) atTop atTop) : Keane := by
  refine keane_iff.2 (Keane.keane_of_boundR (fun r => Zr r k) (3 * k + 500) (by positivity) hZ
    fun r j hj hZ0 => ?_)
  have hN : (0 : ℝ) < N r := by exact_mod_cast N_pos r
  have hD : (|d (seg (u r) (u r + j))| : ℝ) ≤ N r * (Dr r : ℝ) := by
    have := abs_le_Dr hj; exact_mod_cast this
  set Y : ℝ := ((max 0 (Dr r - 2 ^ (r / 4) / N r) : ℚ) : ℝ)
  have hY : Y = max 0 ((Dr r : ℝ) - 2 ^ (r / 4) / N r) := by simp [Y]
  have hM : max ((|d (seg (u r) (u r + j))| : ℝ) - 2 ^ (r / 4)) 0 ≤ N r * Y := by
    rw [hY]
    refine max_le ?_ (mul_nonneg hN.le (le_max_left _ _))
    calc (|d (seg (u r) (u r + j))| : ℝ) - 2 ^ (r / 4) ≤ N r * Dr r - 2 ^ (r / 4) := by linarith
      _ = N r * ((Dr r : ℝ) - 2 ^ (r / 4) / N r) := by field_simp
      _ ≤ N r * max 0 ((Dr r : ℝ) - 2 ^ (r / 4) / N r) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hN.le
  have hM0 : 0 ≤ max ((|d (seg (u r) (u r + j))| : ℝ) - 2 ^ (r / 4)) 0 := le_max_right _ _
  have hG' := hG r
  calc Zr r k * max ((|d (seg (u r) (u r + j))| : ℝ) - 2 ^ (r / 4)) 0 ^ 2
      ≤ Zr r k * (N r * Y) ^ 2 := by gcongr
    _ = N r ^ 2 * (Y ^ 2 * Zr r k) := by ring
    _ ≤ N r ^ 2 * (3 * k + 500) := by gcongr
    _ = (3 * k + 500) * N r ^ 2 := by ring

/-- **keane-criteria, Theorem 13:** given the second inequality of (3.6) at every `k ≥ 1`, `Z_r → ∞` implies Keane. -/
theorem keane_of_Z (hG : ∀ k ≥ 1, GSecond k) (h : ZDiverges) : Keane := by
  obtain ⟨k, hk, hZ⟩ := h
  exact keane_of_GSecond (hG k hk) hZ

/-- (G)'s second inequality for the competitor spins `p = sign(x)` (the open finite step). -/
def GComp (k : ℕ) : Prop :=
  ∀ r, ((max 0 (Dr r - 2 ^ (r / 4) / N r) : ℚ) : ℝ) ^ 2 * (Zcost r k pComp : ℝ) ≤ 3 * k + 500

/-- The competitor bound gives `GSecond`: `Z_r ≤ Zcost(pComp)`. -/
theorem GSecond_of_comp {k : ℕ} (h : GComp k) : GSecond k := fun r =>
  (mul_le_mul_of_nonneg_left (Zr_le r k pComp) (sq_nonneg _)).trans (h r)

end Tgt
end Kol
