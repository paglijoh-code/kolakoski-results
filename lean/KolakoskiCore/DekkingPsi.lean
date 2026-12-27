/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# The projection Ψ (level-set form)

For `f` on a finite set `X`, with distinct values `v_1 < … < v_r` (the sorted image),
`Ψ(f) = Σ_{i<r} (v_{i+1} − v_i) u({f ≥ v_{i+1}})`. Up to the term `v_1 u(X)` (zero in the application,
`u(X) = 0`), this is `Σ_j (f_(j) − f_(j+1)) u(A_j)` with ties merged. Ties give zero
gaps, so no choice of rearrangement is needed.

The coordinates `u` are abstract, with the properties the construction gives:
* `u A` is a unit vector for proper nonempty `A`;
* `u A ⟂ u B` when `|A| ≠ |B|`;
* `u (σ A) = R (u A)` for a linear map `R` attached to `σ` (`R = R_{π(g)}` in the application).

Proved:
* `psi_equivariant`: `Ψ(f ∘ σ⁻¹) = R Ψ(f)`.
* `psi_norm_sq`: `‖Ψ f‖²` is the sum of squared gaps (Pythagoras over distinct sizes).
* `psi_lower`: `(max f − min f)² ≤ |X| ‖Ψ f‖²`.
* `psi_unit_lower`: for `f ≥ 0` with a zero and `Σ f² = 1`, `1 ≤ |X|² ‖Ψ f‖²`. With
  `|X| = 2^H` this is `‖Ψ(f)‖² ≥ 4^{−H}`.
-/

namespace Kol.Dek

open Finset

set_option linter.unusedSectionVars false

variable {X V : Type*} [Fintype X] [DecidableEq X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The upper level set `{f ≥ b}`. -/
noncomputable def lev (f : X → ℝ) (b : ℝ) : Finset X := univ.filter fun x => b ≤ f x

/-- Ψ along a list of levels. -/
noncomputable def psiL (u : Finset X → V) (f : X → ℝ) : List ℝ → V
  | a :: b :: rest => (b - a) • u (lev f b) + psiL u f (b :: rest)
  | _ => 0

/-- The gaps of a list of levels. -/
def gaps : List ℝ → List ℝ
  | a :: b :: rest => (b - a) :: gaps (b :: rest)
  | _ => []

/-- The sorted distinct values of `f`. -/
noncomputable def levels (f : X → ℝ) : List ℝ := (univ.image f).sort (· ≤ ·)

/-- **Ψ.** -/
noncomputable def psi (u : Finset X → V) (f : X → ℝ) : V := psiL u f (levels f)

theorem gaps_sum (a : ℝ) (rest : List ℝ) :
    (gaps (a :: rest)).sum + a = (a :: rest).getLast (List.cons_ne_nil _ _) := by
  induction rest generalizing a with
  | nil => simp [gaps]
  | cons b rest ih =>
    simp only [gaps, List.sum_cons, List.getLast_cons_cons]
    rw [← ih b]; ring

theorem gaps_length (l : List ℝ) : (gaps l).length + 1 ≤ l.length + 1 := by
  match l with
  | [] => simp [gaps]
  | [a] => simp [gaps]
  | a :: b :: rest =>
    have := gaps_length (b :: rest)
    simp only [gaps, List.length_cons] at *; omega

/-- Cauchy–Schwarz for lists. -/
theorem sq_sum_le (cs : List ℝ) : cs.sum ^ 2 ≤ cs.length * (cs.map (· ^ 2)).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons]
    push_cast
    have hq : 0 ≤ (cs.map (· ^ 2)).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; positivity
    rcases Nat.eq_zero_or_pos cs.length with h | h
    · rw [List.length_eq_zero_iff.1 h]; simp
    · have hn : (0 : ℝ) < cs.length := by exact_mod_cast h
      nlinarith [sq_nonneg ((cs.length : ℝ) * c - cs.sum), mul_nonneg hn.le hq]

theorem lev_card_lt {f : X → ℝ} {b c : ℝ} (hbc : b < c) (hc : ∃ x, f x = b) :
    (lev f c).card < (lev f b).card := by
  obtain ⟨x, hx⟩ := hc
  apply card_lt_card
  refine ⟨fun y hy => ?_, fun h => ?_⟩
  · simp only [lev, mem_filter, mem_univ, true_and] at *; linarith
  · have : x ∈ lev f c := h (by simp [lev, hx])
    simp only [lev, mem_filter, mem_univ, true_and] at this; linarith

variable (u : Finset X → V)

theorem inner_psiL (v : V) (f : X → ℝ) (l : List ℝ)
    (h : ∀ c ∈ l.tail, inner ℝ v (u (lev f c)) = 0) : inner ℝ v (psiL u f l) = 0 := by
  match l with
  | [] => simp [psiL]
  | [a] => simp [psiL]
  | a :: b :: rest =>
    simp only [psiL, inner_add_right, inner_smul_right]
    rw [h b (by simp), inner_psiL v f (b :: rest) fun c hc => h c (List.mem_cons_of_mem _ hc)]
    simp

/-- **Pythagoras** along a strictly increasing list of attained levels above an attained one. -/
theorem psiL_norm_sq (hu1 : ∀ A : Finset X, A.Nonempty → A ≠ univ → ‖u A‖ = 1)
    (huo : ∀ A B : Finset X, A.card ≠ B.card → inner ℝ (u A) (u B) = 0) (f : X → ℝ) (l : List ℝ)
    (hl : l.Pairwise (· < ·)) (hatt : ∀ c ∈ l, ∃ x, f x = c) (x₀ : X)
    (hx₀ : ∀ c ∈ l, f x₀ ≤ c) :
    ‖psiL u f l‖ ^ 2 = ((gaps l).map (· ^ 2)).sum := by
  match l with
  | [] => simp [psiL, gaps]
  | [a] => simp [psiL, gaps]
  | a :: b :: rest =>
    have hab : a < b := List.rel_of_pairwise_cons hl (by simp)
    have hl' : (b :: rest).Pairwise (· < ·) := hl.of_cons
    have ih := psiL_norm_sq hu1 huo f (b :: rest) hl'
      (fun c hc => hatt c (List.mem_cons_of_mem _ hc)) x₀
      (fun c hc => hx₀ c (List.mem_cons_of_mem _ hc))
    have hbne : (lev f b).Nonempty := by
      obtain ⟨x, hx⟩ := hatt b (by simp); exact ⟨x, by simp [lev, hx]⟩
    have hbu : lev f b ≠ univ := by
      intro h
      have : x₀ ∈ lev f b := h ▸ mem_univ _
      simp only [lev, mem_filter, mem_univ, true_and] at this
      linarith [hx₀ a (by simp)]
    have horth : inner ℝ (u (lev f b)) (psiL u f (b :: rest)) = 0 := by
      apply inner_psiL
      intro c hc
      have hbc : b < c := List.rel_of_pairwise_cons hl' hc
      exact huo _ _ (ne_of_gt (lev_card_lt hbc (hatt b (by simp))))
    simp only [psiL, gaps, List.map_cons, List.sum_cons]
    rw [← ih, norm_add_sq_real, inner_smul_left, horth, norm_smul, hu1 _ hbne hbu]
    simp [sq_abs]

theorem levels_pairwise (f : X → ℝ) : (levels f).Pairwise (· < ·) :=
  List.sortedLT_iff_pairwise.1 (univ.image f).sortedLT_sort

theorem mem_levels {f : X → ℝ} {c : ℝ} : c ∈ levels f ↔ ∃ x, f x = c := by
  simp [levels]

/-- **Pythagoras for Ψ.** -/
theorem psi_norm_sq (hu1 : ∀ A : Finset X, A.Nonempty → A ≠ univ → ‖u A‖ = 1)
    (huo : ∀ A B : Finset X, A.card ≠ B.card → inner ℝ (u A) (u B) = 0) (f : X → ℝ) :
    ‖psi u f‖ ^ 2 = ((gaps (levels f)).map (· ^ 2)).sum := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · have : levels f = [] := by simp [levels, univ_eq_empty]
    simp [psi, this, psiL, gaps]
  · obtain ⟨y, hy⟩ := (univ : Finset X).exists_min_image f ⟨x, mem_univ _⟩
    exact psiL_norm_sq u hu1 huo f _ (levels_pairwise f) (fun c hc => mem_levels.1 hc) y
      fun c hc => by obtain ⟨z, rfl⟩ := mem_levels.1 hc; exact hy.2 z (mem_univ _)

/-- **Lower bound.** Any spread of `f` is controlled by `Ψ`: `(f x − f y)² ≤ |X| ‖Ψ f‖²`. -/
theorem psi_lower (hu1 : ∀ A : Finset X, A.Nonempty → A ≠ univ → ‖u A‖ = 1)
    (huo : ∀ A B : Finset X, A.card ≠ B.card → inner ℝ (u A) (u B) = 0) (f : X → ℝ)
    (x y : X) (hxy : f y ≤ f x) : (f x - f y) ^ 2 ≤ Fintype.card X * ‖psi u f‖ ^ 2 := by
  rw [psi_norm_sq u hu1 huo]
  have hl := levels_pairwise f
  obtain ⟨a, rest, hal⟩ : ∃ a rest, levels f = a :: rest := by
    cases h : levels f with
    | nil => exact absurd (mem_levels.2 ⟨x, rfl⟩) (by rw [h]; simp)
    | cons a rest => exact ⟨a, rest, rfl⟩
  rw [hal] at hl ⊢
  have hfx : f x ∈ a :: rest := hal ▸ mem_levels.2 ⟨x, rfl⟩
  have hfy : f y ∈ a :: rest := hal ▸ mem_levels.2 ⟨y, rfl⟩
  -- every member lies between the head and the last element
  have hlast : ∀ c ∈ a :: rest, c ≤ (a :: rest).getLast (List.cons_ne_nil _ _) := by
    intro c hc
    have := List.pairwise_iff_getElem.1 hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    rw [List.getLast_eq_getElem]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with h | h
    · simp [h]
    · exact (this i _ hi (by simp) h).le
  have hhead : ∀ c ∈ a :: rest, a ≤ c := by
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · rfl
    · exact (List.rel_of_pairwise_cons hl hc).le
  have hsum := gaps_sum a rest
  have hcs := sq_sum_le (gaps (a :: rest))
  have hlen : ((gaps (a :: rest)).length : ℝ) ≤ Fintype.card X := by
    have h1 := gaps_length (a :: rest)
    have h2 : (a :: rest).length ≤ Fintype.card X := by
      rw [← hal, levels, Finset.length_sort]
      exact (card_image_le).trans (card_univ.le)
    have : (gaps (a :: rest)).length ≤ Fintype.card X := by omega
    exact_mod_cast this
  have hq : 0 ≤ ((gaps (a :: rest)).map (· ^ 2)).sum :=
    List.sum_nonneg fun z hz => by obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz; positivity
  have hspread : f x - f y ≤ (gaps (a :: rest)).sum := by
    linarith [hlast _ hfx, hhead _ hfy]
  have h0 : 0 ≤ f x - f y := by linarith
  calc (f x - f y) ^ 2 ≤ (gaps (a :: rest)).sum ^ 2 := pow_le_pow_left₀ h0 hspread 2
    _ ≤ _ := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_right hlen hq

/-- **The bound** `‖Ψ(f)‖² ≥ 4^{−H}` (with `|X| = 2^H`): for `f ≥ 0` with a zero and
`Σ f² = 1`, `1 ≤ |X|² ‖Ψ f‖²`. -/
theorem psi_unit_lower (hu1 : ∀ A : Finset X, A.Nonempty → A ≠ univ → ‖u A‖ = 1)
    (huo : ∀ A B : Finset X, A.card ≠ B.card → inner ℝ (u A) (u B) = 0) (f : X → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (y : X) (hy : f y = 0) (hf1 : ∑ x, f x ^ 2 = 1) :
    1 ≤ (Fintype.card X : ℝ) ^ 2 * ‖psi u f‖ ^ 2 := by
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.2 ⟨y⟩
  obtain ⟨x, hx⟩ : ∃ x, 1 ≤ Fintype.card X * f x ^ 2 := by
    by_contra hc
    push Not at hc
    have : ∑ x : X, f x ^ 2 < ∑ _x : X, 1 / (Fintype.card X : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ⟨y, mem_univ _⟩ fun x _ => by
        rw [lt_div_iff₀ hn]; linarith [hc x]
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hn.ne', hf1] at this
    exact lt_irrefl _ this
  have := psi_lower u hu1 huo f x y (by rw [hy]; exact hf0 x)
  rw [hy, sub_zero] at this
  nlinarith

/-- **Equivariance.** If `u (σ A) = R (u A)` for a linear `R`, then `Ψ(f ∘ σ⁻¹) = R Ψ(f)`. -/
theorem psi_equivariant (σ : Equiv.Perm X) (R : V →ₗ[ℝ] V)
    (hR : ∀ A : Finset X, u (A.map σ.toEmbedding) = R (u A)) (f : X → ℝ) :
    psi u (f ∘ σ.symm) = R (psi u f) := by
  have hlev : ∀ b, lev (f ∘ σ.symm) b = (lev f b).map σ.toEmbedding := by
    intro b; ext x
    simp only [lev, mem_filter, mem_univ, true_and, Function.comp, mem_map_equiv]
  have himg : univ.image (f ∘ σ.symm) = univ.image f := by
    ext c; simp only [mem_image, mem_univ, true_and, Function.comp]
    exact ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun ⟨x, hx⟩ => ⟨σ x, by simp [hx]⟩⟩
  have key : ∀ l : List ℝ, psiL u (f ∘ σ.symm) l = R (psiL u f l) := by
    intro l
    induction l with
    | nil => simp [psiL]
    | cons a t ih =>
      match t, ih with
      | [], _ => simp [psiL]
      | b :: rest, ih => simp only [psiL, map_add, map_smul, hlev, hR, ih]
  simp only [psi, levels, himg, key]

end Kol.Dek
