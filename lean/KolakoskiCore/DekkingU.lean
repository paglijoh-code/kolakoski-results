/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import KolakoskiCore.DekkingPsi
import KolakoskiCore.DekkingStab
import KolakoskiCore.DekkingTreeAut

/-!
# The coordinates `u`

"For each orbit of proper nonempty subsets choose a representative `A`. Assign a separate
coordinate `e_A` and put `u(gA) = (-1)^{ℓ·π(g)} e_A`." Here `ℓ = ℓ_O` is a character killing the
stabilizer of the representative (`hkill`), which makes the sign well defined, and `R_b` acts on
the coordinate `e_O` by `(-1)^{ℓ_O·b}`.

Proved, for an abstract action of a group `G` on `X` with `π : G →* (ℤ/2)²` and `hkill`:
* `uVec_norm`: `‖u A‖ = 1` for proper nonempty `A`;
* `uVec_orth`: `|A| ≠ |B| → u A ⟂ u B`;
* `uVec_equivariant`: `u (g A) = R_{π g} (u A)`.

Then, for `X = Str (n+2)`, `G = CG (n+2)`: `psiK_equivariant` and `psiK_unit_lower`.
-/

namespace Kol.Dek

open Finset Multiplicative

set_option linter.unusedSectionVars false

#guard dot2 (1, 0) (1, 1) = 1

/-- The sign `(-1)^c` of `c ∈ ℤ/2`. -/
def sgn (c : ZMod 2) : ℝ := if c = 0 then 1 else -1

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn, h, h10]

theorem sgn_sq (a : ZMod 2) : sgn a * sgn a = 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> simp [sgn, h10]

theorem dot2_add (ℓ a b : ZMod 2 × ZMod 2) : dot2 ℓ (a + b) = dot2 ℓ a + dot2 ℓ b := by
  simp only [dot2, Prod.fst_add, Prod.snd_add]; ring

section Abstract

variable {X : Type*} [Fintype X] [DecidableEq X] {G : Type*} [Group G]
  (act : G →* Equiv.Perm X) (π : G →* Multiplicative (ZMod 2 × ZMod 2))

theorem mem_mapg {X G : Type*} [DecidableEq X] [Group G] (act : G →* Equiv.Perm X)
    (A : Finset X) (g : G) (x : X) : x ∈ A.map (act g).toEmbedding ↔ (act g⁻¹) x ∈ A := by
  rw [mem_map_equiv, map_inv, Equiv.Perm.inv_def]

/-- Orbit relation on `Finset X`. -/
def orbRel (A B : Finset X) : Prop := ∃ g : G, A.map (act g).toEmbedding = B

theorem orbRel_equiv : Equivalence (orbRel act (G := G) (X := X)) where
  refl A := ⟨1, by ext x; rw [mem_mapg]; simp⟩
  symm := by
    rintro A B ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    ext x; rw [mem_mapg, mem_mapg]
    simp only [map_inv, inv_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  trans := by
    rintro A B C ⟨g, rfl⟩ ⟨h, rfl⟩
    refine ⟨h * g, ?_⟩
    ext x; rw [mem_mapg, mem_mapg, mem_mapg]
    simp only [mul_inv_rev, map_mul, Equiv.Perm.mul_apply]

/-- The orbit setoid. -/
def orbSetoid : Setoid (Finset X) := ⟨orbRel act, orbRel_equiv act⟩

/-- The set of orbits. -/
abbrev Orb := Quotient (orbSetoid act)

open Classical in
noncomputable instance : Fintype (Orb act) := Quotient.fintype _

open Classical in
noncomputable instance : DecidableEq (Orb act) := inferInstance

/-- The coordinate space. -/
abbrev VK := EuclideanSpace ℝ (Orb act)

variable (hkill : ∀ A : Finset X, A.Nonempty → A ≠ univ →
  ∃ ℓ : ZMod 2 × ZMod 2, ℓ ≠ 0 ∧ ∀ g : G, A.map (act g).toEmbedding = A →
    dot2 ℓ (toAdd (π g)) = 0)

open Classical in
/-- The character `ℓ_O` chosen for the representative of `O`. -/
noncomputable def ellO (O : Orb act) : ZMod 2 × ZMod 2 :=
  if h : (Quotient.out O).Nonempty ∧ Quotient.out O ≠ univ then
    Classical.choose (hkill (Quotient.out O) h.1 h.2) else 0

/-- A group element moving the representative to `A`. -/
noncomputable def gOf (A : Finset X) : G :=
  Classical.choose (Quotient.mk_out (s := orbSetoid act) A)

theorem gOf_spec (A : Finset X) :
    (Quotient.out (Quotient.mk (orbSetoid act) A)).map (act (gOf act A)).toEmbedding = A :=
  Classical.choose_spec (Quotient.mk_out (s := orbSetoid act) A)

/-- Properness (nonempty and not everything). -/
def Prp (A : Finset X) : Prop := A.Nonempty ∧ A ≠ univ

theorem prp_map (A : Finset X) (σ : Equiv.Perm X) : Prp (A.map σ.toEmbedding) ↔ Prp A := by
  unfold Prp
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun h => h2 ?_⟩
    subst h
    ext x; simp [mem_map_equiv]
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun h => h2 ?_⟩
    apply eq_univ_of_card
    have := congrArg card h
    simpa using this

open Classical in
/-- The sign attached to `A`. -/
noncomputable def sgnA (A : Finset X) : ℝ :=
  sgn (dot2 (ellO act π hkill (Quotient.mk (orbSetoid act) A)) (toAdd (π (gOf act A))))

open Classical in
/-- **The coordinates `u`.** -/
noncomputable def uVec (A : Finset X) : VK act :=
  if Prp A then sgnA act π hkill A • EuclideanSpace.single (Quotient.mk (orbSetoid act) A) (1 : ℝ)
  else 0

open Classical in
/-- `R_b`: multiply the coordinate `O` by `(-1)^{ℓ_O·b}`. -/
noncomputable def Rb (b : ZMod 2 × ZMod 2) : VK act →ₗ[ℝ] VK act where
  toFun v := WithLp.toLp 2 (fun O => sgn (dot2 (ellO act π hkill O) b) * v O)
  map_add' v w := by ext O; simp [mul_add]
  map_smul' c v := by ext O; simp; ring

theorem Rb_single (b : ZMod 2 × ZMod 2) (O : Orb act) :
    Rb act π hkill b (EuclideanSpace.single O (1 : ℝ)) =
      sgn (dot2 (ellO act π hkill O) b) • EuclideanSpace.single O (1 : ℝ) := by
  ext P
  by_cases h : P = O <;> simp [Rb, h]

theorem sgnA_sq (A : Finset X) : sgnA act π hkill A * sgnA act π hkill A = 1 := sgn_sq _

theorem uVec_norm (A : Finset X) (hA : A.Nonempty) (hA' : A ≠ univ) :
    ‖uVec act π hkill A‖ = 1 := by
  rw [uVec, if_pos ⟨hA, hA'⟩, norm_smul]
  have : ‖sgnA act π hkill A‖ = 1 := by
    have h := sgnA_sq act π hkill A
    have h2 : |sgnA act π hkill A| * |sgnA act π hkill A| = 1 := by
      rw [← abs_mul, h, abs_one]
    have h3 : 0 ≤ |sgnA act π hkill A| := abs_nonneg _
    rw [Real.norm_eq_abs]; nlinarith
  rw [this]; simp

theorem uVec_orth (A B : Finset X) (h : A.card ≠ B.card) :
    inner ℝ (uVec act π hkill A) (uVec act π hkill B) = 0 := by
  by_cases hA : Prp A
  swap
  · simp [uVec, hA]
  by_cases hB : Prp B
  swap
  · simp [uVec, hB]
  have hne : Quotient.mk (orbSetoid act) A ≠ Quotient.mk (orbSetoid act) B := by
    intro he
    obtain ⟨g, hg⟩ := Quotient.exact he
    apply h
    rw [← hg]; simp
  simp only [uVec, if_pos hA, if_pos hB, inner_smul_left, inner_smul_right]
  rw [EuclideanSpace.inner_single_left]
  simp [hne.symm]

theorem uVec_equivariant (g : G) (A : Finset X) :
    uVec act π hkill (A.map (act g).toEmbedding) =
      Rb act π hkill (toAdd (π g)) (uVec act π hkill A) := by
  by_cases hA : Prp A
  swap
  · have : ¬ Prp (A.map (act g).toEmbedding) := fun h => hA ((prp_map _ _).1 h)
    simp [uVec, hA, this]
  have hB : Prp (A.map (act g).toEmbedding) := (prp_map _ _).2 hA
  set B := A.map (act g).toEmbedding with hBdef
  have hO : Quotient.mk (orbSetoid act) B = Quotient.mk (orbSetoid act) A :=
    Quotient.sound ⟨g⁻¹, by
      ext x; rw [hBdef, mem_mapg, mem_mapg]
      simp only [map_inv, inv_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply]⟩
  set O := Quotient.mk (orbSetoid act) A with hOdef
  simp only [uVec, if_pos hA, if_pos hB, map_smul, hO, Rb_single]
  rw [smul_smul]
  congr 1
  -- representative and stabilizer element
  set r := Quotient.out O with hr
  have hrP : Prp r := by
    have := gOf_spec act A
    rw [← hOdef] at this
    rw [← hr] at this
    exact (prp_map _ _).1 (this ▸ hA)
  have hAg := gOf_spec act A
  have hBg := gOf_spec act B
  rw [hO, ← hr] at hBg
  rw [← hOdef, ← hr] at hAg
  set h : G := (gOf act B)⁻¹ * g * gOf act A with hh
  have key : ∀ (a b : G) (C : Finset X),
      (C.map (act a).toEmbedding).map (act b).toEmbedding = C.map (act (b * a)).toEmbedding := by
    intro a b C; ext x
    rw [mem_mapg, mem_mapg, mem_mapg]
    simp only [mul_inv_rev, map_mul, Equiv.Perm.mul_apply]
  have hstab : r.map (act h).toEmbedding = r := by
    calc r.map (act h).toEmbedding
        = ((r.map (act (gOf act A)).toEmbedding).map (act g).toEmbedding).map
            (act (gOf act B)⁻¹).toEmbedding := by rw [key, key, hh, mul_assoc]
      _ = B.map (act (gOf act B)⁻¹).toEmbedding := by rw [hAg, hBdef]
      _ = (r.map (act (gOf act B)).toEmbedding).map (act (gOf act B)⁻¹).toEmbedding := by
        rw [hBg]
      _ = r := by
        rw [key]; ext x; rw [mem_mapg]; simp
  have hP : r.Nonempty ∧ r ≠ univ := hrP
  have hE : ellO act π hkill O = Classical.choose (hkill r hP.1 hP.2) := by
    unfold ellO; exact dif_pos hP
  have hell : dot2 (ellO act π hkill O) (toAdd (π h)) = 0 := by
    rw [hE]
    exact (Classical.choose_spec (hkill r hP.1 hP.2)).2 h hstab
  have hmul : π (gOf act B) * π h = π g * π (gOf act A) := by
    rw [← map_mul, ← map_mul, hh]; congr 1; group
  have hd : dot2 (ellO act π hkill O) (toAdd (π (gOf act B))) =
      dot2 (ellO act π hkill O) (toAdd (π g)) + dot2 (ellO act π hkill O) (toAdd (π (gOf act A))) := by
    have := congrArg (fun z => dot2 (ellO act π hkill O) (toAdd z)) hmul
    simp only [toAdd_mul, dot2_add, hell, add_zero] at this
    exact this
  unfold sgnA
  rw [hO, ← hOdef, hd, sgn_add]
  ring

end Abstract

section Concrete

/-- The concrete coordinates for `X = Str (n+2)`. -/
noncomputable def uK (n : ℕ) : Finset (Str (n + 2)) → VK (CG (n + 2)).subtype :=
  uVec (CG (n + 2)).subtype (cgPi n)
    (fun A hA hA' => cg_stab_killed n A hA hA')

theorem uK_unit (n : ℕ) (A : Finset (Str (n + 2))) (hA : A.Nonempty) (hA' : A ≠ univ) :
    ‖uK n A‖ = 1 := uVec_norm _ _ _ A hA hA'

theorem uK_orth (n : ℕ) (A B : Finset (Str (n + 2))) (h : A.card ≠ B.card) :
    inner ℝ (uK n A) (uK n B) = 0 := uVec_orth _ _ _ A B h

/-- **Equivariance of Ψ** for the concrete `u`. -/
theorem psiK_equivariant (n : ℕ) (g : CG (n + 2)) (f : Str (n + 2) → ℝ) :
    psi (uK n) (f ∘ (g : Equiv.Perm (Str (n + 2))).symm) =
      Rb (CG (n + 2)).subtype (cgPi n) (fun A hA hA' => cg_stab_killed n A hA hA')
        (toAdd (cgPi n g)) (psi (uK n) f) :=
  psi_equivariant (uK n) (g : Equiv.Perm (Str (n + 2))) _
    (fun A => uVec_equivariant _ _ _ g A) f

/-- **Lower bound for Ψ** for the concrete `u`. -/
theorem psiK_unit_lower (n : ℕ) (f : Str (n + 2) → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (y : Str (n + 2)) (hy : f y = 0) (hf1 : ∑ x, f x ^ 2 = 1) :
    1 ≤ (Fintype.card (Str (n + 2)) : ℝ) ^ 2 * ‖psi (uK n) f‖ ^ 2 :=
  psi_unit_lower (uK n) (uK_unit n) (uK_orth n) f hf0 y hy hf1

end Concrete

end Kol.Dek
