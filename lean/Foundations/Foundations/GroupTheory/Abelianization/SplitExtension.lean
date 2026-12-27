/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Tactic.Group

/-!
# The abelianization of a split extension

Let `r : G →* T` be a retraction with section `i : T →* G` (`r (i t) = t`), and let `M = ker r`,
so that `G = M ⋊ i(T)`. Then
  `G_ab ≃* M / ⁅M, G⁆ × T_ab`.
In particular `(M ⋊ T)_ab ≃* M / ⁅M, M ⋊ T⁆ × T_ab` for a semidirect product.

The first factor, the coinvariants `M / ⁅M, G⁆`, is commutative because `⁅M, M⁆ ≤ ⁅M, G⁆`.

## Main definitions

* `Abelianization.Coinv M`: the quotient `M ⧸ ⁅M, ⊤⁆` of a normal subgroup `M`, as a
  commutative group.
* `Abelianization.splitEquiv`: for a split retraction `r`, the isomorphism
  `Abelianization G ≃* Coinv r.ker × Abelianization T`.
* `SemidirectProduct.abelianizationEquiv`: the same for `N ⋊[φ] T`, with first factor
  `Coinv (rightHom).ker`.

## Main results

* `Abelianization.splitEquiv_of`: `splitEquiv (of g) = (Coinv.mk (g * i (r g)⁻¹), of (r g))`.
* `Abelianization.splitEquiv_symm_mk`, `Abelianization.splitEquiv_symm_of`: the inverse on
  the two factors.

## References

This is the standard formula `H₁(M ⋊ T) = H₀(T, H₁ M) ⊕ H₁ T`, in its non-abelian form; see for
example K. S. Brown, *Cohomology of Groups*, Exercise II.6.2.
-/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Group.Abelianization

variable {G : Type*} [Group G]

section Coinv

variable (M : Subgroup G) [M.Normal]

/-- The coinvariants `M ⧸ ⁅M, ⊤⁆` of a normal subgroup `M` of `G`. -/
def Coinv : Type _ := M ⧸ (⁅M, (⊤ : Subgroup G)⁆).subgroupOf M

instance : Group (Coinv M) := QuotientGroup.Quotient.group _

/-- The quotient map `M →* Coinv M`. -/
def Coinv.mk : M →* Coinv M := QuotientGroup.mk' _

variable {M}

lemma Coinv.mk_surjective : Function.Surjective (Coinv.mk M) :=
  QuotientGroup.mk'_surjective _

lemma Coinv.mk_eq_mk_iff {a b : M} :
    Coinv.mk M a = Coinv.mk M b ↔ ((a : G)⁻¹ * b) ∈ ⁅M, (⊤ : Subgroup G)⁆ := by
  change ((a : M ⧸ (⁅M, (⊤ : Subgroup G)⁆).subgroupOf M) = b) ↔ _
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simp

lemma Coinv.mk_eq_one_iff {a : M} : Coinv.mk M a = 1 ↔ (a : G) ∈ ⁅M, (⊤ : Subgroup G)⁆ := by
  rw [← map_one (Coinv.mk M), Coinv.mk_eq_mk_iff]
  constructor
  · intro h; simpa using inv_mem h
  · intro h; simpa using inv_mem h

/-- Conjugating an element of `M` by any element of `G` does not change its class. -/
lemma Coinv.mk_conj (a : M) (g : G) (h : g * a * g⁻¹ ∈ M) :
    Coinv.mk M ⟨g * a * g⁻¹, h⟩ = Coinv.mk M a := by
  rw [Coinv.mk_eq_mk_iff]
  have : (g * (a : G) * g⁻¹)⁻¹ * a = ⁅(a : G)⁻¹, g⁆⁻¹ := by
    simp only [commutatorElement_def]; group
  rw [this]
  exact inv_mem (commutator_mem_commutator (inv_mem a.2) (mem_top g))

lemma Coinv.mul_comm (a b : Coinv M) : a * b = b * a := by
  obtain ⟨a, rfl⟩ := Coinv.mk_surjective a
  obtain ⟨b, rfl⟩ := Coinv.mk_surjective b
  rw [← map_mul, ← map_mul, Coinv.mk_eq_mk_iff]
  have : ((a : G) * b)⁻¹ * (b * a) = ⁅(b : G)⁻¹, (a : G)⁻¹⁆ := by
    simp only [commutatorElement_def]; group
  simp only [Subgroup.coe_mul]
  rw [this]
  exact commutator_mem_commutator (inv_mem b.2) (mem_top _)

instance : CommGroup (Coinv M) where
  mul_comm := Coinv.mul_comm

/-- The coinvariants map to the abelianization of `G`: `M ⧸ ⁅M, G⁆ → G_ab`, `m ↦ of m`. -/
def Coinv.toAb : Coinv M →* Abelianization G :=
  QuotientGroup.lift _ (of.comp M.subtype) (by
    intro n hn
    rw [Subgroup.mem_subgroupOf] at hn
    change of (n : G) = 1
    rw [← MonoidHom.mem_ker, ker_of, commutator_def]
    exact Subgroup.commutator_mono le_top le_rfl hn)

@[simp] lemma Coinv.toAb_mk (a : M) : Coinv.toAb (Coinv.mk M a) = of (a : G) := rfl

end Coinv

section Split

variable {T : Type*} [Group T] (i : T →* G) (r : G →* T) (hri : ∀ t, r (i t) = t)

/-- The `M`-part `g * i (r g)⁻¹` of `g`, for `M = ker r`. -/
def toKer (g : G) : r.ker :=
  ⟨g * i (r g)⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, ← map_inv, hri, mul_inv_cancel]⟩

lemma coe_toKer (g : G) : (toKer i r hri g : G) = g * i (r g)⁻¹ := rfl

/-- The map `G →* Coinv (ker r) × T_ab`, `g ↦ ([g * i (r g)⁻¹], [r g])`. -/
def splitFwd : G →* Coinv r.ker × Abelianization T where
  toFun g := (Coinv.mk _ (toKer i r hri g), of (r g))
  map_one' := by
    ext
    · change Coinv.mk _ _ = Coinv.mk _ 1
      congr 1; ext; simp [coe_toKer]
    · simp
  map_mul' g h := by
    ext
    · change Coinv.mk _ _ = Coinv.mk _ (toKer i r hri g) * Coinv.mk _ (toKer i r hri h)
      rw [← map_mul, Coinv.mk_eq_mk_iff]
      have hm : h * i (r h)⁻¹ ∈ r.ker := (toKer i r hri h).2
      have e : ((toKer i r hri (g * h) : r.ker) : G)⁻¹ * (toKer i r hri g * toKer i r hri h : r.ker)
          = ⁅(h * i (r h)⁻¹)⁻¹, i (r g)⁆⁻¹ := by
        simp only [Subgroup.coe_mul, coe_toKer, map_mul, map_inv, commutatorElement_def]
        group
      rw [e]
      exact inv_mem (commutator_mem_commutator (inv_mem hm) (mem_top _))
    · simp

/-- The map `Coinv (ker r) × T_ab →* G_ab`, `([m], [t]) ↦ [m * i t]`. -/
def splitBwd : Coinv r.ker × Abelianization T →* Abelianization G :=
  MonoidHom.coprod Coinv.toAb (map i)

/-- **The abelianization of a split extension.** If `r : G →* T` has a section `i`
(`r (i t) = t`), then `G_ab ≃* (ker r) ⧸ ⁅ker r, G⁆ × T_ab`. -/
def splitEquiv : Abelianization G ≃* Coinv r.ker × Abelianization T :=
  MonoidHom.toMulEquiv (lift (splitFwd i r hri)) (splitBwd i r)
    (by
      ext g
      simp [splitBwd, splitFwd, coe_toKer, ← map_mul])
    (by
      refine MonoidHom.ext fun ⟨a, b⟩ => ?_
      obtain ⟨a, rfl⟩ := Coinv.mk_surjective a
      obtain ⟨t, rfl⟩ := surjective_of T b
      simp only [MonoidHom.comp_apply, splitBwd, MonoidHom.coprod_apply, Coinv.toAb_mk, map_of,
        ← map_mul, lift_apply_of, MonoidHom.id_apply]
      have ha : r a = 1 := MonoidHom.mem_ker.mp a.2
      refine Prod.ext ?_ ?_
      · change Coinv.mk _ (toKer i r hri (a * i t)) = Coinv.mk _ a
        congr 1; ext; simp [coe_toKer, ha, hri]
      · simp [splitFwd, ha, hri])

@[simp] lemma splitEquiv_of (g : G) :
    splitEquiv i r hri (of g) = (Coinv.mk _ (toKer i r hri g), of (r g)) := by
  simp [splitEquiv, splitFwd]

@[simp] lemma splitEquiv_symm_mk (a : r.ker) :
    (splitEquiv i r hri).symm (Coinv.mk _ a, 1) = of (a : G) := by
  simp [splitEquiv, splitBwd]

@[simp] lemma splitEquiv_symm_of (t : T) :
    (splitEquiv i r hri).symm (1, of t) = of (i t) := by
  simp [splitEquiv, splitBwd]

end Split

end Group.Abelianization

namespace SemidirectProduct

variable {N T : Type*} [Group N] [Group T] {φ : T →* MulAut N}

/-- **The abelianization of a semidirect product**:
`(N ⋊[φ] T)_ab ≃* Coinv (ker rightHom) × T_ab`, where `ker rightHom = range inl ≅ N`. -/
def abelianizationEquiv :
    Group.Abelianization (N ⋊[φ] T) ≃*
      Group.Abelianization.Coinv (rightHom : N ⋊[φ] T →* T).ker × Group.Abelianization T :=
  Group.Abelianization.splitEquiv inr rightHom rightHom_inr

end SemidirectProduct
