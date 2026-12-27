/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Foundations.GroupTheory.IteratedWreathProduct

/-!
# Automorphisms of the rooted binary tree

`BinaryTreeAut n` is the automorphism group of the rooted binary tree of depth `n` (whose
leaves are the binary strings of length `n`), realised as Mathlib's
`IteratedWreathProduct (Multiplicative (ZMod 2)) n`. An element of level `n + 1` is written
`mk L R s`: root flip `s` and sections `L`, `R` (in level `n`) at the two children. The group law
is the usual one for tree automorphisms (`mk_mul_mk_one`, `mk_mul_mk_fl`).

## Main results

* `BinaryTreeAut.eta`, `BinaryTreeAut.ext_iff'`: an element is determined by its root flip and
  its two sections.
* `BinaryTreeAut.secL_mul`, `secR_mul`, `secL_inv`, `secR_inv`: sections of products and
  inverses.
* `BinaryTreeAut.isPGroup`, `BinaryTreeAut.exists_orderOf_eq`: the group is a `2`-group.
* `BinaryTreeAut.card_eq_two_mul_card_ker`: a subgroup containing the swap of the two subtrees
  has twice the order of its root stabiliser.
-/

@[expose] public section

/-- The automorphism group of the rooted binary tree of depth `n`. -/
abbrev BinaryTreeAut (n : ℕ) := IteratedWreathProduct (Multiplicative (ZMod 2)) n

namespace BinaryTreeAut


/-- `C₂` written multiplicatively: the group of root flips. -/
abbrev C2 := Multiplicative (ZMod 2)

/-- The root flip in `C₂`. -/
def fl : C2 := Multiplicative.ofAdd 1

lemma C2_cases (x : C2) : x = 1 ∨ x = fl := by
  revert x; decide

@[simp] lemma fl_mul_fl : fl * fl = 1 := by decide
@[simp] lemma fl_inv : fl⁻¹ = fl := by decide
@[simp] lemma fl_ne_one : fl ≠ 1 := by decide
@[simp] lemma one_ne_fl : (1 : C2) ≠ fl := by decide

/-- An element of level `n + 1` viewed in the regular wreath product of level `n` by `C₂`. -/
def toWreath {n : ℕ} (g : BinaryTreeAut (n + 1)) : RegularWreathProduct (BinaryTreeAut n) C2 := g

/-- `mk L R s` is the note's `(s; L, R)`: root flip `s`, left section `L`, right section `R`. -/
def mk {n : ℕ} (L R : BinaryTreeAut n) (s : C2) : BinaryTreeAut (n + 1) :=
  (⟨fun x => if x = 1 then L else R, s⟩ : RegularWreathProduct (BinaryTreeAut n) C2)

/-- Left section (at the child `1`). -/
def secL {n : ℕ} (g : BinaryTreeAut (n + 1)) : BinaryTreeAut n := (toWreath g).left 1
/-- Right section (at the child `fl`). -/
def secR {n : ℕ} (g : BinaryTreeAut (n + 1)) : BinaryTreeAut n := (toWreath g).left fl
/-- Root flip. -/
def rootFlip {n : ℕ} (g : BinaryTreeAut (n + 1)) : C2 := (toWreath g).right

@[simp] lemma secL_mk {n : ℕ} (L R : BinaryTreeAut n) (s : C2) :
    secL (mk L R s) = L := by simp [secL, mk, toWreath]
@[simp] lemma secR_mk {n : ℕ} (L R : BinaryTreeAut n) (s : C2) :
    secR (mk L R s) = R := by simp [secR, mk, toWreath]
@[simp] lemma rootFlip_mk {n : ℕ} (L R : BinaryTreeAut n) (s : C2) :
    rootFlip (mk L R s) = s := rfl

lemma eta {n : ℕ} (g : BinaryTreeAut (n + 1)) : mk (secL g) (secR g) (rootFlip g) = g := by
  change (⟨_, _⟩ : RegularWreathProduct (BinaryTreeAut n) C2) = (toWreath g)
  congr 1
  funext x
  rcases C2_cases x with rfl | rfl <;> simp [secL, secR, toWreath]

lemma ext_iff' {n : ℕ} {g h : BinaryTreeAut (n + 1)} :
    g = h ↔ secL g = secL h ∧ secR g = secR h ∧ rootFlip g = rootFlip h := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2, h3⟩; rw [← eta g, ← eta h, h1, h2, h3]

/-- The section at child `x` of an element, as a function of the child. -/
def sec {n : ℕ} (g : BinaryTreeAut (n + 1)) (x : C2) : BinaryTreeAut n := (toWreath g).left x

lemma sec_one {n : ℕ} (g : BinaryTreeAut (n + 1)) : sec g 1 = secL g := rfl
lemma sec_fl {n : ℕ} (g : BinaryTreeAut (n + 1)) : sec g fl = secR g := rfl

lemma sec_mul {n : ℕ} (g h : BinaryTreeAut (n + 1)) (x : C2) :
    sec (g * h) x = sec g x * sec h ((rootFlip g)⁻¹ * x) := rfl

lemma rootFlip_mul {n : ℕ} (g h : BinaryTreeAut (n + 1)) :
    rootFlip (g * h) = rootFlip g * rootFlip h := rfl

lemma rootFlip_one {n : ℕ} : rootFlip (1 : BinaryTreeAut (n + 1)) = 1 := rfl
lemma secL_one {n : ℕ} : secL (1 : BinaryTreeAut (n + 1)) = 1 := rfl
lemma secR_one {n : ℕ} : secR (1 : BinaryTreeAut (n + 1)) = 1 := rfl

lemma secL_mul {n : ℕ} (g h : BinaryTreeAut (n + 1)) :
    secL (g * h) = secL g * (if rootFlip g = 1 then secL h else secR h) := by
  rw [← sec_one, sec_mul]
  rcases C2_cases (rootFlip g) with h1 | h1 <;> simp [h1, sec_one, sec_fl]

lemma secR_mul {n : ℕ} (g h : BinaryTreeAut (n + 1)) :
    secR (g * h) = secR g * (if rootFlip g = 1 then secR h else secL h) := by
  rw [← sec_fl, sec_mul]
  rcases C2_cases (rootFlip g) with h1 | h1 <;> simp [h1, sec_one, sec_fl]

lemma mk_mul_mk_one {n : ℕ} (L R L' R' : BinaryTreeAut n) (s : C2) :
    mk L R 1 * mk L' R' s = mk (L * L') (R * R') s := by
  rw [ext_iff', secL_mul, secR_mul, rootFlip_mul]; simp

lemma mk_mul_mk_fl {n : ℕ} (L R L' R' : BinaryTreeAut n) (s : C2) :
    mk L R fl * mk L' R' s = mk (L * R') (R * L') (fl * s) := by
  rw [ext_iff', secL_mul, secR_mul, rootFlip_mul]; simp

lemma one_eq_mk {n : ℕ} : (1 : BinaryTreeAut (n + 1)) = mk 1 1 1 := by
  rw [ext_iff']; exact ⟨rfl, rfl, rfl⟩

lemma mk_one_pow {n : ℕ} (L R : BinaryTreeAut n) (k : ℕ) :
    mk L R 1 ^ k = mk (L ^ k) (R ^ k) 1 := by
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_eq_mk]
  | succ k ih => rw [pow_succ, ih, mk_mul_mk_one, pow_succ, pow_succ]

lemma mk_inv_one {n : ℕ} (L R : BinaryTreeAut n) : (mk L R 1)⁻¹ = mk L⁻¹ R⁻¹ 1 := by
  rw [inv_eq_iff_mul_eq_one, mk_mul_mk_one, one_eq_mk, mul_inv_cancel, mul_inv_cancel]

lemma rootFlip_inv {n : ℕ} (g : BinaryTreeAut (n + 1)) : rootFlip g⁻¹ = rootFlip g := by
  have h : rootFlip (g⁻¹ * g) = 1 := by rw [inv_mul_cancel]; rfl
  rw [rootFlip_mul] at h
  rcases C2_cases (rootFlip g) with h1 | h1 <;> rw [h1] at h ⊢ <;>
    rcases C2_cases (rootFlip g⁻¹) with h2 | h2 <;> simp_all

/-- Sections of an inverse are inverses of sections (possibly swapped). -/
lemma secL_inv {n : ℕ} (g : BinaryTreeAut (n + 1)) :
    secL g⁻¹ = (if rootFlip g = 1 then secL g else secR g)⁻¹ := by
  have h : secL (g⁻¹ * g) = 1 := by rw [inv_mul_cancel]; rfl
  rw [secL_mul, rootFlip_inv] at h
  exact eq_inv_of_mul_eq_one_left h

lemma secR_inv {n : ℕ} (g : BinaryTreeAut (n + 1)) :
    secR g⁻¹ = (if rootFlip g = 1 then secR g else secL g)⁻¹ := by
  have h : secR (g⁻¹ * g) = 1 := by rw [inv_mul_cancel]; rfl
  rw [secR_mul, rootFlip_inv] at h
  exact eq_inv_of_mul_eq_one_left h

lemma rootFlip_pow {n : ℕ} (g : BinaryTreeAut (n + 1)) (k : ℕ) :
    rootFlip (g ^ k) = rootFlip g ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, rootFlip_mul, ih, pow_succ]

@[simp] lemma fl_pow (k : ℕ) : fl ^ k = if Even k then 1 else fl := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    by_cases h : Even k
    · simp [h, Nat.even_add_one]
    · simp [h, Nat.even_add_one]

instance : Subsingleton (BinaryTreeAut 0) := inferInstanceAs (Subsingleton PUnit)

lemma C2_mul_self (x : C2) : x * x = 1 := by revert x; decide

lemma rootFlip_mul_self {n : ℕ} (g : BinaryTreeAut (n + 1)) : rootFlip (g * g) = 1 := by
  rw [rootFlip_mul, C2_mul_self]

lemma mul_self_of_one (g : BinaryTreeAut 1) : g * g = 1 := by
  rw [ext_iff']
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, rootFlip_mul_self g⟩

lemma eq_of_rootFlip_eq_one {g h : BinaryTreeAut 1} (e : rootFlip g = rootFlip h) : g = h :=
  ext_iff'.2 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, e⟩

lemma mk_one_one_one {n : ℕ} : mk (1 : BinaryTreeAut n) 1 1 = 1 := one_eq_mk.symm

/-- If `g` has both sections with equal flip, then `g²` fixes the first two levels. -/
lemma mul_self_eq_of_rootFlip_sec {n : ℕ} (g : BinaryTreeAut (n + 2))
    (hg : rootFlip (secL g) = rootFlip (secR g)) :
    g * g = mk (mk (secL (secL (g * g))) (secR (secL (g * g))) 1)
      (mk (secL (secR (g * g))) (secR (secR (g * g))) 1) 1 := by
  have h1 : rootFlip (secL (g * g)) = 1 := by
    rw [secL_mul, rootFlip_mul]; split_ifs
    · exact C2_mul_self _
    · rw [hg, C2_mul_self]
  have h2 : rootFlip (secR (g * g)) = 1 := by
    rw [secR_mul, rootFlip_mul]; split_ifs
    · exact C2_mul_self _
    · rw [hg, C2_mul_self]
  conv_lhs => rw [← eta (g * g), ← eta (secL (g * g)), ← eta (secR (g * g))]
  rw [h1, h2, rootFlip_mul_self]

/-- The root flip `f = (1; 1, 1)`. -/
def swapChildren (n : ℕ) : BinaryTreeAut (n + 1) := mk 1 1 fl

lemma swapChildren_mul_swapChildren (n : ℕ) : swapChildren n * swapChildren n = 1 := by
  rw [swapChildren, mk_mul_mk_fl, one_eq_mk, mul_one, fl_mul_fl]

lemma swapChildren_inv (n : ℕ) : (swapChildren n)⁻¹ = swapChildren n :=
  inv_eq_of_mul_eq_one_right (swapChildren_mul_swapChildren n)

lemma isPGroup (n : ℕ) : IsPGroup 2 (BinaryTreeAut n) :=
  IteratedWreathProduct.isPGroup_two C2 (by simp [C2]) n

lemma exists_orderOf_eq (n : ℕ) (g : BinaryTreeAut n) : ∃ k, orderOf g = 2 ^ k :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  IsPGroup.iff_orderOf.1 (isPGroup n) g

/-- The root flip as a homomorphism `Aut(T_{n+2}) → C₂`. -/
def rootFlipHom (n : ℕ) : BinaryTreeAut (n + 1) →* C2 where
  toFun := rootFlip
  map_one' := rfl
  map_mul' := rootFlip_mul

/-- `|H| = 2 |H ∩ St|` when `H` contains an element that flips the root. -/
lemma card_eq_two_mul_card_ker {n : ℕ} (H : Subgroup (BinaryTreeAut (n + 1)))
    (hH : swapChildren n ∈ H) :
    Nat.card H = 2 * Nat.card ((rootFlipHom n).comp H.subtype).ker := by
  set φ := (rootFlipHom n).comp H.subtype
  have hs : Function.Surjective φ := by
    intro c
    rcases C2_cases c with rfl | rfl
    · exact ⟨1, map_one φ⟩
    · exact ⟨⟨swapChildren n, hH⟩, rfl⟩
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hs).toEquiv]
  simp [C2]

lemma card_one : Nat.card (BinaryTreeAut 1) = 2 := by
  rw [IteratedWreathProduct.card_of_card_eq_two C2 (by simp [C2])]; rfl

end BinaryTreeAut
