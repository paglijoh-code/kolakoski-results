/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.SmoothHullWord
import KolakoskiCore.MacaulayConcrete

/-!
# Smooth hull §4: `G_k` is MacAulay's `K_k^{1,2}`

The group `G_k = ⟨a₁, a₂⟩ ≤ Perm (List Bool)` of `SmoothHullWord` acts on the first `k` digits.
Here it is identified with MacAulay's `K_k^{1,2} ≤ Aut(T_{k+1})` of `MacaulayConcrete`. The
identification uses the faithful action of the iterated wreath product on words (`actHom`), which
maps the generators `[1]_k`, `[2]_k` to `a₁`, `a₂` (`actHom_gens`). Hence `|G_k| = |K_k^{1,2}|`
(`card_G_eq`), `|G₁| = 2`, `|G₂| = 4` (`card_G_one`, `card_G_two`), and, given MacAulay's imported
upper bound, `|G_k| = 2^{⌈(2^k+3k)/6⌉}` (`card_G_eq_pow`). For `k ≤ 6` this is
`2, 4, 8, 32, 256, 16384` (`card_G_table`).
-/

namespace Kol
namespace SHG

open BinaryTreeAut Kol.MC

/-- Digit encoding: `true ↦ 1` (the left child), `false ↦ fl`. -/
def enc (d : Bool) : C2 := if d then 1 else fl

/-- Whether an element of level `n+1` flips the root. -/
def flips {n : ℕ} (g : BinaryTreeAut (n + 1)) : Bool := decide (rootFlip g = fl)

/-- The action of `Aut(T_{n+1})` on the first `n` digits of a word. -/
def act : (n : ℕ) → BinaryTreeAut n → List Bool → List Bool
  | 0, _, w => w
  | _ + 1, _, [] => []
  | n + 1, g, d :: w => (d ^^ flips g) :: act n (sec g (enc (d ^^ flips g))) w

lemma enc_xor (d : Bool) (s : C2) :
    enc (d ^^ decide (s = fl)) = s * enc d := by
  rcases C2_cases s with rfl | rfl <;> cases d <;> decide

lemma act_one : ∀ (n : ℕ) (w : List Bool), act n 1 w = w
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, d :: w => by
    simp only [act, flips, rootFlip_one, one_ne_fl, decide_false, Bool.xor_false]
    show d :: act n 1 w = d :: w
    rw [act_one n w]

lemma flips_mul {n : ℕ} (g h : BinaryTreeAut (n + 1)) (d : Bool) :
    (d ^^ flips (g * h)) = ((d ^^ flips h) ^^ flips g) := by
  unfold flips; rw [rootFlip_mul]
  rcases C2_cases (rootFlip g) with e | e <;> rcases C2_cases (rootFlip h) with f | f <;>
    simp [e, f, fl] <;> cases d <;> decide

lemma act_mul : ∀ (n : ℕ) (g h : BinaryTreeAut n) (w : List Bool),
    act n (g * h) w = act n g (act n h w)
  | 0, _, _, _ => rfl
  | _ + 1, _, _, [] => rfl
  | n + 1, g, h, d :: w => by
    simp only [act]
    rw [flips_mul, sec_mul, act_mul n]
    have e : (rootFlip g)⁻¹ * enc ((d ^^ flips h) ^^ flips g) = enc (d ^^ flips h) := by
      unfold flips; rw [enc_xor, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [e]

/-- The action as a homomorphism into `Perm (List Bool)`. -/
def actHom (n : ℕ) : BinaryTreeAut n →* Equiv.Perm (List Bool) where
  toFun g := ⟨act n g, act n g⁻¹,
    fun w => by rw [← act_mul, inv_mul_cancel, act_one],
    fun w => by rw [← act_mul, mul_inv_cancel, act_one]⟩
  map_one' := by ext w : 1; exact act_one n w
  map_mul' g h := by ext w : 1; exact act_mul n g h w

lemma act_cons {n : ℕ} (g : BinaryTreeAut (n + 1)) (d : Bool) (w : List Bool) :
    act (n + 1) g (d :: w) = (d ^^ flips g) :: act n (sec g (enc (d ^^ flips g))) w := rfl

/-- The action is faithful. -/
lemma actHom_injective : ∀ n, Function.Injective (actHom n)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | n + 1 => by
    rw [injective_iff_map_eq_one]
    intro g hg
    have h : ∀ w, act (n + 1) g w = w := fun w => congrArg (fun p : Equiv.Perm _ => p w) hg
    have hf : flips g = false := by
      have := h [true]; simp only [act_cons, List.cons.injEq] at this
      cases hfg : flips g <;> simp_all
    have hsec : ∀ d, sec g (enc d) = 1 := by
      intro d
      apply actHom_injective n
      rw [map_one]; ext w : 1
      have := h (d :: w); rw [act_cons, hf, Bool.xor_false, List.cons.injEq] at this
      exact this.2
    have hr : rootFlip g = 1 := by
      unfold flips at hf; rcases C2_cases (rootFlip g) with e | e
      · exact e
      · simp [e] at hf
    rw [ext_iff']; exact ⟨hsec true, hsec false, hr⟩

lemma flips_mk_fl {n : ℕ} (L R : BinaryTreeAut n) : flips (mk L R fl) = true := by
  simp [flips]

lemma sec_mk_fl_enc {n : ℕ} (L R : BinaryTreeAut n) (d : Bool) :
    sec (mk L R fl) (enc (!d)) = if d then R else L := by
  cases d
  · show secL (mk L R fl) = L; simp
  · show secR (mk L R fl) = R; simp

/-- The generators correspond: `[1]_{m+1} ↦ a₁`, `[2]_{m+1} ↦ a₂`. -/
lemma actHom_gens : ∀ m, actHom (m + 1) (gens 1 2 m).1 = SH.a (m + 1) false ∧
    actHom (m + 1) (gens 1 2 m).2 = SH.a (m + 1) true
  | 0 => by
    constructor <;> ext w : 1 <;> cases w with
    | nil => rfl
    | cons d w => cases d <;> rfl
  | m + 1 => by
    obtain ⟨h1, h2⟩ := actHom_gens m
    have e1 : ∀ w, act (m + 1) (gens 1 2 m).1 w = SH.A (m + 1) false w :=
      fun w => congrArg (fun p : Equiv.Perm (List Bool) => p w) h1
    have e2 : ∀ w, act (m + 1) (gens 1 2 m).2 w = SH.A (m + 1) true w :=
      fun w => congrArg (fun p : Equiv.Perm (List Bool) => p w) h2
    constructor <;> ext w : 1 <;> cases w with
    | nil => rfl
    | cons d w =>
      show act (m + 2) _ (d :: w) = SH.A (m + 2) _ (d :: w)
      simp only [gens, act_cons, flips_mk_fl, Bool.xor_true, sec_mk_fl_enc]
      cases d <;> simp only [SH.A, Bool.false_eq_true, ↓reduceIte] <;>
        (try rw [pow_one]) <;> (try rw [pow_two, act_mul]) <;> simp only [e1, e2]

/-- `G_{m+1}` is the image of `K_{m+1}^{1,2}` under the faithful action. -/
lemma map_K (m : ℕ) : (K 1 2 m).map (actHom (m + 1)) = SH.G (m + 1) := by
  rw [K, MonoidHom.map_closure, Set.image_pair, (actHom_gens m).1, (actHom_gens m).2]; rfl

/-- **`|G_k| = |K_k^{1,2}|`.** -/
theorem card_G_eq (m : ℕ) : Nat.card (SH.G (m + 1)) = Nat.card (K 1 2 m) := by
  rw [← map_K m]
  exact Nat.card_congr ((K 1 2 m).equivMapOfInjective _ (actHom_injective _)).toEquiv.symm

lemma odd12 : Odd ((2 : ℤ) - (1 : ℕ)) := ⟨0, by norm_num⟩

theorem card_G_one : Nat.card (SH.G 1) = 2 := by rw [card_G_eq, card_K_zero]

theorem card_G_two : Nat.card (SH.G 2) = 4 := by rw [card_G_eq, card_K_one 1 2 odd12]

/-- **`|G_k| = 2^{⌈(2^k+3k)/6⌉}`**, given MacAulay's imported bound `|K_k| ≤ 2^{⌈(2^k+3k)/6⌉}`
(`K_k ⊆ J_k` [Mac, Thm 2] and `|J_k|` [Mac, Lemma 4, Cor. 2]). -/
theorem card_G_eq_pow (hle : ∀ m, Nat.card (K 1 2 m) ≤ 2 ^ jexp (m + 1)) (m : ℕ) :
    Nat.card (SH.G (m + 1)) = 2 ^ jexp (m + 1) := by
  rw [card_G_eq, card_K_eq 1 2 odd12 hle]

/-- The table `|G_k| = 2, 4, 8, 32, 256, 16384` for `k = 1, …, 6`, given MacAulay's bound. -/
theorem card_G_table (hle : ∀ m, Nat.card (K 1 2 m) ≤ 2 ^ jexp (m + 1)) :
    (List.range 6).map (fun m => Nat.card (SH.G (m + 1))) = [2, 4, 8, 32, 256, 16384] := by
  simp only [card_G_eq_pow hle]; decide

end SHG
end Kol
