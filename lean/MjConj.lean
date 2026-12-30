/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import MjSet

/-!
# macaulay-conjecture, Theorem 2: the conjugator on finite levels

For a pair `p, q` with odd difference and a level `n`, the element `T` with the recursion
`T_i = (T_{i+1}, T_{i+1} x'^{t_i})` conjugates `K_n^{p,q}` into the model group `K_n^{1,0}`.
Products are read from left to right, so `T` acts here by `g ↦ T⁻¹ g T`.
The numbers `c_i` and `t_i` are integers; the relations of the note hold modulo `2^N`, `n ≤ N`.
-/

namespace Kol.MJ

open BinaryTreeAut Kol.MC DihedralGroup

lemma mk_one_zpow {n : ℕ} (L R : BinaryTreeAut n) (t : ℤ) :
    (mk L R 1) ^ t = mk (L ^ t) (R ^ t) 1 := by
  obtain ⟨k, rfl | rfl⟩ := t.eq_nat_or_neg
  · simp only [zpow_natCast, mk_one_pow]
  · simp only [zpow_neg, zpow_natCast, mk_one_pow, mk_inv_one]

/-- The two letters at level `n`; at level `0` both are trivial. -/
def gg (p q : ℕ) : (n : ℕ) → BinaryTreeAut n × BinaryTreeAut n
  | 0 => (1, 1)
  | m + 1 => gens p q m

/-- The element `x = (0; [p], [q])` at level `n`. -/
def X (p q : ℕ) : (n : ℕ) → BinaryTreeAut n
  | 0 => 1
  | n + 1 => mk (gg p q n).1 (gg p q n).2 1

/-- The root flip; trivial at level `0`. -/
def rf : {n : ℕ} → BinaryTreeAut n → C2
  | 0, _ => 1
  | _ + 1, g => rootFlip g

section General
variable {p q : ℕ}

lemma X_mem (hpq : Odd ((q : ℤ) - p)) : ∀ n, X p q n ∈ KK p q n
  | 0 => Subgroup.mem_top _
  | 1 => mem_one _
  | n + 2 => yy_mem_K p q n hpq

lemma gg_mem : ∀ n, (gg p q n).1 ∈ KK p q n ∧ (gg p q n).2 ∈ KK p q n
  | 0 => ⟨Subgroup.mem_top _, Subgroup.mem_top _⟩
  | n + 1 => gens_mem n

lemma psi_inv (hpq : Odd ((q : ℤ) - p)) {n : ℕ} {g : BinaryTreeAut n} (hg : g ∈ KK p q n) :
    ((psi p q n g⁻¹ : ℤ) : ZMod (2 ^ (n / 2))) = -psi p q n g := by
  have h := (good hpq n).1 _ (inv_mem hg) _ hg
  rw [inv_mul_cancel, psi_one_of (good hpq n).1] at h
  linear_combination -h

lemma psi_zpow (hpq : Odd ((q : ℤ) - p)) {n : ℕ} {g : BinaryTreeAut n} (hg : g ∈ KK p q n)
    (t : ℤ) : ((psi p q n (g ^ t) : ℤ) : ZMod (2 ^ (n / 2))) = t * psi p q n g := by
  obtain ⟨k, rfl | rfl⟩ := t.eq_nat_or_neg
  · rw [zpow_natCast, psi_pow_of (good hpq n).1 hg]; push_cast; ring
  · rw [zpow_neg, zpow_natCast, psi_inv hpq (pow_mem hg k), psi_pow_of (good hpq n).1 hg]
    push_cast; ring

lemma sub_zero_lvl {n : ℕ} (hn : n ≤ 1) : Subsingleton (ZMod (2 ^ (n / 2))) := by
  rw [show n / 2 = 0 by omega]; exact subsingleton_zero

lemma Xc_mul (hpq : Odd ((q : ℤ) - p)) {n : ℕ} {g h : BinaryTreeAut n} (hg : g ∈ KK p q n)
    (hh : h ∈ KK p q n) : ((Xc p q n (g * h) : ℤ) : ZMod (2 ^ (n / 2))) =
      Xc p q n g + (sgn (rf g) : ℤ) * Xc p q n h := by
  rcases n with _ | n
  · have := sub_zero_lvl (n := 0) (by omega); exact Subsingleton.elim _ _
  · have e := (good hpq (n + 1)).2.1 g hg h hh
    rw [Dl_succ, Dl_succ, Dl_succ, dih_mul, ← rootFlip_mul] at e
    exact dih_inj e

/-- Odd and even levels in one formula: `Xc g = (p+q) ψ(g) - 2 ψ(g_R)`. -/
lemma Xc_eq (hpq : Odd ((q : ℤ) - p)) {n : ℕ} (g : BinaryTreeAut (n + 1)) :
    ((Xc p q (n + 1) g : ℤ) : ZMod (2 ^ ((n + 1) / 2))) =
      (((p : ℤ) + q) * psi p q (n + 1) g - 2 * psi p q n (secR g) : ℤ) := by
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have h := odd_spec hpq hn g
    rw [Xc_odd hn, show (n + 1) / 2 = n / 2 by omega]
    push_cast at h ⊢
    linear_combination -h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Xc_even (by omega)]

lemma even_spec (hpq : Odd ((q : ℤ) - p)) {n : ℕ} (hn : n % 2 = 0) (g : BinaryTreeAut (n + 2)) :
    ((((p : ℤ) + q) ^ 2 * psi p q (n + 2) g : ℤ) : ZMod (2 ^ ((n + 2) / 2))) =
      ((2 * (psi p q n (secL (secL g)) + psi p q n (secL (secR g)))
        - del (rootFlip (secL g)) * cc p q : ℤ) : ZMod _) := by
  have u := U_spec hpq (a := (n + 2) / 2) (N := n + 2) (by omega)
  rw [psi_even hn]
  push_cast at u ⊢
  linear_combination (2 * ((psi p q n (secL (secL g)) : ZMod (2 ^ ((n + 2) / 2)))
    + psi p q n (secL (secR g))) - del (rootFlip (secL g)) * cc p q) *
    ((((p : ZMod (2 ^ ((n + 2) / 2))) + q) * U p q (n + 2)) + 1) * u

end General

/-! ### The model pair `(1, 0)` -/

lemma hm : Odd (((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) := by decide

lemma psi_gg (n : ℕ) : ((psi 1 0 n (gg 1 0 n).1 : ℤ) : ZMod (2 ^ (n / 2))) = 1 ∧
    ((psi 1 0 n (gg 1 0 n).2 : ℤ) : ZMod (2 ^ (n / 2))) = 0 := by
  rcases n with _ | n
  · have := sub_zero_lvl (n := 0) (by omega)
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · obtain ⟨h1, h2, -⟩ := (good hm (n + 1)).2.2
    exact ⟨by simpa [gg] using h1, by simpa [gg] using h2⟩

lemma psi_X (n : ℕ) : ((psi 1 0 n (X 1 0 n) : ℤ) : ZMod (2 ^ (n / 2))) = 1 := by
  rcases n with _ | _ | n
  · have := sub_zero_lvl (n := 0) (by omega); exact Subsingleton.elim _ _
  · have := sub_zero_lvl (n := 1) (by omega); exact Subsingleton.elim _ _
  · have e : (gg 1 0 (n + 2)).1 = X 1 0 (n + 2) * (gg 1 0 (n + 2)).2 := by
      change mk ((gens 1 0 n).1 ^ 1) ((gens 1 0 n).2 ^ 1) fl =
        mk (gens 1 0 n).1 (gens 1 0 n).2 1 * mk ((gens 1 0 n).1 ^ 0) ((gens 1 0 n).2 ^ 0) fl
      rw [mk_mul_mk_one]
      exact congrArg₂ (fun a b => mk a b fl)
        ((pow_one _).trans ((mul_one _).symm.trans (congrArg (_ * ·) (pow_zero _).symm)))
        ((pow_one _).trans ((mul_one _).symm.trans (congrArg (_ * ·) (pow_zero _).symm)))
    obtain ⟨h1, h2⟩ := psi_gg (n + 2)
    have h := (good hm (n + 2)).1 _ (X_mem hm (n + 2)) _ (gg_mem (n + 2)).2
    rw [← e, h1, h2] at h
    linear_combination -h

lemma Xc_X (n : ℕ) : ((Xc 1 0 n (X 1 0 n) : ℤ) : ZMod (2 ^ (n / 2))) = 1 := by
  rcases n with _ | _ | n
  · have := sub_zero_lvl (n := 0) (by omega); exact Subsingleton.elim _ _
  · have := sub_zero_lvl (n := 1) (by omega); exact Subsingleton.elim _ _
  · have h := (yvals hm n).1
    rw [Dl_succ] at h
    have h' : ((Xc 1 0 (n + 2) (X 1 0 (n + 2)) : ℤ) : ZMod (2 ^ ((n + 2) / 2))) = _ := dih_inj h
    rw [h']; simp

lemma rf_X_zpow (n : ℕ) (t : ℤ) : rf (X 1 0 n ^ t) = 1 := by
  rcases n with _ | n
  · rfl
  · rw [X, mk_one_zpow]; exact rootFlip_mk _ _ _

lemma psi_Xt (n : ℕ) (t : ℤ) : ((psi 1 0 n (X 1 0 n ^ t) : ℤ) : ZMod (2 ^ (n / 2))) = t := by
  rw [psi_zpow hm (X_mem hm n), psi_X, mul_one]

lemma Xc_Xt (n : ℕ) (t : ℤ) : ((Xc 1 0 n (X 1 0 n ^ t) : ℤ) : ZMod (2 ^ (n / 2))) = t := by
  have m := X_mem hm n
  have h1 : ((Xc 1 0 n 1 : ℤ) : ZMod (2 ^ (n / 2))) = 0 := by
    have h := Xc_mul hm (one_mem (KK 1 0 n)) (one_mem _)
    have e : rf (1 : BinaryTreeAut n) = 1 := by simpa using rf_X_zpow n 0
    rw [mul_one, e, sgn_one] at h
    push_cast at h
    linear_combination -h
  induction t with
  | zero => rw [zpow_zero, h1]; simp
  | succ k ih =>
    rw [zpow_add_one, Xc_mul hm (zpow_mem m _) m, ih, rf_X_zpow, Xc_X]; simp
  | pred k ih =>
    have h := Xc_mul hm (zpow_mem m (-(k : ℤ) - 1)) m
    rw [← zpow_add_one, sub_add_cancel, ih, rf_X_zpow, Xc_X] at h
    push_cast [sgn_one] at h ⊢
    linear_combination -h

/-! ### The conjugator -/

/-- `T_i` at level `n`. -/
def T (t : ℕ → ℤ) : ℕ → (n : ℕ) → BinaryTreeAut n
  | _, 0 => 1
  | i, n + 1 => mk (T t (i + 1) n) (T t (i + 1) n * X 1 0 n ^ t i) 1

/-- Conjugation by `T_i`. -/
def F (t : ℕ → ℤ) (i n : ℕ) (g : BinaryTreeAut n) : BinaryTreeAut n := (T t i n)⁻¹ * g * T t i n

section Conj
variable (t : ℕ → ℤ) (i n : ℕ)

lemma F_eq (g : BinaryTreeAut (n + 1)) : F t i (n + 1) g =
    if rootFlip g = 1 then
      mk (F t (i + 1) n (secL g)) (X 1 0 n ^ (-t i) * F t (i + 1) n (secR g) * X 1 0 n ^ t i) 1
    else mk (F t (i + 1) n (secL g) * X 1 0 n ^ t i) (X 1 0 n ^ (-t i) * F t (i + 1) n (secR g))
      fl := by
  obtain ⟨a, b, s, rfl⟩ : ∃ a b s, g = mk a b s := ⟨_, _, _, (eta g).symm⟩
  rcases C2_cases s with rfl | rfl
  · simp only [F, T, mk_inv_one, mk_mul_mk_one, rootFlip_mk, secL_mk, secR_mk, ↓reduceIte,
      zpow_neg, mul_inv_rev, mul_assoc]
  · simp only [F, T, mk_inv_one, mk_mul_mk_one, mk_mul_mk_fl, rootFlip_mk, secL_mk, secR_mk,
      fl_ne_one, ↓reduceIte, zpow_neg, mul_inv_rev, mul_assoc, mul_one]

lemma rf_F (g : BinaryTreeAut n) : rf (F t i n g) = rf g := by
  rcases n with _ | n
  · rfl
  · change rootFlip _ = rootFlip g
    rw [F_eq]
    rcases C2_cases (rootFlip g) with h | h <;> simp [h]

end Conj

/-- The relations between the numbers `c_i`, `t_i`, modulo `2^k`. -/
def Rel (p q : ℕ) (c t : ℕ → ℤ) (k : ℕ) : Prop := ∀ i,
  ((((p : ℤ) + q) * c (i + 1) : ℤ) : ZMod (2 ^ k)) = (c i : ℤ) ∧
  ((cc p q * c (i + 2) + 4 * t (i + 1) - 2 * t i : ℤ) : ZMod (2 ^ k)) = ((1 : ℤ) : ZMod _)

lemma Rel.down {p q : ℕ} {c t : ℕ → ℤ} {k l : ℕ} (h : Rel p q c t l) (hkl : k ≤ l) :
    Rel p q c t k := fun i => ⟨cast_down hkl (h i).1, cast_down hkl (h i).2⟩

/-- The induction statement at level `n`: (C4) of the note, and `T_i⁻¹ K_n T_i ⊆ K'_n`. -/
def Claim (p q : ℕ) (c t : ℕ → ℤ) (n : ℕ) : Prop := ∀ i, ∀ g ∈ KK p q n,
  F t i n g ∈ KK 1 0 n ∧
  ((psi 1 0 n (F t i n g) : ℤ) : ZMod (2 ^ (n / 2))) = (c i * psi p q n g : ℤ) ∧
  ((Xc 1 0 n (F t i n g) : ℤ) : ZMod (2 ^ (n / 2))) =
    (c (i + 1) * Xc p q n g + 2 * t i * del (rf g) : ℤ)

section Step
variable {p q : ℕ} {c t : ℕ → ℤ}

lemma cc_model : cc 1 0 = 1 := by simp [cc]

/-- Step 1: membership. -/
lemma step_mem (hpq : Odd ((q : ℤ) - p)) {n : ℕ} (hR : Rel p q c t (n / 2))
    (h : Claim p q c t n) (i : ℕ) {g : BinaryTreeAut (n + 1)} (hg : g ∈ KK p q (n + 1)) :
    F t i (n + 1) g ∈ KK 1 0 (n + 1) := by
  rcases n with _ | n
  · exact mem_one _
  obtain ⟨mL, mR⟩ := secs_mem hg
  obtain ⟨aL, -, xL⟩ := h (i + 1) _ mL
  obtain ⟨aR, -, xR⟩ := h (i + 1) _ mR
  have mX := X_mem hm (n + 1)
  have hJ := jcond (good hpq (n + 1)) g hg
  have hf : rootFlip (secL g) = rootFlip (secR g) := rootFlip_secL_eq_secR p q n hg
  rw [Dl_succ, Dl_succ, ← hf, Phi_dih] at hJ
  have hJ' := dih_inj hJ
  have hC := (hR i).2
  have eL : rf (F t (i + 1) (n + 1) (secL g)) = rootFlip (secL g) :=
    rf_F t (i + 1) (n + 1) (secL g)
  have eR : rf (F t (i + 1) (n + 1) (secR g)) = rootFlip (secL g) := (rf_F t (i + 1) (n + 1) (secR g)).trans hf.symm
  change _ = ((c (i + 2) * Xc p q (n + 1) (secL g) + 2 * t (i + 1) *
    del (rootFlip (secL g)) : ℤ) : ZMod (2 ^ ((n + 1) / 2))) at xL
  change _ = ((c (i + 2) * Xc p q (n + 1) (secR g) + 2 * t (i + 1) *
    del (rootFlip (secR g)) : ℤ) : ZMod (2 ^ ((n + 1) / 2))) at xR
  rw [← hf] at xR
  rw [mem_succ hm (by omega), F_eq]
  have e0 : ∀ k : ℤ, rootFlip (X 1 0 (n + 1) ^ k) = 1 := rf_X_zpow (n + 1)
  change rootFlip _ = _ at eL eR
  rcases C2_cases (rootFlip g) with h1 | h1
  · simp only [h1, ↓reduceIte, secL_mk, secR_mk]
    refine ⟨aL, mul_mem (mul_mem (zpow_mem mX _) aR) (zpow_mem mX _), ?_⟩
    rw [Dl_succ, Dl_succ, Phi_dih, rootFlip_mul, rootFlip_mul, e0, e0, eL, eR, one_mul, mul_one]
    congr 1
    rw [Xc_mul hm (mul_mem (zpow_mem mX _) aR) (zpow_mem mX _), Xc_mul hm (zpow_mem mX _) aR,
      Xc_Xt, Xc_Xt, xL, xR, cc_model]
    have e3 : rf (X 1 0 (n + 1) ^ (-t i) * F t (i + 1) (n + 1) (secR g)) =
        rootFlip (secL g) := by
      change rootFlip _ = _
      rw [rootFlip_mul, e0, eR, one_mul]
    rw [e3, rf_X_zpow, sgn_one]
    rcases C2_cases (rootFlip (secL g)) with h2 | h2
    · rw [h2] at hJ' ⊢
      simp only [del_one, sgn_one] at hJ' ⊢
      push_cast at hJ' hC ⊢
      linear_combination (c (i + 2) : ZMod (2 ^ ((n + 1) / 2))) * hJ'
    · rw [h2] at hJ' ⊢
      simp only [del_fl, sgn_fl] at hJ' ⊢
      push_cast at hJ' hC ⊢
      linear_combination (c (i + 2) : ZMod (2 ^ ((n + 1) / 2))) * hJ' + hC
  · simp only [h1, fl_ne_one, ↓reduceIte, secL_mk, secR_mk]
    refine ⟨mul_mem aL (zpow_mem mX _), mul_mem (zpow_mem mX _) aR, ?_⟩
    rw [Dl_succ, Dl_succ, Phi_dih, rootFlip_mul, rootFlip_mul, e0, e0, eL, eR, one_mul, mul_one]
    congr 1
    rw [Xc_mul hm aL (zpow_mem mX _), Xc_mul hm (zpow_mem mX _) aR,
      Xc_Xt, Xc_Xt, xL, xR, cc_model, rf_X_zpow, sgn_one]
    rw [show rf (F t (i + 1) (n + 1) (secL g)) = rootFlip (secL g) from eL]
    rcases C2_cases (rootFlip (secL g)) with h2 | h2
    · rw [h2] at hJ' ⊢
      simp only [del_one, sgn_one] at hJ' ⊢
      push_cast at hJ' hC ⊢
      linear_combination (c (i + 2) : ZMod (2 ^ ((n + 1) / 2))) * hJ'
    · rw [h2] at hJ' ⊢
      simp only [del_fl, sgn_fl] at hJ' ⊢
      push_cast at hJ' hC ⊢
      linear_combination (c (i + 2) : ZMod (2 ^ ((n + 1) / 2))) * hJ' + hC

/-- The characters of the two sections of `T_i⁻¹ g T_i`. -/
lemma psi_secs {n : ℕ} (h : Claim p q c t n) (i : ℕ) {g : BinaryTreeAut (n + 1)}
    (hg : g ∈ KK p q (n + 1)) :
    ((psi 1 0 n (secL (F t i (n + 1) g)) : ℤ) : ZMod (2 ^ (n / 2))) =
      (c (i + 1) * psi p q n (secL g) + t i * del (rootFlip g) : ℤ) ∧
    ((psi 1 0 n (secR (F t i (n + 1) g)) : ℤ) : ZMod (2 ^ (n / 2))) =
      (c (i + 1) * psi p q n (secR g) - t i * del (rootFlip g) : ℤ) := by
  obtain ⟨mL, mR⟩ := secs_mem hg
  obtain ⟨aL, xL, -⟩ := h (i + 1) _ mL
  obtain ⟨aR, xR, -⟩ := h (i + 1) _ mR
  have mX := X_mem hm n
  have H := (good hm n).1
  rw [F_eq]
  rcases C2_cases (rootFlip g) with h1 | h1
  · simp only [h1, ↓reduceIte, secL_mk, secR_mk, del_one]
    rw [H _ (mul_mem (zpow_mem mX _) aR) _ (zpow_mem mX _), H _ (zpow_mem mX _) _ aR,
      psi_Xt, psi_Xt, xL, xR]
    constructor <;> push_cast <;> ring
  · simp only [h1, fl_ne_one, ↓reduceIte, secL_mk, secR_mk, del_fl]
    rw [H _ aL _ (zpow_mem mX _), H _ (zpow_mem mX _) _ aR, psi_Xt, psi_Xt, xL, xR]
    constructor <;> push_cast <;> ring

/-- Step 2 at odd levels. -/
lemma step_psi_odd (hpq : Odd ((q : ℤ) - p)) {n : ℕ} (hn : n % 2 = 0) (hR : Rel p q c t (n / 2))
    (h : Claim p q c t n) (i : ℕ) {g : BinaryTreeAut (n + 1)} (hg : g ∈ KK p q (n + 1)) :
    ((psi 1 0 (n + 1) (F t i (n + 1) g) : ℤ) : ZMod (2 ^ ((n + 1) / 2))) =
      (c i * psi p q (n + 1) g : ℤ) := by
  rw [show (n + 1) / 2 = n / 2 by omega]
  have h1 := odd_spec hm hn (F t i (n + 1) g)
  have h2 := odd_spec hpq hn g
  obtain ⟨hL, hR'⟩ := psi_secs h i hg
  have hc := (hR i).1
  push_cast at h1 h2 hL hR' hc ⊢
  linear_combination h1 + hL + hR' - (c (i + 1) : ZMod (2 ^ (n / 2))) * h2 +
    (psi p q (n + 1) g : ZMod (2 ^ (n / 2))) * hc

/-- The section at `0` of a product with a power of `x'` on the right. -/
lemma psi_secL_mul {n : ℕ} {A : BinaryTreeAut (n + 1)} (hA : A ∈ KK 1 0 (n + 1)) (u : ℤ) :
    ((psi 1 0 n (secL (A * X 1 0 (n + 1) ^ u)) : ℤ) : ZMod (2 ^ (n / 2))) =
      (psi 1 0 n (secL A) + u * (1 - del (rootFlip A)) : ℤ) := by
  have H := (good hm n).1
  obtain ⟨mL, -⟩ := secs_mem hA
  obtain ⟨g1, g2⟩ := gg_mem (p := 1) (q := 0) n
  obtain ⟨v1, v2⟩ := psi_gg n
  rw [X, mk_one_zpow, secL_mul]
  rcases C2_cases (rootFlip A) with h1 | h1
  · simp only [h1, ↓reduceIte, secL_mk, del_one]
    rw [H _ mL _ (zpow_mem g1 _), psi_zpow hm g1, v1]; push_cast; ring
  · simp only [h1, fl_ne_one, ↓reduceIte, secR_mk, del_fl]
    rw [H _ mL _ (zpow_mem g2 _), psi_zpow hm g2, v2]; push_cast; ring

/-- The section at `0` of a product with a power of `x'` on the left. -/
lemma psi_secL_mul' {n : ℕ} {A : BinaryTreeAut (n + 1)} (hA : A ∈ KK 1 0 (n + 1)) (u : ℤ) :
    ((psi 1 0 n (secL (X 1 0 (n + 1) ^ u * A)) : ℤ) : ZMod (2 ^ (n / 2))) =
      (psi 1 0 n (secL A) + u : ℤ) := by
  have H := (good hm n).1
  obtain ⟨mL, -⟩ := secs_mem hA
  obtain ⟨g1, -⟩ := gg_mem (p := 1) (q := 0) n
  rw [X, mk_one_zpow, secL_mul]
  simp only [rootFlip_mk, ↓reduceIte, secL_mk]
  rw [H _ (zpow_mem g1 _) _ mL, psi_zpow hm g1, (psi_gg n).1]; push_cast; ring

/-- Step 2 at even levels. -/
lemma step_psi_even (hpq : Odd ((q : ℤ) - p)) {n : ℕ} (hn : n % 2 = 0)
    (hR : Rel p q c t (n / 2 + 1)) (h0 : Claim p q c t n) (h1 : Claim p q c t (n + 1)) (i : ℕ)
    {g : BinaryTreeAut (n + 2)} (hg : g ∈ KK p q (n + 2)) :
    ((psi 1 0 (n + 2) (F t i (n + 2) g) : ℤ) : ZMod (2 ^ ((n + 2) / 2))) =
      (c i * psi p q (n + 2) g : ℤ) := by
  obtain ⟨mL, mR⟩ := secs_mem hg
  have aL := (h1 (i + 1) _ mL).1
  have aR := (h1 (i + 1) _ mR).1
  have mX := X_mem hm (n + 1)
  have hf : rootFlip (secL g) = rootFlip (secR g) := rootFlip_secL_eq_secR p q n hg
  have eL : rootFlip (F t (i + 1) (n + 1) (secL g)) = rootFlip (secL g) :=
    rf_F t (i + 1) (n + 1) (secL g)
  have eR : rootFlip (F t (i + 1) (n + 1) (secR g)) = rootFlip (secL g) :=
    (rf_F t (i + 1) (n + 1) (secR g)).trans hf.symm
  have e0 : ∀ k : ℤ, rootFlip (X 1 0 (n + 1) ^ k) = 1 := rf_X_zpow (n + 1)
  have sL := (psi_secs h0 (i + 1) mL).1
  have sR := (psi_secs h0 (i + 1) mR).1
  rw [← hf] at sR
  set d := del (rootFlip (secL g)) with hd
  have key : rootFlip (secL (F t i (n + 2) g)) = rootFlip (secL g) ∧
      ((psi 1 0 n (secL (secL (F t i (n + 2) g))) + psi 1 0 n (secL (secR (F t i (n + 2) g))) : ℤ)
        : ZMod (2 ^ (n / 2))) =
      (c (i + 2) * (psi p q n (secL (secL g)) + psi p q n (secL (secR g)))
        + d * (2 * t (i + 1) - t i) : ℤ) := by
    rw [F_eq]
    rcases C2_cases (rootFlip g) with h2 | h2
    · simp only [h2, ↓reduceIte, secL_mk, secR_mk]
      refine ⟨eL, ?_⟩
      have a := psi_secL_mul (mul_mem (zpow_mem mX (-t i)) aR) (t i)
      have b := psi_secL_mul' aR (-t i)
      rw [rootFlip_mul, e0, eR, one_mul, ← hd] at a
      push_cast at a b sL sR ⊢
      linear_combination a + b + sL + sR
    · simp only [h2, fl_ne_one, ↓reduceIte, secL_mk, secR_mk]
      refine ⟨by rw [rootFlip_mul, e0, eL, mul_one], ?_⟩
      have a := psi_secL_mul aL (t i)
      have b := psi_secL_mul' aR (-t i)
      rw [eL, ← hd] at a
      push_cast at a b sL sR ⊢
      linear_combination a + b + sL + sR
  obtain ⟨kf, ks⟩ := key
  have ks2 := cast_dbl ks
  have E1 := even_spec hm hn (F t i (n + 2) g)
  have E2 := even_spec hpq hn g
  have c1 := (hR i).1
  have c2 := (hR (i + 1)).1
  have c6 := (hR i).2
  rw [show (n + 2) / 2 = n / 2 + 1 by omega] at E1 E2 ⊢
  rw [kf, ← hd, cc_model] at E1
  rw [← hd] at E2
  push_cast at ks2 E1 E2 c1 c2 c6 ⊢
  linear_combination E1 + ks2 - (c (i + 2) : ZMod (2 ^ (n / 2 + 1))) * E2
    + (d : ZMod (2 ^ (n / 2 + 1))) * c6
    + (psi p q (n + 2) g : ZMod (2 ^ (n / 2 + 1))) * (((p : ZMod (2 ^ (n / 2 + 1))) + q) * c2 + c1)

/-- Step 3: the dihedral index. -/
lemma step_Xc (hpq : Odd ((q : ℤ) - p)) {n : ℕ} (hR : Rel p q c t ((n + 1) / 2))
    (h : Claim p q c t n) (i : ℕ) {g : BinaryTreeAut (n + 1)} (hg : g ∈ KK p q (n + 1))
    (hψ : ((psi 1 0 (n + 1) (F t i (n + 1) g) : ℤ) : ZMod (2 ^ ((n + 1) / 2))) =
      (c i * psi p q (n + 1) g : ℤ)) :
    ((Xc 1 0 (n + 1) (F t i (n + 1) g) : ℤ) : ZMod (2 ^ ((n + 1) / 2))) =
      (c (i + 1) * Xc p q (n + 1) g + 2 * t i * del (rf g) : ℤ) := by
  have a := cast_down (k := (n + 1) / 2) (by omega) (cast_dbl (psi_secs h i hg).2)
  have b := Xc_eq hm (F t i (n + 1) g)
  have b' := Xc_eq hpq g
  have hc := (hR i).1
  change _ = ((c (i + 1) * Xc p q (n + 1) g + 2 * t i * del (rootFlip g) : ℤ) :
    ZMod (2 ^ ((n + 1) / 2)))
  push_cast at a b b' hc hψ ⊢
  linear_combination b + hψ - a - (c (i + 1) : ZMod (2 ^ ((n + 1) / 2))) * b'
    - (psi p q (n + 1) g : ZMod (2 ^ ((n + 1) / 2))) * hc

lemma claim_zero : Claim p q c t 0 := fun i g _ => by
  have := sub_zero_lvl (n := 0) (by omega)
  exact ⟨Subgroup.mem_top _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

lemma claim_one : Claim p q c t 1 := fun i g _ => by
  have := sub_zero_lvl (n := 1) (by omega)
  exact ⟨mem_one _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

theorem claim (hpq : Odd ((q : ℤ) - p)) {N : ℕ} (hR : Rel p q c t N) :
    ∀ n, n + 1 ≤ N → Claim p q c t n ∧ Claim p q c t (n + 1)
  | 0, _ => ⟨claim_zero, claim_one⟩
  | n + 1, hn => by
    obtain ⟨h0, h1⟩ := claim hpq hR n (by omega)
    refine ⟨h1, fun i g hg => ?_⟩
    have hψ : ((psi 1 0 (n + 2) (F t i (n + 2) g) : ℤ) : ZMod (2 ^ ((n + 2) / 2))) =
        (c i * psi p q (n + 2) g : ℤ) := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · exact step_psi_even hpq h (hR.down (by omega)) h0 h1 i hg
      · exact step_psi_odd hpq (by omega) (hR.down (by omega)) h1 i hg
    exact ⟨step_mem hpq (hR.down (by omega)) h1 i hg, hψ,
      step_Xc hpq (hR.down (by omega)) h1 i hg hψ⟩

/-- **Proposition 9, first part.** Conjugation by `T_i` maps `K_n^{p,q}` onto `K_n^{1,0}`. -/
theorem conj_iff (hpq : Odd ((q : ℤ) - p)) {N n : ℕ} (hR : Rel p q c t N) (hn : n + 1 ≤ N)
    (i : ℕ) (g : BinaryTreeAut n) : g ∈ KK p q n ↔ F t i n g ∈ KK 1 0 n := by
  have h := (claim hpq hR n hn).1 i
  refine ⟨fun hg => (h g hg).1, fun hg => ?_⟩
  let Φ : KK p q n → KK 1 0 n := fun g => ⟨F t i n g, (h g g.2).1⟩
  have inj : ∀ a b, F t i n a = F t i n b → a = b := fun a b e =>
    mul_left_cancel (mul_right_cancel e)
  have hΦ : Function.Injective Φ := fun a b e => Subtype.ext (inj _ _ (congrArg Subtype.val e))
  have hc : Nat.card (KK 1 0 n) ≤ Nat.card (KK p q n) := by
    rcases n with _ | n
    · exact (Nat.card_congr (Equiv.refl _)).le
    · exact ((card_K 1 0 hm n).trans (card_K p q hpq n).symm).le
  obtain ⟨⟨a, ha⟩, e⟩ := (hΦ.bijective_of_nat_card_le hc).2 ⟨_, hg⟩
  exact inj _ _ (congrArg Subtype.val e) ▸ ha

end Step

/-! ### The numbers -/

/-- An inverse of `p + q` modulo `2^(N+1)`. -/
def Mi (p q N : ℕ) : ℤ := U p q (N + 1)

/-- The numbers `t_i = (1 - L^{-i})/2`, with `L⁻¹` replaced by an inverse modulo `2^(N+1)`. -/
def tt (p q N i : ℕ) : ℤ := (1 - Mi p q N ^ i) / 2

lemma tt_zero (p q N : ℕ) : tt p q N 0 = 0 := by simp [tt]

lemma Mi_spec {p q : ℕ} (hpq : Odd ((q : ℤ) - p)) {N k : ℕ} (hk : k ≤ N + 1) :
    ((((p : ℤ) + q) * Mi p q N : ℤ) : ZMod (2 ^ k)) = ((1 : ℤ) : ZMod _) := by
  have := U_spec hpq hk
  push_cast at this ⊢
  exact this

lemma Mi_odd {p q : ℕ} (hpq : Odd ((q : ℤ) - p)) (N : ℕ) : Odd (Mi p q N) := by
  have h := Mi_spec hpq (N := N) (k := 1) (by omega)
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at h
  have h2 : Odd (((p : ℤ) + q) * Mi p q N) := by
    obtain ⟨a, ha⟩ := h
    exact ⟨-a, by push_cast at ha; linarith⟩
  exact (Int.odd_mul.1 h2).2

lemma two_tt {p q : ℕ} (hpq : Odd ((q : ℤ) - p)) (N i : ℕ) :
    2 * tt p q N i = 1 - Mi p q N ^ i := by
  have h : (2 : ℤ) ∣ 1 - Mi p q N ^ i := (Odd.sub_odd odd_one ((Mi_odd hpq N).pow)).two_dvd
  exact Int.mul_ediv_cancel' h

theorem exists_rel {p q : ℕ} (hpq : Odd ((q : ℤ) - p)) (N : ℕ) : ∃ c, Rel p q c (tt p q N) N := by
  obtain ⟨u, hu⟩ := isUnit_of_odd (odd_sub hpq) N
  set e : ℤ := ((((u⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N))).val : ℤ)
  have he : (((p : ℤ) - q : ℤ) : ZMod (2 ^ N)) * (e : ZMod (2 ^ N)) = 1 := by
    rw [← hu]
    simp [e]
  refine ⟨fun i => (2 - ((p : ℤ) + q)) * e * Mi p q N ^ i, fun i => ?_⟩
  have hM := Mi_spec hpq (N := N) (k := N) (by omega)
  have a := two_tt hpq N i
  have b := two_tt hpq N (i + 1)
  rw [show cc p q * ((2 - ((p : ℤ) + q)) * e * Mi p q N ^ (i + 2)) + 4 * tt p q N (i + 1)
    - 2 * tt p q N i = cc p q * ((2 - ((p : ℤ) + q)) * e * Mi p q N ^ (i + 2))
      + 2 * (1 - Mi p q N ^ (i + 1)) - (1 - Mi p q N ^ i) by linarith]
  push_cast [cc] at he hM ⊢
  set L := (p : ZMod (2 ^ N)) + q
  set M := (Mi p q N : ZMod (2 ^ N))
  constructor
  · linear_combination ((2 - L) * (e : ZMod (2 ^ N)) * M ^ i) * hM
  · linear_combination (L * (2 - L) * M ^ (i + 2)) * he + ((2 - L) * M ^ (i + 1) - M ^ i) * hM

/-- The numbers for different `N` agree modulo `2^N`. -/
lemma tt_congr {p q : ℕ} (hpq : Odd ((q : ℤ) - p)) (N i : ℕ) :
    (2 : ℤ) ^ N ∣ tt p q (N + 1) i - tt p q N i := by
  have h1 := Mi_spec hpq (N := N) (k := N + 1) (by omega)
  have h2 := Mi_spec hpq (N := N + 1) (k := N + 1) (by omega)
  have h3 : ((Mi p q (N + 1) : ℤ) : ZMod (2 ^ (N + 1))) = Mi p q N := by
    push_cast at h1 h2 ⊢
    linear_combination (Mi p q N : ZMod (2 ^ (N + 1))) * h2 - (Mi p q (N + 1) : ZMod (2 ^ (N + 1))) * h1
  have h4 : (((Mi p q (N + 1)) ^ i : ℤ) : ZMod (2 ^ (N + 1))) = ((Mi p q N ^ i : ℤ) : ZMod _) := by
    push_cast; rw [h3]
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at h4
  have a := two_tt hpq N i
  have b := two_tt hpq (N + 1) i
  have h5 : (2 : ℤ) * 2 ^ N ∣ 2 * (tt p q (N + 1) i - tt p q N i) := by
    have : 2 * (tt p q (N + 1) i - tt p q N i) = Mi p q N ^ i - Mi p q (N + 1) ^ i := by linarith
    rw [this, ← pow_succ']
    exact_mod_cast h4
  exact (mul_dvd_mul_iff_left two_ne_zero).1 h5

end Kol.MJ
