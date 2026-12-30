/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import MgDefs
import MjConj

/-!
# macaulay-conjecture: `K_n = J_n` as sets, and the results on finite levels
-/

namespace MacaulayGroups

open BinaryTreeAut Kol.MJ

variable {p q : ℕ}

/-! ### Comparison with the working definitions -/

lemma node_eq {n : ℕ} (L R : Aut n) : node 0 L R = mk L R 1 ∧ node 1 L R = mk L R fl :=
  ⟨rfl, rfl⟩

lemma left_eq {n : ℕ} (g : Aut (n + 1)) : left g = secL g := rfl
lemma right_eq {n : ℕ} (g : Aut (n + 1)) : right g = secR g := rfl
lemma flip_eq {n : ℕ} (g : Aut (n + 1)) : flip g = Multiplicative.toAdd (rootFlip g) := rfl

lemma letters_succ : ∀ n, letters p q (n + 1) = Kol.MC.gens p q n
  | 0 => by
    have e : ∀ a b : Aut 0, a = b := fun a b => Subsingleton.elim (α := BinaryTreeAut 0) a b
    exact Prod.ext (congrArg₂ (node 1) (e _ _) (e _ _)) (congrArg₂ (node 1) (e _ _) (e _ _))
  | n + 1 => by
    rw [letters, letters_succ n]; rfl

lemma K_eq : ∀ n, K p q n = KK p q n
  | 0 => by
    ext x
    rw [Subsingleton.elim (α := BinaryTreeAut 0) x 1]
    exact ⟨fun _ => one_mem _, fun _ => one_mem _⟩
  | n + 1 => by rw [K, letters_succ]; rfl

lemma rep_cast {k l : ℕ} (h : k ≤ l) (z : ℤ) :
    (((rep ((z : ZMod (2 ^ l))) : ZMod (2 ^ k)))) = z := by
  have e : (((z : ZMod (2 ^ l)).val : ℤ) : ZMod (2 ^ l)) = z := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have := cast_down h e
  rw [rep, ← this]; simp

lemma two_rep {k : ℕ} {l : ℕ} (h : l ≤ k + 1) (z : ℤ) :
    (2 * (rep ((z : ZMod (2 ^ k))) : ZMod (2 ^ l))) = 2 * z := by
  have e : (((z : ZMod (2 ^ k)).val : ℤ) : ZMod (2 ^ k)) = z := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have := cast_down h (cast_dbl e)
  rw [rep]
  push_cast at this
  exact this

lemma rep_flip {k : ℕ} (c : C2) : (rep (Multiplicative.toAdd c) : ZMod k) = del c := by
  rcases C2_cases c with rfl | rfl
  · simp [rep]
  · have : (Multiplicative.toAdd fl : ZMod 2).val = 1 := by decide
    simp [rep, this]

lemma inv_mul_eq (hpq : Odd ((q : ℤ) - p)) {k N : ℕ} (hk : k ≤ N) :
    ((p + q : ZMod (2 ^ k)))⁻¹ = U p q N := by
  have h := U_spec hpq hk
  have hu := isUnit_of_odd (odd_add hpq) k
  push_cast at h hu
  have h2 := ZMod.inv_mul_of_unit _ hu
  linear_combination (U p q N : ZMod (2 ^ k)) * h2 - ((p + q : ZMod (2 ^ k)))⁻¹ * h

lemma inv_sq (x : ZMod (2 ^ k)) (hu : IsUnit x) : (x ^ 2)⁻¹ = x⁻¹ ^ 2 := by
  have h1 := ZMod.inv_mul_of_unit _ hu
  have h2 := ZMod.inv_mul_of_unit _ (hu.pow 2)
  linear_combination x⁻¹ ^ 2 * h2 - (x ^ 2)⁻¹ * (x⁻¹ * x + 1) * h1

lemma psi_eq (hpq : Odd ((q : ℤ) - p)) : ∀ n (g : Aut n),
    psi p q n g = ((Kol.MJ.psi p q n g : ℤ) : ZMod (2 ^ (n / 2)))
  | 0, _ => by simp [psi, Kol.MJ.psi]
  | 1, _ => by simp [psi, Kol.MJ.psi]
  | 2, g => by
    have h := even_spec hpq (n := 0) rfl g
    have hL := cast_down (k := 1) (l := 1) le_rfl (a := (p : ℤ) + q) (b := 1) (by
      rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
      obtain ⟨k, hk⟩ := odd_add hpq; exact ⟨-k, by push_cast; linarith⟩)
    have hE := cast_down (k := 1) (l := 1) le_rfl (a := (p : ℤ) - q) (b := 1) (by
      rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
      obtain ⟨k, hk⟩ := odd_sub hpq; exact ⟨-k, by push_cast; linarith⟩)
    have h2 : (2 : ZMod (2 ^ 1)) = 0 := by decide
    rw [psi, left_eq, flip_eq, rep_flip]
    simp only [Kol.MJ.psi, cc] at h ⊢
    change ((_ : ℤ) : ZMod (2 ^ 1)) = ((_ : ℤ) : ZMod (2 ^ 1)) at h
    change ((_ : ℤ) : ZMod (2 ^ 1)) = ((_ : ℤ) : ZMod (2 ^ 1))
    push_cast at h hL hE ⊢
    rw [hL, hE] at h
    rw [hL, hE]
    linear_combination -h + (del (rootFlip (secL g)) : ZMod (2 ^ 1)) * h2
  | n + 3, g => by
    have i1 := psi_eq hpq (n + 1)
    have i2 := psi_eq hpq (n + 2)
    have hu := isUnit_of_odd (odd_add hpq) ((n + 3) / 2)
    push_cast at hu
    rw [psi]
    by_cases h : Even n
    · have hn : (n + 1) % 2 = 1 := by have := Nat.even_iff.1 h; omega
      have hk : (n + 3) / 2 ≤ (n + 2) / 2 := by have := Nat.even_iff.1 h; omega
      rw [ite_eq_left h, i2, i2, rep_cast hk, rep_cast hk, inv_mul_eq hpq (N := n + 3) (by omega),
        psi_odd hn]
      push_cast; rfl
    · have hn : (n + 1) % 2 = 0 := by have := Nat.not_even_iff.1 h; omega
      rw [ite_eq_right h, i1, i1, mul_add, two_rep (by omega), two_rep (by omega), flip_eq, rep_flip,
        inv_sq _ hu, inv_mul_eq hpq (N := n + 3) (by omega), psi_even hn, cc]
      push_cast [left_eq, right_eq]; ring

lemma Delta_eq (hpq : Odd ((q : ℤ) - p)) : ∀ n (g : Aut (n + 1)),
    Delta p q (n + 1) g = (flip g, ((Xc p q (n + 1) g : ℤ) : ZMod (2 ^ ((n + 1) / 2))))
  | 0, g => by simp [Delta, Xc, Kol.MJ.psi]
  | 1, g => by
    have h := Xc_even (p := p) (q := q) (n := 0) rfl g
    have hL := cast_down (k := 1) (l := 1) le_rfl (a := (p : ℤ) + q) (b := 1) (by
      rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
      obtain ⟨k, hk⟩ := odd_add hpq; exact ⟨-k, by push_cast; linarith⟩)
    rw [Delta, h, psi_eq hpq]
    refine Prod.ext rfl ?_
    have e : Kol.MJ.psi p q (0 + 1) (secR g) = 0 := by simp [Kol.MJ.psi]
    rw [e]
    change ((_ : ℤ) : ZMod (2 ^ 1)) = ((_ : ℤ) : ZMod (2 ^ 1))
    push_cast at hL ⊢
    rw [hL]; ring
  | n + 2, g => by
    rw [Delta]
    refine Prod.ext rfl ?_
    change (if Even n then _ else _) = _
    by_cases h : Even n
    · have hn : (n + 2) % 2 = 0 := by have := Nat.even_iff.1 h; omega
      have hk : (n + 3) / 2 ≤ (n + 2) / 2 := by have := Nat.even_iff.1 h; omega
      rw [ite_eq_left h, psi_eq hpq, psi_eq hpq, rep_cast hk, rep_cast hk, Xc_odd hn]
      push_cast; rfl
    · have hn : (n + 1) % 2 = 0 := by have := Nat.not_even_iff.1 h; omega
      rw [ite_eq_right h, psi_eq hpq, psi_eq hpq, two_rep (by omega), Xc_even hn]
      push_cast; rfl

/-- The pair `(f, x)` as an element of Mathlib's dihedral group. -/
def toD {m : ℕ} (a : ZMod 2 × ZMod m) : DihedralGroup m := dih (.ofAdd a.1) a.2

lemma toD_inj {m : ℕ} {a b : ZMod 2 × ZMod m} (h : toD a = toD b) : a = b := by
  obtain ⟨a, x⟩ := a
  obtain ⟨b, y⟩ := b
  have e : a = b := by
    rcases C2_cases (.ofAdd a) with h1 | h1 <;> rcases C2_cases (.ofAdd b) with h2 | h2 <;>
      simp only [toD, h1, h2, dih_one', dih_fl, reduceCtorEq] at h
    · exact h1.trans h2.symm
    · exact h1.trans h2.symm
  subst e
  exact congrArg _ (dih_inj h)

lemma toD_surj {m : ℕ} (d : DihedralGroup m) : ∃ a, toD a = d := by
  rcases d with x | x
  · exact ⟨(0, x), dih_one' x⟩
  · exact ⟨(1, -x), (dih_fl (-x)).trans (by rw [neg_neg])⟩

lemma toD_dihMul {m : ℕ} (a b : ZMod 2 × ZMod m) : toD (dihMul a b) = toD a * toD b := by
  rw [toD, toD, toD, dih_mul]
  congr 1
  rw [dihMul]
  rcases C2_cases (.ofAdd a.1) with h | h
  · have : a.1 = 0 := h
    rw [h, this]; simp
  · have h1 : a.1 = 1 := h
    have : (1 : ZMod 2).val = 1 := by decide
    rw [h, h1, this]; simp

lemma toD_Phi {n : ℕ} (a : ZMod 2 × ZMod (2 ^ (n / 2))) :
    toD (Phi p q a) = Ph p q n (toD a) := by
  rw [toD, toD, Phi_dih, Phi]
  congr 1
  have h := rep_flip (k := 2 ^ (n / 2)) (.ofAdd a.1)
  rw [toAdd_ofAdd] at h
  rw [h, cc]; push_cast; rfl

lemma toD_Delta (hpq : Odd ((q : ℤ) - p)) (n : ℕ) (g : Aut (n + 1)) :
    toD (Delta p q (n + 1) g) = Dl p q (n + 1) g := by
  rw [Delta_eq hpq]; rfl

lemma odd_of (h : Odd (p + q)) : Odd ((q : ℤ) - p) := by
  obtain ⟨k, hk⟩ := h; exact ⟨k - p, by push_cast [← Int.natCast_inj] at hk; linarith⟩

lemma cond_iff (hpq : Odd ((q : ℤ) - p)) (n : ℕ) (a b : Aut (n + 1)) :
    Delta p q (n + 1) a = Phi p q (Delta p q (n + 1) b) ↔
      Dl p q (n + 1) a = Ph p q (n + 1) (Dl p q (n + 1) b) := by
  rw [← toD_Delta hpq, ← toD_Delta hpq, ← toD_Phi]
  exact ⟨congrArg _, toD_inj⟩

/-! ### The theorems -/

/-- **Theorem 1.** MacAulay's conjecture: `K_n = J_n`, as sets of tree automorphisms. -/
theorem K_eq_J (h : Odd (p + q)) : ∀ n, (K p q n : Set (Aut n)) = J p q n
  | 0 => by rw [K_eq]; rfl
  | 1 => by rw [K_eq]; exact Set.eq_univ_of_forall mem_one
  | 2 => by
    ext g
    rw [K_eq, SetLike.mem_coe, mem_succ (odd_of h) le_rfl, J, Set.mem_ofPred_eq, left_eq, right_eq]
    have := subsingleton_one
    refine ⟨fun ⟨_, _, e⟩ => ?_, fun e => ⟨mem_one _, mem_one _, ?_⟩⟩
    · rw [Dl_succ, Dl_succ, Phi_dih] at e
      refine eq_of_rootFlip_eq_one ?_
      rcases C2_cases (rootFlip (secL g)) with h1 | h1 <;>
        rcases C2_cases (rootFlip (secR g)) with h2 | h2 <;>
        simp [h1, h2, dih_one', dih_fl] at e ⊢
    · rw [Dl_succ, Dl_succ, Phi_dih, e]
      exact congrArg _ (Subsingleton.elim _ _)
  | n + 3 => by
    ext g
    have i := K_eq_J h (n + 2)
    rw [K_eq, SetLike.mem_coe, mem_succ (odd_of h) (by omega), J, Set.mem_ofPred_eq, ← i, K_eq,
      cond_iff (odd_of h) (n + 1)]
    rfl

/-- **Theorem 1, the order.** `|K_n| = 2 ^ ⌈(2 ^ n + 3 n) / 6⌉`. -/
theorem card_K (h : Odd (p + q)) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (K p q n) = 2 ^ ⌈((2 : ℚ) ^ n + 3 * n) / 6⌉₊ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [K_eq]
  refine (Kol.MJ.card_K p q (odd_of h) m).trans ?_
  congr 1
  obtain ⟨h1, h2⟩ := Kol.MC.jexp_ceil (m + 1)
  have h3 : (2 : ℚ) ^ (m + 1) + 3 * (m + 1 : ℕ) ≤ 6 * Kol.MC.jexp (m + 1) := by exact_mod_cast h1
  have h4 : (6 : ℚ) * Kol.MC.jexp (m + 1) < 2 ^ (m + 1) + 3 * (m + 1 : ℕ) + 6 := by
    exact_mod_cast h2
  refine ((Nat.ceil_eq_iff (by simp [Kol.MC.jexp]; have := @Nat.one_le_two_pow (m + 1); omega)).2
    ⟨?_, ?_⟩).symm
  · have : ((Kol.MC.jexp (m + 1) - 1 : ℕ) : ℚ) = Kol.MC.jexp (m + 1) - 1 := by
      rw [Nat.cast_sub (by simp only [Kol.MC.jexp]; have := @Nat.one_le_two_pow (m + 1); omega)]
      simp
    rw [this]; linarith
  · linarith

/-- The order of `J_n`. -/
theorem card_J (h : Odd (p + q)) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (J p q n) = 2 ^ ⌈((2 : ℚ) ^ n + 3 * n) / 6⌉₊ := by
  rw [← K_eq_J h]; exact card_K h hn

/-- The recursion of the orders: `|J_{n+1}| = 2 |J_n| ^ 2 / 2 ^ (⌊n / 2⌋ + 1)`. -/
theorem card_J_succ (h : Odd (p + q)) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (J p q (n + 1)) * 2 ^ (n / 2 + 1) = 2 * Nat.card (J p q n) ^ 2 := by
  have e := card_succ_eq (odd_of h) hn
  rw [DihedralGroup.nat_card, ← pow_succ'] at e
  rw [← K_eq_J h, ← K_eq_J h, K_eq, K_eq]
  exact e

/-- `Δ_n` is a homomorphism from `J_n` onto the dihedral group. -/
theorem Delta_hom (h : Odd (p + q)) {n : ℕ} (hn : 1 ≤ n) :
    (∀ g ∈ J p q n, ∀ g' ∈ J p q n,
      Delta p q n (g * g') = dihMul (Delta p q n g) (Delta p q n g')) ∧
    ∀ d, ∃ g ∈ J p q n, Delta p q n g = d := by
  have hpq := odd_of h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← K_eq_J h, K_eq]
  refine ⟨fun g hg g' hg' => toD_inj ?_, fun d => ?_⟩
  · rw [toD_dihMul, toD_Delta hpq, toD_Delta hpq, toD_Delta hpq]
    exact (good hpq _).2.1 g hg g' hg'
  · obtain ⟨⟨g, hg⟩, e⟩ := dl_surj hpq hn (toD d)
    exact ⟨g, hg, toD_inj ((toD_Delta hpq _ _).trans e)⟩

/-- **Corollary, the fibre product.** -/
theorem stabiliser_iff (h : Odd (p + q)) {n : ℕ} (hn : 1 ≤ n) (a b : Aut n) :
    node 0 a b ∈ K p q (n + 1) ↔ a ∈ K p q n ∧ b ∈ K p q n ∧
      Delta p q n a = Phi p q (Delta p q n b) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [K_eq, K_eq, mem_succ (odd_of h) hn, cond_iff (odd_of h)]
  exact Iff.of_eq (by rw [(node_eq a b).1, secL_mk, secR_mk])

/-- The gluing involution `Φ` exchanges the images of the two letters. -/
theorem Phi_letters (h : Odd (p + q)) {n : ℕ} (hn : 1 ≤ n) :
    Phi p q (Delta p q n (letters p q n).2) = Delta p q n (letters p q n).1 := by
  refine ((stabiliser_iff h hn _ _).1 ?_).2.2.symm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [K_eq, letters_succ, (node_eq _ _).1]
  exact Kol.MC.yy_mem_K p q m (odd_of h)

/-- **Corollary, the order of `y_n`.** -/
theorem orderOf_y (h : Odd (p + q)) {n : ℕ} (hn : 1 ≤ n) :
    orderOf (node 0 (letters p q n).1 (letters p q n).2) = 2 ^ ((n + 1) / 2) := by
  have hpq := odd_of h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [letters_succ, (node_eq _ _).1]
  change orderOf (Kol.MC.yy p q m) = 2 ^ ((m + 2) / 2)
  have hy := (yvals hpq m).1
  have hD := (good hpq (m + 2)).2.1
  have mem := Kol.MC.yy_mem_K p q m hpq
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_
  · rw [Kol.MC.yy, mk_one_pow, Kol.MC.pow_exponent_eq_one p q m _ (gens_mem m).1,
      Kol.MC.pow_exponent_eq_one p q m _ (gens_mem m).2, mk_one_one_one]
  · have e := congrArg (Dl p q (m + 2)) (pow_orderOf_eq_one (Kol.MC.yy p q m))
    rw [Dl_pow_of hD mem, hy, Dl_one_of hD, dih_one', r_pow', DihedralGroup.one_def] at e
    have e2 := DihedralGroup.r.inj e
    have hu := isUnit_of_odd (odd_sub hpq) ((m + 2) / 2)
    have e3 := (hu.mul_left_eq_zero).1 e2
    exact (ZMod.natCast_eq_zero_iff _ _).1 e3

end MacaulayGroups
