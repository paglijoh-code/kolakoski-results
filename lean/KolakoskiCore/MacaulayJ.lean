import KolakoskiCore.MacaulayConcrete
import Foundations

/-!
# MacAulay's homomorphisms `ψ_n`, `Δ_n` on `K_n`, and the order of `K_n`

This file formalizes the parts of MacAulay (2026, §3.2–3.4) that the order formula for the groups
`K_n^{p,q}` needs, and so discharges the hypothesis `hle` of `Kol.MC.card_K_eq`.

MacAulay defines groups `J_n ⊆ Aut(T_{n+1})` with maps `ψ_n : J_n → ℤ/2^{⌊n/2⌋}` and
`Δ_n : J_n → D_{2^{⌊n/2⌋+1}}` (Definitions 6–11), proves that they are homomorphisms (Theorem 1),
that `K_n ⊆ J_n` with explicit values on the generators (Theorem 2), that `Δ_n` is onto
(Lemma 3) and counts `J_n` (Lemma 4, Corollary 2). We do not define `J_n` as a set: the maps
`psi`, `Dl` are defined on all of `Aut(T_{n+1})` by MacAulay's recursive formulas (with integer
representatives and an integer inverse of `p + q`), and every property is proved for elements of
`K_n` only, by induction on `n`. This is all the order formula uses:

* `homPsi`, `homDl` (Theorem 1 (b), (c) on `K_n`);
* `jcond` (Theorem 2 (a): `K_n ⊆ J_n`, i.e. `Δ_{n-1}(g_L) = Φ(Δ_{n-1}(g_R))`);
* `vals` (Theorem 2 (b), (c));
* `dl_surj` (Lemma 3, on `K_n`);
* `card_succ_le` (Lemma 4 for `K`: `|K_n| · |D_{2^{⌊(n-1)/2⌋+1}}| ≤ 2 |K_{n-1}|²`);
* `card_K_le`, `card_K` (Corollary 2 for `K`, and with `Kol.MC.card_K_eq` the exact order).

Levels: `BinaryTreeAut n` is `Aut(T_{n+1})` in MacAulay's notation, and `KK p q n = K_n`
(`KK p q (m + 1) = Kol.MC.K p q m`).

The dihedral group of order `2m` is Mathlib's `DihedralGroup m`; MacAulay's pair `(f, x)` is
`dih f x` (`r x` for `f = 0`, `sr (-x)` for `f = 1`), which matches his product rule
`(f₁, x₁)(f₂, x₂) = (f₁ + f₂, x₁ + (-1)^{f₁} x₂)` (`dih_mul`).
-/

namespace Kol.MJ

open BinaryTreeAut DihedralGroup Kol.MC

local notation "sw" => BinaryTreeAut.swapChildren

/-! ### Dihedral groups in MacAulay's notation -/

/-- MacAulay's `(f, x) ∈ D_{2m}`. -/
def dih {m : ℕ} (f : C2) (x : ZMod m) : DihedralGroup m := if f = 1 then r x else sr (-x)

lemma dih_one' {m : ℕ} (x : ZMod m) : dih 1 x = r x := by simp [dih]
lemma dih_fl {m : ℕ} (x : ZMod m) : dih fl x = sr (-x) := by simp [dih]

/-- `(-1)^f`. -/
def sgn (f : C2) : ℤ := if f = 1 then 1 else -1
/-- `δ(f = 1)`, as an integer. -/
def del (f : C2) : ℤ := if f = 1 then 0 else 1

@[simp] lemma sgn_one : sgn 1 = 1 := rfl
@[simp] lemma sgn_fl : sgn fl = -1 := by simp [sgn]
@[simp] lemma del_one : del 1 = 0 := rfl
@[simp] lemma del_fl : del fl = 1 := by simp [del]

lemma del_fl_mul (f : C2) : del (fl * f) = 1 - del f := by
  rcases C2_cases f with rfl | rfl <;> simp

lemma dih_mul {m : ℕ} (f f' : C2) (x y : ZMod m) :
    dih f x * dih f' y = dih (f * f') (x + (sgn f : ZMod m) * y) := by
  rcases C2_cases f with rfl | rfl <;> rcases C2_cases f' with rfl | rfl <;>
    simp only [dih_one', dih_fl, one_mul, mul_one, fl_mul_fl, sgn_one, sgn_fl, r_mul_r, r_mul_sr,
      sr_mul_r, sr_mul_sr, r.injEq, sr.injEq, Int.cast_one, Int.cast_neg] <;> ring

lemma dih_inj {m : ℕ} {f : C2} {x y : ZMod m} (h : dih f x = dih f y) : x = y := by
  rcases C2_cases f with rfl | rfl
  · rw [dih_one', dih_one'] at h; exact r.inj h
  · rw [dih_fl, dih_fl] at h; exact neg_inj.1 (sr.inj h)

lemma r_pow' {m : ℕ} (x : ZMod m) (k : ℕ) : r x ^ k = r ((k : ZMod m) * x) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, one_def]
  | succ k ih => rw [pow_succ, ih, r_mul_r]; push_cast; ring_nf

/-- The map `Φ` of MacAulay's Definition 8, with `c = (p + q)(p - q)`. -/
def phiFun {m : ℕ} (c : ZMod m) : DihedralGroup m → DihedralGroup m
  | r i => r (-i)
  | sr j => sr (-j - c)

/-- MacAulay's involution `Φ(f, x) = (f, δ(f = 1) c - x)` as a homomorphism. -/
def Phi {m : ℕ} (c : ZMod m) : DihedralGroup m →* DihedralGroup m where
  toFun := phiFun c
  map_one' := by rw [one_def]; simp [phiFun]
  map_mul' := by
    rintro (i | i) (j | j) <;>
      simp only [phiFun, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, r.injEq, sr.injEq] <;> ring

lemma Phi_dih {m : ℕ} (c : ZMod m) (f : C2) (x : ZMod m) :
    Phi c (dih f x) = dih f ((del f : ZMod m) * c - x) := by
  rcases C2_cases f with rfl | rfl
  · simp [Phi, dih_one', phiFun]
  · simp only [Phi, dih_fl, phiFun, MonoidHom.coe_mk, OneHom.coe_mk, del_fl, Int.cast_one,
      one_mul, sr.injEq]
    ring

lemma Phi_Phi {m : ℕ} (c : ZMod m) (d : DihedralGroup m) : Phi c (Phi c d) = d := by
  cases d <;> simp only [Phi, phiFun, MonoidHom.coe_mk, OneHom.coe_mk, r.injEq, sr.injEq] <;>
    ring

/-! ### Arithmetic modulo powers of two -/

lemma isUnit_of_odd {z : ℤ} (hz : Odd z) (a : ℕ) : IsUnit (z : ZMod (2 ^ a)) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime]
  obtain ⟨k, rfl⟩ := hz
  have h2 : IsCoprime (2 : ℤ) (2 * k + 1) := ⟨-k, 1, by ring⟩
  push_cast
  exact h2.pow_left

lemma cast_dbl {k : ℕ} {a b : ℤ} (h : (a : ZMod (2 ^ k)) = b) :
    ((2 * a : ℤ) : ZMod (2 ^ (k + 1))) = ((2 * b : ℤ) : ZMod (2 ^ (k + 1))) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
  obtain ⟨t, ht⟩ := h
  exact ⟨t, by push_cast at ht ⊢; rw [pow_succ]; linear_combination 2 * ht⟩

lemma cast_down {k l : ℕ} (hkl : k ≤ l) {a b : ℤ} (h : (a : ZMod (2 ^ l)) = b) :
    (a : ZMod (2 ^ k)) = b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
  exact (Int.natCast_dvd_natCast.2 (pow_dvd_pow 2 hkl)).trans h

lemma subsingleton_zero : Subsingleton (ZMod (2 ^ (0 / 2))) := ZMod.subsingleton_iff.2 rfl
lemma subsingleton_one : Subsingleton (ZMod (2 ^ (1 / 2))) := ZMod.subsingleton_iff.2 rfl

variable (p q : ℕ)

/-- `c = (p + q)(p - q)`. -/
def cc : ℤ := ((p : ℤ) + q) * ((p : ℤ) - q)

/-- An integer inverse of `p + q` modulo `2^N`. -/
def U (N : ℕ) : ℤ := ((((((p : ℤ) + q : ℤ)) : ZMod (2 ^ N))⁻¹).val : ℤ)

variable {p q}

lemma odd_add (hpq : Odd ((q : ℤ) - p)) : Odd ((p : ℤ) + q) := by
  obtain ⟨k, hk⟩ := hpq; exact ⟨k + p, by linarith⟩

lemma odd_sub (hpq : Odd ((q : ℤ) - p)) : Odd ((p : ℤ) - q) := by
  obtain ⟨k, hk⟩ := hpq; exact ⟨-k - 1, by linarith⟩

lemma U_spec (hpq : Odd ((q : ℤ) - p)) {a N : ℕ} (ha : a ≤ N) :
    ((((p : ℤ) + q : ℤ) : ZMod (2 ^ a)) * (U p q N : ZMod (2 ^ a))) = 1 := by
  have hu := isUnit_of_odd (odd_add hpq) N
  have h1 : ((((p : ℤ) + q : ℤ) : ZMod (2 ^ N)) * (U p q N : ZMod (2 ^ N))) = 1 := by
    rw [U, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hu]
  have h2 := cast_down ha (a := ((p : ℤ) + q) * U p q N) (b := 1) (by push_cast; exact_mod_cast h1)
  exact_mod_cast h2

/-! ### MacAulay's maps, by integer representatives -/

variable (p q)

/-- `ψ_n` (Definition 10), as an integer representative of a class modulo `2^{⌊n/2⌋}`. -/
def psi : (n : ℕ) → BinaryTreeAut n → ℤ
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, g =>
    if n % 2 = 1 then (psi (n + 1) (secL g) + psi (n + 1) (secR g)) * U p q (n + 2)
    else (2 * (psi n (secL (secL g)) + psi n (secL (secR g)))
      - del (rootFlip (secL g)) * cc p q) * U p q (n + 2) ^ 2

/-- The second coordinate of `Δ_n` (Definition 11), as an integer representative. -/
def Xc : (n : ℕ) → BinaryTreeAut n → ℤ
  | 0, _ => 0
  | n + 1, g => if n % 2 = 0 then psi p q n (secL g) - psi p q n (secR g)
      else ((p : ℤ) + q) * psi p q (n + 1) g - 2 * psi p q n (secR g)

/-- `Δ_n : Aut(T_{n+1}) → D_{2^{⌊n/2⌋+1}}` (Definitions 6, 7, 11). -/
def Dl : (n : ℕ) → BinaryTreeAut n → DihedralGroup (2 ^ (n / 2))
  | 0, _ => 1
  | n + 1, g => dih (rootFlip g) ((Xc p q (n + 1) g : ℤ) : ZMod (2 ^ ((n + 1) / 2)))

/-- `K_n` at every level (`K_0` is the trivial group). -/
def KK : (n : ℕ) → Subgroup (BinaryTreeAut n)
  | 0 => ⊤
  | m + 1 => K p q m

/-- `Φ` at level `n`. -/
abbrev Ph (n : ℕ) : DihedralGroup (2 ^ (n / 2)) →* DihedralGroup (2 ^ (n / 2)) :=
  Phi ((cc p q : ℤ) : ZMod (2 ^ (n / 2)))

variable {p q}

lemma psi_odd {n : ℕ} (hn : n % 2 = 1) (g : BinaryTreeAut (n + 2)) :
    psi p q (n + 2) g = (psi p q (n + 1) (secL g) + psi p q (n + 1) (secR g)) * U p q (n + 2) := by
  simp only [psi, hn, ↓reduceIte]

lemma psi_even {n : ℕ} (hn : n % 2 = 0) (g : BinaryTreeAut (n + 2)) :
    psi p q (n + 2) g = (2 * (psi p q n (secL (secL g)) + psi p q n (secL (secR g)))
      - del (rootFlip (secL g)) * cc p q) * U p q (n + 2) ^ 2 := by
  simp only [psi, show ¬ n % 2 = 1 by omega, ↓reduceIte]

lemma Xc_odd {n : ℕ} (hn : n % 2 = 0) (g : BinaryTreeAut (n + 1)) :
    Xc p q (n + 1) g = psi p q n (secL g) - psi p q n (secR g) := by
  simp only [Xc, hn, ↓reduceIte]

lemma Xc_even {n : ℕ} (hn : n % 2 = 0) (g : BinaryTreeAut (n + 2)) :
    Xc p q (n + 2) g = ((p : ℤ) + q) * psi p q (n + 2) g - 2 * psi p q (n + 1) (secR g) := by
  simp only [Xc, show ¬ (n + 1) % 2 = 0 by omega, ↓reduceIte]

lemma Dl_succ {n : ℕ} (g : BinaryTreeAut (n + 1)) :
    Dl p q (n + 1) g = dih (rootFlip g) ((Xc p q (n + 1) g : ℤ) : ZMod (2 ^ ((n + 1) / 2))) :=
  rfl

lemma secs_mem {n : ℕ} {g : BinaryTreeAut (n + 1)} (hg : g ∈ KK p q (n + 1)) :
    secL g ∈ KK p q n ∧ secR g ∈ KK p q n := by
  rcases n with _ | m
  · exact ⟨Subgroup.mem_top _, Subgroup.mem_top _⟩
  · exact sec_mem_K p q m hg

lemma gens_mem (m : ℕ) : (gens p q m).1 ∈ KK p q (m + 1) ∧ (gens p q m).2 ∈ KK p q (m + 1) :=
  ⟨Subgroup.subset_closure (Set.mem_insert _ _),
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩

/-! ### The induction statements -/

variable (p q)

/-- `ψ_n` is a homomorphism on `K_n` (Theorem 1 (b)). -/
def HomPsi (n : ℕ) : Prop := ∀ g ∈ KK p q n, ∀ h ∈ KK p q n,
  ((psi p q n (g * h) : ℤ) : ZMod (2 ^ (n / 2))) = psi p q n g + psi p q n h

/-- `Δ_n` is a homomorphism on `K_n` (Theorem 1 (c)). -/
def HomDl (n : ℕ) : Prop := ∀ g ∈ KK p q n, ∀ h ∈ KK p q n,
  Dl p q n (g * h) = Dl p q n g * Dl p q n h

/-- Theorem 2 (b), (c) for `[p]_{m+1}`, `[q]_{m+1}`. -/
def Vals (m : ℕ) : Prop :=
  ((psi p q (m + 1) (gens p q m).1 : ℤ) : ZMod (2 ^ ((m + 1) / 2))) = p ∧
  ((psi p q (m + 1) (gens p q m).2 : ℤ) : ZMod (2 ^ ((m + 1) / 2))) = q ∧
  Dl p q (m + 1) (gens p q m).1 = dih fl (((p * ((p : ℤ) - q) : ℤ)) : ZMod _) ∧
  Dl p q (m + 1) (gens p q m).2 = dih fl (((q * ((p : ℤ) - q) : ℤ)) : ZMod _)

/-- The values, from level `1` on. -/
def V : ℕ → Prop
  | 0 => True
  | m + 1 => Vals p q m

/-- Theorem 2 (c) for `y_{n+2}` and the root flip `f`, used for Lemma 3. -/
def YVals (n : ℕ) : Prop :=
  Dl p q (n + 2) (yy p q n) = dih 1 ((((p : ℤ) - q : ℤ)) : ZMod _) ∧
  Dl p q (n + 2) (sw (n + 1)) = dih fl 0

/-- The induction statement at level `n`. -/
def Good (n : ℕ) : Prop := HomPsi p q n ∧ HomDl p q n ∧ V p q n

variable {p q}

/-! ### Consequences of the homomorphism property -/

lemma psi_one_of {n : ℕ} (h : HomPsi p q n) : ((psi p q n 1 : ℤ) : ZMod (2 ^ (n / 2))) = 0 := by
  have := h 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  linear_combination -this

lemma psi_pow_of {n : ℕ} (h : HomPsi p q n) {g : BinaryTreeAut n} (hg : g ∈ KK p q n) (k : ℕ) :
    ((psi p q n (g ^ k) : ℤ) : ZMod (2 ^ (n / 2))) = k * psi p q n g := by
  induction k with
  | zero => rw [pow_zero, psi_one_of h]; simp
  | succ k ih => rw [pow_succ, h _ (pow_mem hg k) _ hg, ih]; push_cast; ring

/-- `Δ_n` restricted to `K_n`, as a homomorphism. -/
def DlHom {n : ℕ} (h : HomDl p q n) : KK p q n →* DihedralGroup (2 ^ (n / 2)) where
  toFun g := Dl p q n g
  map_one' := by
    have := h 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact mul_left_cancel (this.symm.trans (mul_one _).symm)
  map_mul' g g' := h _ g.2 _ g'.2

lemma Dl_one_of {n : ℕ} (h : HomDl p q n) : Dl p q n 1 = 1 := (DlHom h).map_one

lemma Dl_pow_of {n : ℕ} (h : HomDl p q n) {g : BinaryTreeAut n} (hg : g ∈ KK p q n) (k : ℕ) :
    Dl p q n (g ^ k) = Dl p q n g ^ k :=
  (DlHom h).map_pow ⟨g, hg⟩ k

lemma Dl_inv_of {n : ℕ} (h : HomDl p q n) {g : BinaryTreeAut n} (hg : g ∈ KK p q n) :
    Dl p q n g⁻¹ = (Dl p q n g)⁻¹ :=
  (DlHom h).map_inv ⟨g, hg⟩

/-! ### `K_n ⊆ J_n` (Theorem 2 (a)) -/

/-- **Theorem 2 (a).** Every `g ∈ K_{n+1}` satisfies MacAulay's condition
`Δ_n(g_L) = Φ(Δ_n(g_R))`. -/
theorem jcond {n : ℕ} (hG : Good p q n) :
    ∀ g ∈ KK p q (n + 1), Dl p q n (secL g) = Ph p q n (Dl p q n (secR g)) := by
  rcases n with _ | m
  · intro g _; exact (map_one _).symm
  obtain ⟨-, hD, hV⟩ := hG
  obtain ⟨-, -, hVp, hVq⟩ := hV
  intro g hg
  change g ∈ K p q (m + 1) at hg
  have hPhi : Dl p q (m + 1) (gens p q m).1 = Ph p q (m + 1) (Dl p q (m + 1) (gens p q m).2) := by
    rw [hVp, hVq, Phi_dih, del_fl]
    congr 1
    push_cast [cc]
    ring
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · show Dl p q (m + 1) (secL (mk _ _ fl)) = Ph p q (m + 1) (Dl p q (m + 1) (secR (mk _ _ fl)))
      rw [secL_mk, secR_mk, Dl_pow_of hD (gens_mem m).1, Dl_pow_of hD (gens_mem m).2, map_pow,
        hPhi]
    · show Dl p q (m + 1) (secL (mk _ _ fl)) = Ph p q (m + 1) (Dl p q (m + 1) (secR (mk _ _ fl)))
      rw [secL_mk, secR_mk, Dl_pow_of hD (gens_mem m).1, Dl_pow_of hD (gens_mem m).2, map_pow,
        hPhi]
  | one => rw [secL_one, secR_one, Dl_one_of hD, map_one]
  | mul x y hx hy ihx ihy =>
    have mx := sec_mem_K p q m hx
    have my := sec_mem_K p q m hy
    rw [secL_mul, secR_mul]
    split_ifs
    · rw [hD _ mx.1 _ my.1, hD _ mx.2 _ my.2, map_mul, ihx, ihy]
    · rw [hD _ mx.1 _ my.2, hD _ mx.2 _ my.1, map_mul, ihx, ihy, Phi_Phi]
  | inv x hx ihx =>
    have mx := sec_mem_K p q m hx
    rw [secL_inv, secR_inv]
    split_ifs
    · rw [Dl_inv_of hD mx.1, Dl_inv_of hD mx.2, map_inv, ihx]
    · rw [Dl_inv_of hD mx.1, Dl_inv_of hD mx.2, map_inv, ihx, Phi_Phi]

/-! ### Levels `0` and `1` -/

lemma good_zero : Good p q 0 :=
  ⟨fun _ _ _ _ => by simp [psi], fun _ _ _ _ => (mul_one 1).symm, trivial⟩

lemma good_one : Good p q 1 := by
  refine ⟨fun _ _ _ _ => by simp [psi], fun g _ h _ => ?_, ?_⟩
  · rw [Dl_succ, Dl_succ, Dl_succ, dih_mul, rootFlip_mul]
    simp [Xc, psi]
  · have := subsingleton_one
    refine ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, ?_, ?_⟩ <;>
      · show dih (rootFlip (mk 1 1 fl)) _ = _
        rw [rootFlip_mk]
        exact congrArg _ (Subsingleton.elim _ _)

/-! ### The odd step -/

/-- Sum of the two sections' `ψ`, for a product (both cases of the root flip). -/
lemma sum_secs {n : ℕ} (hψ : HomPsi p q n) {g h : BinaryTreeAut (n + 1)}
    (hg : g ∈ KK p q (n + 1)) (hh : h ∈ KK p q (n + 1)) :
    ((psi p q n (secL (g * h)) + psi p q n (secR (g * h)) : ℤ) : ZMod (2 ^ (n / 2))) =
      ((psi p q n (secL g) + psi p q n (secR g) + (psi p q n (secL h) + psi p q n (secR h)) : ℤ)
        : ZMod (2 ^ (n / 2))) := by
  have mg := secs_mem hg
  have mh := secs_mem hh
  push_cast
  rw [secL_mul, secR_mul]
  split_ifs
  · rw [hψ _ mg.1 _ mh.1, hψ _ mg.2 _ mh.2]; ring
  · rw [hψ _ mg.1 _ mh.2, hψ _ mg.2 _ mh.1]; ring

/-- Difference of the two sections' `ψ`, for a product. -/
lemma diff_secs {n : ℕ} (hψ : HomPsi p q n) {g h : BinaryTreeAut (n + 1)}
    (hg : g ∈ KK p q (n + 1)) (hh : h ∈ KK p q (n + 1)) :
    ((psi p q n (secL (g * h)) - psi p q n (secR (g * h)) : ℤ) : ZMod (2 ^ (n / 2))) =
      ((psi p q n (secL g) - psi p q n (secR g) +
        sgn (rootFlip g) * (psi p q n (secL h) - psi p q n (secR h)) : ℤ)
        : ZMod (2 ^ (n / 2))) := by
  have mg := secs_mem hg
  have mh := secs_mem hh
  push_cast
  rw [secL_mul, secR_mul]
  rcases C2_cases (rootFlip g) with h1 | h1
  · simp only [h1, ↓reduceIte, sgn_one]
    rw [hψ _ mg.1 _ mh.1, hψ _ mg.2 _ mh.2]; push_cast; ring
  · simp only [h1, fl_ne_one, ↓reduceIte, sgn_fl]
    rw [hψ _ mg.1 _ mh.2, hψ _ mg.2 _ mh.1]; push_cast; ring

lemma step_odd (hpq : Odd ((q : ℤ) - p)) {n : ℕ} (hn : n % 2 = 1) (h1 : Good p q (n + 1)) :
    Good p q (n + 2) ∧ YVals p q n := by
  obtain ⟨hψ, hD, hV⟩ := h1
  obtain ⟨vp, vq, -, -⟩ := hV
  have e : (n + 2) / 2 = (n + 1) / 2 := by omega
  have hn' : (n + 1) % 2 = 0 := by omega
  have hU := U_spec hpq (a := (n + 1) / 2) (N := n + 2) (by omega)
  push_cast at hU
  have g1 : (gens p q (n + 1)).1 = mk ((gens p q n).1 ^ p) ((gens p q n).2 ^ p) fl := rfl
  have g2 : (gens p q (n + 1)).2 = mk ((gens p q n).1 ^ q) ((gens p q n).2 ^ q) fl := rfl
  have ma := (gens_mem (p := p) (q := q) n).1
  have mb := (gens_mem (p := p) (q := q) n).2
  -- values of `ψ_{n+1}` on powers of the generators
  have pw : ∀ (x : BinaryTreeAut (n + 1)) (hx : x ∈ KK p q (n + 1)) (k : ℕ),
      ((psi p q (n + 1) (x ^ k) : ℤ) : ZMod (2 ^ ((n + 1) / 2))) = k * psi p q (n + 1) x :=
    fun x hx k => psi_pow_of hψ hx k
  refine ⟨⟨fun g hg h hh => ?_, fun g hg h hh => ?_, ?_⟩, ?_⟩
  · -- `ψ_{n+2}` is a homomorphism
    have key := sum_secs hψ hg hh
    rw [e, psi_odd hn, psi_odd hn, psi_odd hn]
    push_cast at key ⊢
    linear_combination (U p q (n + 2) : ZMod (2 ^ ((n + 1) / 2))) * key
  · -- `Δ_{n+2}` is a homomorphism
    have key := diff_secs hψ hg hh
    rw [Dl_succ, Dl_succ, Dl_succ, dih_mul, rootFlip_mul]
    congr 1
    rw [Xc_odd hn', Xc_odd hn', Xc_odd hn']
    rw [e]
    push_cast at key ⊢
    exact key
  · -- Theorem 2 (b), (c) at level `n + 2`
    show Vals p q (n + 1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ((psi p q (n + 2) (mk _ _ fl) : ℤ) : ZMod (2 ^ ((n + 2) / 2))) = p
      rw [e, psi_odd hn, secL_mk, secR_mk]
      push_cast
      rw [pw _ ma, pw _ mb, vp, vq]
      linear_combination (p : ZMod (2 ^ ((n + 1) / 2))) * hU
    · show ((psi p q (n + 2) (mk _ _ fl) : ℤ) : ZMod (2 ^ ((n + 2) / 2))) = q
      rw [e, psi_odd hn, secL_mk, secR_mk]
      push_cast
      rw [pw _ ma, pw _ mb, vp, vq]
      linear_combination (q : ZMod (2 ^ ((n + 1) / 2))) * hU
    · rw [Dl_succ, g1, rootFlip_mk, Xc_odd hn', secL_mk, secR_mk]
      congr 1
      rw [e]
      push_cast
      rw [pw _ ma, pw _ mb, vp, vq]
      ring
    · rw [Dl_succ, g2, rootFlip_mk, Xc_odd hn', secL_mk, secR_mk]
      congr 1
      rw [e]
      push_cast
      rw [pw _ ma, pw _ mb, vp, vq]
      ring
  · -- values on `y` and `f`
    refine ⟨?_, ?_⟩
    · rw [Dl_succ, yy, rootFlip_mk, Xc_odd hn', secL_mk, secR_mk]
      congr 1
      rw [e]
      push_cast
      rw [vp, vq]
    · rw [Dl_succ, swapChildren, rootFlip_mk, Xc_odd hn', secL_mk, secR_mk]
      simp

/-! ### The even step -/

variable (p q) in
/-- `ψ(g_{LL}) + ψ(g_{RL})`. -/
def S2 {n : ℕ} (x : BinaryTreeAut (n + 2)) : ℤ :=
  psi p q n (secL (secL x)) + psi p q n (secL (secR x))

variable (p q) in
/-- `ψ(g_{LR}) + ψ(g_{RR})`. -/
def T2 {n : ℕ} (x : BinaryTreeAut (n + 2)) : ℤ :=
  psi p q n (secR (secL x)) + psi p q n (secR (secR x))

lemma rf_secR {n : ℕ} {x : BinaryTreeAut (n + 2)} (hx : x ∈ KK p q (n + 2)) :
    rootFlip (secR x) = rootFlip (secL x) := (rootFlip_secL_eq_secR p q n hx).symm

lemma rf_secL_mul {n : ℕ} {g h : BinaryTreeAut (n + 2)} (hh : h ∈ KK p q (n + 2)) :
    rootFlip (secL (g * h)) = rootFlip (secL g) * rootFlip (secL h) := by
  rw [secL_mul, rootFlip_mul]
  split_ifs
  · rfl
  · rw [rf_secR hh]

lemma secvals {n : ℕ} (hG : Good p q n) :
    ((psi p q n (secL (gens p q n).1) : ℤ) : ZMod (2 ^ (n / 2))) = p * p ∧
    ((psi p q n (secL (gens p q n).2) : ℤ) : ZMod (2 ^ (n / 2))) = q * p := by
  rcases n with _ | m
  · have := subsingleton_zero
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  obtain ⟨hψ, -, vp, -, -, -⟩ := hG
  have ma := (gens_mem (p := p) (q := q) m).1
  refine ⟨?_, ?_⟩
  · have g1 : (gens p q (m + 1)).1 = mk ((gens p q m).1 ^ p) ((gens p q m).2 ^ p) fl := rfl
    rw [g1, secL_mk, psi_pow_of hψ ma, vp]
  · have g2 : (gens p q (m + 1)).2 = mk ((gens p q m).1 ^ q) ((gens p q m).2 ^ q) fl := rfl
    rw [g2, secL_mk, psi_pow_of hψ ma, vp]

lemma S2_mul {n : ℕ} (hψ : HomPsi p q n) {g h : BinaryTreeAut (n + 2)}
    (hg : g ∈ KK p q (n + 2)) (hh : h ∈ KK p q (n + 2)) :
    ((S2 p q (g * h) : ℤ) : ZMod (2 ^ (n / 2))) =
      ((S2 p q g + (if rootFlip (secL g) = 1 then S2 p q h else T2 p q h) : ℤ) : ZMod _) := by
  obtain ⟨mgL, mgR⟩ := secs_mem hg
  obtain ⟨mhL, mhR⟩ := secs_mem hh
  obtain ⟨mgLL, mgLR⟩ := secs_mem mgL
  obtain ⟨mgRL, mgRR⟩ := secs_mem mgR
  obtain ⟨mhLL, mhLR⟩ := secs_mem mhL
  obtain ⟨mhRL, mhRR⟩ := secs_mem mhR
  have efg := rf_secR hg
  unfold S2 T2
  rcases C2_cases (rootFlip g) with h1 | h1 <;> rcases C2_cases (rootFlip (secL g)) with h2 | h2 <;>
  · simp only [secL_mul, secR_mul, h1, efg, h2, fl_ne_one, ↓reduceIte]
    push_cast
    simp only [hψ _ mgLL _ mhLL, hψ _ mgLL _ mhLR, hψ _ mgLL _ mhRL, hψ _ mgLL _ mhRR,
      hψ _ mgRL _ mhLL, hψ _ mgRL _ mhLR, hψ _ mgRL _ mhRL, hψ _ mgRL _ mhRR]
    ring

/-- MacAulay's equation (4), from `K_{n+2} ⊆ J_{n+2}` (`n` even). -/
lemma eq4 {n : ℕ} (hn : n % 2 = 0) (hG1 : Good p q (n + 1)) {x : BinaryTreeAut (n + 2)}
    (hx : x ∈ KK p q (n + 2)) :
    ((T2 p q x : ℤ) : ZMod (2 ^ (n / 2))) =
      ((S2 p q x - del (rootFlip (secL x)) * cc p q : ℤ) : ZMod _) := by
  have j := jcond hG1 x hx
  rw [Dl_succ, Dl_succ, Phi_dih, rf_secR hx] at j
  have j' := dih_inj j
  rw [Xc_odd hn, Xc_odd hn] at j'
  have e1 : (n + 1) / 2 = n / 2 := by omega
  rw [e1] at j'
  unfold S2 T2
  push_cast at j' ⊢
  linear_combination -j'

/-- `(p+q) ψ_{n+1}(y) = ψ_n(y_L) + ψ_n(y_R)` for `n` even (Definition 10, odd case). -/
lemma odd_spec (hpq : Odd ((q : ℤ) - p)) {n : ℕ} (hn : n % 2 = 0) (y : BinaryTreeAut (n + 1)) :
    ((((p : ℤ) + q) * psi p q (n + 1) y : ℤ) : ZMod (2 ^ (n / 2))) =
      ((psi p q n (secL y) + psi p q n (secR y) : ℤ) : ZMod _) := by
  rcases n with _ | k
  · have := subsingleton_zero
    exact Subsingleton.elim _ _
  have hk : k % 2 = 1 := by omega
  have hU := U_spec hpq (a := (k + 1) / 2) (N := k + 2) (by omega)
  push_cast at hU
  rw [psi_odd hk]
  push_cast
  linear_combination (((psi p q (k + 1) (secL y) : ℤ) : ZMod (2 ^ ((k + 1) / 2))) +
    ((psi p q (k + 1) (secR y) : ℤ) : ZMod (2 ^ ((k + 1) / 2)))) * hU

/-- **Lemma 2** (even `n + 2`): `(p+q) ψ_{n+2}(x) = ψ_{n+1}(x_L) + ψ_{n+1}(x_R)` mod `2^{n/2}`. -/
lemma lemma2 (hpq : Odd ((q : ℤ) - p)) {n : ℕ} (hn : n % 2 = 0) (hG1 : Good p q (n + 1))
    {x : BinaryTreeAut (n + 2)} (hx : x ∈ KK p q (n + 2)) :
    ((((p : ℤ) + q) * psi p q (n + 2) x : ℤ) : ZMod (2 ^ (n / 2))) =
      ((psi p q (n + 1) (secL x) + psi p q (n + 1) (secR x) : ℤ) : ZMod _) := by
  have hu := isUnit_of_odd (odd_add hpq) (n / 2)
  have hU := U_spec hpq (a := n / 2) (N := n + 2) (by omega)
  have o1 := odd_spec hpq hn (secL x)
  have o2 := odd_spec hpq hn (secR x)
  have e4 := eq4 hn hG1 hx
  apply hu.mul_left_cancel
  rw [psi_even hn]
  unfold S2 T2 at e4
  push_cast at hU o1 o2 e4 ⊢
  linear_combination (2 * (((psi p q n (secL (secL x)) : ℤ) : ZMod (2 ^ (n / 2))) +
      ((psi p q n (secL (secR x)) : ℤ) : ZMod (2 ^ (n / 2)))) -
      ((del (rootFlip (secL x)) : ℤ) : ZMod (2 ^ (n / 2))) * ((cc p q : ℤ) : ZMod (2 ^ (n / 2)))) *
      (((p : ZMod (2 ^ (n / 2))) + q) * ((U p q (n + 2) : ℤ) : ZMod (2 ^ (n / 2))) + 1) * hU
      - o1 - o2 - e4

lemma step_even (hpq : Odd ((q : ℤ) - p)) {n : ℕ} (hn : n % 2 = 0) (h0 : Good p q n)
    (h1 : Good p q (n + 1)) : Good p q (n + 2) ∧ YVals p q n := by
  have hψ0 := h0.1
  have hψ1 := h1.1
  have e1 : (n + 1) / 2 = n / 2 := by omega
  have e2 : (n + 2) / 2 = n / 2 + 1 := by omega
  have hU := U_spec hpq (a := n / 2 + 1) (N := n + 2) (by omega)
  push_cast at hU
  -- `ψ_{n+2}` is a homomorphism
  have hψ2 : HomPsi p q (n + 2) := by
    intro g hg h hh
    have key : ((2 * S2 p q (g * h) - del (rootFlip (secL (g * h))) * cc p q : ℤ)
        : ZMod (2 ^ ((n + 2) / 2))) = ((2 * S2 p q g - del (rootFlip (secL g)) * cc p q) +
          (2 * S2 p q h - del (rootFlip (secL h)) * cc p q) : ℤ) := by
      have sm := S2_mul hψ0 hg hh
      rw [e2, rf_secL_mul hh]
      rcases C2_cases (rootFlip (secL g)) with h2 | h2
      · simp only [h2, ↓reduceIte] at sm
        have d := cast_dbl sm
        rw [h2, one_mul, del_one]
        push_cast at d ⊢
        linear_combination d
      · simp only [h2, fl_ne_one, ↓reduceIte] at sm
        have e4 := eq4 hn h1 hh
        have sm' : ((S2 p q (g * h) : ℤ) : ZMod (2 ^ (n / 2))) =
            ((S2 p q g + (S2 p q h - del (rootFlip (secL h)) * cc p q) : ℤ) : ZMod _) := by
          rw [sm]; push_cast at e4 ⊢; rw [e4]
        have d := cast_dbl sm'
        rw [h2, del_fl_mul, del_fl]
        push_cast at d ⊢
        linear_combination d
    rw [psi_even hn, psi_even hn, psi_even hn]
    unfold S2 at key
    push_cast at key ⊢
    linear_combination (U p q (n + 2) : ZMod _) ^ 2 * key
  obtain ⟨-, -, vp, vq, -, -⟩ := id h1
  rw [e1] at vp vq
  have ma := (gens_mem (p := p) (q := q) n).1
  have mb := (gens_mem (p := p) (q := q) n).2
  have ymem : yy p q n ∈ KK p q (n + 2) := yy_mem_K p q n hpq
  have smem : sw (n + 1) ∈ KK p q (n + 2) := swapChildren_mem_K p q n hpq
  -- `ψ(y) = 1`, `ψ(f) = 0`
  have hyy : ((psi p q (n + 2) (yy p q n) : ℤ) : ZMod (2 ^ (n / 2 + 1))) = 1 := by
    obtain ⟨sp, sq⟩ := secvals h0
    have d : ((2 * (psi p q n (secL (secL (yy p q n))) + psi p q n (secL (secR (yy p q n))))
        : ℤ) : ZMod (2 ^ (n / 2 + 1))) = ((2 * (p * p + q * p : ℤ) : ℤ) : ZMod _) := by
      apply cast_dbl
      simp only [yy, secL_mk, secR_mk]
      push_cast
      rw [sp, sq]
    rw [psi_even hn]
    simp only [yy, secL_mk, rootFlip_gens_fst, del_fl] at d ⊢
    push_cast [cc] at d ⊢
    linear_combination ((U p q (n + 2) : ℤ) : ZMod (2 ^ (n / 2 + 1))) ^ 2 * d +
      (((p : ZMod (2 ^ (n / 2 + 1))) + q) * ((U p q (n + 2) : ℤ) : ZMod (2 ^ (n / 2 + 1))) + 1)
        * hU
  have hsw : ((psi p q (n + 2) (sw (n + 1)) : ℤ) : ZMod (2 ^ (n / 2 + 1))) = 0 := by
    have d : ((2 * (psi p q n (secL (secL (sw (n + 1)))) +
        psi p q n (secL (secR (sw (n + 1)))))
        : ℤ) : ZMod (2 ^ (n / 2 + 1))) = ((2 * 0 : ℤ) : ZMod _) := by
      apply cast_dbl
      simp only [swapChildren, secL_mk, secR_mk, secL_one]
      push_cast
      rw [psi_one_of hψ0, add_zero]
    rw [psi_even hn]
    simp only [swapChildren, secL_mk, rootFlip_one, del_one] at d ⊢
    push_cast at d ⊢
    linear_combination ((U p q (n + 2) : ℤ) : ZMod (2 ^ (n / 2 + 1))) ^ 2 * d
  -- values on the generators
  have gp : ∀ k : ℕ, (mk ((gens p q n).1 ^ k) ((gens p q n).2 ^ k) fl : BinaryTreeAut (n + 2)) =
      yy p q n ^ k * sw (n + 1) := by
    intro k
    rw [yy, swapChildren, mk_one_pow, mk_mul_mk_one, mul_one, mul_one]
  have hgen : ∀ k : ℕ,
      ((psi p q (n + 2) (mk ((gens p q n).1 ^ k) ((gens p q n).2 ^ k) fl) : ℤ)
        : ZMod (2 ^ (n / 2 + 1))) = k := by
    intro k
    have := hψ2 _ (pow_mem ymem k) _ smem
    rw [psi_pow_of hψ2 ymem, e2] at this
    rw [gp, this, hyy, hsw]
    ring
  have hb : ∀ k : ℕ, ((psi p q (n + 1) ((gens p q n).2 ^ k) : ℤ) : ZMod (2 ^ (n / 2))) =
      ((k * q : ℤ) : ZMod _) := by
    intro k
    have := psi_pow_of hψ1 mb k
    rw [e1] at this
    rw [vq] at this
    push_cast
    exact this
  have hDg : ∀ k : ℕ,
      Dl p q (n + 2) (mk ((gens p q n).1 ^ k) ((gens p q n).2 ^ k) fl) =
        dih fl ((((k : ℤ) * ((p : ℤ) - q) : ℤ)) : ZMod _) := by
    intro k
    rw [Dl_succ, rootFlip_mk, Xc_even hn]
    congr 1
    have d := cast_dbl (hb k)
    rw [secR_mk, e2]
    push_cast at d ⊢
    linear_combination ((p : ZMod (2 ^ (n / 2 + 1))) + q) * hgen k - d
  refine ⟨⟨hψ2, fun g hg h hh => ?_, ?_⟩, ?_, ?_⟩
  · -- `Δ_{n+2}` is a homomorphism
    obtain ⟨mgL, mgR⟩ := secs_mem hg
    obtain ⟨mhL, mhR⟩ := secs_mem hh
    have b := hψ2 g hg h hh
    rw [e2] at b
    rw [Dl_succ, Dl_succ, Dl_succ, dih_mul, rootFlip_mul]
    congr 1
    rw [Xc_even hn, Xc_even hn, Xc_even hn, e2, secR_mul]
    rcases C2_cases (rootFlip g) with h1' | h1'
    · simp only [h1', ↓reduceIte, sgn_one]
      have a := hψ1 _ mgR _ mhR
      rw [e1] at a
      have d := cast_dbl (a := psi p q (n + 1) (secR g * secR h))
        (b := psi p q (n + 1) (secR g) + psi p q (n + 1) (secR h)) (by push_cast; exact a)
      push_cast at d b ⊢
      linear_combination ((p : ZMod (2 ^ (n / 2 + 1))) + q) * b - d
    · simp only [h1', fl_ne_one, ↓reduceIte, sgn_fl]
      have a := hψ1 _ mgR _ mhL
      rw [e1] at a
      have d := cast_dbl (a := psi p q (n + 1) (secR g * secL h))
        (b := psi p q (n + 1) (secR g) + psi p q (n + 1) (secL h)) (by push_cast; exact a)
      have dl := cast_dbl (lemma2 hpq hn h1 hh)
      push_cast at d b dl ⊢
      linear_combination ((p : ZMod (2 ^ (n / 2 + 1))) + q) * b - d + dl
  · show Vals p q (n + 1)
    have h1p := hgen p
    have h1q := hgen q
    rw [← e2] at h1p h1q
    exact ⟨h1p, h1q, hDg p, hDg q⟩
  · -- `Δ(y) = (0, p - q)`
    rw [Dl_succ, yy, rootFlip_mk, Xc_even hn]
    congr 1
    have d := cast_dbl (a := psi p q (n + 1) (gens p q n).2) (b := (q : ℤ)) (by exact_mod_cast vq)
    rw [secR_mk, e2]
    have hy := hyy
    rw [yy] at hy
    push_cast at d ⊢
    linear_combination ((p : ZMod (2 ^ (n / 2 + 1))) + q) * hy - d
  · -- `Δ(f) = (1, 0)`
    rw [Dl_succ, swapChildren, rootFlip_mk, Xc_even hn]
    congr 1
    have o := psi_one_of hψ1
    rw [e1] at o
    have d := cast_dbl (a := psi p q (n + 1) 1) (b := 0) (by push_cast; exact o)
    rw [secR_mk, e2]
    have hy := hsw
    rw [swapChildren] at hy
    push_cast at d ⊢
    linear_combination ((p : ZMod (2 ^ (n / 2 + 1))) + q) * hy - d

/-! ### Theorems 1 and 2 on `K_n` -/

theorem good_pair (hpq : Odd ((q : ℤ) - p)) : ∀ n, Good p q n ∧ Good p q (n + 1)
  | 0 => ⟨good_zero, good_one⟩
  | n + 1 => by
    obtain ⟨h0, h1⟩ := good_pair hpq n
    refine ⟨h1, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · exact (step_even hpq hn h0 h1).1
    · exact (step_odd hpq hn h1).1

/-- **Theorem 1 (b), (c) and Theorem 2 (b), (c) on `K_n`.** -/
theorem good (hpq : Odd ((q : ℤ) - p)) (n : ℕ) : Good p q n := (good_pair hpq n).1

theorem yvals (hpq : Odd ((q : ℤ) - p)) (n : ℕ) : YVals p q n := by
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · exact (step_even hpq hn (good hpq n) (good hpq (n + 1))).2
  · exact (step_odd hpq hn (good hpq (n + 1))).2

/-! ### Lemma 3: `Δ_n` is onto, on `K_n` already -/

theorem dl_surj (hpq : Odd ((q : ℤ) - p)) {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (DlHom (good hpq n).2.1) := by
  have hD := (good hpq n).2.1
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rcases n with _ | n
  · -- level 1: `D_2` has two elements
    have m1 := (gens_mem (p := p) (q := q) 0).1
    have v1 : Dl p q 1 (gens p q 0).1 = sr 0 := by
      show dih (rootFlip (mk 1 1 fl)) _ = _
      rw [rootFlip_mk, dih_fl]
      exact congrArg sr (Subsingleton.elim (h := subsingleton_one) _ _)
    have v0 : Dl p q 1 1 = r 0 := (Dl_one_of hD).trans one_def
    rintro (x | x)
    · refine ⟨⟨1, one_mem _⟩, ?_⟩
      show Dl p q 1 1 = r x
      rw [v0]; exact congrArg r (Subsingleton.elim (h := subsingleton_one) _ _)
    · refine ⟨⟨_, m1⟩, ?_⟩
      show Dl p q 1 (gens p q 0).1 = sr x
      rw [v1]; exact congrArg sr (Subsingleton.elim (h := subsingleton_one) _ _)
  · obtain ⟨hy, hs⟩ := yvals hpq n
    have ymem : yy p q n ∈ KK p q (n + 2) := yy_mem_K p q n hpq
    have smem : sw (n + 1) ∈ KK p q (n + 2) := swapChildren_mem_K p q n hpq
    set M := 2 ^ ((n + 2) / 2)
    have hu : IsUnit ((((p : ℤ) - q : ℤ)) : ZMod M) := isUnit_of_odd (odd_sub hpq) _
    set u := ((((p : ℤ) - q : ℤ)) : ZMod M)
    have hpow : ∀ x : ZMod M, ∃ k : ℕ, Dl p q (n + 2) (yy p q n ^ k) = r x := by
      intro x
      refine ⟨(x * hu.unit⁻¹).val, ?_⟩
      rw [Dl_pow_of hD ymem, hy, dih_one', r_pow', ZMod.natCast_zmod_val, mul_assoc]
      congr 1
      rw [IsUnit.val_inv_mul, mul_one]
    rintro (x | x)
    · obtain ⟨k, hk⟩ := hpow x
      exact ⟨⟨_, pow_mem ymem k⟩, hk⟩
    · obtain ⟨k, hk⟩ := hpow (-x)
      refine ⟨⟨_, mul_mem (pow_mem ymem k) smem⟩, ?_⟩
      show Dl p q (n + 2) (yy p q n ^ k * sw (n + 1)) = sr x
      rw [hD _ (pow_mem ymem k) _ smem, hk, hs, dih_fl, r_mul_sr]
      congr 1
      ring

/-! ### Lemma 4 and Corollary 2 for `K_n` -/

/-- **Lemma 4 (for `K`).** `|K_{n+1}| · |D| ≤ 2 |K_n|²`, from `K_{n+1} ⊆ J_{n+1}` and
`Δ_n` onto. -/
theorem card_succ_le (hpq : Odd ((q : ℤ) - p)) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (KK p q (n + 1)) * Nat.card (DihedralGroup (2 ^ (n / 2))) ≤
      2 * Nat.card (KK p q n) ^ 2 := by
  have hG := good hpq n
  have hD := hG.2.1
  have hJ := jcond hG
  let L := MonoidHom.pairLocus (DlHom hD) (Ph p q n)
  let F : KK p q (n + 1) → C2 × L := fun g =>
    (rootFlip g.1, ⟨(⟨secL g.1, (secs_mem g.2).1⟩, ⟨secR g.1, (secs_mem g.2).2⟩),
      MonoidHom.mem_pairLocus.2 (hJ g.1 g.2)⟩)
  have hF : Function.Injective F := by
    rintro ⟨g, hg⟩ ⟨h, hh⟩ e
    simp only [F, Prod.mk.injEq, Subtype.mk.injEq] at e
    exact Subtype.ext (ext_iff'.2 ⟨e.2.1, e.2.2, e.1⟩)
  have h1 := Nat.card_le_card_of_injective F hF
  have h2 := MonoidHom.card_pairLocus_mul_card (DlHom hD) (dl_surj hpq hn) (Ph p q n)
  rw [Nat.card_prod] at h1
  have hC2 : Nat.card C2 = 2 := by simp [C2]
  rw [hC2] at h1
  calc Nat.card (KK p q (n + 1)) * Nat.card (DihedralGroup (2 ^ (n / 2)))
      ≤ 2 * Nat.card L * Nat.card (DihedralGroup (2 ^ (n / 2))) := Nat.mul_le_mul_right _ h1
    _ = 2 * Nat.card (KK p q n) ^ 2 := by rw [mul_assoc, h2]

/-- **Corollary 2 (upper bound, for `K`).** `|K_n| ≤ 2^{j_{n+1}}`. -/
theorem card_K_le (hpq : Odd ((q : ℤ) - p)) : ∀ m, Nat.card (K p q m) ≤ 2 ^ jexp (m + 1)
  | 0 => by rw [card_K_zero, jexp_one]; norm_num
  | m + 1 => by
    have ih := card_K_le hpq m
    have h := card_succ_le hpq (n := m + 1) (by omega)
    have hr := jexp_rec (m + 2) (by omega)
    rw [show m + 2 - 1 = m + 1 by omega] at hr
    rw [DihedralGroup.nat_card] at h
    change Nat.card (K p q (m + 1)) * _ ≤ 2 * Nat.card (K p q m) ^ 2 at h
    have h3 : Nat.card (K p q (m + 1)) * 2 ^ ((m + 1) / 2) ≤ 2 ^ jexp (m + 1 + 1) *
        2 ^ ((m + 1) / 2) := by
      rw [← pow_add, hr, pow_mul']
      have : 2 * (Nat.card (K p q (m + 1)) * 2 ^ ((m + 1) / 2)) ≤
          2 * (2 ^ jexp (m + 1)) ^ 2 := by
        calc 2 * (Nat.card (K p q (m + 1)) * 2 ^ ((m + 1) / 2))
            = Nat.card (K p q (m + 1)) * (2 * 2 ^ ((m + 1) / 2)) := by ring
          _ ≤ 2 * Nat.card (K p q m) ^ 2 := h
          _ ≤ 2 * (2 ^ jexp (m + 1)) ^ 2 := by gcongr
      omega
    exact Nat.le_of_mul_le_mul_right h3 (by positivity)

/-- **MacAulay's order formula, unconditionally.** `|K_n^{p,q}| = 2^{j_{n+1}}` whenever
`q - p` is odd, where `j_n = ⌈(2^n + 3n)/6⌉`. -/
theorem card_K (p q : ℕ) (hpq : Odd ((q : ℤ) - p)) (m : ℕ) :
    Nat.card (K p q m) = 2 ^ jexp (m + 1) :=
  card_K_eq p q hpq (card_K_le hpq) m

end Kol.MJ
