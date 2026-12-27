/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.GroupStructure
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# group-structure, §2: the map `G → D∞ × C₃` and the fibre product

Everything in Theorem 2.1 except the step that needs the relation (3) `C·W₂ = C·E′`:

* `qG : G →* Q`, `Q = D∞ × C₃` (`DihedralGroup 0 × Multiplicative (ZMod 3)`), with `s ↦ σ`,
  `x ↦ ρζ` (`qG_s`, `qG_x`), onto (`qG_surjective`), and `N = ⟨⟨p⟩⟩ ≤ ker qG` (`N_le_ker`).
  The `D∞` part is built from `χ` of the two sections, the `C₃` part is `χ mod 3`.
* On `H`: `qG h = (ρ^{i−j}, ζ^{i+j})` (`qG_eta`).
* `lam`, the involution `λ` (`lam_lam`), and `H ⊆` the fibre product (2) (`sec_mem_fibre`).
* `1 × N` and `N × 1` lie in the image of `H` (`exists_sec_one_left`, `exists_sec_one_right`).
* **Theorem 2.1 from (3)**: if `ker qG ≤ N` (this is what (3) gives in §2.4), then
  `G ⧸ N ≃* Q` (`thm21a`) and the sections map `H` onto the whole fibre product (`thm21b`).
* The hypothesis reduced to one commutator: `ker_le_N` (`[x, y] ∈ N → ker qG ≤ N`) and its
  converse `comm_mem_N_of_ker`; so Theorem 2.1 is equivalent to `[x, y] ∈ N` (`thm21a'`,
  `thm21b'`), which is exactly what (3) gives in §2.4.
* Remarks 2.3–2.4: `χ mod 3` is onto `C₃` and does not factor through any level `G_n`
  (`chi3_not_factor`).
-/

namespace Kol.GS

open BinaryTreeAut DihedralGroup

/-- `D∞ × C₃`. -/
abbrev Q := DihedralGroup 0 × Multiplicative (ZMod 3)

/-! ### `D∞` with integer exponents -/

/-- `ρ^k` in `D∞ = DihedralGroup 0`. -/
def rr (k : ℤ) : DihedralGroup 0 := DihedralGroup.r k
/-- `σρ^k`. -/
def rs (k : ℤ) : DihedralGroup 0 := DihedralGroup.sr k

lemma rr_mul_rr (i j : ℤ) : rr i * rr j = rr (i + j) := r_mul_r (n := 0) i j
lemma rr_mul_rs (i j : ℤ) : rr i * rs j = rs (j - i) := r_mul_sr (n := 0) i j
lemma rs_mul_rr (i j : ℤ) : rs i * rr j = rs (i + j) := sr_mul_r (n := 0) i j
lemma rs_mul_rs (i j : ℤ) : rs i * rs j = rr (j - i) := sr_mul_sr (n := 0) i j
lemma rr_zero : rr 0 = 1 := r_zero
lemma rr_inj {i j : ℤ} : rr i = rr j ↔ i = j := ⟨fun h => DihedralGroup.r.inj h, fun h => h ▸ rfl⟩
lemma rs_inj {i j : ℤ} : rs i = rs j ↔ i = j := ⟨fun h => DihedralGroup.sr.inj h, fun h => h ▸ rfl⟩

/-! ### `D∞` from a character of the sections -/

section Dinf

variable {D : Type*} [Group D] (c : D →* Multiplicative ℤ)

/-- `c(right section) − c(left section)`. -/
def dif (g : RegularWreathProduct D C2) : ℤ :=
  Multiplicative.toAdd (c (g.left fl)) - Multiplicative.toAdd (c (g.left 1))

/-- `(L, R) ↦ ρ^{c R − c L}`, `(L, R)·flip ↦ σρ^{c L − c R}`. -/
def wDf (g : RegularWreathProduct D C2) : DihedralGroup 0 :=
  if g.right = 1 then rr (dif c g) else rs (-dif c g)

lemma wDf_one (L R : D) : wDf c (wk L R 1) =
    rr (Multiplicative.toAdd (c R) - Multiplicative.toAdd (c L)) := by
  simp [wDf, dif, wk]

lemma wDf_fl (L R : D) : wDf c (wk L R fl) =
    rs (Multiplicative.toAdd (c L) - Multiplicative.toAdd (c R)) := by
  simp [wDf, dif, wk, one_ne_fl.symm]

/-- The homomorphism `D ≀ C₂ → D∞`. -/
def wD : RegularWreathProduct D C2 →* DihedralGroup 0 where
  toFun := wDf c
  map_one' := by rw [wk_one, wDf_one]; simp; rfl
  map_mul' a b := by
    obtain ⟨L, R, u, rfl⟩ : ∃ L R u, a = wk L R u := ⟨_, _, _, (wk_eta a).symm⟩
    obtain ⟨L', R', u', rfl⟩ : ∃ L R u, b = wk L R u := ⟨_, _, _, (wk_eta b).symm⟩
    rcases C2_cases u with rfl | rfl <;> rcases C2_cases u' with rfl | rfl
    · rw [wk_mul_one, wDf_one, wDf_one, wDf_one, rr_mul_rr]
      congr 1; simp only [map_mul, toAdd_mul]; ring
    · rw [wk_mul_one, wDf_fl, wDf_one, wDf_fl, rr_mul_rs]
      congr 1; simp only [map_mul, toAdd_mul]; ring
    · rw [wk_mul_fl, mul_one, wDf_fl, wDf_fl, wDf_one, rs_mul_rr]
      congr 1; simp only [map_mul, toAdd_mul]; ring
    · rw [wk_mul_fl, fl_mul_fl, wDf_one, wDf_fl, wDf_fl, rs_mul_rs]
      congr 1; simp only [map_mul, toAdd_mul]; ring

end Dinf

/-! ### The map `G → Q` -/

/-- `χ mod 3`. -/
def chi3 : G →* Multiplicative (ZMod 3) := (Int.castAddHom (ZMod 3)).toMultiplicative.comp chi

/-- The `D∞` coordinate. -/
def dG : G →* DihedralGroup 0 := (wD chi).comp secG

/-- `G → D∞ × C₃`. -/
def qG : G →* Q := dG.prod chi3

lemma dG_eq (g : G) : dG g = wDf chi (secG g) := rfl

lemma qG_s : qG s = (rs 0, 1) := by
  simp only [qG, MonoidHom.prod_apply, dG_eq, secG_s, wDf_fl, map_one]
  simp [chi3]

lemma qG_x : qG x = (rr 1, Multiplicative.ofAdd 1) := by
  simp only [qG, MonoidHom.prod_apply, dG_eq, secG_x, wDf_one, chi_A, chi_B]
  simp [chi3]

lemma qG_y : qG y = (rr (-1), Multiplicative.ofAdd 1) := by
  simp only [qG, MonoidHom.prod_apply, dG_eq, secG_y, wDf_one, chi_A, chi_B]
  simp [chi3, y]

lemma qG_A : qG gA = (rs 1, Multiplicative.ofAdd 1) := by
  rw [A_eq, map_mul, qG_s, qG_x]; simp [rs_mul_rr]

lemma qG_B : qG gB = (rs 2, Multiplicative.ofAdd 2) := by
  rw [B_eq, map_mul, map_pow, qG_s, qG_x]
  simp [sq, rs_mul_rr, rr_mul_rr]; constructor

lemma qG_p : qG p = 1 := by
  rw [p, map_pow, map_mul, map_pow, qG_s, qG_x]
  simp [pow_succ, rs_mul_rr, rr_mul_rr, rs_mul_rs]
  constructor
  · rfl
  · decide

/-- `N = ⟨⟨p⟩⟩_G`. -/
def N : Subgroup G := Subgroup.normalClosure {p}

instance : N.Normal := Subgroup.normalClosure_normal

lemma N_le_ker : N ≤ qG.ker :=
  Subgroup.normalClosure_le_normal (by simp [qG_p])

lemma qG_surjective : Function.Surjective qG := by
  have hz : qG (y * x) ^ (2 : ℤ) = (1, Multiplicative.ofAdd 1) := by
    rw [zpow_two, map_mul, qG_y, qG_x]; simp [rr_mul_rr]; constructor <;> rfl
  have hrot : ∀ k : ℤ, ∀ j : ℤ, qG (x ^ k * (y * x) ^ (2 * (j - k))) =
      (rr k, Multiplicative.ofAdd (j : ZMod 3)) := by
    intro k j
    rw [map_mul, map_zpow, map_zpow, zpow_mul, hz, qG_x]
    simp only [Prod.pow_def, Prod.mk_mul_mk, one_zpow, mul_one]
    refine Prod.ext ?_ ?_
    · show rr 1 ^ k = rr k
      induction k using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [zpow_add_one, ih, rr_mul_rr]
      | pred n ih =>
        have hinv : (rr 1)⁻¹ = rr (-1) :=
          inv_eq_of_mul_eq_one_right (by rw [rr_mul_rr, add_neg_cancel, rr_zero])
        rw [zpow_sub_one, ih, hinv, rr_mul_rr, sub_eq_add_neg]
    · show Multiplicative.ofAdd (1 : ZMod 3) ^ k * Multiplicative.ofAdd (1 : ZMod 3) ^ (j - k) =
        Multiplicative.ofAdd (j : ZMod 3)
      rw [← zpow_add, add_sub_cancel, ← ofAdd_zsmul, zsmul_one]
  rintro ⟨d, z⟩
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, Multiplicative.ofAdd (j : ZMod 3) = z :=
    ⟨(Multiplicative.toAdd z).val, by simp⟩
  cases d with
  | r k => exact ⟨_, hrot k j⟩
  | sr k =>
    let k' : ℤ := k
    refine ⟨s * (x ^ k' * (y * x) ^ (2 * (j - k'))), ?_⟩
    rw [map_mul, qG_s, hrot, Prod.mk_mul_mk, rs_mul_rr, zero_add, one_mul]; rfl

/-! ### `qG` on `H` -/

lemma qG_eta (w : F) : qG (eta w) =
    (rr (Multiplicative.toAdd (expX w) - Multiplicative.toAdd (expY w)),
      Multiplicative.ofAdd ((Multiplicative.toAdd (expX w) + Multiplicative.toAdd (expY w) : ℤ) :
        ZMod 3)) := by
  have hc : chi (eta w) = expX w * expY w := by
    have : chi.comp eta = expX * expY := by
      ext c; cases c <;> simp [eta, expX, expY, y]
    exact DFunLike.congr_fun this w
  refine Prod.ext ?_ ?_
  · show wDf chi (secG (eta w)) = _
    rw [secG_eta, wDf_one, (chi_secs w).1, (chi_secs w).2]
    simp; ring_nf
  · show Multiplicative.ofAdd ((Multiplicative.toAdd (chi (eta w)) : ℤ) : ZMod 3) = _
    rw [hc]; simp

/-! ### The involution `λ` -/

/-- `λ` on `D∞`: `σ ↦ σρ³`, `ρ ↦ ρ⁻¹`. -/
def lamDf : DihedralGroup 0 → DihedralGroup 0
  | .r i => .r (-i)
  | .sr i => .sr (3 - i)

def lamD : DihedralGroup 0 →* DihedralGroup 0 where
  toFun := lamDf
  map_one' := by rw [one_def]; simp [lamDf]
  map_mul' a b := by
    cases a <;> cases b <;> simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, lamDf] <;>
      congr 1 <;> ring

/-- `λ` on `Q`: `σ ↦ σρ³`, `ρ ↦ ρ⁻¹`, `ζ ↦ ζ⁻¹`. -/
def lam : Q →* Q := lamD.prodMap (MonoidHom.id _)⁻¹

lemma lam_lam (q : Q) : lam (lam q) = q := by
  obtain ⟨d, z⟩ := q
  refine Prod.ext ?_ ?_
  · cases d <;> simp [lam, lamD, lamDf]
  · simp [lam]

/-- **Theorem 2.1(b), containment.** The section pair of every `h ∈ H` lies in the fibre
product (2): `q(h|₁) = λ(q(h|₀))`. -/
theorem sec_mem_fibre {h : G} (hh : h ∈ H) :
    qG ((secG h).left fl) = lam (qG ((secG h).left 1)) := by
  have hr : h ∈ eta.range := by
    have hset : Set.range (fun c : Bool => if c then y else x) = {x, y} := by
      ext g; constructor
      · rintro ⟨c, rfl⟩; cases c <;> simp
      · rintro (rfl | rfl)
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
    rw [eta, FreeGroup.range_lift_eq_closure, hset, ← H_eq_closure]; exact hh
  obtain ⟨w, rfl⟩ := hr
  rw [secG_eta]
  have : qG.comp phi1 = lam.comp (qG.comp phi0) := FreeGroup.ext_hom _ _ fun c => by
    cases c
    · simp only [MonoidHom.comp_apply, phi0, phi1, FreeGroup.lift_apply_of]
      simp [qG_A, qG_B, lam, lamD, lamDf]; constructor <;> rfl
    · simp only [MonoidHom.comp_apply, phi0, phi1, FreeGroup.lift_apply_of]
      simp [qG_A, qG_B, lam, lamD, lamDf]; constructor <;> rfl
  simpa [wk] using DFunLike.congr_fun this w

/-! ### `1 × N` and `N × 1` -/

lemma phi0_surjective : Function.Surjective phi0 := by
  rw [← MonoidHom.range_eq_top, phi0, FreeGroup.range_lift_eq_closure, ← closure_AB]
  congr 1; ext g; constructor
  · rintro ⟨c, rfl⟩; cases c <;> simp
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

lemma phi1_surjective : Function.Surjective phi1 := by
  rw [← MonoidHom.range_eq_top, phi1, FreeGroup.range_lift_eq_closure, ← closure_AB]
  congr 1; ext g; constructor
  · rintro ⟨c, rfl⟩; cases c <;> simp
  · rintro (rfl | rfl)
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩

lemma eta_mem_H (w : F) : eta w ∈ H := by
  show (secG (eta w)).right = 1
  rw [secG_eta]; rfl

/-- The elements `n` with `(1, n)` a section pair of some `h ∈ H`. -/
def N1 : Subgroup G where
  carrier := {n | ∃ h ∈ H, secG h = wk 1 n 1}
  mul_mem' := by
    rintro a b ⟨h, hh, ha⟩ ⟨h', hh', hb⟩
    exact ⟨h * h', mul_mem hh hh', by rw [map_mul, ha, hb, wk_mul_one, one_mul]⟩
  one_mem' := ⟨1, one_mem _, by rw [map_one, wk_one]⟩
  inv_mem' := by
    rintro a ⟨h, hh, ha⟩
    exact ⟨h⁻¹, inv_mem hh, by rw [map_inv, ha, wk_inv_one, inv_one]⟩

/-- The elements `n` with `(n, 1)` a section pair of some `h ∈ H`. -/
def N0 : Subgroup G where
  carrier := {n | ∃ h ∈ H, secG h = wk n 1 1}
  mul_mem' := by
    rintro a b ⟨h, hh, ha⟩ ⟨h', hh', hb⟩
    exact ⟨h * h', mul_mem hh hh', by rw [map_mul, ha, hb, wk_mul_one, one_mul]⟩
  one_mem' := ⟨1, one_mem _, by rw [map_one, wk_one]⟩
  inv_mem' := by
    rintro a ⟨h, hh, ha⟩
    exact ⟨h⁻¹, inv_mem hh, by rw [map_inv, ha, wk_inv_one, inv_one]⟩

instance : N1.Normal where
  conj_mem n := by
    rintro ⟨h, hh, hn⟩ g
    obtain ⟨w, rfl⟩ := phi1_surjective g
    refine ⟨eta w * h * (eta w)⁻¹, mul_mem (mul_mem (eta_mem_H w) hh) (inv_mem (eta_mem_H w)), ?_⟩
    rw [map_mul, map_mul, map_inv, secG_eta, hn, wk_inv_one, wk_mul_one, wk_mul_one]
    simp

instance : N0.Normal where
  conj_mem n := by
    rintro ⟨h, hh, hn⟩ g
    obtain ⟨w, rfl⟩ := phi0_surjective g
    refine ⟨eta w * h * (eta w)⁻¹, mul_mem (mul_mem (eta_mem_H w) hh) (inv_mem (eta_mem_H w)), ?_⟩
    rw [map_mul, map_mul, map_inv, secG_eta, hn, wk_inv_one, wk_mul_one, wk_mul_one]
    simp

lemma r_mem_H : r ∈ H := by
  show (secG r).right = 1
  rw [secG_r]; rfl

lemma t_mem_H : t ∈ H := by
  show (secG t).right = 1
  rw [secG_t]; rfl

/-- `1 × N ≤ H` (via sections). -/
theorem exists_sec_one_left {n : G} (hn : n ∈ N) : ∃ h ∈ H, secG h = wk 1 n 1 :=
  (Subgroup.normalClosure_le_normal (N := N1) (by
    rintro _ rfl; exact ⟨r, r_mem_H, secG_r⟩)) hn

/-- `N × 1 ≤ H` (via sections). -/
theorem exists_sec_one_right {n : G} (hn : n ∈ N) : ∃ h ∈ H, secG h = wk n 1 1 :=
  (Subgroup.normalClosure_le_normal (N := N0) (by
    rintro _ rfl; exact ⟨t, t_mem_H, secG_t⟩)) hn

/-! ### Theorem 2.1 from (3) -/

/-- **Theorem 2.1(a)**, given `ker qG ≤ N` (the consequence of (3) used in §2.4):
`G/N ≅ D∞ × C₃`, induced by `qG` (`s ↦ σ`, `x ↦ ρζ`). -/
noncomputable def thm21a (h3 : qG.ker ≤ N) : G ⧸ N ≃* Q :=
  (QuotientGroup.quotientMulEquivOfEq (le_antisymm N_le_ker h3)).trans
    (QuotientGroup.quotientKerEquivOfSurjective qG qG_surjective)

lemma thm21a_mk (h3 : qG.ker ≤ N) (g : G) : thm21a h3 (g : G ⧸ N) = qG g := rfl

/-- **Theorem 2.1(b)**, given `ker qG ≤ N`: the section map sends `H` onto the fibre product
`{(g, g′) : q(g′) = λ(q(g))}`. With `sec_mem_fibre` and `secG_injective`, this is (2). -/
theorem thm21b (h3 : qG.ker ≤ N) {g g' : G} (hg : qG g' = lam (qG g)) :
    ∃ h ∈ H, secG h = wk g g' 1 := by
  obtain ⟨w, rfl⟩ := phi0_surjective g
  have h1 : qG (phi1 w) = lam (qG (phi0 w)) := by
    simpa [secG_eta, wk, one_ne_fl.symm] using sec_mem_fibre (eta_mem_H w)
  have hk : (phi1 w)⁻¹ * g' ∈ N := h3 (by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h1, hg, inv_mul_cancel])
  obtain ⟨h2, hh2, hs⟩ := exists_sec_one_left hk
  refine ⟨eta w * h2, mul_mem (eta_mem_H w) hh2, ?_⟩
  rw [map_mul, secG_eta, hs, wk_mul_one, mul_one, mul_inv_cancel_left]

/-! ### The hypothesis reduced to one commutator -/

lemma rr_one_zpow (k : ℤ) : rr 1 ^ k = rr k := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [zpow_add_one, ih, rr_mul_rr]
  | pred n ih =>
    have hinv : (rr 1)⁻¹ = rr (-1) :=
      inv_eq_of_mul_eq_one_right (by rw [rr_mul_rr, add_neg_cancel, rr_zero])
    rw [zpow_sub_one, ih, hinv, rr_mul_rr, sub_eq_add_neg]

lemma rr_neg_one_zpow (k : ℤ) : rr (-1) ^ k = rr (-k) := by
  have hinv : rr (-1) = (rr 1)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (by rw [rr_mul_rr, add_neg_cancel, rr_zero])).symm
  rw [hinv, inv_zpow', rr_one_zpow]

lemma qG_xy (a b : ℤ) : qG (x ^ a * y ^ b) =
    (rr (a - b), Multiplicative.ofAdd ((a + b : ℤ) : ZMod 3)) := by
  rw [map_mul, map_zpow, map_zpow, qG_x, qG_y]
  refine Prod.ext ?_ ?_
  · show rr 1 ^ a * rr (-1) ^ b = _
    rw [rr_one_zpow, rr_neg_one_zpow, rr_mul_rr, sub_eq_add_neg]
  · show Multiplicative.ofAdd (1 : ZMod 3) ^ a * Multiplicative.ofAdd (1 : ZMod 3) ^ b = _
    rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, zsmul_one, zsmul_one, Int.cast_add]

lemma mem_H_of_qG {g : G} (hg : qG g = 1) : g ∈ H := by
  by_contra hH
  have hfl : (secG g).right = fl := (C2_cases _).resolve_left hH
  have hd : dG g = 1 := congrArg Prod.fst hg
  rw [dG_eq, ← wk_eta (secG g), hfl, wDf_fl] at hd
  rw [rs, one_def] at hd
  cases hd

/-- **Theorem 2.1, the step that needs (3).** If `[x, y] ∈ N` (so `H/N` is abelian; this is what
(3) gives, since `W₂` acts trivially), then `ker qG ≤ N`. -/
theorem ker_le_N (hxy : x⁻¹ * y⁻¹ * x * y ∈ N) : qG.ker ≤ N := by
  set π := QuotientGroup.mk' N
  have hc : Commute (π x) (π y) := by
    have : π (x⁻¹ * y⁻¹ * x * y) = 1 := (QuotientGroup.eq_one_iff _).2 hxy
    simp only [map_mul, map_inv] at this
    have h2 := congrArg (fun z => π y * π x * z) this
    simp only [mul_assoc, mul_inv_cancel_left, mul_one] at h2
    exact h2
  have hform : ∀ h ∈ H, ∃ a b : ℤ, π h = π (x ^ a * y ^ b) := by
    intro h hh
    rw [H_eq_closure] at hh
    induction hh using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | one => exact ⟨0, 0, by simp⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨a1, b1, ha⟩ := iha
      obtain ⟨a2, b2, hb⟩ := ihb
      refine ⟨a1 + a2, b1 + b2, ?_⟩
      rw [map_mul, ha, hb]
      simp only [map_mul, map_zpow, zpow_add]
      rw [mul_assoc, ← mul_assoc (π y ^ b1), ((hc.zpow_zpow a2 b1).symm).eq]
      group
    | inv a _ iha =>
      obtain ⟨a1, b1, ha⟩ := iha
      refine ⟨-a1, -b1, ?_⟩
      rw [map_inv, ha]
      simp only [map_mul, map_zpow, mul_inv_rev, ← zpow_neg]
      exact ((hc.zpow_zpow (-a1) (-b1)).symm).eq
  intro g hg
  have hq : qG g = 1 := hg
  obtain ⟨a, b, hab⟩ := hform g (mem_H_of_qG hq)
  have hn : (x ^ a * y ^ b)⁻¹ * g ∈ N := by
    rw [← QuotientGroup.eq_one_iff]
    show π ((x ^ a * y ^ b)⁻¹ * g) = 1
    rw [map_mul, map_inv, hab]; exact inv_mul_cancel _
  have hq2 : qG (x ^ a * y ^ b) = 1 := by
    have := N_le_ker hn
    rw [MonoidHom.mem_ker, map_mul, map_inv, hq, mul_one, inv_eq_one] at this
    exact this
  rw [qG_xy] at hq2
  have h1 : rr (a - b) = rr 0 := (congrArg Prod.fst hq2).trans rr_zero.symm
  have h2 : ((a + b : ℤ) : ZMod 3) = 0 := congrArg Multiplicative.toAdd (congrArg Prod.snd hq2)
  rw [rr_inj] at h1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  obtain ⟨c, rfl⟩ : ∃ c, a = 3 * c := ⟨a / 3, by omega⟩
  obtain rfl : b = 3 * c := by omega
  have hp : π p = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  rw [← QuotientGroup.eq_one_iff]
  show π g = 1
  rw [hab]
  simp only [map_mul, map_zpow, zpow_mul]
  rw [p_eq, map_mul, map_pow, map_pow] at hp
  have hc3 : Commute (π x ^ (3 : ℤ)) (π y ^ (3 : ℤ)) := hc.zpow_zpow 3 3
  rw [← hc3.mul_zpow, hc3.eq]
  have : π y ^ (3 : ℤ) * π x ^ (3 : ℤ) = 1 := by exact_mod_cast hp
  rw [this, one_zpow]

/-- **Theorem 2.1(a)** from `[x, y] ∈ N`. -/
noncomputable def thm21a' (hxy : x⁻¹ * y⁻¹ * x * y ∈ N) : G ⧸ N ≃* Q := thm21a (ker_le_N hxy)

/-- **Theorem 2.1(b)** from `[x, y] ∈ N`. -/
theorem thm21b' (hxy : x⁻¹ * y⁻¹ * x * y ∈ N) {g g' : G} (hg : qG g' = lam (qG g)) :
    ∃ h ∈ H, secG h = wk g g' 1 := thm21b (ker_le_N hxy) hg

/-- Conversely, Theorem 2.1(a) forces `[x, y] ∈ N` (its image in `Q` is trivial). -/
theorem comm_mem_N_of_ker (h3 : qG.ker ≤ N) : x⁻¹ * y⁻¹ * x * y ∈ N := by
  apply h3
  rw [MonoidHom.mem_ker]
  simp only [map_mul, map_inv, qG_x, qG_y]
  refine Prod.ext ?_ ?_
  · show (rr 1)⁻¹ * (rr (-1))⁻¹ * rr 1 * rr (-1) = 1
    rw [mul_assoc _ (rr 1), rr_mul_rr, add_neg_cancel, rr_zero, mul_one, ← mul_inv_rev,
      rr_mul_rr, neg_add_cancel, rr_zero, inv_one]
  · simp

/-! ### Remarks 2.3 and 2.4 -/

lemma chi3_surjective : Function.Surjective chi3 := by
  intro z
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, Multiplicative.ofAdd (k : ZMod 3) = z :=
    ⟨(Multiplicative.toAdd z).val, by simp⟩
  refine ⟨x ^ k, ?_⟩
  simp [chi3]

/-- **Remark 2.4.** `χ mod 3` does not factor through any level `G_n` (a finite `2`-group):
some `g` acts trivially on level `n` with `χ(g) ≢ 0 mod 3`. -/
theorem chi3_not_factor (n : ℕ) : ∃ g : G, levG n g = 1 ∧ chi3 g ≠ 1 := by
  obtain ⟨k, hk⟩ := exists_orderOf_eq n (levG n x)
  refine ⟨x ^ (2 ^ k), by rw [map_pow, ← hk, pow_orderOf_eq_one], ?_⟩
  simp only [chi3, MonoidHom.comp_apply, map_pow, chi_x]
  intro h
  have h' := congrArg Multiplicative.toAdd h
  simp at h'
  exact absurd h'.1 (by decide)

end Kol.GS
