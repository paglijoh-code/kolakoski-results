/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.GroupStructureQuotient

/-!
# group-structure, §2: the relation (3), and Theorem 2.1 unconditionally

The note proves (3) `C·W₂ = C·E′` via Lemma 2.2 (a word `w*` with `b(w*) = −80`) and §2.3.
In `G` all that Theorem 2.1 needs from (3) is `[x, y] ∈ N` (`ker_le_N`). We prove that
directly, by a shorter route with the same ingredients (the relations (4) and the section
map), replacing `w*` by the element `T₃ = t·(x t x⁻¹)·(x² t x⁻²)`, whose right section is `1`.

Write `Γ = G ⧸ N`, `X, Y` for the images of `x, y`, `Z = X³`, `a = XY`.

* **A.** `L = ⟨⟨Z, a²⟩⟩ ⊴ Γ` is abelian: each conjugate of `a²` is `Z^e` times the image of an
  `H`-conjugate of `r⁻¹`, and also of `t⁻¹`, and these commute by (4).
* **B.** In `Γ ⧸ L`, `X³ = Y³ = (XY)² = 1` and `θ(r)`, `θ(t)` commute; a finite argument
  (`stepB`) gives `XY = 1` there, so `a ∈ L`. Hence `ℤ² ⋊ ℤ → Γ`, `((i, j), k) ↦ a^i b^j X^k`
  (`b = XaX⁻¹`) is a homomorphism (`mu`), and every computation below is done in `ℤ² ⋊ ℤ`.
* **C.** `[θ(r), θ(t)] = 1` gives `a⁹ = 1`.
* **D.** `ψ : N → Γ`, `n ↦` image of the `h ∈ H` with sections `(n, 1)`. It is equivariant,
  and `ψ(n) ≡ t^{χ(n)/6}` modulo `(1 − ω)L`. Applied to `1 = [r, T₃]`, with `T₃ z⁶ ∈ N`, it
  gives `a^{-20-3v₁} b^{20-3v₂} = 1` for some `v`.
* **E.** With `a⁹ = 1` this forces `b = a`, so `[X, Y] = 1`: `[x, y] ∈ N` (`comm_mem_N`).

Then `thm21a_uncond`, `thm21b_uncond` are Theorem 2.1(a)(b) with no hypothesis.
-/

namespace Kol.GS

open BinaryTreeAut

/-! ### B, abstractly: a quotient of the triangle group `(3, 3, 2)` -/

section StepB

variable {Q : Type*} [Group Q]

/-- **Step B**, abstractly: in a group with `x³ = y³ = (xy)² = 1`, if `θ(r) = (d e⁻¹ d)²` and
`θ(t) = (e d⁻¹ e)²` commute (`d = x⁻¹y`, `e = yx⁻¹`), then `xy = 1`. -/
theorem stepB (x y : Q) (hx : x * x * x = 1) (hy : y * y * y = 1) (ha : x * y * (x * y) = 1)
    (hθ : Commute ((x⁻¹ * y * (y * x⁻¹)⁻¹ * (x⁻¹ * y)) * (x⁻¹ * y * (y * x⁻¹)⁻¹ * (x⁻¹ * y)))
      ((y * x⁻¹ * (x⁻¹ * y)⁻¹ * (y * x⁻¹)) * (y * x⁻¹ * (x⁻¹ * y)⁻¹ * (y * x⁻¹)))) :
    x * y = 1 := by
  set a := x * y with ha_def
  set b := y * x with hb_def
  set c := x * a * x⁻¹ with hc_def
  have hxi : x⁻¹ = x * x := by
    rw [inv_eq_iff_mul_eq_one]; simpa [mul_assoc] using hx
  have hyi : y⁻¹ = y * y := by
    rw [inv_eq_iff_mul_eq_one]; simpa [mul_assoc] using hy
  -- conjugation by x permutes a → c → b → a
  have hxc : x * c * x⁻¹ = b := by
    rw [hc_def, ha_def, hb_def]
    have hxx : x⁻¹ * x⁻¹ = x := by
      rw [hxi]
      calc x * x * (x * x) = (x * x * x) * x := by group
        _ = x := by rw [hx, one_mul]
    calc x * (x * (x * y) * x⁻¹) * x⁻¹ = (x * x * x) * y * (x⁻¹ * x⁻¹) := by group
      _ = y * x := by rw [hx, one_mul, hxx]
  have hxb : x * b * x⁻¹ = a := by
    rw [hb_def, ha_def]; group
  have ha2 : a * a = 1 := ha
  have hb2 : b * b = 1 := by
    rw [← hxc, hc_def]
    calc x * (x * a * x⁻¹) * x⁻¹ * (x * (x * a * x⁻¹) * x⁻¹) = x * x * (a * a) * x⁻¹ * x⁻¹ := by
          group
      _ = 1 := by rw [ha2]; group
  have hc2 : c * c = 1 := by
    rw [hc_def]
    calc x * a * x⁻¹ * (x * a * x⁻¹) = x * (a * a) * x⁻¹ := by group
      _ = 1 := by rw [ha2]; group
  have habc : a * b * c = 1 := by
    rw [hc_def, ha_def, hb_def]
    calc x * y * (y * x) * (x * (x * y) * x⁻¹) = x * (y * y * (x * x * x) * y) * x⁻¹ := by group
      _ = 1 := by rw [hx, mul_one, hy]; group
  have inv_self : ∀ g : Q, g * g = 1 → g⁻¹ = g := fun g h => inv_eq_of_mul_eq_one_right h
  -- the three involutions commute
  have hab_c : a * b = c := by
    have : a * b = c⁻¹ := eq_inv_of_mul_eq_one_left habc
    rw [this, inv_self c hc2]
  have hcomm_ab : a * b = b * a := by
    have h1 : (a * b) * (a * b) = 1 := by rw [hab_c, hc2]
    have h2 : a * b = (a * b)⁻¹ := (inv_self _ h1).symm
    rw [h2, mul_inv_rev, inv_self a ha2, inv_self b hb2]
  have hcomm_ac : a * c = c * a := by
    rw [← hab_c, ← mul_assoc, ha2, one_mul, hcomm_ab, mul_assoc, ha2, mul_one]
  have hcomm_bc : b * c = c * b := by
    rw [← hab_c, hcomm_ab, ← mul_assoc, hb2, one_mul, ← hcomm_ab, mul_assoc, hb2, mul_one]
  -- d = x a, e = b x
  set d := x⁻¹ * y with hd_def
  set e := y * x⁻¹ with he_def
  have hd : d = x * a := by rw [hd_def, ha_def, hxi]; group
  have he : e = b * x := by rw [he_def, hb_def, hxi]; group
  have hk : d * e⁻¹ = c * b := by
    rw [hd, he, hc_def, mul_inv_rev, inv_self b hb2]; group
  have hk2 : (d * e⁻¹) * (d * e⁻¹) = 1 := by
    rw [hk]
    calc c * b * (c * b) = c * (b * c) * b := by group
      _ = c * (c * b) * b := by rw [hcomm_bc]
      _ = (c * c) * (b * b) := by group
      _ = 1 := by rw [hc2, hb2, one_mul]
  have hθr : d * e⁻¹ * d * (d * e⁻¹ * d) = e * e := by
    have : d * e⁻¹ * d = e := by
      calc d * e⁻¹ * d = (d * e⁻¹) * (d * e⁻¹) * e := by group
        _ = e := by rw [hk2, one_mul]
    rw [this]
  have hθt : e * d⁻¹ * e * (e * d⁻¹ * e) = d * d := by
    have : e * d⁻¹ * e = d := by
      have h' : (e * d⁻¹) * (e * d⁻¹) = 1 := by
        have : e * d⁻¹ = (d * e⁻¹)⁻¹ := by group
        rw [this, ← mul_inv_rev, hk2, inv_one]
      calc e * d⁻¹ * e = (e * d⁻¹) * (e * d⁻¹) * d := by group
        _ = d := by rw [h', one_mul]
    rw [this]
  have hd3 : d * d * d = 1 := by
    rw [hd]
    calc x * a * (x * a) * (x * a)
      _ = (x * a * x⁻¹) * (x * (x * a * x⁻¹) * x⁻¹) * (x * x * x) * a := by group
      _ = a * b * b * a := by rw [← hc_def, hxc, hx, mul_one, hab_c]
      _ = a * (b * b) * a := by group
      _ = 1 := by rw [hb2, mul_one, ha2]
  have he3 : e * e * e = 1 := by
    rw [he]
    calc b * x * (b * x) * (b * x)
      _ = b * (x * b * x⁻¹) * (x * (x * b * x⁻¹) * x⁻¹) * (x * x * x) := by group
      _ = 1 := by rw [hxb, ← hc_def, hx, mul_one, ← hcomm_ab, habc]
  have hθ' : Commute (e * e) (d * d) := by rw [← hθr, ← hθt]; exact hθ
  have hde : Commute e d := by
    have h1 : e * e = e⁻¹ := (eq_inv_of_mul_eq_one_left (by rw [← he3]))
    have h2 : d * d = d⁻¹ := (eq_inv_of_mul_eq_one_left (by rw [← hd3]))
    rw [h1, h2] at hθ'
    exact Commute.inv_inv_iff.1 hθ'
  -- k = d e⁻¹ is fixed by conjugation by d, which acts on V as conjugation by x
  have hfix : d * (c * b) * d⁻¹ = c * b := by
    rw [← hk]
    have hde' : e⁻¹ * d⁻¹ = d⁻¹ * e⁻¹ := hde.inv_inv.eq
    calc d * (d * e⁻¹) * d⁻¹ = d * d * (e⁻¹ * d⁻¹) := by group
      _ = d * d * (d⁻¹ * e⁻¹) := by rw [hde']
      _ = d * e⁻¹ := by group
  have hact : d * (c * b) * d⁻¹ = b * a := by
    rw [hd]
    calc x * a * (c * b) * (x * a)⁻¹ = x * (a * c * b * a⁻¹) * x⁻¹ := by group
      _ = x * (c * (a * b * a)) * x⁻¹ := by rw [inv_self a ha2, hcomm_ac]; group
      _ = x * (c * b) * x⁻¹ := by rw [hcomm_ab, mul_assoc b, ha2, mul_one]
      _ = (x * c * x⁻¹) * (x * b * x⁻¹) := by group
      _ = b * a := by rw [hxc, hxb]
  have hca : c = a := by
    have : c * b = a * b := by rw [← hfix, hact, hcomm_ab]
    exact mul_right_cancel this
  have hb1 : b = 1 := by
    have : a * b * a = 1 := by have h := habc; rw [hca] at h; exact h
    rw [hcomm_ab, mul_assoc, ha2, mul_one] at this
    exact this
  calc x * y = x * (y * x) * x⁻¹ := by group
    _ = 1 := by rw [← hb_def, hb1]; group


end StepB

/-! ### The model group `ℤ² ⋊ ℤ` -/

/-- `ω^k` on `ℤ²`, with `ω (i, j) = (-j, i - j)` of order three. -/
def Mp (k : ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  if k % 3 = 0 then v else if k % 3 = 1 then (-v.2, v.1 - v.2) else (v.2 - v.1, -v.1)

lemma Mp_add (k : ℤ) (v w : ℤ × ℤ) : Mp k (v + w) = Mp k v + Mp k w := by
  unfold Mp; split_ifs <;> ext <;> simp <;> ring

lemma Mp_neg (k : ℤ) (v : ℤ × ℤ) : Mp k (-v) = -Mp k v := by
  unfold Mp; split_ifs <;> ext <;> simp <;> ring

lemma Mp_zero_vec (k : ℤ) : Mp k 0 = 0 := by
  unfold Mp; split_ifs <;> simp

lemma Mp_congr {k l : ℤ} (h : k % 3 = l % 3) : Mp k = Mp l := by
  funext v; simp only [Mp, h]

lemma Mp_Mp (k l : ℤ) (v : ℤ × ℤ) : Mp k (Mp l v) = Mp (k + l) v := by
  rw [Mp_congr (show k % 3 = (k % 3) % 3 by omega), Mp_congr (show l % 3 = (l % 3) % 3 by omega),
    Mp_congr (show (k + l) % 3 = (k % 3 + l % 3) % 3 by omega)]
  have hk : 0 ≤ k % 3 := by omega
  have hk' : k % 3 < 3 := by omega
  have hl : 0 ≤ l % 3 := by omega
  have hl' : l % 3 < 3 := by omega
  generalize k % 3 = a at *
  generalize l % 3 = b at *
  interval_cases a <;> interval_cases b <;> simp [Mp] <;> ring_nf

lemma Mp_zero (v : ℤ × ℤ) : Mp 0 v = v := by simp [Mp]

/-- The model group `ℤ² ⋊ ℤ`, the generator of `ℤ` acting by `ω`. -/
@[ext] structure Mdl where
  v : ℤ × ℤ
  k : ℤ
deriving DecidableEq

namespace Mdl

instance : Mul Mdl := ⟨fun m n => ⟨m.v + Mp m.k n.v, m.k + n.k⟩⟩
instance : One Mdl := ⟨⟨0, 0⟩⟩
instance : Inv Mdl := ⟨fun m => ⟨-Mp (-m.k) m.v, -m.k⟩⟩

lemma mul_def (m n : Mdl) : m * n = ⟨m.v + Mp m.k n.v, m.k + n.k⟩ := rfl
lemma one_def : (1 : Mdl) = ⟨0, 0⟩ := rfl
lemma inv_def (m : Mdl) : m⁻¹ = ⟨-Mp (-m.k) m.v, -m.k⟩ := rfl

instance : Group Mdl where
  mul_assoc a b c := by
    ext1
    · simp only [mul_def, Mp_add, Mp_Mp, add_assoc]
    · simp only [mul_def, add_assoc]
  one_mul a := by ext1 <;> simp [mul_def, one_def, Mp_zero]
  mul_one a := by ext1 <;> simp [mul_def, one_def, Mp_zero_vec]
  inv_mul_cancel a := by
    ext1
    · simp [mul_def, inv_def, one_def]
    · simp [mul_def, inv_def, one_def]

/-- Conjugating an element over `3ℤ` acts by `ω^k` on its vector. -/
lemma conj_three (w : Mdl) (u : ℤ × ℤ) (j : ℤ) :
    w * ⟨u, 3 * j⟩ * w⁻¹ = ⟨Mp w.k u, 3 * j⟩ := by
  ext1
  · simp only [mul_def, inv_def, Mp_neg, Mp_Mp]
    have : w.k + 3 * j + -w.k = 0 + 3 * j := by ring
    rw [this, Mp_congr (show (0 + 3 * j) % 3 = 0 % 3 by omega), Mp_zero]
    abel
  · simp only [mul_def, inv_def]; ring

end Mdl

/-! ### Relations in `G` from the section map -/

lemma comm_wk (A B : G) : Commute (wk 1 A 1 : RegularWreathProduct G C2) (wk B 1 1) := by
  show _ * _ = _ * _
  rw [wk_mul_one, wk_mul_one]; simp

lemma conj_r_sec {g : G} (hg : g ∈ H) : ∃ A, secG (g * r * g⁻¹) = wk 1 A 1 := by
  have h := secG_of_mem_H hg
  generalize (secG g).left 1 = L at h
  generalize (secG g).left fl = R at h
  refine ⟨R * p * R⁻¹, ?_⟩
  rw [map_mul, map_mul, map_inv, h, secG_r, wk_inv_one, wk_mul_one, wk_mul_one]
  simp

lemma conj_t_sec {g : G} (hg : g ∈ H) : ∃ B, secG (g * t * g⁻¹) = wk B 1 1 := by
  have h := secG_of_mem_H hg
  generalize (secG g).left 1 = L at h
  generalize (secG g).left fl = R at h
  refine ⟨L * p * L⁻¹, ?_⟩
  rw [map_mul, map_mul, map_inv, h, secG_t, wk_inv_one, wk_mul_one, wk_mul_one]
  simp

lemma commute_of_sec {g h : G} (hc : Commute (secG g) (secG h)) : Commute g h :=
  secG_injective (by rw [map_mul, map_mul]; exact hc)

/-- (4), first half: `H`-conjugates of `r` and of `t` commute (sections `(1, *)`, `(*, 1)`). -/
theorem commute_conj_r_t {g h : G} (hg : g ∈ H) (hh : h ∈ H) :
    Commute (g * r * g⁻¹) (h * t * h⁻¹) := by
  obtain ⟨A, hA⟩ := conj_r_sec hg
  obtain ⟨B, hB⟩ := conj_t_sec hh
  exact commute_of_sec (by rw [hA, hB]; exact comm_wk A B)

lemma secG_d : secG (x⁻¹ * y) = wk x x⁻¹ 1 := by
  rw [map_mul, map_inv, secG_x, secG_y, wk_inv_one, wk_mul_one]
  congr 1

lemma y_eq_BA : y = gB * gA⁻¹ := by
  rw [A_eq, B_eq, y, mul_inv_rev, s_inv]; group

lemma secG_e : secG (y * x⁻¹) = wk y y⁻¹ 1 := by
  rw [map_mul, map_inv, secG_x, secG_y, wk_inv_one, wk_mul_one, y_eq_BA, mul_inv_rev, inv_inv]

/-- (4), second half: `θ(r) = (d e⁻¹ d)²` and `θ(t) = (e d⁻¹ e)²` commute, where `d = x⁻¹y`,
`e = yx⁻¹` have sections `(x, x⁻¹)`, `(y, y⁻¹)`; so `θ(r) = (r, r⁻¹)`, `θ(t) = (t, t⁻¹)`. -/
theorem commute_theta :
    Commute ((x⁻¹ * y * (y * x⁻¹)⁻¹ * (x⁻¹ * y)) * (x⁻¹ * y * (y * x⁻¹)⁻¹ * (x⁻¹ * y)))
      ((y * x⁻¹ * (x⁻¹ * y)⁻¹ * (y * x⁻¹)) * (y * x⁻¹ * (x⁻¹ * y)⁻¹ * (y * x⁻¹))) := by
  have sd := secG_d
  have se := secG_e
  generalize x⁻¹ * y = d at sd ⊢
  generalize y * x⁻¹ = e at se ⊢
  apply commute_of_sec
  simp only [map_mul, map_inv, sd, se, wk_inv_one, wk_mul_one, inv_inv]
  have h1 : x * y⁻¹ * x * (x * y⁻¹ * x) = r := by simp only [r, U, sq]
  have h2 : x⁻¹ * y * x⁻¹ * (x⁻¹ * y * x⁻¹) = r⁻¹ := by simp only [r, U, sq]; group
  have h3 : y * x⁻¹ * y * (y * x⁻¹ * y) = t := by simp only [t, V, sq]
  have h4 : y⁻¹ * x * y⁻¹ * (y⁻¹ * x * y⁻¹) = t⁻¹ := by simp only [t, V, sq]; group
  rw [h1, h2, h3, h4]
  show _ * _ = _ * _
  rw [wk_mul_one, wk_mul_one, commute_r_t.eq, (commute_r_t.inv_inv).eq]

/-- `T₃ = t · (x t x⁻¹) · (x² t x⁻²)`: its right section is `1`. -/
def T3 : G := t * (x * t * x⁻¹) * (x ^ 2 * t * (x ^ 2)⁻¹)

theorem commute_r_T3 : Commute r T3 := by
  apply commute_of_sec
  simp only [T3, map_mul, map_inv, map_pow, secG_t, secG_r, secG_x, wk_pow, wk_inv_one,
    wk_mul_one, mul_one, mul_inv_cancel]
  exact comm_wk _ _

lemma s_conj_mul (g h : G) : s * (g * h) * s = (s * g * s) * (s * h * s) := by
  calc s * (g * h) * s = s * g * (s * s) * h * s := by rw [s_sq]; group
    _ = _ := by group

lemma s_y_s : s * y * s = x := by rw [y]; simp only [mul_assoc, ss, s_sq, mul_one]

lemma s_r_s : s * r * s = t := by
  have hyi : s * y⁻¹ * s = x⁻¹ := by
    rw [← s_y_s]; simp only [mul_inv_rev, s_inv, mul_assoc]
  have hU : s * U * s = V := by
    rw [U, s_conj_mul, s_conj_mul, hyi]; rfl
  rw [r, t, sq, sq, s_conj_mul, hU]

lemma s_t_s : s * t * s = r := by
  rw [← s_r_s]; simp only [mul_assoc, ss, s_sq, mul_one]

instance : H.Normal := rho.normal_ker

lemma s_conj_mem_H {k : G} (hk : k ∈ H) : s * k * s ∈ H := by
  have := (inferInstance : H.Normal).conj_mem k hk s
  rwa [s_inv] at this

/-! ### `Γ = G ⧸ N` -/

/-- The quotient map `G → Γ = G ⧸ N`. -/
abbrev pi : G →* G ⧸ N := QuotientGroup.mk' N

/-- `X`, `Y`, `Z = X³`, `a = XY`, and the image of `s`, in `Γ`. -/
def qx : G ⧸ N := pi x
def qy : G ⧸ N := pi y
def qz : G ⧸ N := qx ^ 3
def qa : G ⧸ N := qx * qy
def qs : G ⧸ N := pi s

lemma pi_eq_one {g : G} : pi g = 1 ↔ g ∈ N := QuotientGroup.eq_one_iff g

lemma pi_p : pi p = 1 := pi_eq_one.2 (Subgroup.subset_normalClosure rfl)

lemma qy3 : qy ^ 3 = qz⁻¹ := by
  have := pi_p
  rw [p_eq, map_mul, map_pow, map_pow] at this
  exact eq_inv_of_mul_eq_one_left this

lemma comm_qz_qy : Commute qz qy := by
  have : qz = (qy ^ 3)⁻¹ := by rw [qy3, inv_inv]
  rw [this]; exact ((Commute.refl qy).pow_left 3).inv_left

lemma comm_qz_qx : Commute qz qx := (Commute.refl qx).pow_left 3

/-- `Z` is central in the image of `H`. -/
lemma comm_qz_H {h : G} (hh : h ∈ H) : Commute qz (pi h) := by
  rw [H_eq_closure] at hh
  induction hh using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact comm_qz_qx
    · exact comm_qz_qy
  | one => rw [map_one]; exact Commute.one_right _
  | mul a b _ _ ha hb => rw [map_mul]; exact ha.mul_right hb
  | inv a _ ha => rw [map_inv]; exact ha.inv_right

lemma comm_qz_qa : Commute qz qa := comm_qz_qx.mul_right comm_qz_qy

lemma qs_inv : qs⁻¹ = qs := by rw [qs, ← map_inv, s_inv]

lemma qs_conj (g : G) : qs * pi g * qs = pi (s * g * s) := by simp [qs]

lemma qs_qz : qs * qz * qs = qz⁻¹ := by
  rw [← qy3, qz, qx, ← map_pow, qs_conj, ← zpow_natCast, conj_x, qy, ← map_pow, ← zpow_natCast]

lemma qz_eq : qz = qx * qx * qx := by rw [qz, pow_three, mul_assoc]

/-- `X⁻¹ U X = Z a⁻¹`. -/
lemma hU : qx⁻¹ * pi U * qx = qz * qa⁻¹ := by
  have hc : qz * qy⁻¹ = qy⁻¹ * qz := comm_qz_qy.inv_right.eq
  rw [qz_eq] at hc
  calc qx⁻¹ * pi U * qx = qy⁻¹ * (qx * qx * qx) * qx⁻¹ := by
        simp only [U, map_mul, map_inv, qx, qy]; group
    _ = qx * qx * qx * qy⁻¹ * qx⁻¹ := by rw [← hc]
    _ = qz * qa⁻¹ := by rw [qz_eq, qa]; group

/-- `Y V Y⁻¹ = Z⁻¹ a⁻¹`. -/
lemma hV : qy * pi V * qy⁻¹ = qz⁻¹ * qa⁻¹ := by
  calc qy * pi V * qy⁻¹ = (qy * qy * qy) * (qx * qy)⁻¹ := by
        simp only [V, map_mul, map_inv, qx, qy]; group
    _ = _ := by rw [← pow_three', qy3, qa]

/-- If `u` commutes with `Z`, then `(Z^e u)² = Z^{2e} u²`. -/
lemma sq_zu {u : G ⧸ N} (h : Commute qz u) (e : ℤ) :
    (qz ^ e * u) * (qz ^ e * u) = qz ^ (2 * e) * (u * u) := by
  have h' : u * qz ^ e = qz ^ e * u := (h.zpow_left e).eq.symm
  calc (qz ^ e * u) * (qz ^ e * u) = qz ^ e * (u * qz ^ e) * u := by group
    _ = qz ^ e * (qz ^ e * u) * u := by rw [h']
    _ = _ := by group

/-- `a² = Z² · image of x⁻¹ r⁻¹ x`. -/
lemma a2_r : qa ^ 2 = qz ^ (2 : ℤ) * pi (x⁻¹ * r⁻¹ * x) := by
  have e : pi (x⁻¹ * r⁻¹ * x) = ((qx⁻¹ * pi U * qx) * (qx⁻¹ * pi U * qx))⁻¹ := by
    simp only [r, sq, map_mul, map_inv, qx]; group
  have h2 := sq_zu comm_qz_qa.inv_right 1
  rw [zpow_one] at h2
  have hc := (comm_qz_qa.mul_right comm_qz_qa).zpow_left 2
  rw [show (2 : ℤ) * 1 = 2 by norm_num] at h2
  rw [e, hU, h2, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, hc.eq, mul_inv_cancel_right, sq]

/-- `a² = Z⁻² · image of y t⁻¹ y⁻¹`. -/
lemma a2_t : qa ^ 2 = qz ^ (-2 : ℤ) * pi (y * t⁻¹ * y⁻¹) := by
  have e : pi (y * t⁻¹ * y⁻¹) = ((qy * pi V * qy⁻¹) * (qy * pi V * qy⁻¹))⁻¹ := by
    simp only [t, sq, map_mul, map_inv, qy]; group
  have h2 := sq_zu comm_qz_qa.inv_right (-1)
  rw [zpow_neg_one] at h2
  have hc := (comm_qz_qa.mul_right comm_qz_qa).zpow_left (-2)
  rw [show (2 : ℤ) * -1 = -2 by norm_num] at h2
  rw [e, hV, h2, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, hc.eq, mul_inv_cancel_right, sq]

/-! ### A: `L = ⟨⟨Z, a²⟩⟩` is abelian -/

/-- `L = ⟨⟨Z, a²⟩⟩ ⊴ Γ`. -/
def Lsub : Subgroup (G ⧸ N) := Subgroup.normalClosure {qz, qa ^ 2}

instance : Lsub.Normal := Subgroup.normalClosure_normal

/-- The shapes of the conjugates of `Z` and `a²`: a power of `Z`, or both
`Z^e · (H-conjugate of r⁻¹)` and `Z^{e'} · (H-conjugate of t⁻¹)`. -/
def Good (c : G ⧸ N) : Prop :=
  (∃ e : ℤ, c = qz ^ e) ∨
  ((∃ k ∈ H, ∃ e : ℤ, c = qz ^ e * pi (k * r⁻¹ * k⁻¹)) ∧
    (∃ k ∈ H, ∃ e : ℤ, c = qz ^ e * pi (k * t⁻¹ * k⁻¹)))

lemma conj_r_mem {k : G} (hk : k ∈ H) : k * r⁻¹ * k⁻¹ ∈ H :=
  mul_mem (mul_mem hk (inv_mem r_mem_H)) (inv_mem hk)

lemma conj_t_mem {k : G} (hk : k ∈ H) : k * t⁻¹ * k⁻¹ ∈ H :=
  mul_mem (mul_mem hk (inv_mem t_mem_H)) (inv_mem hk)

lemma comm_zpow_mulH (e e' : ℤ) {m : G} (hm : m ∈ H) : Commute (qz ^ e') (qz ^ e * pi m) :=
  (Commute.zpow_zpow_self qz e' e).mul_right ((comm_qz_H hm).zpow_left e')

lemma comm_zpow_good {c : G ⧸ N} (hc : Good c) (e : ℤ) : Commute (qz ^ e) c := by
  rcases hc with ⟨e', rfl⟩ | ⟨⟨k, hk, e', rfl⟩, -⟩
  · exact Commute.zpow_zpow_self qz e e'
  · exact comm_zpow_mulH e' e (conj_r_mem hk)

lemma good_comm {c d : G ⧸ N} (hc : Good c) (hd : Good d) : Commute c d := by
  rcases hc with ⟨e, rfl⟩ | ⟨⟨k, hk, e, rfl⟩, -⟩
  · exact comm_zpow_good hd e
  rcases hd with ⟨e', rfl⟩ | ⟨-, ⟨k', hk', e', rfl⟩⟩
  · exact (comm_zpow_mulH e e' (conj_r_mem hk)).symm
  have hRT : Commute (pi (k * r⁻¹ * k⁻¹)) (pi (k' * t⁻¹ * k'⁻¹)) := by
    have := (commute_conj_r_t hk hk').inv_inv.map pi
    rwa [show (k * r * k⁻¹)⁻¹ = k * r⁻¹ * k⁻¹ by group,
      show (k' * t * k'⁻¹)⁻¹ = k' * t⁻¹ * k'⁻¹ by group] at this
  exact (comm_zpow_mulH e' e (conj_t_mem hk')).mul_left
    (((comm_qz_H (conj_r_mem hk)).zpow_left e').symm.mul_right hRT)

lemma conj_zpow_mul {h : G} (hh : h ∈ H) (e : ℤ) (m : G) :
    pi h * (qz ^ e * pi m) * (pi h)⁻¹ = qz ^ e * pi (h * m * h⁻¹) := by
  have hc : pi h * qz ^ e = qz ^ e * pi h := ((comm_qz_H hh).zpow_left e).eq.symm
  rw [map_mul, map_mul, map_inv, ← mul_assoc, hc]; group

lemma good_conj_H {c : G ⧸ N} (hc : Good c) {h : G} (hh : h ∈ H) :
    Good (pi h * c * (pi h)⁻¹) := by
  rcases hc with ⟨e, rfl⟩ | ⟨⟨k, hk, e, rfl⟩, ⟨k', hk', e', hk'e⟩⟩
  · left; exact ⟨e, by rw [((comm_qz_H hh).zpow_left e).symm.eq, mul_inv_cancel_right]⟩
  · right; refine ⟨⟨h * k, mul_mem hh hk, e, ?_⟩, ⟨h * k', mul_mem hh hk', e', ?_⟩⟩
    · rw [conj_zpow_mul hh]; congr 2; group
    · rw [hk'e, conj_zpow_mul hh]; congr 2; group

lemma qs_conj_eq (g : G ⧸ N) : qs * g * qs = MulAut.conj qs g := by
  rw [MulAut.conj_apply, qs_inv]

lemma qs_conj_zpow_mul (e : ℤ) (m : G) :
    qs * (qz ^ e * pi m) * qs = qz ^ (-e) * pi (s * m * s) := by
  rw [qs_conj_eq, map_mul, map_zpow, ← qs_conj_eq, ← qs_conj_eq, qs_qz, qs_conj, inv_zpow,
    zpow_neg]

lemma good_conj_s {c : G ⧸ N} (hc : Good c) : Good (qs * c * qs) := by
  rcases hc with ⟨e, rfl⟩ | ⟨⟨k, hk, e, rfl⟩, ⟨k', hk', e', hk'e⟩⟩
  · left; refine ⟨-e, ?_⟩
    rw [qs_conj_eq, map_zpow, ← qs_conj_eq, qs_qz, inv_zpow, zpow_neg]
  · right
    refine ⟨⟨s * k' * s, s_conj_mem_H hk', -e', ?_⟩, ⟨s * k * s, s_conj_mem_H hk, -e, ?_⟩⟩
    · rw [hk'e, qs_conj_zpow_mul]; congr 2
      calc s * (k' * t⁻¹ * k'⁻¹) * s = (s * k' * s) * (s * t * s)⁻¹ * (s * k' * s)⁻¹ := by
            simp only [mul_inv_rev, s_inv]; simp only [mul_assoc, ss]
        _ = _ := by rw [s_t_s]
    · rw [qs_conj_zpow_mul]; congr 2
      calc s * (k * r⁻¹ * k⁻¹) * s = (s * k * s) * (s * r * s)⁻¹ * (s * k * s)⁻¹ := by
            simp only [mul_inv_rev, s_inv]; simp only [mul_assoc, ss]
        _ = _ := by rw [s_r_s]

lemma good_conj {c : G ⧸ N} (hc : Good c) (g : G ⧸ N) : Good (g * c * g⁻¹) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N g
  rcases C2_cases (rho g) with h | h
  · exact good_conj_H hc h
  · have hs : s * g ∈ H := by
      show rho (s * g) = 1
      rw [map_mul, rho_s, h, fl_mul_fl]
    have := good_conj_s (good_conj_H hc hs)
    convert this using 1
    have e : (QuotientGroup.mk' N) g = qs * pi (s * g) := by
      rw [map_mul, ← mul_assoc, qs, ← map_mul, s_sq, map_one, one_mul]
    rw [e, mul_inv_rev, qs_inv]; group

lemma good_qz : Good qz := Or.inl ⟨1, (zpow_one qz).symm⟩

lemma good_qa2 : Good (qa ^ 2) :=
  Or.inr ⟨⟨x⁻¹, inv_mem x_mem_H, 2, by rw [a2_r, inv_inv]⟩,
    ⟨y, y_mem_H, -2, a2_t⟩⟩

/-- **A.** `L` is abelian. -/
theorem L_comm {u v : G ⧸ N} (hu : u ∈ Lsub) (hv : v ∈ Lsub) : Commute u v := by
  have hgen : ∀ c ∈ Group.conjugatesOfSet ({qz, qa ^ 2} : Set (G ⧸ N)), Good c := by
    intro c hc
    obtain ⟨d, hd, hdc⟩ := Group.mem_conjugatesOfSet_iff.1 hc
    obtain ⟨g, rfl⟩ := isConj_iff.1 hdc
    rcases hd with rfl | rfl
    · exact good_conj good_qz g
    · exact good_conj good_qa2 g
  induction hu, hv using Subgroup.closure_induction₂ with
  | mem a b ha hb => exact good_comm (hgen a ha) (hgen b hb)
  | one_left => exact Commute.one_left _
  | one_right => exact Commute.one_right _
  | mul_left _ _ _ _ _ _ h1 h2 => exact h1.mul_left h2
  | mul_right _ _ _ _ _ _ h1 h2 => exact h1.mul_right h2
  | inv_left _ _ _ _ h => exact h.inv_left
  | inv_right _ _ _ _ h => exact h.inv_right

/-! ### B: `a ∈ L` -/

/-- **B.** `a ∈ L`: apply `stepB` in `Γ/L`, where `X³ = Y³ = (XY)² = 1`. -/
theorem qa_mem_L : qa ∈ Lsub := by
  set q := QuotientGroup.mk' Lsub
  have hz : q qz = 1 := (QuotientGroup.eq_one_iff _).2
    (Subgroup.subset_normalClosure (Set.mem_insert _ _))
  have ha2 : q (qa ^ 2) = 1 := (QuotientGroup.eq_one_iff _).2
    (Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ rfl))
  have hx : q qx * q qx * q qx = 1 := by rw [← map_mul, ← map_mul, ← qz_eq, hz]
  have hy : q qy * q qy * q qy = 1 := by
    rw [← map_mul, ← map_mul, ← pow_three', qy3, map_inv, hz, inv_one]
  have ha : q qx * q qy * (q qx * q qy) = 1 := by
    rw [← map_mul, ← map_mul]; rw [sq] at ha2; exact ha2
  have hθ := (commute_theta.map pi).map q
  simp only [map_mul, map_inv] at hθ
  have := stepB (q qx) (q qy) hx hy ha hθ
  rw [← map_mul, ← qa] at this
  exact (QuotientGroup.eq_one_iff _).1 this

/-- `b = X a X⁻¹`. -/
def qb : G ⧸ N := qx * qa * qx⁻¹

lemma comm_ab : Commute qa qb :=
  L_comm qa_mem_L ((inferInstance : Lsub.Normal).conj_mem qa qa_mem_L qx)

lemma qy_eq : qy = qx⁻¹ * qa := by rw [qa, inv_mul_cancel_left]

/-- `X b X⁻¹ = (ab)⁻¹`. -/
lemma conj_qb : qx * qb * qx⁻¹ = (qa * qb)⁻¹ := by
  have e1 : qa = qz * qa * qz⁻¹ := by rw [comm_qz_qa.eq, mul_inv_cancel_right]
  have h2 : qx⁻¹ * qa * qx = qx * qb * qx⁻¹ := by
    calc qx⁻¹ * qa * qx = qx⁻¹ * (qz * qa * qz⁻¹) * qx := by rw [← e1]
      _ = _ := by rw [qz_eq, qb]; group
  have h3 : qx⁻¹ * qx⁻¹ * qa * qx * qx = qb := by
    calc qx⁻¹ * qx⁻¹ * qa * qx * qx
      _ = qx⁻¹ * qx⁻¹ * (qz * qa * qz⁻¹) * qx * qx := by rw [← e1]
      _ = _ := by rw [qz_eq, qb]; group
  have hy3 := qy3
  rw [qy_eq, qz_eq, pow_three'] at hy3
  have h1 : qa * (qx⁻¹ * qa * qx) * (qx⁻¹ * qx⁻¹ * qa * qx * qx) = 1 := by
    calc _ = qx * ((qx⁻¹ * qa) * (qx⁻¹ * qa) * (qx⁻¹ * qa) * (qx * qx * qx)) * qx⁻¹ := by group
      _ = 1 := by rw [hy3, inv_mul_cancel, mul_one, mul_inv_cancel]
  rw [h2, h3] at h1
  rw [comm_ab.eq, mul_inv_rev]
  calc qx * qb * qx⁻¹ = qa⁻¹ * (qa * (qx * qb * qx⁻¹) * qb) * qb⁻¹ := by group
    _ = _ := by rw [h1, mul_one]

/-! ### The model map `ℤ² ⋊ ℤ → Γ` -/

/-- `E(i, j) = aⁱ bʲ`. -/
def E (v : ℤ × ℤ) : G ⧸ N := qa ^ v.1 * qb ^ v.2

lemma E_add (v w : ℤ × ℤ) : E (v + w) = E v * E w := by
  simp only [E, Prod.fst_add, Prod.snd_add, zpow_add]
  rw [mul_assoc, mul_assoc, ← mul_assoc (qa ^ w.1), (comm_ab.zpow_zpow w.1 v.2).eq]; group

lemma E_zero : E 0 = 1 := by simp [E]

lemma E_neg (v : ℤ × ℤ) : E (-v) = (E v)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← E_add, neg_add_cancel, E_zero])

lemma Mp_one (v : ℤ × ℤ) : Mp 1 v = (-v.2, v.1 - v.2) := by simp [Mp]

lemma E_conj1 (v : ℤ × ℤ) : qx * E v * qx⁻¹ = E (Mp 1 v) := by
  have hc : ∀ g : G ⧸ N, qx * g * qx⁻¹ = MulAut.conj qx g := fun g => rfl
  rw [hc, E, map_mul, map_zpow, map_zpow, ← hc, ← hc, conj_qb, Mp_one, E]
  change qb ^ v.1 * (qa * qb)⁻¹ ^ v.2 = qa ^ (-v.2) * qb ^ (v.1 - v.2)
  rw [inv_zpow', comm_ab.mul_zpow, ← mul_assoc, ← (comm_ab.zpow_zpow (-v.2) v.1).eq, mul_assoc,
    ← zpow_add, sub_eq_add_neg]

lemma E_conjm1 (w : ℤ × ℤ) : qx⁻¹ * E w * qx = E (Mp (-1) w) := by
  have := E_conj1 (Mp (-1) w)
  rw [Mp_Mp, show (1 : ℤ) + -1 = 0 by norm_num, Mp_zero] at this
  rw [← this]; group

lemma E_conj (k : ℤ) (v : ℤ × ℤ) : qx ^ k * E v * qx ^ (-k) = E (Mp k v) := by
  induction k using Int.induction_on generalizing v with
  | zero => simp [Mp_zero]
  | succ i ih =>
    rw [show (i : ℤ) + 1 = 1 + i by ring, ← Mp_Mp, ← E_conj1, ← ih, zpow_add, neg_add, zpow_add,
      zpow_one, zpow_neg_one]; group
  | pred i ih =>
    rw [show -(i : ℤ) - 1 = -1 + -i by ring, ← Mp_Mp, ← E_conjm1, ← ih, zpow_add, neg_add,
      zpow_add, zpow_neg_one, neg_neg, zpow_one]; group

/-- `μ(v, k) = E(v) Xᵏ`: a homomorphism `ℤ² ⋊ ℤ → Γ`. -/
def mu : Mdl →* G ⧸ N where
  toFun m := E m.v * qx ^ m.k
  map_one' := by simp [Mdl.one_def, E_zero]
  map_mul' m n := by
    simp only [Mdl.mul_def, E_add, zpow_add]
    rw [← E_conj m.k n.v]; group

lemma mu_apply (m : Mdl) : mu m = E m.v * qx ^ m.k := rfl

/-- The model images of `x` and `y`. -/
def X0 : Mdl := ⟨0, 1⟩
def Y0 : Mdl := ⟨(-1, -1), -1⟩

lemma piX : pi x = mu X0 := by
  rw [mu_apply, X0]; simp only [E_zero, one_mul, zpow_one]; rfl

lemma piY : pi y = mu Y0 := by
  rw [mu_apply, Y0]
  change qy = _
  have h := E_conjm1 (1, 0)
  rw [show Mp (-1) ((1 : ℤ), (0 : ℤ)) = (-1, -1) by decide] at h
  rw [← h, qy_eq]; simp [E]

lemma mu_eval {m m' : Mdl} (h : mu m = 1) (e : m = m') : mu m' = 1 := e ▸ h

/-! ### C: `a⁹ = b⁹ = 1` -/

theorem qa9 : qa ^ (9 : ℤ) = 1 := by
  have h := (commute_theta.map pi).eq
  simp only [map_mul, map_inv] at h
  rw [piX, piY] at h
  simp only [← map_mul mu, ← map_inv mu] at h
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul] at h
  have h9 := mu_eval h (by decide : _ = ⟨(-9, 0), 0⟩)
  rw [mu_apply] at h9
  simp only [E, zpow_zero, mul_one] at h9
  rw [show (-9 : ℤ) = -(9 : ℤ) by norm_num, zpow_neg, inv_eq_one] at h9
  exact h9

theorem qb9 : qb ^ (9 : ℤ) = 1 := by
  rw [qb, conj_zpow, qa9]; group

/-! ### D: the left-section map `ψ` on `N` -/

lemma chi_y : chi y = Multiplicative.ofAdd 1 := by simp [y]

/-- `Psi g m`: some `h` has sections `(g, 1)` and image `μ(m)` in `Γ`. -/
def Psi (g : G) (m : Mdl) : Prop := ∃ h, secG h = wk g 1 1 ∧ pi h = mu m

lemma Psi_one : Psi 1 1 := ⟨1, by rw [map_one, wk_one], by rw [map_one, map_one]⟩

lemma Psi_mul {g g' : G} {m m' : Mdl} (h : Psi g m) (h' : Psi g' m') : Psi (g * g') (m * m') := by
  obtain ⟨k, hk, hk'⟩ := h
  obtain ⟨k', hl, hl'⟩ := h'
  exact ⟨k * k', by rw [map_mul, hk, hl, wk_mul_one, mul_one], by rw [map_mul, map_mul, hk', hl']⟩

lemma Psi_inv {g : G} {m : Mdl} (h : Psi g m) : Psi g⁻¹ m⁻¹ := by
  obtain ⟨k, hk, hk'⟩ := h
  exact ⟨k⁻¹, by rw [map_inv, hk, wk_inv_one, inv_one], by rw [map_inv, map_inv, hk']⟩

lemma Psi_congr {g : G} {m m' : Mdl} (h : Psi g m) (e : m = m') : Psi g m' := e ▸ h

lemma Psi_unique {g : G} {m m' : Mdl} (h : Psi g m) (h' : Psi g m') : mu m = mu m' := by
  obtain ⟨k, hk, hk'⟩ := h
  obtain ⟨k', hl, hl'⟩ := h'
  rw [← hk', ← hl', secG_injective (hk.trans hl.symm)]

/-- The model word map `F → ℤ² ⋊ ℤ`. -/
def mw : F →* Mdl := FreeGroup.lift fun c => if c then Y0 else X0

lemma pi_eta (w : F) : pi (eta w) = mu (mw w) := by
  have : pi.comp eta = mu.comp mw := FreeGroup.ext_hom _ _ fun c => by
    cases c
    · simp only [eta, mw, FreeGroup.lift_apply_of, MonoidHom.comp_apply]; exact piX
    · simp only [eta, mw, FreeGroup.lift_apply_of, MonoidHom.comp_apply]; exact piY
  exact DFunLike.congr_fun this w

/-- The `ℤ`-coordinate of the model. -/
def kHom : Mdl →* Multiplicative ℤ where
  toFun m := Multiplicative.ofAdd m.k
  map_one' := rfl
  map_mul' m n := by simp [Mdl.mul_def, ofAdd_add]

lemma mw_k (w : F) : (mw w).k = Multiplicative.toAdd (expX w) - Multiplicative.toAdd (expY w) := by
  have : kHom.comp mw = expX * expY⁻¹ := FreeGroup.ext_hom _ _ fun c => by
    cases c <;> simp [kHom, mw, X0, Y0, expX, expY]
  have h := DFunLike.congr_fun this w
  simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply] at h
  have h2 := congrArg Multiplicative.toAdd h
  simpa [kHom, sub_eq_add_neg] using h2

/-- Conjugation by `f ∈ G` acts on `Psi` through `ω^{χ(f)}` (for `m` over `3ℤ`). -/
lemma Psi_conj {g : G} {m : Mdl} (h : Psi g m) (hm : m.k % 3 = 0) (f : G) :
    Psi (f * g * f⁻¹) ⟨Mp (Multiplicative.toAdd (chi f)) m.v, m.k⟩ := by
  obtain ⟨k, hk, hk'⟩ := h
  obtain ⟨w, rfl⟩ := phi0_surjective f
  refine ⟨eta w * k * (eta w)⁻¹, ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, secG_eta, hk, wk_inv_one, wk_mul_one, wk_mul_one]
    simp
  · obtain ⟨j, hj⟩ : ∃ j, m.k = 3 * j := ⟨m.k / 3, by omega⟩
    rw [map_mul, map_mul, map_inv, pi_eta, hk', ← map_inv, ← map_mul, ← map_mul]
    have e : m = ⟨m.v, 3 * j⟩ := by rw [← hj]
    have hc := Mdl.conj_three (mw w) m.v j
    rw [← e] at hc
    rw [hc, hj]
    congr 2
    apply congrFun (Mp_congr _)
    rw [mw_k, (chi_secs w).1]
    simp only [toAdd_mul, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat]
    omega

/-- `ψ(p) = μ(t) = ((0,-2), -6)`. -/
lemma Psi_p : Psi p ⟨(0, -2), -6⟩ := by
  refine ⟨t, secG_t, ?_⟩
  simp only [t, V, map_pow, map_mul, map_inv]
  rw [piX, piY]
  simp only [← map_mul mu, ← map_inv mu, ← map_pow mu]
  congr 1

lemma chi_p' : Multiplicative.toAdd (chi p) = 6 := by simp [p_eq, chi_y]

lemma Mp_triv {k : ℤ} (h : k % 3 = 0) (v : ℤ × ℤ) : Mp k v = v := by
  rw [Mp_congr (show k % 3 = 0 % 3 by omega), Mp_zero]

/-- `t`'s model vector. -/
def tv : ℤ × ℤ := (0, -2)

/-- **The count.** Every `n ∈ N` has `χ(n) = 6c` and `ψ(n) = (c·tv + (1-ω)v, -6c)`. -/
theorem Psi_N {n : G} (hn : n ∈ N) : ∃ c : ℤ, Multiplicative.toAdd (chi n) = 6 * c ∧
    ∃ v : ℤ × ℤ, Psi n ⟨c • tv + (v - Mp 1 v), -6 * c⟩ := by
  change n ∈ Subgroup.closure (Group.conjugatesOfSet {p}) at hn
  induction hn using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨d, hd, hdc⟩ := Group.mem_conjugatesOfSet_iff.1 hg
    rw [Set.mem_singleton_iff] at hd
    subst hd
    obtain ⟨f, rfl⟩ := isConj_iff.1 hdc
    refine ⟨1, by simp, ?_⟩
    have h := Psi_conj Psi_p (by decide) f
    set j := Multiplicative.toAdd (chi f)
    obtain hj | hj | hj : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    · rw [Mp_congr (show j % 3 = 0 % 3 by omega)] at h
      exact ⟨0, Psi_congr h (by decide)⟩
    · rw [Mp_congr (show j % 3 = 1 % 3 by omega)] at h
      exact ⟨(0, 2), Psi_congr h (by decide)⟩
    · rw [Mp_congr (show j % 3 = 2 % 3 by omega)] at h
      exact ⟨(-2, 0), Psi_congr h (by decide)⟩
  | one => exact ⟨0, by simp, 0, Psi_congr Psi_one (by decide)⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, hc, v, hv⟩ := ha
    obtain ⟨c', hc', v', hv'⟩ := hb
    refine ⟨c + c', by simp [hc, hc']; ring, v + v', Psi_congr (Psi_mul hv hv') ?_⟩
    rw [Mdl.mul_def]; dsimp only
    rw [Mp_triv (show (-6 * c) % 3 = 0 by omega)]
    congr 1
    · rw [add_smul, Mp_add]; abel
    · ring
  | inv a _ ha =>
    obtain ⟨c, hc, v, hv⟩ := ha
    refine ⟨-c, by simp [hc], -v, Psi_congr (Psi_inv hv) ?_⟩
    rw [Mdl.inv_def]; dsimp only
    rw [Mp_triv (show (-(-6 * c)) % 3 = 0 by omega)]
    congr 1
    · rw [neg_smul, Mp_neg]; abel
    · ring

/-! ### D: the relation `[r, T₃] = 1` read through `ψ` -/

/-- `M = T₃ x¹⁸`. -/
def Mel : G := T3 * x ^ 18
/-- `w = x⁻³` and `W = w⁶ = x⁻¹⁸`. -/
def Wd : G := (x ^ 3)⁻¹
def W : G := Wd ^ 6

lemma pi_Mel : pi Mel = 1 := by
  simp only [Mel, T3, t, V, map_mul, map_inv, map_pow]
  rw [piX, piY]
  simp only [← map_mul mu, ← map_inv mu, ← map_pow mu]
  rw [← map_one mu]
  congr 1

lemma Mel_mem : Mel ∈ N := pi_eq_one.1 pi_Mel

lemma chi_Mel : Multiplicative.toAdd (chi Mel) = 24 := by
  simp [Mel, T3, t, V, chi_y]

lemma chi_r' : Multiplicative.toAdd (chi r) = 2 := by simp [r, U, chi_y]
lemma chi_U' : Multiplicative.toAdd (chi U) = 1 := by simp [U, chi_y]
lemma chi_x' : Multiplicative.toAdd (chi x) = 1 := by simp
lemma chi_y' : Multiplicative.toAdd (chi y) = 1 := by simp [chi_y]
lemma chi_yi : Multiplicative.toAdd (chi y⁻¹) = -1 := by simp [chi_y]
lemma chi_Wd : Multiplicative.toAdd (chi Wd) = -3 := by simp [Wd]

lemma Psi_q1 : Psi (y * Wd * y⁻¹ * Wd⁻¹) ⟨(-2, -4), 0⟩ := by
  have e : y * Wd * y⁻¹ * Wd⁻¹ = y * p⁻¹ * y⁻¹ * p := by rw [p_eq, Wd]; group
  rw [e]
  have h := Psi_conj (Psi_inv Psi_p) (by decide) y
  rw [chi_y'] at h
  exact Psi_congr (Psi_mul h Psi_p) (by decide)

lemma Psi_comm_pow (n : ℕ) :
    Psi (y * Wd ^ n * y⁻¹ * (Wd ^ n)⁻¹) ⟨(-2 * n, -4 * n), 0⟩ := by
  induction n with
  | zero =>
    have : y * Wd ^ 0 * y⁻¹ * (Wd ^ 0)⁻¹ = 1 := by group
    rw [this]; exact Psi_congr Psi_one (by rfl)
  | succ n ih =>
    have e : y * Wd ^ (n + 1) * y⁻¹ * (Wd ^ (n + 1))⁻¹ =
        (y * Wd * y⁻¹ * Wd⁻¹) * (Wd * (y * Wd ^ n * y⁻¹ * (Wd ^ n)⁻¹) * Wd⁻¹) := by group
    rw [e]
    have h := Psi_conj ih (by simp) Wd
    rw [chi_Wd, Mp_triv (by decide)] at h
    refine Psi_congr (Psi_mul Psi_q1 h) ?_
    rw [Mdl.mul_def, Mp_zero]
    congr 1
    · ext <;> simp <;> ring

lemma Psi_cW : Psi (y * W * y⁻¹ * W⁻¹) ⟨(-12, -24), 0⟩ :=
  Psi_congr (Psi_comm_pow 6) (by norm_num)

/-- `c = [r, W]` has `ψ(c) = ((-12, 12), 0)`. -/
lemma Psi_cel : Psi (r * W * r⁻¹ * W⁻¹) ⟨(-12, 12), 0⟩ := by
  have h1 := Psi_conj (Psi_inv Psi_cW) (by decide) y⁻¹
  rw [chi_yi] at h1
  have h2 := Psi_conj h1 (by decide) x
  rw [chi_x'] at h2
  have h3 := Psi_mul (Psi_conj h2 (by decide) U) h2
  rw [chi_U'] at h3
  have e : r * W * r⁻¹ * W⁻¹ =
      U * (x * (y⁻¹ * (y * W * y⁻¹ * W⁻¹)⁻¹ * y⁻¹⁻¹) * x⁻¹) * U⁻¹ *
        (x * (y⁻¹ * (y * W * y⁻¹ * W⁻¹)⁻¹ * y⁻¹⁻¹) * x⁻¹) := by
    simp only [r, U, W, Wd, sq]; group
  rw [e]
  exact Psi_congr h3 (by decide)

lemma Mp_two (v : ℤ × ℤ) : Mp 2 v = (v.2 - v.1, -v.1) := by simp [Mp]

/-- **D.** Some `E((-20, 20) - 3v)` is trivial. -/
theorem E_u : ∃ v : ℤ × ℤ, E ((-20, 20) - 3 • v) = 1 := by
  obtain ⟨c, hc, v, hv⟩ := Psi_N Mel_mem
  have c4 : c = 4 := by rw [chi_Mel] at hc; omega
  subst c4
  have hr := Psi_conj hv (by simp) r
  rw [chi_r'] at hr
  have hprod := Psi_mul (Psi_mul hr Psi_cel) (Psi_inv hv)
  have hT : T3 = Mel * W := by simp only [Mel, W, Wd]; group
  have hid : r * Mel * r⁻¹ * (r * W * r⁻¹ * W⁻¹) * Mel⁻¹ = 1 := by
    calc r * Mel * r⁻¹ * (r * W * r⁻¹ * W⁻¹) * Mel⁻¹ = r * (Mel * W) * r⁻¹ * (Mel * W)⁻¹ := by
          group
      _ = 1 := by rw [← hT, commute_r_T3.eq, mul_inv_cancel_right, mul_inv_cancel]
  rw [hid] at hprod
  have h1 := Psi_unique hprod Psi_one
  rw [map_one] at h1
  refine ⟨v, ?_⟩
  have h2 := mu_eval h1 (m' := ⟨(-20, 20) - 3 • v, 0⟩) ?_
  · rw [mu_apply] at h2; simpa using h2
  rw [Mdl.mul_def, Mdl.mul_def, Mdl.inv_def]
  dsimp only
  rw [Mp_triv (show (-6 * 4 : ℤ) % 3 = 0 by norm_num),
    Mp_triv (show (-6 * 4 + 0 : ℤ) % 3 = 0 by norm_num),
    Mp_triv (show (-(-6 * 4) : ℤ) % 3 = 0 by norm_num), Mp_two, Mp_one]
  refine Mdl.ext ?_ ?_
  · ext <;> simp [tv] <;> ring
  · norm_num

/-! ### E: `b = a`, hence `[x, y] ∈ N` -/

/-- `K = {w : E(w) = 1}`, an `ω`-stable subgroup of `ℤ²`. -/
def K : AddSubgroup (ℤ × ℤ) where
  carrier := {w | E w = 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *; rw [E_add, ha, hb, one_mul]
  zero_mem' := E_zero
  neg_mem' {a} ha := by simp only [Set.mem_ofPred_eq] at *; rw [E_neg, ha, inv_one]

lemma mem_K {w : ℤ × ℤ} : w ∈ K ↔ E w = 1 := Iff.rfl

lemma K_Mp1 {w : ℤ × ℤ} (h : w ∈ K) : Mp 1 w ∈ K := by
  rw [mem_K] at *; rw [← E_conj1, h, mul_one, mul_inv_cancel]

lemma K_e9 : ((9 : ℤ), (0 : ℤ)) ∈ K := by
  rw [mem_K]; change qa ^ (9 : ℤ) * qb ^ (0 : ℤ) = 1; rw [qa9, zpow_zero, one_mul]

lemma K_f9 : ((0 : ℤ), (9 : ℤ)) ∈ K := by
  rw [mem_K]; change qa ^ (0 : ℤ) * qb ^ (9 : ℤ) = 1; rw [qb9, zpow_zero, one_mul]

/-- **E.** `(1, -1) ∈ K`, i.e. `a = b`. -/
theorem f_mem_K : ((1 : ℤ), (-1 : ℤ)) ∈ K := by
  obtain ⟨v, hv⟩ := E_u
  have hu : (-20, 20) - 3 • v ∈ K := hv
  have h3 : ((3 : ℤ), (-3 : ℤ)) ∈ K := by
    have e : ((3 : ℤ), (-3 : ℤ)) = (-6 : ℤ) • ((-20, 20) - 3 • v) +
        (-(2 * v.1 + 13)) • ((9 : ℤ), (0 : ℤ)) + (13 - 2 * v.2) • ((0 : ℤ), (9 : ℤ)) := by
      ext <;> simp <;> ring
    rw [e]
    exact add_mem (add_mem (zsmul_mem hu _) (zsmul_mem K_e9 _)) (zsmul_mem K_f9 _)
  set c := v.1 + v.2
  have hg1 : ((1 : ℤ), -1 - 3 * c) ∈ K := by
    have e : ((1 : ℤ), -1 - 3 * c) = ((-20, 20) - 3 • v) + (7 + v.1) • ((3 : ℤ), (-3 : ℤ)) := by
      ext <;> simp [c] <;> ring
    rw [e]; exact add_mem hu (zsmul_mem h3 _)
  have hg2 := K_Mp1 hg1
  rw [Mp_one] at hg2
  have e : ((1 : ℤ), (-1 : ℤ)) = (1 + 2 * c) • ((1 : ℤ), -1 - 3 * c) +
      c • (-(-1 - 3 * c), (1 : ℤ) - (-1 - 3 * c)) - (c + c ^ 2) • ((3 : ℤ), (-3 : ℤ)) := by
    ext <;> simp <;> ring
  rw [e]
  exact sub_mem (add_mem (zsmul_mem hg1 _) (zsmul_mem hg2 _)) (zsmul_mem h3 _)

lemma qb_eq_qa : qb = qa := by
  have h : qa ^ (1 : ℤ) * qb ^ (-1 : ℤ) = 1 := f_mem_K
  rw [zpow_one, zpow_neg_one, mul_inv_eq_one] at h
  exact h.symm

/-- **(3)** `[x, y] ∈ N`. -/
theorem comm_mem_N : x⁻¹ * y⁻¹ * x * y ∈ N := by
  have h := qb_eq_qa
  rw [qb, mul_inv_eq_iff_eq_mul, qa, mul_assoc] at h
  have hxy : qx * qy = qy * qx := mul_left_cancel h
  apply pi_eq_one.1
  simp only [map_mul, map_inv]
  change qx⁻¹ * qy⁻¹ * qx * qy = 1
  rw [mul_assoc _ qx, hxy]; group

/-- **Theorem 2.1(a)**, unconditionally: `G/N ≅ D∞ × C₃`. -/
noncomputable def thm21a_uncond : G ⧸ N ≃* Q := thm21a' comm_mem_N

/-- **Theorem 2.1(b)**, unconditionally: the sections map `H` onto the fibre product. -/
theorem thm21b_uncond {g g' : G} (hg : qG g' = lam (qG g)) : ∃ h ∈ H, secG h = wk g g' 1 :=
  thm21b' comm_mem_N hg

end Kol.GS
