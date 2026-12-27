/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.GroupStructureBranch

/-!
# group-structure, §3: Theorem 3.2, step 1: `B₀ = K₀/[H, K₀] ≅ C₄`

`M₀ = [H, K₀]` and `P = G/M₀` (`pq : G → P`). `K₀ = H′` (`K0_eq_commutator`), so `K₀` is
normal in `G`.

* **Class two.** For `g, h ∈ H`, `[g, h] ≡ F^{det(ab g, ab h)}` modulo `M₀`, where
  `F = [x, y]` (`pq_comm_formula`). So `K₀/M₀` is cyclic on `F` (`K0_mod`).
* **`F¹² ∈ M₀`**: `[r, t] = 1` and `det((4, −2), (−2, 4)) = 12` (`Fh_pow_12`).
* **`F⁴⁰ ∈ M₀`** (`Fh_pow_40`), the role of Lemma 2.2's `w*`. Lift `n ∈ N` to the
  `h ∈ H` with sections `(n, 1)`; modulo `M₀`, read the relation `[r, T₃] = 1` of
  `GroupStructureRel3` (`T₃ = M·x⁻¹⁸`, `M ∈ N`, `χ(M) = 24`) through these lifts:
  `[r, M]` lifts to `[θ(r), M̂]`, worth `F⁻¹⁶`, and `[r, x⁻¹⁸]` is worth `F⁻²⁴` (from
  `[y, x⁻³] = (y p⁻¹ y⁻¹) p`, which lifts to `[e, t⁻¹]`, worth `F²`).
* Hence `F⁴ ∈ M₀` (`Fh_pow_4`), and with the lower bound `qHom` of `GroupStructureBranch`,
  `B₀ ≅ C₄` with `f ↦ 1` (`B0_equiv`, `B0_equiv_fc`).

The note's route takes `gcd(12, 80) = 4` with `w*` of signed area `−80`; the relation used
here has signed area `−40` (it is `[r, T₃]`, the relation behind `E_u` in `GroupStructureRel3`).
-/

namespace Kol.GS

open BinaryTreeAut
open scoped commutatorElement

/-! ### `K₀ = H′`, `M₀ = [H, K₀]` -/

theorem K0_eq_commutator : K0 = ⁅H, H⁆ := by
  have hk : abH.ker = commutator H := by
    ext h
    simp only [MonoidHom.mem_ker, abH, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      map_eq_one_iff _ abelianizationH.injective]
    rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of]
  rw [K0, hk, commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype]

instance : K0.Normal := by rw [K0_eq_commutator]; infer_instance

/-- `M₀ = [H, K₀]`. -/
noncomputable def M0 : Subgroup G := ⁅H, K0⁆

instance : M0.Normal := by unfold M0; infer_instance

/-- The quotient map `G → G/M₀`. -/
noncomputable def pq : G →* G ⧸ M0 := QuotientGroup.mk' M0

lemma K0_le_H : K0 ≤ H := fun _ hk => (mem_K0.1 hk).1

lemma comm_mem_K0 {g h : G} (hg : g ∈ H) (hh : h ∈ H) : ⁅g, h⁆ ∈ K0 :=
  K0_eq_commutator ▸ Subgroup.commutator_mem_commutator hg hh

lemma pq_commute {h k : G} (hh : h ∈ H) (hk : k ∈ K0) : Commute (pq h) (pq k) := by
  have h1 : pq ⁅h, k⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.commutator_mem_commutator hh hk)
  rwa [map_commutatorElement, commutatorElement_eq_one_iff_commute] at h1

/-- `F = [x, y] = x y x⁻¹ y⁻¹` modulo `M₀`. -/
noncomputable def Fh : G ⧸ M0 := pq ⁅x, y⁆

lemma Fh_comm {h : G} (hh : h ∈ H) : Commute Fh (pq h) :=
  (pq_commute hh (comm_mem_K0 x_mem_H y_mem_H)).symm

lemma ajG_x : ajG x = 0 := by rw [ajG_mk x_mem_H]; exact aj_hx
lemma ajG_y : ajG y = 1 := by rw [ajG_mk y_mem_H]; exact aj_hy

/-- A function on `H`, multiplicative there, with commuting values on `x` and `y`, is
`g ↦ X^{i(g)} Y^{j(g)}`. -/
lemma eq_zpow_ab {Q : Type*} [Group Q] (Φ : G → Q) (X Y : Q) (hXY : Commute X Y)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, Φ (a * b) = Φ a * Φ b) (hx : Φ x = X) (hy : Φ y = Y) :
    ∀ g ∈ H, Φ g = X ^ aiG g * Y ^ ajG g := by
  have h1 : Φ 1 = 1 := by
    have := hmul 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    exact mul_eq_left.mp this.symm
  intro g hg
  have hg' : g ∈ Subgroup.closure ({x, y} : Set G) := H_eq_closure ▸ hg
  induction hg' using Subgroup.closure_induction with
  | mem g hgm =>
    rcases hgm with h | h
    · rw [h, hx, aiG_x, ajG_x]; simp
    · rw [Set.mem_singleton_iff] at h; rw [h, hy, aiG_y, ajG_y]; simp
  | one =>
    have e0 : aiG 1 = 0 := by rw [aiG_mk (one_mem H)]; show ai 1 = 0; simp [ai]
    have e1 : ajG 1 = 0 := by rw [ajG_mk (one_mem H)]; show aj 1 = 0; simp [aj]
    simp [h1, e0, e1]
  | mul a b ha hb iha ihb =>
    have haH : a ∈ H := H_eq_closure.symm ▸ ha
    have hbH : b ∈ H := H_eq_closure.symm ▸ hb
    rw [hmul a haH b hbH, iha haH, ihb hbH, aiG_mul haH hbH, ajG_mul haH hbH, zpow_add,
      zpow_add]
    have c := (hXY.zpow_zpow (aiG b) (ajG a)).eq
    calc X ^ aiG a * Y ^ ajG a * (X ^ aiG b * Y ^ ajG b)
        = X ^ aiG a * (Y ^ ajG a * X ^ aiG b) * Y ^ ajG b := by group
      _ = X ^ aiG a * X ^ aiG b * (Y ^ ajG a * Y ^ ajG b) := by rw [← c]; group
  | inv a ha iha =>
    have haH : a ∈ H := H_eq_closure.symm ▸ ha
    have e := hmul a⁻¹ (inv_mem haH) a haH
    rw [inv_mul_cancel, h1, iha haH] at e
    rw [eq_inv_of_mul_eq_one_left e.symm, aiG_inv haH, ajG_inv haH, mul_inv_rev,
      ((hXY.zpow_zpow (aiG a) (ajG a)).inv_inv).eq.symm.trans rfl]
    simp only [zpow_neg]

/-- **Class two:** for `g, h ∈ H`, `[g, h] ≡ F^{i(g) j(h) − j(g) i(h)}` modulo `M₀`. -/
theorem pq_comm_formula {g h : G} (hg : g ∈ H) (hh : h ∈ H) :
    pq ⁅g, h⁆ = Fh ^ (aiG g * ajG h - ajG g * aiG h) := by
  -- multiplicativity in each argument
  have m1 : ∀ h ∈ H, ∀ a ∈ H, ∀ b ∈ H, pq ⁅a * b, h⁆ = pq ⁅a, h⁆ * pq ⁅b, h⁆ := by
    intro h hh a ha b hb
    have e : ⁅a * b, h⁆ = a * ⁅b, h⁆ * a⁻¹ * ⁅a, h⁆ := by
      simp only [commutatorElement_def]; group
    rw [e, map_mul, map_mul, map_mul, map_inv, (pq_commute ha (comm_mem_K0 hb hh)).eq,
      mul_inv_cancel_right]
    exact (pq_commute (K0_le_H (comm_mem_K0 hb hh)) (comm_mem_K0 ha hh)).eq
  have m2 : ∀ g ∈ H, ∀ a ∈ H, ∀ b ∈ H, pq ⁅g, a * b⁆ = pq ⁅g, a⁆ * pq ⁅g, b⁆ := by
    intro g hg a ha b hb
    have e : ⁅g, a * b⁆ = ⁅g, a⁆ * (a * ⁅g, b⁆ * a⁻¹) := by
      simp only [commutatorElement_def]; group
    rw [e, map_mul, map_mul, map_mul, map_inv, (pq_commute ha (comm_mem_K0 hg hb)).eq,
      mul_inv_cancel_right]
  have cK : ∀ {u v : G}, u ∈ K0 → v ∈ K0 → Commute (pq u) (pq v) :=
    fun hu hv => pq_commute (K0_le_H hu) hv
  have hx := eq_zpow_ab (fun h => pq ⁅x, h⁆) (pq ⁅x, x⁆) (pq ⁅x, y⁆)
    (cK (comm_mem_K0 x_mem_H x_mem_H) (comm_mem_K0 x_mem_H y_mem_H))
    (m2 x x_mem_H) rfl rfl h hh
  have hy := eq_zpow_ab (fun h => pq ⁅y, h⁆) (pq ⁅y, x⁆) (pq ⁅y, y⁆)
    (cK (comm_mem_K0 y_mem_H x_mem_H) (comm_mem_K0 y_mem_H y_mem_H))
    (m2 y y_mem_H) rfl rfl h hh
  have hg' := eq_zpow_ab (fun g => pq ⁅g, h⁆) (pq ⁅x, h⁆) (pq ⁅y, h⁆)
    (cK (comm_mem_K0 x_mem_H hh) (comm_mem_K0 y_mem_H hh))
    (fun a ha b hb => m1 h hh a ha b hb) rfl rfl g hg
  rw [hg', hx, hy]
  simp only [commutatorElement_self, map_one, one_zpow, one_mul, mul_one]
  rw [← commutatorElement_inv x y, map_inv, show pq ⁅x, y⁆ = Fh from rfl, ← zpow_mul,
    inv_zpow', ← zpow_mul, ← zpow_add]
  congr 1; ring

/-! ### `F¹² ∈ M₀` -/

lemma ab_of_eta {g : G} (w : F) (h : eta w = g) :
    aiG g = Multiplicative.toAdd (expX w) ∧ ajG g = Multiplicative.toAdd (expY w) :=
  h ▸ ⟨aiG_eta w, ajG_eta w⟩

local notation "fX" => (FreeGroup.of false : F)
local notation "fY" => (FreeGroup.of true : F)

lemma eta_X : eta fX = x := by simp [eta]
lemma eta_Y : eta fY = y := by simp [eta]

lemma ab_r : aiG r = 4 ∧ ajG r = -2 := by
  have := ab_of_eta (g := r) ((fX * fY⁻¹ * fX) ^ 2) (by simp [r, U, eta_X, eta_Y])
  simpa [expX, expY] using this

lemma ab_t : aiG t = -2 ∧ ajG t = 4 := by
  have := ab_of_eta (g := t) ((fY * fX⁻¹ * fY) ^ 2) (by simp [t, V, eta_X, eta_Y])
  simpa [expX, expY] using this

theorem Fh_pow_12 : Fh ^ (12 : ℤ) = 1 := by
  have h := pq_comm_formula r_mem_H t_mem_H
  rw [commutatorElement_eq_one_iff_commute.2 commute_r_t, map_one, ab_r.1, ab_r.2, ab_t.1,
    ab_t.2] at h
  norm_num at h
  exact h.symm

/-! ### Lifts `(n, 1)` of `n ∈ N`, and `F⁴⁰ ∈ M₀` -/

/-- `A ∈ H` has sections `(n, 1)`. -/
def Lf (n A : G) : Prop := A ∈ H ∧ sc0 A = n ∧ sc1 A = 1

lemma sc1_inv {g : G} (hg : g ∈ H) : sc1 g⁻¹ = (sc1 g)⁻¹ := by
  have h := sc1_mul (h := g⁻¹) hg
  rw [mul_inv_cancel] at h
  have h1 : sc1 1 = 1 := by simp [sc1]
  rw [h1] at h
  exact eq_inv_of_mul_eq_one_right h.symm

lemma Lf_unique {n A B : G} (hA : Lf n A) (hB : Lf n B) : A = B :=
  secG_injective (by rw [secG_H hA.1, secG_H hB.1, hA.2.1, hA.2.2, hB.2.1, hB.2.2])

lemma Lf_one : Lf 1 1 := ⟨one_mem _, by simp [sc0], by simp [sc1]⟩

lemma Lf_mul {a b A B : G} (hA : Lf a A) (hB : Lf b B) : Lf (a * b) (A * B) :=
  ⟨mul_mem hA.1 hB.1, by rw [sc0_mul hA.1, hA.2.1, hB.2.1], by
    rw [sc1_mul hA.1, hA.2.2, hB.2.2, one_mul]⟩

lemma Lf_inv {a A : G} (hA : Lf a A) : Lf a⁻¹ A⁻¹ :=
  ⟨inv_mem hA.1, by rw [sc0_inv hA.1, hA.2.1], by rw [sc1_inv hA.1, hA.2.2, inv_one]⟩

lemma Lf_conj {c a A : G} (hc : c ∈ H) (hA : Lf a A) :
    Lf (sc0 c * a * (sc0 c)⁻¹) (c * A * c⁻¹) := by
  obtain ⟨h0, h1⟩ := sc_conj hc hA.1
  exact ⟨conj_mem_H' hA.1, by rw [h0, hA.2.1], by rw [h1, hA.2.2, mul_one, mul_inv_cancel]⟩

lemma Lf_ab {n A : G} (hA : Lf n A) :
    3 * aiG A = -Multiplicative.toAdd (chi n) ∧ 3 * ajG A = 2 * Multiplicative.toAdd (chi n) := by
  obtain ⟨h0, h1⟩ := sec_chi ⟨A, hA.1⟩
  have e0 : (secG (⟨A, hA.1⟩ : H)).left 1 = n := hA.2.1
  have e1 : (secG (⟨A, hA.1⟩ : H)).left fl = 1 := hA.2.2
  rw [e0] at h0
  rw [e1, map_one, toAdd_one] at h1
  rw [aiG_mk hA.1, ajG_mk hA.1]
  omega

lemma Lf_exists {n : G} (hn : n ∈ N) : ∃ A, Lf n A := by
  have hq : qG 1 = lam (qG n) := by
    rw [map_one, (MonoidHom.mem_ker.1 (N_le_ker hn)), map_one]
  obtain ⟨h, hh, hs⟩ := thm21b_uncond hq
  exact ⟨h, hh, by simp [sc0, hs, wk], by simp [sc1, hs, wk]⟩

/-- `n` has a lift worth `F^k` modulo `M₀`. -/
def LV (n : G) (k : ℤ) : Prop := ∃ A, Lf n A ∧ pq A = Fh ^ k

lemma LV_mul {a b : G} {k l : ℤ} (ha : LV a k) (hb : LV b l) : LV (a * b) (k + l) := by
  obtain ⟨A, hA, hA'⟩ := ha
  obtain ⟨B, hB, hB'⟩ := hb
  exact ⟨A * B, Lf_mul hA hB, by rw [map_mul, hA', hB', zpow_add]⟩

lemma LV_inv {a : G} {k : ℤ} (ha : LV a k) : LV a⁻¹ (-k) := by
  obtain ⟨A, hA, hA'⟩ := ha
  exact ⟨A⁻¹, Lf_inv hA, by rw [map_inv, hA', zpow_neg]⟩

lemma LV_conj {c a : G} {k : ℤ} (hc : c ∈ H) (ha : LV a k) :
    LV (sc0 c * a * (sc0 c)⁻¹) k := by
  obtain ⟨A, hA, hA'⟩ := ha
  refine ⟨c * A * c⁻¹, Lf_conj hc hA, ?_⟩
  rw [map_mul, map_mul, map_inv, hA', ((Fh_comm hc).zpow_left k).eq.symm, mul_inv_cancel_right]

lemma LV_congr {a b : G} {k : ℤ} (e : a = b) (ha : LV a k) : LV b k := e ▸ ha

/-- `[a b, w] = a [b, w] a⁻¹ [a, w]`, read through lifts. -/
lemma LV_comm_mul {a b w c : G} {k l : ℤ} (hc : c ∈ H) (hca : sc0 c = a)
    (hb : LV ⁅b, w⁆ k) (ha : LV ⁅a, w⁆ l) : LV ⁅a * b, w⁆ (k + l) := by
  have := LV_mul (LV_conj hc hb) ha
  rw [hca] at this
  exact LV_congr (by simp only [commutatorElement_def]; group) this

/-- `[r, a b] = [r, a] · a [r, b] a⁻¹`, read through lifts. -/
lemma LV_comm_mul' {g a b c : G} {k l : ℤ} (hc : c ∈ H) (hca : sc0 c = a)
    (ha : LV ⁅g, a⁆ k) (hb : LV ⁅g, b⁆ l) : LV ⁅g, a * b⁆ (k + l) := by
  have := LV_mul ha (LV_conj hc hb)
  rw [hca] at this
  exact LV_congr (by simp only [commutatorElement_def]; group) this

/-- `e = y x⁻¹ = (y, y⁻¹)` and `d = x⁻¹ y = (x, x⁻¹)`. -/
def eL : G := y * x⁻¹
def dL : G := x⁻¹ * y

lemma eL_mem : eL ∈ H := mul_mem y_mem_H (inv_mem x_mem_H)
lemma dL_mem : dL ∈ H := mul_mem (inv_mem x_mem_H) y_mem_H
lemma sc0_eL : sc0 eL = y := by simp [sc0, eL, secG_e, wk]
lemma sc0_dL : sc0 dL = x := by simp [sc0, dL, secG_d, wk]
lemma sc1_eL : sc1 eL = y⁻¹ := by simp [sc1, eL, secG_e, wk]
lemma sc1_dL : sc1 dL = x⁻¹ := by simp [sc1, dL, secG_d, wk]

lemma ab_eL : aiG eL = -1 ∧ ajG eL = 1 := by
  have := ab_of_eta (g := eL) (fY * fX⁻¹) (by simp [eL, eta_X, eta_Y])
  simpa [expX, expY] using this

lemma Lf_t : Lf p t := ⟨t_mem_H, by simp [sc0, secG_t, wk], by simp [sc1, secG_t, wk]⟩

/-- `[y, x⁻³] = (y p⁻¹ y⁻¹) p` lifts to `[e, t⁻¹]`, worth `F²`. -/
lemma LV_y_Wd : LV ⁅y, Wd⁆ 2 := by
  have hl := Lf_mul (Lf_conj eL_mem (Lf_inv Lf_t)) Lf_t
  rw [sc0_eL] at hl
  refine LV_congr (a := y * p⁻¹ * y⁻¹ * p) ?_ ⟨_, hl, ?_⟩
  · rw [Wd, p_eq]; simp only [commutatorElement_def]; group
  have e : eL * t⁻¹ * eL⁻¹ * t = ⁅eL, t⁻¹⁆ := by simp only [commutatorElement_def, inv_inv]
  rw [e, pq_comm_formula eL_mem (inv_mem t_mem_H), aiG_inv t_mem_H, ajG_inv t_mem_H, ab_eL.1,
    ab_eL.2, ab_t.1, ab_t.2]
  norm_num

lemma LV_one : LV 1 0 := ⟨1, Lf_one, by rw [map_one, zpow_zero]⟩

lemma LV_yi_Wd : LV ⁅y⁻¹, Wd⁆ (-2) := by
  have := LV_conj (inv_mem eL_mem) (LV_inv LV_y_Wd)
  rw [sc0_inv eL_mem, sc0_eL] at this
  exact LV_congr (by simp only [commutatorElement_def]; group) this

lemma LV_x_Wd : LV ⁅x, Wd⁆ 0 :=
  LV_congr (commutatorElement_eq_one_iff_commute.2 ((Commute.self_pow x 3).inv_right)).symm LV_one

lemma dLeLi_mem : dL * eL⁻¹ ∈ H := mul_mem dL_mem (inv_mem eL_mem)

lemma sc0_dLeLi : sc0 (dL * eL⁻¹) = x * y⁻¹ := by
  rw [sc0_mul dL_mem, sc0_inv eL_mem, sc0_dL, sc0_eL]

/-- `θ(U) = d e⁻¹ d = (U, U⁻¹)`, `U = x y⁻¹ x`. -/
def thU : G := dL * eL⁻¹ * dL

lemma thU_mem : thU ∈ H := mul_mem dLeLi_mem dL_mem

lemma sc0_thU : sc0 thU = U := by
  rw [thU, sc0_mul dLeLi_mem, sc0_dLeLi, sc0_dL]; rfl

lemma LV_xyi_Wd : LV ⁅x * y⁻¹, Wd⁆ (-2) := by
  simpa using LV_comm_mul dL_mem sc0_dL LV_yi_Wd LV_x_Wd

lemma LV_U_Wd : LV ⁅U, Wd⁆ (-2) := by
  simpa [U] using LV_comm_mul dLeLi_mem sc0_dLeLi LV_x_Wd LV_xyi_Wd

lemma LV_r_Wd : LV ⁅r, Wd⁆ (-4) := by
  have := LV_comm_mul thU_mem sc0_thU LV_U_Wd LV_U_Wd
  rw [r, pow_two]; convert this using 1; norm_num

lemma sc0_pow {g : G} (hg : g ∈ H) (n : ℕ) : sc0 (g ^ n) = sc0 g ^ n := by
  induction n with
  | zero => simp [sc0]
  | succ n ih => rw [pow_succ, sc0_mul (pow_mem hg n), ih, pow_succ]

/-- The lift `d⁻³ = (x⁻³, x³)` of `x⁻³`. -/
lemma Wd_lift : (dL ^ 3)⁻¹ ∈ H ∧ sc0 (dL ^ 3)⁻¹ = Wd := by
  refine ⟨inv_mem (pow_mem dL_mem 3), ?_⟩
  rw [sc0_inv (pow_mem dL_mem 3), sc0_pow dL_mem, sc0_dL]; rfl

lemma LV_r_Wdn (n : ℕ) : LV ⁅r, Wd ^ n⁆ (-4 * n) := by
  induction n with
  | zero => simpa using LV_one
  | succ n ih =>
    have hc : ((dL ^ 3)⁻¹) ^ n ∈ H := pow_mem Wd_lift.1 n
    have hca : sc0 (((dL ^ 3)⁻¹) ^ n) = Wd ^ n := by rw [sc0_pow Wd_lift.1, Wd_lift.2]
    have := LV_comm_mul' hc hca ih LV_r_Wd
    rw [pow_succ]; convert this using 1; push_cast; ring

/-- `θ(r) = θ(U)² = (r, r⁻¹)`. -/
lemma thr_mem : thU ^ 2 ∈ H := pow_mem thU_mem 2

lemma sc0_thr : sc0 (thU ^ 2) = r := by rw [sc0_pow thU_mem, sc0_thU]; rfl

lemma ab_thr : aiG (thU ^ 2) = -2 ∧ ajG (thU ^ 2) = 2 := by
  have := ab_of_eta (g := thU ^ 2) ((fX⁻¹ * fY * (fY * fX⁻¹)⁻¹ * (fX⁻¹ * fY)) ^ 2)
    (by simp [thU, dL, eL, eta_X, eta_Y])
  simpa [expX, expY] using this

/-- **The relation of signed area `−40`**: `F⁴⁰ ∈ M₀`. -/
theorem Fh_pow_40 : Fh ^ (40 : ℤ) = 1 := by
  obtain ⟨Mh, hM⟩ := Lf_exists Mel_mem
  have hab := Lf_ab hM
  rw [chi_Mel] at hab
  have h1 : LV ⁅r, Mel⁆ (-16) := by
    have hl := Lf_mul (Lf_conj thr_mem hM) (Lf_inv hM)
    rw [sc0_thr] at hl
    refine ⟨_, hl, ?_⟩
    rw [show thU ^ 2 * Mh * (thU ^ 2)⁻¹ * Mh⁻¹ = ⁅thU ^ 2, Mh⁆ from rfl,
      pq_comm_formula thr_mem hM.1, ab_thr.1, ab_thr.2]
    congr 1; omega
  have h2 : LV ⁅r, Wd ^ 6⁆ (-24) := by simpa using LV_r_Wdn 6
  have h3 := LV_mul h1 (LV_conj hM.1 h2)
  rw [hM.2.1] at h3
  have e : ⁅r, Mel⁆ * (Mel * ⁅r, Wd ^ 6⁆ * Mel⁻¹) = 1 := by
    have e1 : ⁅r, Mel⁆ * (Mel * ⁅r, Wd ^ 6⁆ * Mel⁻¹) = ⁅r, Mel * Wd ^ 6⁆ := by
      simp only [commutatorElement_def]; group
    have e2 : Mel * Wd ^ 6 = T3 := by rw [Mel, Wd]; group
    rw [e1, e2, commutatorElement_eq_one_iff_commute]
    exact commute_r_T3
  rw [e] at h3
  obtain ⟨A, hA, hA'⟩ := h3
  rw [Lf_unique hA Lf_one, map_one] at hA'
  rw [show (40 : ℤ) = -(-16 + -24) by norm_num, zpow_neg, ← hA', inv_one]

/-- **`F⁴ ∈ M₀`.** -/
theorem Fh_pow_4 : Fh ^ (4 : ℤ) = 1 := by
  rw [show (4 : ℤ) = 40 + 12 * (-3) by norm_num, zpow_add, zpow_mul, Fh_pow_40, Fh_pow_12,
    one_zpow, one_mul]

/-! ### `B₀ ≅ C₄` -/

/-- `K₀/M₀` is cyclic on `F`. -/
theorem K0_mod {k : G} (hk : k ∈ K0) : ∃ n : ℤ, pq k = Fh ^ n := by
  rw [K0_eq_commutator, Subgroup.commutator_def] at hk
  induction hk using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hg
    exact ⟨_, pq_comm_formula ha hb⟩
  | one => exact ⟨0, by rw [map_one, zpow_zero]⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨n, hn⟩ := iha
    obtain ⟨m, hm⟩ := ihb
    exact ⟨n + m, by rw [map_mul, hn, hm, zpow_add]⟩
  | inv a _ iha =>
    obtain ⟨n, hn⟩ := iha
    exact ⟨-n, by rw [map_inv, hn, zpow_neg]⟩

lemma pq_fc : pq fc = Fh := by
  have e : fc = ⁅x⁻¹, y⁻¹⁆ := by simp only [fc, commutatorElement_def, inv_inv]
  rw [e, pq_comm_formula (inv_mem x_mem_H) (inv_mem y_mem_H), aiG_inv x_mem_H, ajG_inv x_mem_H,
    aiG_inv y_mem_H, ajG_inv y_mem_H, aiG_x, ajG_x, aiG_y, ajG_y]
  norm_num

lemma M0_le_K0 : M0 ≤ K0 :=
  Subgroup.commutator_le.2 fun _ hh _ hk => mul_mem (conj_K0 hh hk) (inv_mem hk)

lemma M0_le_ker : M0 ≤ qHom.ker.map K0.subtype := by
  refine Subgroup.commutator_le.2 fun h hh k hk => ?_
  exact ⟨⟨_, mul_mem (conj_K0 hh hk) (inv_mem hk)⟩, B0_maps_onto_C4.1 h hh k hk, rfl⟩

lemma qHom_zpow_fc (n : ℤ) :
    qHom (⟨fc, fc_mem_K0⟩ ^ n) = Multiplicative.ofAdd (n : ZMod 4) := by
  rw [map_zpow, qHom_fc, ← ofAdd_zsmul, zsmul_one]

/-- **Theorem 3.2, step 1:** `ker q = [H, K₀]` (inside `K₀`). -/
theorem ker_qHom : qHom.ker = M0.subgroupOf K0 := by
  ext ⟨k, hk⟩
  simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro hq
    obtain ⟨n, hn⟩ := K0_mod hk
    have hm : k * (fc ^ n)⁻¹ ∈ M0 := by
      rw [← QuotientGroup.eq_one_iff (N := M0)]
      change pq (k * (fc ^ n)⁻¹) = 1
      rw [map_mul, map_inv, map_zpow, pq_fc, hn, mul_inv_cancel]
    obtain ⟨⟨m, hmK⟩, hm1, hm2⟩ := M0_le_ker hm
    have e : (⟨m, hmK⟩ : K0) = ⟨k, hk⟩ * (⟨fc, fc_mem_K0⟩ ^ n)⁻¹ :=
      Subtype.ext (by simpa using hm2)
    rw [SetLike.mem_coe, MonoidHom.mem_ker, e, map_mul, map_inv, hq, one_mul, inv_eq_one,
      qHom_zpow_fc] at hm1
    have h4 : (4 : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n 4).1 (by simpa using hm1)
    obtain ⟨c, rfl⟩ := h4
    rw [← QuotientGroup.eq_one_iff (N := M0)]
    change pq k = 1
    rw [hn, zpow_mul, Fh_pow_4, one_zpow]
  · intro hm
    obtain ⟨⟨m, hmK⟩, hm1, hm2⟩ := M0_le_ker hm
    simp only [Subgroup.coe_subtype] at hm2
    subst hm2
    exact hm1

lemma qHom_surjective : Function.Surjective qHom := by
  intro c
  refine ⟨⟨fc, fc_mem_K0⟩ ^ ((Multiplicative.toAdd c).val : ℤ), ?_⟩
  rw [qHom_zpow_fc]
  simp

/-- **Theorem 3.2, step 1:** `B₀ = K₀/[H, K₀] ≅ C₄`. -/
noncomputable def B0_equiv : K0 ⧸ M0.subgroupOf K0 ≃* Multiplicative (ZMod 4) :=
  (QuotientGroup.quotientMulEquivOfEq ker_qHom.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective qHom qHom_surjective)

/-- `B₀ ≅ C₄` sends `f` to the generator. -/
theorem B0_equiv_fc :
    B0_equiv (QuotientGroup.mk ⟨fc, fc_mem_K0⟩) = Multiplicative.ofAdd 1 := qHom_fc

end Kol.GS
