import KolakoskiCore.GroupStructureB0

/-!
# group-structure, Theorem 3.2 step 2: the involution `J`, `μ` and `θ`

The note (step 2 of Theorem 3.2): let `J` complement every bit. Then `JAJ = A⁻¹`, `JBJ = B⁻¹`,
`JsJ = s`, so conjugation by `sJ` inverts `x` and `y`; hence `μ : x ↦ x⁻¹, y ↦ y⁻¹` is an
automorphism of `H`, and `θ(h) = (h, μ(h))` is a homomorphism `H → L₀`.

* `iotaF`: `A ↦ A⁻¹`, `B ↦ B⁻¹` on words; `ev_iota`: at every level it is conjugation by some
  `J_n` (the bit complement), so it preserves `R` and induces `Jg : G →* G`.
* `muG = conj s ∘ Jg`, with `muG x = x⁻¹`, `muG y = y⁻¹`, `muG (muG g) = g`, `ab (muG h) = −ab h`.
* `theta : H →* G` with `secG (theta h) = (h, muG h)` and `theta h ∈ L₀`.
* `iota1 : K0 →* G` with `secG (iota1 k) = (1, k)`, `iota1 k ∈ K₀`.
-/

namespace Kol.GS

open BinaryTreeAut Kol.MC Kol.MJ
open scoped commutatorElement

/-! ### `J` -/

/-- `A ↦ A⁻¹`, `B ↦ B⁻¹` on words. -/
def iotaF : F →* F := FreeGroup.lift fun c => (FreeGroup.of c)⁻¹

lemma iotaF_of (c : Bool) : iotaF (FreeGroup.of c) = (FreeGroup.of c)⁻¹ :=
  FreeGroup.lift_apply_of

lemma iotaF_iotaF (w : F) : iotaF (iotaF w) = w := by
  have : iotaF.comp iotaF = MonoidHom.id F :=
    FreeGroup.ext_hom _ _ fun c => by simp [iotaF_of]
  exact DFunLike.congr_fun this w

section Swap

variable {D : Type*} [Group D]

/-- Conjugation by the pure root flip swaps the sections. -/
lemma swap_conj (L R : D) (c : C2) : wk 1 1 fl * wk L R c * (wk 1 1 fl)⁻¹ = wk R L c := by
  rcases C2_cases c with rfl | rfl
  · rw [wk_inv_fl, wk_mul_fl, mul_one, wk_mul_fl, fl_mul_fl]; simp
  · rw [wk_inv_fl, wk_mul_fl, fl_mul_fl, wk_mul_one]; simp

lemma conj_wk_diag (J L R : D) (c : C2) :
    wk J J 1 * wk L R c * (wk J J 1)⁻¹ = wk (J * L * J⁻¹) (J * R * J⁻¹) c := by
  rcases C2_cases c with rfl | rfl
  · rw [wk_inv_one, wk_mul_one, wk_mul_one]
  · rw [wk_inv_one, wk_mul_one, wk_mul_fl, mul_one]

end Swap

/-- `ψ(ι w)` is `ι` applied to the sections of `ψ(w)`, swapped. -/
lemma psiW_iota (w : F) :
    psiW (iotaF w) = wk 1 1 fl * wmap iotaF (psiW w) * (wk 1 1 fl)⁻¹ := by
  have : psiW.comp iotaF = (MulAut.conj (wk 1 1 fl : RegularWreathProduct F C2)).toMonoidHom.comp
      ((wmap iotaF).comp psiW) := FreeGroup.ext_hom _ _ fun c => by
    simp only [MonoidHom.comp_apply, iotaF_of, map_inv, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, psiW, FreeGroup.lift_apply_of, wmap_wk, map_pow, wk_inv_fl]
    rw [show wk (1 : F)⁻¹ 1⁻¹ fl = (wk 1 1 fl)⁻¹ from (wk_inv_fl 1 1).symm, swap_conj, inv_pow,
      inv_pow]
  exact DFunLike.congr_fun this w

/-- At every level `ι` is an inner automorphism (conjugation by the bit complement). -/
lemma ev_iota (n : ℕ) : ∃ J : BinaryTreeAut n, ∀ w, ev n (iotaF w) = J * ev n w * J⁻¹ := by
  induction n with
  | zero => exact ⟨1, fun _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨J, hJ⟩ := ih
    refine ⟨(wk 1 1 fl * wk J J 1 : RegularWreathProduct (BinaryTreeAut n) C2), fun w => ?_⟩
    have key : ∀ a : RegularWreathProduct F C2,
        wmap (ev n) (wk 1 1 fl * wmap iotaF a * (wk 1 1 fl)⁻¹) =
          (wk 1 1 fl * wk J J 1) * wmap (ev n) a * (wk 1 1 fl * wk J J 1)⁻¹ := by
      intro a
      obtain ⟨L, R, c, rfl⟩ : ∃ L R c, a = wk L R c := ⟨_, _, _, (wk_eta _).symm⟩
      simp only [map_mul, map_inv, wmap_wk, map_one, hJ]
      rw [← conj_wk_diag, mul_inv_rev]
      group
    show (ev (n + 1) (iotaF w) : RegularWreathProduct (BinaryTreeAut n) C2) =
      (wk 1 1 fl * wk J J 1) * (ev (n + 1) w : RegularWreathProduct (BinaryTreeAut n) C2) *
        (wk 1 1 fl * wk J J 1)⁻¹
    rw [ev_succ_apply, ev_succ_apply, psiW_iota]
    exact key _

lemma iotaF_R {w : F} (hw : w ∈ R) : iotaF w ∈ R := by
  rw [mem_R] at hw ⊢
  intro n
  obtain ⟨J, hJ⟩ := ev_iota n
  rw [hJ, hw n, mul_one, mul_inv_cancel]

/-- The automorphism of `G` induced by `A ↦ A⁻¹`, `B ↦ B⁻¹` (conjugation by `J`). -/
def Jg : G →* G := QuotientGroup.map R R iotaF fun _ hw => iotaF_R hw

lemma Jg_mk (w : F) : Jg (w : G) = (iotaF w : G) := rfl

lemma Jg_Jg (g : G) : Jg (Jg g) = g := by
  induction g using QuotientGroup.induction_on with
  | H w => rw [Jg_mk, Jg_mk, iotaF_iotaF]

lemma Jg_A : Jg gA = gA⁻¹ := by
  show Jg ((FreeGroup.of false : F) : G) = _; rw [Jg_mk, iotaF_of]; rfl
lemma Jg_B : Jg gB = gB⁻¹ := by
  show Jg ((FreeGroup.of true : F) : G) = _; rw [Jg_mk, iotaF_of]; rfl

lemma Jg_s : Jg s = s := by
  have e : Jg s = s⁻¹ := by rw [s, map_mul, map_mul, map_inv, Jg_A, Jg_B]; group
  rw [e, s_inv]

/-! ### `μ` -/

/-- `μ = conj s ∘ J`: `x ↦ x⁻¹`, `y ↦ y⁻¹`. -/
def muG : G →* G := (MulAut.conj s).toMonoidHom.comp Jg

lemma muG_apply (g : G) : muG g = s * Jg g * s := by
  simp [muG, s_inv]

lemma muG_x : muG x = x⁻¹ := by
  have hx : x = s * gA := by rw [A_eq, ← mul_assoc, s_sq, one_mul]
  rw [muG_apply, hx, map_mul, Jg_s, Jg_A, mul_inv_rev, s_inv, ← mul_assoc, s_sq, one_mul]

lemma muG_s : muG s = s := by rw [muG_apply, Jg_s, s_sq, one_mul]

lemma muG_y : muG y = y⁻¹ := by
  rw [y, map_mul, map_mul, muG_s, muG_x, mul_inv_rev, mul_inv_rev, s_inv, mul_assoc]

lemma muG_muG (g : G) : muG (muG g) = g := by
  rw [muG_apply, muG_apply, map_mul, map_mul, Jg_s, Jg_Jg]
  simp only [← mul_assoc, s_sq, one_mul]
  rw [mul_assoc, s_sq, mul_one]

lemma muG_eta (w : F) : muG (eta w) = eta (iotaF w) := by
  have : muG.comp eta = eta.comp iotaF := FreeGroup.ext_hom _ _ fun c => by
    cases c
    · simp only [MonoidHom.comp_apply, iotaF_of, map_inv, eta, FreeGroup.lift_apply_of,
        Bool.false_eq_true, ↓reduceIte, muG_x]
    · simp only [MonoidHom.comp_apply, iotaF_of, map_inv, eta, FreeGroup.lift_apply_of,
        ↓reduceIte, muG_y]
  exact DFunLike.congr_fun this w

lemma muG_mem {h : G} (hh : h ∈ H) : muG h ∈ H := by
  obtain ⟨w, rfl⟩ := eta_range hh
  rw [muG_eta]; exact eta_mem_H _

lemma expX_iotaF (w : F) :
    Multiplicative.toAdd (expX (iotaF w)) = -Multiplicative.toAdd (expX w) := by
  have : expX.comp iotaF = (expX)⁻¹ := FreeGroup.ext_hom _ _ fun c => by
    cases c <;> simp [expX, iotaF_of]
  rw [show expX (iotaF w) = (expX)⁻¹ w from DFunLike.congr_fun this w]
  simp

lemma expY_iotaF (w : F) :
    Multiplicative.toAdd (expY (iotaF w)) = -Multiplicative.toAdd (expY w) := by
  have : expY.comp iotaF = (expY)⁻¹ := FreeGroup.ext_hom _ _ fun c => by
    cases c <;> simp [expY, iotaF_of]
  rw [show expY (iotaF w) = (expY)⁻¹ w from DFunLike.congr_fun this w]
  simp

/-- `ab ∘ μ = −ab` on `H`. -/
lemma ab_mu {h : G} (hh : h ∈ H) : aiG (muG h) = -aiG h ∧ ajG (muG h) = -ajG h := by
  obtain ⟨w, rfl⟩ := eta_range hh
  rw [muG_eta, aiG_eta, ajG_eta, aiG_eta, ajG_eta, expX_iotaF, expY_iotaF]
  exact ⟨rfl, rfl⟩

/-! ### `θ(h) = (h, μ h)` -/

lemma theta_exists {h : G} (hh : h ∈ H) : ∃ g, secG g = wk h (muG h) 1 := by
  rw [H_eq_closure] at hh
  induction hh using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact ⟨dL, by rw [muG_x]; exact secG_d⟩
    · exact ⟨eL, by rw [muG_y]; exact secG_e⟩
  | one => exact ⟨1, by rw [map_one, map_one, wk_one]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨g, hg⟩ := ha
    obtain ⟨g', hg'⟩ := hb
    exact ⟨g * g', by rw [map_mul, hg, hg', wk_mul_one, map_mul]⟩
  | inv a _ ha =>
    obtain ⟨g, hg⟩ := ha
    exact ⟨g⁻¹, by rw [map_inv, hg, wk_inv_one, map_inv]⟩

/-- `θ(h)`: the element with sections `(h, μ h)`. -/
noncomputable def thetaF (h : H) : G := Classical.choose (theta_exists h.2)

lemma secG_thetaF (h : H) : secG (thetaF h) = wk (h : G) (muG h) 1 :=
  Classical.choose_spec (theta_exists h.2)

/-- **`θ : H → G`, `h ↦ (h, μ h)`**, a homomorphism. -/
noncomputable def theta : H →* G where
  toFun := thetaF
  map_one' := secG_injective (by rw [secG_thetaF, map_one]; simp [wk_one])
  map_mul' a b := secG_injective (by
    rw [map_mul, secG_thetaF, secG_thetaF, secG_thetaF, wk_mul_one]; simp)

lemma secG_theta (h : H) : secG (theta h) = wk (h : G) (muG h) 1 := secG_thetaF h

lemma theta_mem_H (h : H) : theta h ∈ H := by
  rw [mem_H_iff, secG_theta]; rfl

lemma sc0_theta (h : H) : sc0 (theta h) = h := by simp [sc0, secG_theta, wk]
lemma sc1_theta (h : H) : sc1 (theta h) = muG h := by simp [sc1, secG_theta, wk]

lemma abH_eq {a : H} : abH a = (Multiplicative.ofAdd (ai a), Multiplicative.ofAdd (aj a)) := rfl

lemma theta_mem_L0 (h : H) : theta h ∈ L0 := by
  have hm := muG_mem h.2
  refine cor31_L0_of_sec h ⟨muG h, hm⟩ (secG_theta h) ?_
  have e := ab_mu h.2
  rw [aiG_mk h.2, ajG_mk h.2, aiG_mk hm, ajG_mk hm] at e
  rw [abH_eq, abH_eq, e.1, e.2]; rfl

/-! ### `ι₁(k) = (1, k)` on `K₀` -/

lemma iota1_exists {k : G} (hk : k ∈ K0) : ∃ g ∈ K0, secG g = wk 1 k 1 := by
  obtain ⟨g, hgK, hg⟩ := K0_prod (one_mem K0) hk
  exact ⟨g, hgK, hg⟩

end Kol.GS
