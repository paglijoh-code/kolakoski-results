/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.GroupStructureBranch

/-!
# group-structure §4: the representations `σ_n`

The note's induced pair `I(S, X)`, (6), is the representation `ind ρ` of `G` obtained from a
representation `ρ` through the section map: `(L, R) ↦ diag(ρ L, ρ R)` and
`(L, R)·flip ↦ [[0, ρ L], [ρ R, 0]]` (`blk`). Indeed `s = (1, 1)·flip` gives `S′ = [[0, I], [I, 0]]`
and `x = (A, B) = (s x, s x²)` gives `X′ = diag(S X, S X²)`.

The start `(S₃, X₃)` is `ind ε` for the character `ε = (−1)^χ`, since `ε(A) = −1`, `ε(B) = 1`.
So `σ_{m+2} = sig (m+1)`, where `sig 0 = ε` and `sig (m+1) = ind (sig m)`, on `ℝ^{Idx m}`,
`|Idx m| = 2^m`.

Results (Theorem 4.1 in full):
* `sig` is a representation of `G` by orthogonal matrices (`sig_transpose`, `sig_orthogonal`),
  satisfying (6) (`sig_s`, `sig_x`, `sig_one_x`), of dimension `2^m` (`card_Idx`);
* `sig_p_ne_one`: `σ_n(p) ≠ I` for every `n ≥ 3`, via `ker σ_{n+1} ≤ ker σ_n` (`sig_ker_mono`);
* **`sig_absIrr`**: for `n ≥ 3`, every complex matrix commuting with `σ_n(G)` is scalar
  (absolute irreducibility). This is the note's step 4. Its input, that `t = (p, 1)` would force
  `σ_n(p) = I`, is closed by `sig_p_ne_one` instead of by the note's step 3;
* **`permMat_eq_piV`** (step 1): the matrix of the permutation action of `G` (`levG`,
  `SHG.act`) on `V_{m+1}` in the basis `δ_{w·1} − δ_{w·0}` is `piV m` (`piV 0 = η`,
  `piV (m + 1) = I (piV m)`);
* **`V_equiv`** (step 2 and the induction): `V_n ≅ σ_n ⊕ σ_n` for `n ≥ 3`;
* inequivalence of the `σ_n`: their dimensions `2^{n−2}` differ (`card_Idx`);
* **`lap_charpoly`** (Remark 4.2): the operator `¼((I − A)ᵀ(I − A) + (I − B)ᵀ(I − B))` on `V_n`
  has characteristic polynomial the square of that on `σ_n`.
-/

namespace Kol.GS

open Matrix BinaryTreeAut
open scoped ComplexOrder

/-! ### The induced representation -/

section Ind

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- The block matrix of a wreath element. -/
def blk (ρ : G →* Matrix ι ι R) (a : RegularWreathProduct G C2) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  if a.right = 1 then fromBlocks (ρ (a.left 1)) 0 0 (ρ (a.left fl))
  else fromBlocks 0 (ρ (a.left 1)) (ρ (a.left fl)) 0

lemma blk_one (ρ : G →* Matrix ι ι R) (L M : G) :
    blk ρ (wk L M 1) = fromBlocks (ρ L) 0 0 (ρ M) := by
  simp [blk, wk]

lemma blk_fl (ρ : G →* Matrix ι ι R) (L M : G) :
    blk ρ (wk L M fl) = fromBlocks 0 (ρ L) (ρ M) 0 := by
  simp [blk, wk]

lemma blk_mul (ρ : G →* Matrix ι ι R) (a b : RegularWreathProduct G C2) :
    blk ρ (a * b) = blk ρ a * blk ρ b := by
  rw [← wk_eta a, ← wk_eta b]
  generalize a.left 1 = L; generalize a.left fl = M
  generalize b.left 1 = L'; generalize b.left fl = M'
  rcases C2_cases a.right with ha | ha <;> rcases C2_cases b.right with hb | hb <;>
    rw [ha, hb]
  · rw [wk_mul_one, blk_one, blk_one, blk_one, fromBlocks_multiply]; simp
  · rw [wk_mul_one, blk_fl, blk_one, blk_fl, fromBlocks_multiply]; simp
  · rw [wk_mul_fl, mul_one, blk_fl, blk_fl, blk_one, fromBlocks_multiply]; simp
  · rw [wk_mul_fl, fl_mul_fl, blk_one, blk_fl, blk_fl, fromBlocks_multiply]; simp

/-- The induced representation `I ρ` of (6). -/
def ind (ρ : G →* Matrix ι ι R) : G →* Matrix (ι ⊕ ι) (ι ⊕ ι) R where
  toFun g := blk ρ (secG g)
  map_one' := by rw [map_one, wk_one, blk_one, map_one, fromBlocks_one]
  map_mul' a b := by rw [map_mul, blk_mul]

lemma ind_apply (ρ : G →* Matrix ι ι R) (g : G) : ind ρ g = blk ρ (secG g) := rfl

lemma ind_of_sec (ρ : G →* Matrix ι ι R) {g L M : G} (h : secG g = wk L M 1) :
    ind ρ g = fromBlocks (ρ L) 0 0 (ρ M) := by
  rw [ind_apply, h, blk_one]

lemma ind_s (ρ : G →* Matrix ι ι R) : ind ρ s = fromBlocks 0 1 1 0 := by
  rw [ind_apply, secG_s, blk_fl, map_one]

lemma ind_x (ρ : G →* Matrix ι ι R) :
    ind ρ x = fromBlocks (ρ s * ρ x) 0 0 (ρ s * ρ x ^ 2) := by
  rw [ind_of_sec ρ secG_x, A_eq, B_eq, map_mul, map_mul, map_pow]

/-- Transposes: if `ρ(g)ᵀ = ρ(g⁻¹)`, the same holds for `I ρ`. -/
lemma ind_transpose (ρ : G →* Matrix ι ι R) (hT : ∀ g, (ρ g)ᵀ = ρ g⁻¹) (g : G) :
    (ind ρ g)ᵀ = ind ρ g⁻¹ := by
  rw [ind_apply, ind_apply, map_inv, ← wk_eta (secG g)]
  generalize (secG g).left 1 = L; generalize (secG g).left fl = M
  rcases C2_cases (secG g).right with h | h <;> rw [h]
  · rw [wk_inv_one, blk_one, blk_one, fromBlocks_transpose, hT, hT]; simp
  · rw [wk_inv_fl, blk_fl, blk_fl, fromBlocks_transpose, hT, hT]; simp

lemma ind_eq_one [Nonempty ι] [Nontrivial R] (ρ : G →* Matrix ι ι R) {g : G}
    (h : ind ρ g = 1) : g ∈ H ∧ ρ ((secG g).left 1) = 1 ∧ ρ ((secG g).left fl) = 1 := by
  rw [ind_apply, ← wk_eta (secG g)] at h
  rcases C2_cases (secG g).right with hr | hr
  · rw [hr, blk_one, ← fromBlocks_one, fromBlocks_inj] at h
    exact ⟨mem_H_iff.2 hr, h.1, h.2.2.2⟩
  · rw [hr, blk_fl, ← fromBlocks_one, fromBlocks_inj] at h
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := congrFun (congrFun h.1 i) i
    simp at this

end Ind

/-! ### Complexification -/

section Cx

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The complexification of a real representation. -/
noncomputable def cx (ρ : G →* Matrix ι ι ℝ) : G →* Matrix ι ι ℂ :=
  (RingHom.mapMatrix (algebraMap ℝ ℂ)).toMonoidHom.comp ρ

lemma cx_apply (ρ : G →* Matrix ι ι ℝ) (g : G) : cx ρ g = (ρ g).map (algebraMap ℝ ℂ) := rfl

lemma cx_ind (ρ : G →* Matrix ι ι ℝ) : cx (ind ρ) = ind (cx ρ) := by
  refine MonoidHom.ext fun g => ?_
  rw [cx_apply, ind_apply, ind_apply, blk, blk]
  split_ifs <;> simp [fromBlocks_map, cx_apply]

lemma cx_conjTranspose (ρ : G →* Matrix ι ι ℝ) (hT : ∀ g, (ρ g)ᵀ = ρ g⁻¹) (g : G) :
    (cx ρ g)ᴴ = cx ρ g⁻¹ := by
  rw [cx_apply, cx_apply, ← hT]
  ext i j
  simp [conjTranspose_apply]

lemma cx_ne_one (ρ : G →* Matrix ι ι ℝ) {g : G} (h : ρ g ≠ 1) : cx ρ g ≠ 1 := by
  intro h'
  apply h
  apply Matrix.map_injective (algebraMap ℝ ℂ).injective
  show (ρ g).map _ = (1 : Matrix ι ι ℝ).map _
  rw [← cx_apply, h']; simp

end Cx

/-! ### Absolute irreducibility of an induced representation -/

/-- Every complex matrix commuting with the image of `τ` is scalar. -/
def AbsIrr {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : G →* Matrix ι ι ℂ) : Prop :=
  ∀ M : Matrix ι ι ℂ, (∀ g, M * τ g = τ g * M) → ∃ c : ℂ, M = c • 1

lemma pair_exists (g : G) : ∃ g', qG g' = lam (qG g) := qG_surjective _

lemma pair_exists' (g' : G) : ∃ g, qG g' = lam (qG g) := by
  obtain ⟨g, hg⟩ := qG_surjective (lam (qG g'))
  exact ⟨g, by rw [hg, lam_lam]⟩

/-- The note's step 4: if `τ` is unitary, absolutely irreducible and `τ(p) ≠ I`, then `I τ` is
absolutely irreducible. -/
theorem ind_absIrr {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : G →* Matrix ι ι ℂ)
    (hU : ∀ g, (τ g)ᴴ = τ g⁻¹) (hI : AbsIrr τ) (hp : τ p ≠ 1) : AbsIrr (ind τ) := by
  intro M hM
  rw [← fromBlocks_toBlocks M] at hM ⊢
  set a := M.toBlocks₁₁; set b := M.toBlocks₁₂
  set c := M.toBlocks₂₁; set d := M.toBlocks₂₂
  -- the root flip
  have hs := hM s
  rw [ind_s, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at hs
  simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero, Matrix.zero_mul,
    Matrix.one_mul] at hs
  obtain ⟨hbc, had, -, -⟩ := hs
  -- elements of `H`
  have hH : ∀ g g', qG g' = lam (qG g) → a * τ g = τ g * a ∧ b * τ g' = τ g * b := by
    intro g g' hq
    obtain ⟨h, -, hh⟩ := thm21b_uncond hq
    have := hM h
    rw [ind_of_sec τ hh, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at this
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at this
    exact ⟨this.1, this.2.1⟩
  -- the diagonal block is scalar
  obtain ⟨c1, hc1⟩ := hI a fun g => by
    obtain ⟨g', hg'⟩ := pair_exists g
    exact (hH g g' hg').1
  -- the off-diagonal block vanishes
  have hb : ∀ g g', qG g' = lam (qG g) → b * τ g' = τ g * b := fun g g' h => (hH g g' h).2
  have hbs : ∀ g g', qG g' = lam (qG g) → bᴴ * τ g = τ g' * bᴴ := by
    intro g g' hq
    have := congrArg conjTranspose (hb g⁻¹ g'⁻¹ (by rw [map_inv, map_inv, hq, map_inv]))
    rw [conjTranspose_mul, conjTranspose_mul, hU, hU, inv_inv, inv_inv] at this
    exact this.symm
  obtain ⟨c2, hc2⟩ := hI (bᴴ * b) fun g' => by
    obtain ⟨g, hg⟩ := pair_exists' g'
    rw [Matrix.mul_assoc, hb g g' hg, ← Matrix.mul_assoc, hbs g g' hg, Matrix.mul_assoc]
  have hb0 : b = 0 := by
    by_cases h2 : c2 = 0
    · rw [h2, zero_smul] at hc2
      exact conjTranspose_mul_self_eq_zero.1 hc2
    · exfalso
      have hl : (c2⁻¹ • bᴴ) * b = 1 := by
        rw [Matrix.smul_mul, hc2, smul_smul, inv_mul_cancel₀ h2, one_smul]
      have hr : b * (c2⁻¹ • bᴴ) = 1 := mul_eq_one_comm.1 hl
      -- `t = (p, 1)`
      have ht := hM t
      rw [ind_of_sec τ secG_t, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at ht
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, map_one,
        Matrix.mul_one] at ht
      apply hp
      have e : b = τ p * b := ht.2.1
      calc τ p = τ p * (b * (c2⁻¹ • bᴴ)) := by rw [hr, Matrix.mul_one]
        _ = (τ p * b) * (c2⁻¹ • bᴴ) := by rw [Matrix.mul_assoc]
        _ = 1 := by rw [← e, hr]
  refine ⟨c1, ?_⟩
  rw [← hbc, hb0, ← had, hc1, ← fromBlocks_one, fromBlocks_smul, smul_zero]

/-! ### The tower `σ_n` -/

/-- Index type: `Idx 0 = Unit`, `Idx (m + 1) = Idx m ⊕ Idx m`. -/
def Idx : ℕ → Type
  | 0 => Unit
  | m + 1 => Idx m ⊕ Idx m

instance instFintypeIdx : ∀ m, Fintype (Idx m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m + 1 => by letI := instFintypeIdx m; exact inferInstanceAs (Fintype (Idx m ⊕ Idx m))

instance instDecEqIdx : ∀ m, DecidableEq (Idx m)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | m + 1 => by letI := instDecEqIdx m; exact inferInstanceAs (DecidableEq (Idx m ⊕ Idx m))

instance instNonemptyIdx : ∀ m, Nonempty (Idx m)
  | 0 => inferInstanceAs (Nonempty Unit)
  | m + 1 => by let := instNonemptyIdx m; exact inferInstanceAs (Nonempty (Idx m ⊕ Idx m))

/-- `dim σ_{m+2} = 2^m`. -/
theorem card_Idx (m : ℕ) : Fintype.card (Idx m) = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Fintype.card (Idx m ⊕ Idx m) = _
    rw [Fintype.card_sum, ih, pow_succ, mul_two]

/-- `ε = (−1)^χ` as a real number. -/
noncomputable def epsR : G →* ℝ where
  toFun g := (-1 : ℝ) ^ (Multiplicative.toAdd (chi g))
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul, toAdd_mul, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]

lemma epsR_apply (g : G) : epsR g = (-1 : ℝ) ^ (Multiplicative.toAdd (chi g)) := rfl

lemma epsR_eq_one {g : G} : epsR g = 1 ↔ Even (Multiplicative.toAdd (chi g)) := by
  rw [epsR_apply]
  rcases Int.even_or_odd (Multiplicative.toAdd (chi g)) with h | h
  · simp [h.neg_one_zpow, h]
  · rw [h.neg_one_zpow]
    simp only [show ¬ Even (Multiplicative.toAdd (chi g)) from Int.not_even_iff_odd.2 h,
      iff_false]
    norm_num

lemma epsR_inv (g : G) : epsR g⁻¹ = epsR g := by
  rw [epsR_apply, epsR_apply, map_inv, toAdd_inv, _root_.zpow_neg]
  rcases Int.even_or_odd (Multiplicative.toAdd (chi g)) with h | h
  · rw [h.neg_one_zpow, inv_one]
  · rw [h.neg_one_zpow]; norm_num

/-- The character `ε` as a `1 × 1` representation (the note's start, before inducing). -/
noncomputable def eps : G →* Matrix (Idx 0) (Idx 0) ℝ :=
  (Matrix.scalar Unit : ℝ →+* Matrix Unit Unit ℝ).toMonoidHom.comp epsR

/-- `sig m = σ_{m+2}`: `sig 0 = ε`, `sig (m + 1) = I (sig m)`. -/
noncomputable def sig : (m : ℕ) → (G →* Matrix (Idx m) (Idx m) ℝ)
  | 0 => eps
  | m + 1 => ind (sig m)

lemma sig_succ (m : ℕ) : sig (m + 1) = ind (sig m) := rfl

/-- `σ_n(g)ᵀ = σ_n(g⁻¹)`. -/
theorem sig_transpose : ∀ (m : ℕ) (g : G), (sig m g)ᵀ = sig m g⁻¹
  | 0, g => by
    ext i j
    change (scalar Unit (epsR g))ᵀ i j = scalar Unit (epsR g⁻¹) i j
    rw [epsR_inv]; rfl
  | m + 1, g => ind_transpose (sig m) (sig_transpose m) g

/-- **σ_n is orthogonal.** -/
theorem sig_orthogonal (m : ℕ) (g : G) : sig m g * (sig m g)ᵀ = 1 := by
  rw [sig_transpose, ← map_mul, mul_inv_cancel, map_one]

/-- (6): `S_{n+1} = [[0, I], [I, 0]]`. -/
theorem sig_s (m : ℕ) : sig (m + 1) s = fromBlocks 0 1 1 0 := ind_s _

/-- (6): `X_{n+1} = diag(S_n X_n, S_n X_n²)`. -/
theorem sig_x (m : ℕ) :
    sig (m + 1) x = fromBlocks (sig m s * sig m x) 0 0 (sig m s * sig m x ^ 2) := ind_x _

lemma sig_of_sec (m : ℕ) {g L M : G} (h : secG g = wk L M 1) :
    sig (m + 1) g = fromBlocks (sig m L) 0 0 (sig m M) := ind_of_sec (sig m) h

lemma sig_eq_one (m : ℕ) {g : G} (h : sig (m + 1) g = 1) :
    g ∈ H ∧ sig m ((secG g).left 1) = 1 ∧ sig m ((secG g).left fl) = 1 :=
  ind_eq_one (sig m) h

lemma eps_apply (g : G) : eps g = scalar Unit (epsR g) := rfl

lemma epsR_A : epsR gA = -1 := by rw [epsR_apply]; simp
lemma epsR_B : epsR gB = 1 := by rw [epsR_apply]; simp

/-- The start: `S₃ = [[0, 1], [1, 0]]`, `X₃ = diag(−1, 1)`. -/
theorem sig_one_x : sig 1 x = fromBlocks (-1) 0 0 1 := by
  rw [sig_of_sec 0 secG_x]
  change fromBlocks (eps gA) 0 0 (eps gB) = _
  rw [eps_apply, eps_apply, epsR_A, epsR_B, map_neg, map_one]
  rfl

/-! ### `σ_n(p) ≠ I` -/

lemma even_chi_of_eps_sec {g : G} (hg : g ∈ H) (h0 : epsR ((secG g).left 1) = 1)
    (h1 : epsR ((secG g).left fl) = 1) : Even (Multiplicative.toAdd (chi g)) := by
  rw [epsR_eq_one] at h0 h1
  have hs := sec_chi ⟨g, hg⟩
  have hc := chi_H ⟨g, hg⟩
  simp only at hs hc
  rw [hs.1] at h0; rw [hs.2] at h1; rw [hc]
  obtain ⟨u, hu⟩ := h0; obtain ⟨v, hv⟩ := h1
  exact ⟨u - aj ⟨g, hg⟩ + v - ai ⟨g, hg⟩, by omega⟩

lemma eps_eq_one_iff (g : G) : eps g = 1 ↔ epsR g = 1 := by
  constructor
  · intro h
    have := congrFun (congrFun h ()) ()
    change (scalar Unit (epsR g)) () () = (1 : Matrix Unit Unit ℝ) () () at this
    simpa using this
  · intro h; rw [eps_apply, h, map_one]; rfl

lemma sig_one_eq_one {g : G} (h : sig 1 g = 1) : epsR g = 1 := by
  obtain ⟨hg, e0, e1⟩ := sig_eq_one 0 h
  rw [show sig 0 = eps from rfl, eps_eq_one_iff] at e0 e1
  exact epsR_eq_one.2 (even_chi_of_eps_sec hg e0 e1)

/-- `ker σ_{n+1} ≤ ker σ_n` for `n ≥ 3`. -/
theorem sig_ker_mono : ∀ (m : ℕ) (g : G), sig (m + 2) g = 1 → sig (m + 1) g = 1
  | 0, g, h => by
    obtain ⟨hg, h0, h1⟩ := sig_eq_one 1 h
    rw [sig_of_sec 0 (secG_of_mem_H hg), show sig 0 = eps from rfl,
      (eps_eq_one_iff _).2 (sig_one_eq_one h0), (eps_eq_one_iff _).2 (sig_one_eq_one h1),
      fromBlocks_one]
    rfl
  | m + 1, g, h => by
    obtain ⟨hg, h0, h1⟩ := sig_eq_one (m + 2) h
    rw [sig_of_sec (m + 1) (secG_of_mem_H hg), sig_ker_mono m _ h0, sig_ker_mono m _ h1,
      fromBlocks_one]
    rfl

lemma secG_p : secG p = wk (gB ^ 3 * gA ^ 3) (gA ^ 3 * gB ^ 3) 1 := by
  rw [p, map_pow, map_mul, map_pow, secG_s, secG_x, wk_pow, wk_mul_fl]
  simp only [one_mul, mul_one]
  rw [pow_two, wk_mul_fl, fl_mul_fl]

lemma sig_one_p_ne : sig 1 p ≠ 1 := by
  intro h
  obtain ⟨-, h0, -⟩ := sig_eq_one 0 h
  rw [secG_p, show sig 0 = eps from rfl, eps_eq_one_iff, epsR_eq_one] at h0
  simp only [wk, ↓reduceIte, map_mul, map_pow, chi_A, chi_B, toAdd_mul, toAdd_pow,
    toAdd_ofAdd] at h0
  norm_num at h0

/-- `σ_n(p) ≠ I` for every `n ≥ 3`. -/
theorem sig_p_ne_one : ∀ m : ℕ, sig (m + 1) p ≠ 1
  | 0 => sig_one_p_ne
  | m + 1 => fun h => sig_p_ne_one m (sig_ker_mono m p h)

/-! ### Absolute irreducibility -/

/-- The complexified `σ_n`, built by the same recursion. -/
noncomputable def sigC : (m : ℕ) → (G →* Matrix (Idx m) (Idx m) ℂ)
  | 0 => cx eps
  | m + 1 => ind (sigC m)

lemma blk_map {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℝ)
    (a : RegularWreathProduct G C2) : (blk ρ a).map (algebraMap ℝ ℂ) = blk (cx ρ) a := by
  rw [blk, blk]
  split_ifs <;> simp [fromBlocks_map, cx_apply]

lemma sigC_eq : ∀ (m : ℕ), sigC m = cx (sig m)
  | 0 => rfl
  | m + 1 => by
    refine MonoidHom.ext fun g => ?_
    show blk (sigC m) (secG g) = (blk (sig m) (secG g)).map (algebraMap ℝ ℂ)
    rw [blk_map, sigC_eq m]

lemma sigC_unitary (m : ℕ) (g : G) : (sigC m g)ᴴ = sigC m g⁻¹ := by
  rw [sigC_eq]; exact cx_conjTranspose (sig m) (sig_transpose m) g

lemma sigC_p_ne_one (m : ℕ) : sigC (m + 1) p ≠ 1 := by
  rw [sigC_eq]; exact cx_ne_one _ (sig_p_ne_one m)

/-- The base case of step 4: `I τ` for a character `τ` with `τ(A) = −1`, `τ(B) = 1`. -/
lemma ind_absIrr_base (τ : G →* Matrix Unit Unit ℂ) (hA : τ gA = -1) (hB : τ gB = 1) :
    AbsIrr (ind τ) := by
  intro M hM
  rw [← fromBlocks_toBlocks M] at hM ⊢
  set a := M.toBlocks₁₁; set b := M.toBlocks₁₂
  set c := M.toBlocks₂₁; set d := M.toBlocks₂₂
  have hs := hM s
  rw [ind_s, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at hs
  simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero, Matrix.zero_mul,
    Matrix.one_mul] at hs
  obtain ⟨hbc, had, -, -⟩ := hs
  have hx := hM x
  rw [ind_of_sec τ secG_x, hA, hB, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj] at hx
  simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul] at hx
  have hb : b = 0 := by
    ext i j
    have := congrFun (congrFun hx.2.1 i) j
    simp only [Matrix.neg_apply] at this
    simp only [Matrix.zero_apply]
    linear_combination this / 2
  refine ⟨a () (), ?_⟩
  rw [← hbc, hb, ← had, ← fromBlocks_one, fromBlocks_smul, smul_zero]
  congr 1 <;> ext i j <;> cases i <;> cases j <;> simp

lemma cx_eps_A : cx eps gA = -1 := by
  ext i j; cases i; cases j
  change ((scalar Unit (epsR gA)).map (algebraMap ℝ ℂ) : Matrix Unit Unit ℂ) () () =
    (-1 : Matrix Unit Unit ℂ) () ()
  rw [epsR_A]; simp
lemma cx_eps_B : cx eps gB = 1 := by
  ext i j; cases i; cases j
  change ((scalar Unit (epsR gB)).map (algebraMap ℝ ℂ) : Matrix Unit Unit ℂ) () () =
    (1 : Matrix Unit Unit ℂ) () ()
  rw [epsR_B]; simp

/-- **Theorem 4.1, absolute irreducibility.** For every `n ≥ 3`, a complex matrix commuting
with `σ_n(G)` is scalar. (`sigC (m + 1)` is `σ_{m+3}`.) -/
theorem sig_absIrr : ∀ m : ℕ, AbsIrr (sigC (m + 1))
  | 0 => ind_absIrr_base (cx eps) cx_eps_A cx_eps_B
  | m + 1 => ind_absIrr (sigC (m + 1)) (sigC_unitary (m + 1)) (sig_absIrr m) (sigC_p_ne_one m)

/-! ### `V_n ≅ σ_n ⊕ σ_n`

Step 1 of the note: in the basis of `V_n` given by splitting at the first bit, `V_{n+1} = I V_n`,
and `V₁` is the sign `η` of the root flip (`s ↦ −1`, `x ↦ 1`). So `V_{m+1}` is `piV m`, with
`piV 0 = η` and `piV (m + 1) = I (piV m)`. The theorem `V_equiv` proves
`piV (m + 2) ≅ σ_{m+3} ⊕ σ_{m+3}`, i.e. `V_n ≅ σ_n ⊕ σ_n` for `n ≥ 3`, by the note's step 2:
`V₂ = I η ≅ ε ⊕ εη` (`εη` is the other character of step 2), `I(εη) ≅ I ε = σ₃` by swapping
coordinates, and `I` commutes with `⊕` up to reordering the basis. -/

section Equivalence

variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]

/-- `τ ≅ τ'`: an invertible real matrix intertwines them. -/
def Equivalent (τ : G →* Matrix ι ι ℝ) (τ' : G →* Matrix κ κ ℝ) : Prop :=
  ∃ (P : Matrix κ ι ℝ) (Q : Matrix ι κ ℝ), P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, P * τ g = τ' g * P

lemma Equivalent.refl (τ : G →* Matrix ι ι ℝ) : Equivalent τ τ :=
  ⟨1, 1, Matrix.one_mul 1, Matrix.one_mul 1, fun g => by rw [Matrix.one_mul, Matrix.mul_one]⟩

lemma Equivalent.trans {τ : G →* Matrix ι ι ℝ} {τ' : G →* Matrix κ κ ℝ}
    {τ'' : G →* Matrix ν ν ℝ} (h : Equivalent τ τ') (h' : Equivalent τ' τ'') :
    Equivalent τ τ'' := by
  obtain ⟨P, Q, h1, h2, h3⟩ := h
  obtain ⟨P', Q', h1', h2', h3'⟩ := h'
  refine ⟨P' * P, Q * Q', ?_, ?_, fun g => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, h1, Matrix.one_mul, h1']
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q', h2', Matrix.one_mul, h2]
  · rw [Matrix.mul_assoc, h3, ← Matrix.mul_assoc, h3', Matrix.mul_assoc]

/-- An intertwining relation on the generators `A`, `B` holds on all of `G`. -/
lemma intertwine_of_gens (τ : G →* Matrix ι ι ℝ) (τ' : G →* Matrix κ κ ℝ) (P : Matrix κ ι ℝ)
    (hA : P * τ gA = τ' gA * P) (hB : P * τ gB = τ' gB * P) (g : G) :
    P * τ g = τ' g * P := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective R g
  induction w using FreeGroup.induction_on with
  | one => rw [map_one, map_one, map_one, Matrix.mul_one, Matrix.one_mul]
  | of c => cases c; exacts [hA, hB]
  | inv_of c h =>
    set a : G := QuotientGroup.mk' R (FreeGroup.of c)
    change P * τ a⁻¹ = τ' a⁻¹ * P
    calc P * τ a⁻¹ = τ' a⁻¹ * τ' a * P * τ a⁻¹ := by
          rw [← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
      _ = τ' a⁻¹ * (P * τ a) * τ a⁻¹ := by rw [h, Matrix.mul_assoc (τ' a⁻¹)]
      _ = τ' a⁻¹ * P := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one,
            Matrix.mul_one]
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, ← Matrix.mul_assoc, ha, Matrix.mul_assoc, hb,
      Matrix.mul_assoc]

lemma equivalent_of_reindex (τ : G →* Matrix ι ι ℝ) (τ' : G →* Matrix κ κ ℝ) (e : κ ≃ ι)
    (h : ∀ g, τ' g = (τ g).submatrix e e) : Equivalent τ τ' := by
  refine ⟨e.toPEquiv.toMatrix, e.symm.toPEquiv.toMatrix, ?_, ?_, fun g => ?_⟩
  · rw [PEquiv.toMatrix_toPEquiv_mul]
    ext i j
    simp [PEquiv.toMatrix_apply, Matrix.one_apply]
  · rw [PEquiv.toMatrix_toPEquiv_mul]
    ext i j
    simp [PEquiv.toMatrix_apply, Matrix.one_apply]
  · rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, h, Matrix.submatrix_submatrix]
    simp

/-- Block-diagonal sum `τ ⊕ τ'`. -/
def dsum (τ : G →* Matrix ι ι ℝ) (τ' : G →* Matrix κ κ ℝ) :
    G →* Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ where
  toFun g := fromBlocks (τ g) 0 0 (τ' g)
  map_one' := by rw [map_one, map_one, fromBlocks_one]
  map_mul' a b := by rw [fromBlocks_multiply, map_mul, map_mul]; simp

lemma dsum_apply (τ : G →* Matrix ι ι ℝ) (τ' : G →* Matrix κ κ ℝ) (g : G) :
    dsum τ τ' g = fromBlocks (τ g) 0 0 (τ' g) := rfl

lemma ind_equivalent {τ : G →* Matrix ι ι ℝ} {τ' : G →* Matrix κ κ ℝ} (h : Equivalent τ τ') :
    Equivalent (ind τ) (ind τ') := by
  obtain ⟨P, Q, h1, h2, h3⟩ := h
  refine ⟨fromBlocks P 0 0 P, fromBlocks Q 0 0 Q, ?_, ?_, fun g => ?_⟩
  · rw [fromBlocks_multiply]; simp [h1]
  · rw [fromBlocks_multiply]; simp [h2]
  · rw [ind_apply, ind_apply, ← wk_eta (secG g)]
    generalize (secG g).left 1 = L; generalize (secG g).left fl = M
    rcases C2_cases (secG g).right with hr | hr <;> rw [hr]
    · rw [blk_one, blk_one, fromBlocks_multiply, fromBlocks_multiply]; simp [h3]
    · rw [blk_fl, blk_fl, fromBlocks_multiply, fromBlocks_multiply]; simp [h3]

lemma dsum_equivalent {τ₁ : G →* Matrix ι ι ℝ} {τ₁' : G →* Matrix κ κ ℝ}
    {τ₂ : G →* Matrix ν ν ℝ} (h : Equivalent τ₁ τ₁') :
    Equivalent (dsum τ₂ τ₁) (dsum τ₂ τ₁') := by
  obtain ⟨P, Q, h1, h2, h3⟩ := h
  refine ⟨fromBlocks 1 0 0 P, fromBlocks 1 0 0 Q, ?_, ?_, fun g => ?_⟩
  · rw [fromBlocks_multiply]; simp [h1]
  · rw [fromBlocks_multiply]; simp [h2]
  · rw [dsum_apply, dsum_apply, fromBlocks_multiply, fromBlocks_multiply]; simp [h3]

/-- `I (τ ⊕ τ') ≅ I τ ⊕ I τ'`, by reordering the basis. -/
lemma ind_dsum (τ : G →* Matrix ι ι ℝ) (τ' : G →* Matrix κ κ ℝ) :
    Equivalent (ind (dsum τ τ')) (dsum (ind τ) (ind τ')) := by
  refine equivalent_of_reindex _ _ (Equiv.sumSumSumComm ι ι κ κ) fun g => ?_
  rw [dsum_apply, ind_apply, ind_apply, ind_apply, ← wk_eta (secG g)]
  generalize (secG g).left 1 = L; generalize (secG g).left fl = M
  rcases C2_cases (secG g).right with hr | hr <;> rw [hr]
  · rw [blk_one, blk_one, blk_one]
    ext (i | i) (j | j) <;> rcases i with i | i <;> rcases j with j | j <;>
      simp [dsum_apply, Equiv.sumSumSumComm]
  · rw [blk_fl, blk_fl, blk_fl]
    ext (i | i) (j | j) <;> rcases i with i | i <;> rcases j with j | j <;>
      simp [dsum_apply, Equiv.sumSumSumComm]

end Equivalence

/-- The sign `η` of the root flip: `η(A) = η(B) = −1`. -/
def etaR : G →* ℝ where
  toFun g := if rho g = 1 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul]
    rcases C2_cases (rho a) with h | h <;> rcases C2_cases (rho b) with h' | h' <;>
      simp [h, h', one_ne_fl.symm]

lemma etaR_A : etaR gA = -1 := by
  change (if rho gA = 1 then (1 : ℝ) else -1) = -1; rw [rho_A]; simp [one_ne_fl.symm]
lemma etaR_B : etaR gB = -1 := by
  change (if rho gB = 1 then (1 : ℝ) else -1) = -1; rw [rho_B]; simp [one_ne_fl.symm]

/-- A real character as a `1 × 1` representation. -/
noncomputable def chr (c : G →* ℝ) : G →* Matrix Unit Unit ℝ :=
  (Matrix.scalar Unit : ℝ →+* Matrix Unit Unit ℝ).toMonoidHom.comp c

lemma chr_apply (c : G →* ℝ) (g : G) (i j : Unit) : chr c g i j = c g := by
  cases i; cases j; simp [chr]

lemma chr_pow_apply (c : G →* ℝ) (g : G) (k : ℕ) (i j : Unit) : (chr c g ^ k) i j = c g ^ k := by
  rw [← map_pow, chr_apply, map_pow]

/-- `piV m` is `V_{m+1}` in the basis of step 1: `V₁ = η`, `V_{n+1} = I V_n`. -/
noncomputable def piV : (m : ℕ) → (G →* Matrix (Idx m) (Idx m) ℝ)
  | 0 => chr etaR
  | m + 1 => ind (piV m)

/-- `dim V_n = 2^{n−1}`. -/
theorem card_V (m : ℕ) : Fintype.card (Idx m) = 2 ^ m := card_Idx m

lemma sec_sq_A : secG (gA ^ 2) = wk (gB * gA) (gA * gB) 1 := by
  rw [map_pow, secG_A, pow_two, wk_mul_fl, fl_mul_fl]
lemma sec_sq_B : secG (gB ^ 2) = wk (gB ^ 2 * gA ^ 2) (gA ^ 2 * gB ^ 2) 1 := by
  rw [map_pow, secG_B, pow_two, wk_mul_fl, fl_mul_fl]

/-- The Hadamard matrix `[[1, 1], [1, −1]]`. -/
noncomputable def had : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ := fromBlocks 1 1 1 (-1)

lemma had_sq : had * had = (2 : ℝ) • 1 := by
  rw [had, fromBlocks_multiply]
  ext (i | i) (j | j) <;> cases i <;> cases j <;> simp <;> norm_num

/-- Step 2: `V₂ = I η ≅ ε ⊕ εη`. -/
lemma V2_equiv' : Equivalent (ind (chr etaR)) (dsum (chr epsR) (chr (epsR * etaR))) := by
  refine ⟨had, (1 / 2 : ℝ) • had, ?_, ?_, intertwine_of_gens _ _ had ?_ ?_⟩
  · rw [Matrix.mul_smul, had_sq, smul_smul]; norm_num
  · rw [Matrix.smul_mul, had_sq, smul_smul]; norm_num
  · rw [ind_apply, secG_A, blk_fl]
    ext (i | i) (j | j) <;> cases i <;> cases j <;>
      simp [had, Matrix.mul_apply, Fintype.sum_sum_type, dsum_apply, chr_apply,
        etaR_A, etaR_B, epsR_A]
  · rw [ind_apply, secG_B, blk_fl]
    ext (i | i) (j | j) <;> cases i <;> cases j <;>
      simp [had, Matrix.mul_apply, Fintype.sum_sum_type, dsum_apply, chr_apply, chr_pow_apply,
        etaR_A, etaR_B, epsR_B]

/-- Step 2: `I(εη) ≅ I ε = σ₃`, by swapping coordinates. -/
lemma ind_epsEta_equiv : Equivalent (ind (chr (epsR * etaR))) (ind (chr epsR)) := by
  refine ⟨fromBlocks 0 1 1 0, fromBlocks 0 1 1 0, ?_, ?_, intertwine_of_gens _ _ _ ?_ ?_⟩
  · rw [fromBlocks_multiply]; simp
  · rw [fromBlocks_multiply]; simp
  · rw [ind_apply, ind_apply, secG_A, blk_fl, blk_fl]
    ext (i | i) (j | j) <;> cases i <;> cases j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, chr_apply, etaR_A, etaR_B,
        epsR_A, epsR_B]
  · rw [ind_apply, ind_apply, secG_B, blk_fl, blk_fl]
    ext (i | i) (j | j) <;> cases i <;> cases j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, chr_pow_apply, etaR_A, etaR_B,
        epsR_A, epsR_B]

/-- `V₃ ≅ σ₃ ⊕ σ₃`. -/
lemma V3_equiv : Equivalent (piV 2) (dsum (sig 1) (sig 1)) :=
  ((ind_equivalent V2_equiv').trans (ind_dsum _ _)).trans (dsum_equivalent ind_epsEta_equiv)

/-- **Theorem 4.1, `V_n ≅ σ_n ⊕ σ_n` for `n ≥ 3`** (`piV (m + 2)` is `V_{m+3}`). -/
theorem V_equiv : ∀ m : ℕ, Equivalent (piV (m + 2)) (dsum (sig (m + 1)) (sig (m + 1)))
  | 0 => V3_equiv
  | m + 1 => (ind_equivalent (V_equiv m)).trans (ind_dsum _ _)

/-! ### Step 1: `piV` is the permutation module

`V_{m+1}` (functions on words of length `m + 1` that change sign when the last bit is flipped)
has the basis `e_w = δ_{w·1} − δ_{w·0}`, `w` of length `m`. A tree automorphism maps the sibling
pair `{v·1, v·0}` to a sibling pair `{u·1, u·0}`, so `g e_v = e_u` if `g(v·1) = u·1` and
`g e_v = −e_u` if `g(v·1) = u·0`. `permMat m g` is this matrix, for the actual level action of
`G` (`levG` and `SHG.act`), and `permMat_eq_piV` shows that it is `piV m g`. -/

/-- The word of a basis index: `inl ↦ true` (child `1`), `inr ↦ false`. -/
def word : (m : ℕ) → Idx m → List Bool
  | 0, _ => []
  | m + 1, Sum.inl i => true :: word m i
  | m + 1, Sum.inr i => false :: word m i

/-- The matrix of `g` on `V_{m+1}` in the basis `e_w`. -/
noncomputable def permMat (m : ℕ) (g : G) : Matrix (Idx m) (Idx m) ℝ := fun u v =>
  if SHG.act (m + 1) (levG (m + 1) g) (word m v ++ [true]) = word m u ++ [true] then 1
  else if SHG.act (m + 1) (levG (m + 1) g) (word m v ++ [true]) = word m u ++ [false] then -1
  else 0

lemma act_levG_cons (n : ℕ) (g : G) (d : Bool) (w : List Bool) :
    SHG.act (n + 1) (levG (n + 1) g) (d :: w) =
      (d ^^ decide ((secG g).right = fl)) ::
        SHG.act n (levG n ((secG g).left (SHG.enc (d ^^ decide ((secG g).right = fl))))) w := by
  rw [SHG.act_cons, flips_levG, sec_levG]

/-- **Step 1**: the permutation action of `G` on `V_{m+1}` is `piV m` (`V₁ = η`,
`V_{n+1} = I V_n`). -/
theorem permMat_eq_piV : ∀ (m : ℕ) (g : G), permMat m g = piV m g
  | 0, g => by
    ext u v
    cases u; cases v
    change _ = chr etaR g () ()
    rw [chr_apply]
    change _ = if rho g = 1 then (1 : ℝ) else -1
    have hr : rho g = (secG g).right := rfl
    simp only [permMat, word, List.nil_append, act_levG_cons]
    rcases C2_cases (secG g).right with h | h <;>
      simp [hr, h, one_ne_fl, one_ne_fl.symm, SHG.act]
  | m + 1, g => by
    ext u v
    have ih : ∀ g' u' v', permMat m g' u' v' = piV m g' u' v' := fun g' u' v' => by
      rw [permMat_eq_piV m g']
    change _ = blk (piV m) (secG g) u v
    rcases u with u | u <;> rcases v with v | v <;>
    · simp only [permMat, word, List.cons_append, act_levG_cons]
      rcases C2_cases (secG g).right with h | h <;>
        simp [h, blk, one_ne_fl, one_ne_fl.symm, SHG.enc, ← ih, permMat]

/-- Theorem 4.1's absolute irreducibility, stated for the complexification of `σ_{m+3}`. -/
theorem sig_absIrr_cx (m : ℕ) : AbsIrr (cx (sig (m + 1))) := by
  rw [← sigC_eq]; exact sig_absIrr m

/-! ### Remark 4.2: spectra on `V_n` are those on one copy of `σ_n`, doubled -/

section Lap

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The operator of Remark 4.2: `¼((I − A)ᵀ(I − A) + (I − B)ᵀ(I − B))`. -/
noncomputable def lap (τ : G →* Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 4 : ℝ) • ((1 - τ gA)ᵀ * (1 - τ gA) + (1 - τ gB)ᵀ * (1 - τ gB))

/-- The same operator written in the group algebra. -/
noncomputable def lapG (τ : G →* Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 4 : ℝ) • ((1 - τ gA⁻¹) * (1 - τ gA) + (1 - τ gB⁻¹) * (1 - τ gB))

lemma lap_eq_lapG (τ : G →* Matrix ι ι ℝ) (hT : ∀ g, (τ g)ᵀ = τ g⁻¹) : lap τ = lapG τ := by
  rw [lap, lapG, transpose_sub, transpose_sub, transpose_one, hT, hT]

lemma lapG_intertwine {τ : G →* Matrix ι ι ℝ} {τ' : G →* Matrix κ κ ℝ} {P : Matrix κ ι ℝ}
    (h : ∀ g, P * τ g = τ' g * P) : P * lapG τ = lapG τ' * P := by
  have h1 : ∀ g, P * (1 - τ g) = (1 - τ' g) * P := fun g => by
    rw [Matrix.mul_sub, Matrix.sub_mul, h, Matrix.mul_one, Matrix.one_mul]
  have h2 : ∀ g g', P * ((1 - τ g) * (1 - τ g')) = ((1 - τ' g) * (1 - τ' g')) * P :=
    fun g g' => by rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h1, Matrix.mul_assoc]
  rw [lapG, lapG, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, h2, h2]

omit [Fintype ι] [Fintype κ] in
lemma one_sub_fromBlocks (a : Matrix ι ι ℝ) (b : Matrix κ κ ℝ) :
    1 - fromBlocks a 0 0 b = fromBlocks (1 - a) 0 0 (1 - b) := by
  rw [sub_eq_add_neg, fromBlocks_neg, ← fromBlocks_one, fromBlocks_add]
  simp [sub_eq_add_neg]

/-- Intertwined matrices of the same size have the same characteristic polynomial. -/
lemma charpoly_eq_of_intertwine {P : Matrix κ ι ℝ} {Q : Matrix ι κ ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) (hc : Fintype.card κ = Fintype.card ι) {L : Matrix ι ι ℝ}
    {L' : Matrix κ κ ℝ} (h : P * L = L' * P) : L'.charpoly = L.charpoly := by
  have e : L' = P * (L * Q) := by
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  rw [e, charpoly_mul_comm_of_le P (L * Q) hc.ge, Matrix.mul_assoc, hQP, Matrix.mul_one, hc,
    Nat.sub_self, pow_zero, one_mul]

end Lap

lemma piV_transpose : ∀ (m : ℕ) (g : G), (piV m g)ᵀ = piV m g⁻¹
  | 0, g => by
    ext i j
    cases i; cases j
    change chr etaR g () () = chr etaR g⁻¹ () ()
    rw [chr_apply, chr_apply]
    change (if rho g = 1 then (1 : ℝ) else -1) = if rho g⁻¹ = 1 then 1 else -1
    rw [map_inv]
    rcases C2_cases (rho g) with h | h <;>
      simp [h, show fl⁻¹ = fl from inv_eq_of_mul_eq_one_right fl_mul_fl]
  | m + 1, g => ind_transpose (piV m) (piV_transpose m) g

/-- **Remark 4.2**: for `n ≥ 3`, the operator of Remark 4.2 on `V_n` has characteristic
polynomial the square of that on `σ_n` (`piV (m + 2)` is `V_{m+3}`, `sig (m + 1)` is
`σ_{m+3}`). So its spectrum, and its bottom `κ_n`, are those on one copy of `σ_n`. -/
theorem lap_charpoly (m : ℕ) :
    (lap (piV (m + 2))).charpoly = (lap (sig (m + 1))).charpoly ^ 2 := by
  obtain ⟨P, Q, hPQ, hQP, hP⟩ := V_equiv m
  have hc : Fintype.card (Idx (m + 1) ⊕ Idx (m + 1)) = Fintype.card (Idx (m + 2)) := by
    rw [Fintype.card_sum, card_Idx, card_Idx, pow_succ 2 (m + 1), mul_two]
  rw [lap_eq_lapG _ (piV_transpose _), lap_eq_lapG _ (sig_transpose _),
    ← charpoly_eq_of_intertwine hPQ hQP hc (lapG_intertwine hP)]
  have : lapG (dsum (sig (m + 1)) (sig (m + 1))) =
      fromBlocks (lapG (sig (m + 1))) 0 0 (lapG (sig (m + 1))) := by
    rw [lapG, lapG, dsum_apply, dsum_apply, dsum_apply, dsum_apply, one_sub_fromBlocks,
      one_sub_fromBlocks, one_sub_fromBlocks, one_sub_fromBlocks, fromBlocks_multiply,
      fromBlocks_multiply, fromBlocks_add, fromBlocks_smul]
    simp
  rw [this, charpoly_fromBlocks_zero₁₂, sq]

end Kol.GS
