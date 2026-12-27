/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.DekkingU
import KolakoskiCore.DekkingAbstract

/-!
# The normalized equivariant projection Φ

`psiS u f = Σ_A γ_A(f) u(A)`, where `γ_A(f) = max(0, min_A f − max_{Aᶜ} f)` is the gap of `f` at the
level set `A` (zero unless `A` is one). This is Ψ of `DekkingPsi.lean` written as a sum over all sets.

* `gam_lip`, `psiS_lip`: Ψ is Lipschitz. The constant here is `2 · 2^|X|`, not the sharper 2;
  the argument only needs some constant depending on `H`.
* `psiS_ne_zero`: Ψ does not vanish on nonconstant `f`; `psiS_lower` gives a uniform lower bound on
  unit nonnegative `f` with a zero, by compactness (not the explicit `2^{−H}`).
* `exists_phi`: the interface used on K. A finite family of real coordinates `Φ_O`, each with a
  nonzero character `ℓ_O`, such that `Φ(f ∘ G⁻¹)_O = (−1)^{ℓ_O·π(G)} Φ(f)_O`, `Σ_O Φ_O² = 1`, and
  `Σ_O (Φ f − Φ f')_O² ≤ C Σ (f − f')²`, on such `f`.
-/

namespace Kol.Dek

open Finset Multiplicative

set_option linter.unusedSectionVars false

section Gap

variable {X V : Type*} [Fintype X] [DecidableEq X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The gap of `f` at `A`: `max(0, min_A f − max_{Aᶜ} f)`; zero if `A` is empty or everything. -/
noncomputable def gam (f : X → ℝ) (A : Finset X) : ℝ :=
  if h : (A ×ˢ Aᶜ).Nonempty then max 0 ((A ×ˢ Aᶜ).inf' h fun p => f p.1 - f p.2) else 0

/-- Ψ as a sum over all sets. -/
noncomputable def psiS (u : Finset X → V) (f : X → ℝ) : V := ∑ A, gam f A • u A

lemma gam_nonneg (f : X → ℝ) (A : Finset X) : 0 ≤ gam f A := by
  unfold gam; split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma gam_pos {f : X → ℝ} {A : Finset X} (h : 0 < gam f A) :
    ∀ x ∈ A, ∀ y ∉ A, f y < f x := by
  intro x hx y hy
  have hm : (x, y) ∈ A ×ˢ Aᶜ := by simp [hx, hy]
  have hne : (A ×ˢ Aᶜ).Nonempty := ⟨_, hm⟩
  rw [gam, dite_eq_left hne] at h
  have h1 := (lt_max_iff.1 h).resolve_left (lt_irrefl _)
  have h2 := inf'_le (fun p : X × X => f p.1 - f p.2) hm
  have : 0 < f x - f y := h1.trans_le h2
  linarith

lemma gam_lip_aux {f g : X → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x, |f x - g x| ≤ ε) (A : Finset X) :
    gam f A ≤ gam g A + 2 * ε := by
  unfold gam; split_ifs with hne
  · apply max_le
    · have := le_max_left 0 ((A ×ˢ Aᶜ).inf' hne fun p => g p.1 - g p.2); linarith
    · obtain ⟨p, hp, he⟩ := exists_mem_eq_inf' hne fun p : X × X => g p.1 - g p.2
      have h1 := inf'_le (fun p : X × X => f p.1 - f p.2) hp
      have h2 := le_max_right 0 ((A ×ˢ Aᶜ).inf' hne fun p => g p.1 - g p.2)
      have h3 := abs_le.1 (h p.1); have h4 := abs_le.1 (h p.2)
      linarith
  · linarith

lemma gam_lip {f g : X → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x, |f x - g x| ≤ ε) (A : Finset X) :
    |gam f A - gam g A| ≤ 2 * ε := by
  have h1 := gam_lip_aux hε h A
  have h2 := gam_lip_aux hε (fun x => by rw [abs_sub_comm]; exact h x) A
  rw [abs_le]; constructor <;> linarith

lemma gam_perm_le (σ : Equiv.Perm X) (f : X → ℝ) (A : Finset X) :
    gam f A ≤ gam (f ∘ σ.symm) (A.map σ.toEmbedding) := by
  by_cases hne : (A ×ˢ Aᶜ).Nonempty
  · obtain ⟨⟨x, y⟩, hxy⟩ := id hne
    simp only [mem_product, mem_compl] at hxy
    have hne' : ((A.map σ.toEmbedding) ×ˢ (A.map σ.toEmbedding)ᶜ).Nonempty :=
      ⟨(σ x, σ y), by simp [hxy.1, hxy.2]⟩
    rw [gam, gam, dite_eq_left hne, dite_eq_left hne']
    apply max_le_max le_rfl
    apply le_inf'
    rintro ⟨a, b⟩ hab
    simp only [mem_product, mem_compl, mem_map_equiv] at hab
    exact inf'_le (fun p : X × X => f p.1 - f p.2) (b := (σ.symm a, σ.symm b)) (by simp [hab])
  · rw [gam, dite_eq_right hne]; exact gam_nonneg _ _

lemma gam_perm (σ : Equiv.Perm X) (f : X → ℝ) (A : Finset X) :
    gam (f ∘ σ.symm) (A.map σ.toEmbedding) = gam f A := by
  apply le_antisymm _ (gam_perm_le σ f A)
  have h := gam_perm_le σ.symm (f ∘ σ.symm) (A.map σ.toEmbedding)
  have h1 : (A.map σ.toEmbedding).map σ.symm.toEmbedding = A := by ext x; simp
  have h2 : (f ∘ σ.symm) ∘ σ.symm.symm = f := by ext x; simp
  rwa [h1, h2] at h

lemma psiS_equivariant (u : Finset X → V) (σ : Equiv.Perm X) (R : V →ₗ[ℝ] V)
    (hR : ∀ A, u (A.map σ.toEmbedding) = R (u A)) (f : X → ℝ) :
    psiS u (f ∘ σ.symm) = R (psiS u f) := by
  unfold psiS
  rw [map_sum, ← (Equiv.finsetCongr σ).sum_comp]
  refine sum_congr rfl fun A _ => ?_
  rw [Equiv.finsetCongr_apply, gam_perm, hR, map_smul]

lemma psiS_lip (u : Finset X → V) (hu : ∀ A, ‖u A‖ ≤ 1) {f g : X → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x, |f x - g x| ≤ ε) :
    ‖psiS u f - psiS u g‖ ≤ Fintype.card (Finset X) * (2 * ε) := by
  unfold psiS
  rw [← sum_sub_distrib]
  calc _ ≤ ∑ A : Finset X, 2 * ε := by
        refine norm_sum_le_of_le _ fun A _ => ?_
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        have h1 := gam_lip hε h A
        have := mul_le_mul h1 (hu A) (norm_nonneg _) (by positivity)
        simpa using this
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]

/-- Two sets of positive gap and the same size are equal. -/
lemma gam_unique {f : X → ℝ} {A B : Finset X} (hA : 0 < gam f A) (hB : 0 < gam f B)
    (hc : A.card = B.card) : A = B := by
  by_contra hne
  have h1 : ¬ A ⊆ B := fun h => hne (eq_of_subset_of_card_le h hc.ge)
  have h2 : ¬ B ⊆ A := fun h => hne (eq_of_subset_of_card_le h hc.le).symm
  obtain ⟨x, hx, hx'⟩ := not_subset.1 h1
  obtain ⟨y, hy, hy'⟩ := not_subset.1 h2
  exact lt_asymm (gam_pos hA x hx y hy') (gam_pos hB y hy x hx')

lemma exists_gam_pos {f : X → ℝ} {x y : X} (h : f y < f x) :
    ∃ A : Finset X, A.Nonempty ∧ A ≠ univ ∧ 0 < gam f A := by
  obtain ⟨z, -, hz⟩ := (univ : Finset X).exists_max_image f ⟨x, mem_univ _⟩
  set A := univ.filter fun w => f w = f z with hA
  have hzA : z ∈ A := by simp [hA]
  have hyA : y ∉ A := by
    simp only [hA, mem_filter, mem_univ, true_and]
    have := hz x (mem_univ _); intro h'; linarith
  refine ⟨A, ⟨z, hzA⟩, fun h' => hyA (h' ▸ mem_univ _), ?_⟩
  have hne : (A ×ˢ Aᶜ).Nonempty := ⟨(z, y), by simp [hzA, hyA]⟩
  rw [gam, dite_eq_left hne]
  apply lt_max_of_lt_right
  rw [lt_inf'_iff]
  rintro ⟨a, b⟩ hab
  simp only [mem_product, mem_compl, hA, mem_filter, mem_univ, true_and] at hab
  have := lt_of_le_of_ne (hz b (mem_univ _)) hab.2
  simp only; rw [hab.1]; linarith

lemma psiS_ne_zero (u : Finset X → V) (hu1 : ∀ A : Finset X, A.Nonempty → A ≠ univ → ‖u A‖ = 1)
    (huo : ∀ A B : Finset X, A.card ≠ B.card → inner ℝ (u A) (u B) = 0)
    {f : X → ℝ} {x y : X} (h : f y < f x) : psiS u f ≠ 0 := by
  obtain ⟨A, h1, h2, h3⟩ := exists_gam_pos h
  intro h0
  have h4 : inner ℝ (psiS u f) (u A) = gam f A := by
    unfold psiS
    rw [sum_inner, sum_eq_single A]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu1 A h1 h2]; ring
    · intro B _ hB
      rw [real_inner_smul_left]
      by_cases hc : B.card = A.card
      · have : gam f B = 0 := by
          by_contra hne
          exact hB (gam_unique (lt_of_le_of_ne (gam_nonneg f B) (Ne.symm hne)) h3 hc)
        rw [this, zero_mul]
      · rw [huo B A hc, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  rw [h0, inner_zero_left] at h4
  linarith

/-- Unit nonnegative functions with a zero. -/
def Good (f : X → ℝ) : Prop := (∀ x, 0 ≤ f x) ∧ ∑ x, f x ^ 2 = 1 ∧ ∃ x, f x = 0

lemma good_lt {f : X → ℝ} (h : Good f) : ∃ x y, f y < f x := by
  obtain ⟨h0, h1, y, hy⟩ := h
  by_contra hc
  push Not at hc
  have : ∀ x, f x = 0 := fun x => le_antisymm (hy ▸ hc x y) (h0 x)
  simp [this] at h1

lemma isCompact_good : IsCompact {f : X → ℝ | Good f} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : {f : X → ℝ | Good f} =
        (⋂ x, {f : X → ℝ | 0 ≤ f x}) ∩ ({f | ∑ x, f x ^ 2 = 1} ∩ {f | ∏ x, f x = 0}) := by
      ext f; simp [Good, prod_eq_zero_iff]
    rw [this]
    refine (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const))
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun f hf => ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    obtain ⟨h0, h1, -⟩ := hf
    have := single_le_sum (f := fun x => f x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)
    rw [h1] at this
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
    nlinarith [h0 x]

lemma abs_sub_le_sqrt (f g : X → ℝ) (x : X) : |f x - g x| ≤ √(∑ x, (f x - g x) ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact single_le_sum (f := fun x => (f x - g x) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)

lemma continuous_psiS (u : Finset X → V) (hu : ∀ A, ‖u A‖ ≤ 1) : Continuous (psiS u) := by
  refine (LipschitzWith.of_dist_le_mul (K := Fintype.card (Finset X) * 2) fun f g => ?_).continuous
  rw [dist_eq_norm]
  refine (psiS_lip u hu (dist_nonneg (x := f) (y := g)) fun x => ?_).trans (le_of_eq ?_)
  · rw [← Real.dist_eq]; exact dist_le_pi_dist f g x
  · push_cast; ring

/-- **Uniform lower bound for Ψ** on unit nonnegative functions with a zero. -/
lemma psiS_lower (u : Finset X → V) (hu : ∀ A, ‖u A‖ ≤ 1)
    (hu1 : ∀ A : Finset X, A.Nonempty → A ≠ univ → ‖u A‖ = 1)
    (huo : ∀ A B : Finset X, A.card ≠ B.card → inner ℝ (u A) (u B) = 0) :
    ∃ c > 0, ∀ f : X → ℝ, Good f → c ≤ ‖psiS u f‖ := by
  rcases Set.eq_empty_or_nonempty {f : X → ℝ | Good f} with he | hne
  · exact ⟨1, one_pos, fun f hf => absurd (show f ∈ {f : X → ℝ | Good f} from hf) (by simp [he])⟩
  · obtain ⟨f, hf, hmin⟩ := isCompact_good.exists_isMinOn hne
      (continuous_norm.comp (continuous_psiS u hu)).continuousOn
    obtain ⟨x, y, hxy⟩ := good_lt hf
    exact ⟨‖psiS u f‖, norm_pos_iff.2 (psiS_ne_zero u hu1 huo hxy), fun g hg => hmin hg⟩

/-- **Φ is Lipschitz** for the ℓ² distance. -/
lemma normalized_lip (u : Finset X → V) (hu : ∀ A, ‖u A‖ ≤ 1)
    (hu1 : ∀ A : Finset X, A.Nonempty → A ≠ univ → ‖u A‖ = 1)
    (huo : ∀ A B : Finset X, A.card ≠ B.card → inner ℝ (u A) (u B) = 0) :
    ∃ C ≥ 0, ∀ f g : X → ℝ, Good f → Good g →
      ‖‖psiS u f‖⁻¹ • psiS u f - ‖psiS u g‖⁻¹ • psiS u g‖ ^ 2 ≤ C * ∑ x, (f x - g x) ^ 2 := by
  obtain ⟨c, hc, hlow⟩ := psiS_lower u hu hu1 huo
  set K : ℝ := Fintype.card (Finset X) * 2
  refine ⟨K ^ 2 / c ^ 2, by positivity, fun f g hf hg => ?_⟩
  have hfc := hlow f hf; have hgc := hlow g hg
  have h1 := normalize_dist_sq (psiS u f) (psiS u g) (norm_pos_iff.1 (hc.trans_le hfc))
    (norm_pos_iff.1 (hc.trans_le hgc))
  have hS : 0 ≤ ∑ x, (f x - g x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ‖psiS u f - psiS u g‖ ^ 2 ≤ K ^ 2 * ∑ x, (f x - g x) ^ 2 := by
    have := psiS_lip u hu (Real.sqrt_nonneg _) (abs_sub_le_sqrt f g)
    calc _ ≤ (K * √(∑ x, (f x - g x) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (this.trans (le_of_eq (by simp only [K]; ring))) 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hS]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (h1.trans h2)
  nlinarith

end Gap

/-- **The interface.** Real coordinates `Φ_O` with nonzero characters `ℓ_O`. -/
theorem exists_phi (n : ℕ) : ∃ (κ : Type) (_ : Fintype κ) (l : κ → ZMod 2 × ZMod 2)
    (Φ : (Str (n + 2) → ℝ) → κ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ O, l O ≠ 0) ∧
    (∀ (G : CG (n + 2)) (f : Str (n + 2) → ℝ) (O : κ),
      Φ (f ∘ (G : Equiv.Perm (Str (n + 2))).symm) O =
        sgn (dot2 (l O) (toAdd (cgPi n G))) * Φ f O) ∧
    (∀ f, Good f → ∑ O, Φ f O ^ 2 = 1) ∧
    (∀ f g, Good f → Good g → ∑ O, (Φ f O - Φ g O) ^ 2 ≤ C * ∑ s, (f s - g s) ^ 2) := by
  classical
  set act := (CG (n + 2)).subtype
  have hk := fun A hA hA' => cg_stab_killed n A hA hA'
  set u := uK n with hudef
  set ell := ellO act (cgPi n) hk with hell
  have hu1 := uK_unit n
  have huo := uK_orth n
  have hzero : ∀ A (O : Orb act), ell O = 0 → u A O = 0 := by
    intro A O hO
    by_cases hA : Prp A
    · by_cases hAO : O = Quotient.mk (orbSetoid act) A
      · exfalso
        have hP : Prp (Quotient.out O) := by
          have h := gOf_spec act A
          rw [← hAO] at h
          rw [← h] at hA
          exact (prp_map _ _).1 hA
        have : ell O = Classical.choose (hk (Quotient.out O) hP.1 hP.2) := by
          rw [hell]; unfold ellO; exact dite_eq_left ⟨hP.1, hP.2⟩
        rw [this] at hO
        exact (Classical.choose_spec (hk (Quotient.out O) hP.1 hP.2)).1 hO
      · simp [hudef, uK, uVec, hA, hAO, act]
    · simp [hudef, uK, uVec, hA]
  have hu : ∀ A, ‖u A‖ ≤ 1 := by
    intro A
    by_cases hA : Prp A
    · exact (hu1 A hA.1 hA.2).le
    · simp [hudef, uK, uVec, hA]
  obtain ⟨C, hC, hlip⟩ := normalized_lip u hu hu1 huo
  set F : (Str (n + 2) → ℝ) → VK act := fun f => ‖psiS u f‖⁻¹ • psiS u f with hF
  have hFz : ∀ f (O : Orb act), ell O = 0 → F f O = 0 := by
    intro f O hO
    have : psiS u f O = 0 := by
      unfold psiS
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      exact sum_eq_zero fun A _ => by simp [hzero A O hO]
    simp [hF, this]
  have hsub : ∀ v : VK act, (∀ O, ell O = 0 → v O = 0) →
      ∑ O : {O // ell O ≠ 0}, v O.1 ^ 2 = ‖v‖ ^ 2 := by
    intro v hv
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_subtype (univ.filter fun O => ell O ≠ 0)
      (by simp) (fun O => v O ^ 2), sum_filter]
    refine sum_congr rfl fun O _ => ?_
    by_cases h : ell O = 0
    · simp [h, hv O h]
    · simp [h]
  refine ⟨{O // ell O ≠ 0}, inferInstance, fun O => ell O.1, fun f O => F f O.1, C, hC,
    fun O => O.2, ?_, ?_, ?_⟩
  · intro G f O
    have h1 : psiS u (f ∘ (G : Equiv.Perm (Str (n + 2))).symm) =
        Rb act (cgPi n) hk (toAdd (cgPi n G)) (psiS u f) :=
      psiS_equivariant u _ _ (fun A => uVec_equivariant _ _ _ G A) f
    have h2 : ‖Rb act (cgPi n) hk (toAdd (cgPi n G)) (psiS u f)‖ = ‖psiS u f‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun O _ => ?_
      simp only [Rb, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
      rw [mul_pow, pow_two (sgn _), sgn_sq, one_mul]
    simp only [hF, h1, h2]
    simp only [Rb, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro f hf
    rw [hsub _ (hFz f)]
    obtain ⟨x, y, hxy⟩ := good_lt hf
    have := psiS_ne_zero u hu1 huo hxy
    simp only [hF, norm_smul, norm_inv, norm_norm]
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 this), one_pow]
  · intro f g hf hg
    have := hsub (F f - F g) fun O hO => by simp [hFz f O hO, hFz g O hO]
    simp only [PiLp.sub_apply] at this
    rw [this]
    exact hlip f g hf hg

end Kol.Dek
