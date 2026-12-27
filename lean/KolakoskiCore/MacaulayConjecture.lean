/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import Mathlib

/-!
# MacAulay's conjecture: the group-theoretic core

Published note `results/structure/macaulay-conjecture/NOTE.md`.

The proof reduces to three facts about a finite group `G = ⟨f, z⟩` with `f² = 1` and `z` of
`2`-power order, and to an order count. All are proved here in that abstract form:

* Lemma 1 (`closure_gen`, `ker_eq_closure`, `card_eq_two_mul_ker`): `⟨f z^p, f z^q⟩ = ⟨f, z⟩`
  for `q − p` odd; the kernel of the root-flip sign is `⟨y, f y f⟩` and has index `2`.
* Lemma 3 (`card_sq_le`): for `D = ⟨(a,b),(b,a)⟩ ≤ G × G` with `a = f z^p`, `b = f z^q`,
  `|G|² ≤ |D| · 2 ord(z)` (common quotient dihedral of order `≤ 2 ord z`).
* Lemma 2 (`exponent_bound`): the recursion `e(m) ≤ 2e(m−2)` gives `e(m) ≤ 2^{⌈m/2⌉}`.
* Theorem (`jexp_rec`, `orders_eq`): `⌈(2^n+3n)/6⌉` satisfies MacAulay's order recursion, and
  the inequalities force `|K_n| = |J_n|`.

The concrete tree-automorphism groups `K_n`, MacAulay's `J_n`, and his imported results
(`K_n ⊆ J_n`, Lemma 4) are not formalized here.
-/

namespace Kol.MC

variable {G : Type*} [Group G]


/-- An element of `2`-power order is a power of any odd power of itself. -/
lemma mem_zpowers_odd {z : G} {k : ℕ} (hz : orderOf z = 2 ^ k) {m : ℤ} (hm : Odd m) :
    z ∈ Subgroup.zpowers (z ^ m) := by
  obtain ⟨t, rfl⟩ := hm
  have h2 : IsCoprime (2 * t + 1) (2 : ℤ) := ⟨1, -t, by ring⟩
  obtain ⟨u, v, huv⟩ := h2.pow_right (n := k)
  refine ⟨u, ?_⟩
  have hk : z ^ ((2 : ℤ) ^ k) = 1 := by
    rw [show ((2 : ℤ) ^ k) = ((2 ^ k : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, ← hz,
      pow_orderOf_eq_one]
  have e : z ^ (u * (2 * t + 1) + v * 2 ^ k) = (z ^ (2 * t + 1)) ^ u := by
    rw [zpow_add (a := z), mul_comm v, zpow_mul z ((2 : ℤ) ^ k), hk, one_zpow, mul_one,
      ← zpow_mul, mul_comm]
  show (z ^ (2 * t + 1)) ^ u = z
  rw [← e, huv, zpow_one]

/-- **Lemma 1 (abstract).** If `f² = 1`, `z` has `2`-power order and `q − p` is odd, then
`⟨f z^p, f z^q⟩ = ⟨f, z⟩`. -/
theorem closure_gen {f z : G} (hf : f * f = 1) {k : ℕ} (hz : orderOf z = 2 ^ k) {p q : ℤ}
    (hpq : Odd (q - p)) :
    Subgroup.closure {f * z ^ p, f * z ^ q} = Subgroup.closure {f, z} := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl <;>
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
  · set H := Subgroup.closure {f * z ^ p, f * z ^ q}
    have ha : f * z ^ p ∈ H := Subgroup.subset_closure (by simp)
    have hb : f * z ^ q ∈ H := Subgroup.subset_closure (by simp)
    have hw : z ^ (q - p) ∈ H := by
      have := H.mul_mem (H.inv_mem ha) hb
      have hfi : f⁻¹ = f := inv_eq_of_mul_eq_one_right hf
      rwa [mul_inv_rev, hfi, mul_assoc, ← mul_assoc f f, hf, one_mul, ← zpow_neg,
        ← zpow_add, neg_add_eq_sub] at this
    have hzH : z ∈ H := by
      obtain ⟨u, hu⟩ := mem_zpowers_odd hz hpq
      rw [← hu]; exact H.zpow_mem hw u
    have hfH : f ∈ H := by
      have := H.mul_mem ha (H.zpow_mem hzH (-p))
      rwa [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one] at this
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hfH
    · exact hzH


section Lemma3
variable [Finite G] {f z : G} (hf : f * f = 1) {k : ℕ} (hz : orderOf z = 2 ^ k)
  (htop : Subgroup.closure {f, z} = ⊤) {p q : ℤ} (hpq : Odd (q - p))
include hf hz htop hpq

/-- The diagonal-swap subgroup `D = ⟨(a,b), (b,a)⟩ ≤ G × G`, `a = f z^p`, `b = f z^q`. -/
abbrev D (f z : G) (p q : ℤ) : Subgroup (G × G) :=
  Subgroup.closure {((f * z ^ p, f * z ^ q) : G × G), (f * z ^ q, f * z ^ p)}

omit [Finite G] in
lemma map_fst_D : (D f z p q).map (MonoidHom.fst G G) = ⊤ := by
  rw [MonoidHom.map_closure, ← htop, ← closure_gen hf hz hpq]
  congr 1; ext x; simp

omit [Finite G] in
lemma map_snd_D : (D f z p q).map (MonoidHom.snd G G) = ⊤ := by
  have hqp : Odd (p - q) := by rw [← neg_sub]; exact hpq.neg
  rw [MonoidHom.map_closure, ← htop, ← closure_gen hf hz hqp]
  congr 1; ext x; simp [or_comm]

omit [Finite G] htop in
lemma z_mem_D : ((z, z⁻¹) : G × G) ∈ D f z p q := by
  have hfi : f⁻¹ = f := inv_eq_of_mul_eq_one_right hf
  have h1 : ((f * z ^ p, f * z ^ q) : G × G) ∈ D f z p q := Subgroup.subset_closure (by simp)
  have h2 : ((f * z ^ q, f * z ^ p) : G × G) ∈ D f z p q := Subgroup.subset_closure (by simp)
  have h3 := (D f z p q).mul_mem ((D f z p q).inv_mem h1) h2
  have e : ((f * z ^ p, f * z ^ q) : G × G)⁻¹ * (f * z ^ q, f * z ^ p) =
      (z ^ (q - p), (z ^ (q - p))⁻¹) := by
    ext <;> simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, mul_inv_rev, hfi]
    · rw [mul_assoc, ← mul_assoc f f, hf, one_mul, ← zpow_neg, ← zpow_add, neg_add_eq_sub]
    · rw [mul_assoc, ← mul_assoc f f, hf, one_mul, ← zpow_neg, ← zpow_add, ← zpow_neg,
        neg_sub, neg_add_eq_sub]
  rw [e] at h3
  obtain ⟨u, hu⟩ := mem_zpowers_odd hz hpq
  have := (D f z p q).zpow_mem h3 u
  simp only [Prod.pow_mk, inv_zpow'] at this
  have hu' : (z ^ (q - p)) ^ u = z := hu
  rwa [zpow_neg, hu'] at this

omit [Finite G] htop in
lemma relation_mem_D : ((1, (f * z ^ (p + q)) * (f * z ^ (p + q))) : G × G) ∈ D f z p q := by
  have h1 : ((f * z ^ p, f * z ^ q) : G × G) ∈ D f z p q := Subgroup.subset_closure (by simp)
  have h2 : ((z ^ (-p), z⁻¹ ^ (-p)) : G × G) ∈ D f z p q :=
    (D f z p q).zpow_mem (z_mem_D hf hz hpq) (-p)
  have h3 := (D f z p q).mul_mem h1 h2
  have e : ((f * z ^ p, f * z ^ q) : G × G) * (z ^ (-p), z⁻¹ ^ (-p)) = (f, f * z ^ (p + q)) := by
    ext <;> simp only [Prod.fst_mul, Prod.snd_mul]
    · rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
    · rw [inv_zpow', neg_neg, mul_assoc, ← zpow_add, add_comm q]
  rw [e] at h3
  have := (D f z p q).mul_mem h3 h3
  simpa [hf] using this

/-- `R = {h : (1, h) ∈ D}`. -/
abbrev R (f z : G) (p q : ℤ) : Subgroup G := (D f z p q).comap (MonoidHom.inr G G)

omit [Finite G] in
lemma R_normal : (R f z p q).Normal := by
  constructor
  intro n hn g
  have hg : g ∈ (D f z p q).map (MonoidHom.snd G G) := by rw [map_snd_D hf hz htop hpq]; trivial
  obtain ⟨d, hd, rfl⟩ := hg
  have := (D f z p q).mul_mem ((D f z p q).mul_mem hd hn) ((D f z p q).inv_mem hd)
  show ((1 : G), d.2 * n * d.2⁻¹) ∈ D f z p q
  convert this using 1
  ext <;> simp

/-- In `G/R` the image of `f` inverts the image of `z`; hence `|G/R| ≤ 2 ord(z)`. -/
lemma card_quotient_le :
    haveI := R_normal hf hz htop hpq
    Nat.card (G ⧸ R f z p q) ≤ 2 * orderOf z := by
  classical
  have := R_normal hf hz htop hpq
  set φ := QuotientGroup.mk' (R f z p q)
  set F := φ f; set Z := φ z
  have hF : F * F = 1 := by rw [← map_mul, hf, map_one]
  have hFi : F⁻¹ = F := inv_eq_of_mul_eq_one_right hF
  -- F X F X = 1 with X = Z^(p+q)
  have hrel : F * Z ^ (p + q) * (F * Z ^ (p + q)) = 1 := by
    have := relation_mem_D hf hz hpq (G := G)
    have h1 : (f * z ^ (p + q)) * (f * z ^ (p + q)) ∈ R f z p q := this
    have := (QuotientGroup.eq_one_iff _).2 h1
    simpa [φ, F, Z, map_mul, map_zpow] using this
  -- conjugation by F inverts X, hence Z
  have hconjX : F * Z ^ (p + q) * F = (Z ^ (p + q))⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← hrel]; group
  have hZord : ∃ j, orderOf Z = 2 ^ j := by
    have := orderOf_map_dvd φ z
    rw [hz] at this
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 this
    exact ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hZord
  have hodd : Odd (p + q) := by
    have : p + q = (q - p) + 2 * p := by ring
    rw [this]; exact hpq.add_even (even_two_mul p)
  obtain ⟨u, hu⟩ := mem_zpowers_odd hj hodd
  have hu' : (Z ^ (p + q)) ^ u = Z := hu
  have hc : F * Z * F = Z⁻¹ := by
    have h1 : F * Z * F = F * (Z ^ (p + q)) ^ u * F⁻¹ := by rw [hu', hFi]
    rw [h1, ← conj_zpow, hFi, hconjX, inv_zpow, hu']
  have hconj : ∀ i : ℤ, F * Z ^ i * F = Z ^ (-i) := by
    intro i
    have h1 : F * Z ^ i * F = F * Z ^ i * F⁻¹ := by rw [hFi]
    rw [h1, ← conj_zpow, hFi, hc, inv_zpow, zpow_neg]
  -- every element is Z^i or Z^i F
  let S : Subgroup (G ⧸ R f z p q) :=
    { carrier := {x | ∃ i : ℤ, x = Z ^ i ∨ x = Z ^ i * F}
      mul_mem' := by
        rintro x y ⟨i, rfl | rfl⟩ ⟨l, rfl | rfl⟩
        · exact ⟨i + l, Or.inl (zpow_add Z i l).symm⟩
        · exact ⟨i + l, Or.inr (by rw [zpow_add, mul_assoc])⟩
        · refine ⟨i - l, Or.inr ?_⟩
          have := hconj l
          calc Z ^ i * F * Z ^ l = Z ^ i * (F * Z ^ l * F) * F := by simp only [mul_assoc, hF, mul_one]
            _ = Z ^ (i - l) * F := by rw [this, ← zpow_add, sub_eq_add_neg]
        · refine ⟨i - l, Or.inl ?_⟩
          have := hconj l
          calc Z ^ i * F * (Z ^ l * F) = Z ^ i * (F * Z ^ l * F) := by simp only [mul_assoc]
            _ = Z ^ (i - l) := by rw [this, ← zpow_add, sub_eq_add_neg]
      one_mem' := ⟨0, Or.inl (zpow_zero Z).symm⟩
      inv_mem' := by
        rintro x ⟨i, rfl | rfl⟩
        · exact ⟨-i, Or.inl (zpow_neg Z i).symm⟩
        · refine ⟨i, Or.inr ?_⟩
          rw [mul_inv_rev, hFi, ← zpow_neg]
          have := hconj (-i)
          rw [neg_neg] at this
          calc F * Z ^ (-i) = (F * Z ^ (-i) * F) * F := by rw [mul_assoc _ F, hF, mul_one]
            _ = Z ^ i * F := by rw [this] }
  have hS : S = ⊤ := by
    have hsurj : Function.Surjective φ := QuotientGroup.mk'_surjective _
    have : (Subgroup.closure ({f, z} : Set G)).map φ = ⊤ := by
      rw [htop, Subgroup.map_top_of_surjective _ hsurj]
    rw [MonoidHom.map_closure] at this
    rw [eq_top_iff, ← this, Subgroup.closure_le]
    rintro x ⟨y, hy, rfl⟩
    rcases hy with rfl | rfl
    · exact ⟨0, Or.inr (by simp [F])⟩
    · exact ⟨1, Or.inl (by simp [Z])⟩
  -- count
  have hcover : ∀ x : G ⧸ R f z p q, x ∈ (Finset.range (orderOf Z) ×ˢ (Finset.univ : Finset Bool)).image
      (fun ib : ℕ × Bool => Z ^ ib.1 * (if ib.2 then F else 1)) := by
    intro x
    have hx : x ∈ S := by rw [hS]; trivial
    obtain ⟨i, rfl | rfl⟩ := hx
    · refine Finset.mem_image.2 ⟨((i % orderOf Z).toNat, false), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
        have hpos : 0 < (orderOf Z : ℤ) := by rw [hj]; positivity
        have := Int.emod_lt_of_pos i hpos
        have := Int.emod_nonneg i hpos.ne'
        omega
      · have hpos : 0 < (orderOf Z : ℤ) := by rw [hj]; positivity
        simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg i hpos.ne'), zpow_mod_orderOf]
    · refine Finset.mem_image.2 ⟨((i % orderOf Z).toNat, true), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
        have hpos : 0 < (orderOf Z : ℤ) := by rw [hj]; positivity
        have := Int.emod_lt_of_pos i hpos
        have := Int.emod_nonneg i hpos.ne'
        omega
      · have hpos : 0 < (orderOf Z : ℤ) := by rw [hj]; positivity
        simp only [↓reduceIte]
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg i hpos.ne'), zpow_mod_orderOf]
  haveI : Fintype (G ⧸ R f z p q) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  calc Finset.univ.card ≤ ((Finset.range (orderOf Z) ×ˢ (Finset.univ : Finset Bool)).image
        (fun ib : ℕ × Bool => Z ^ ib.1 * (if ib.2 then F else 1))).card :=
        Finset.card_le_card fun x _ => hcover x
    _ ≤ (Finset.range (orderOf Z) ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_image_le
    _ = 2 * orderOf Z := by simp [mul_comm]
    _ ≤ 2 * orderOf z := Nat.mul_le_mul_left 2 (Nat.le_of_dvd (orderOf_pos z) (orderOf_map_dvd φ z))

omit [Finite G] in
/-- `|D| = |G| · |R|`: the first projection `D → G` is onto with kernel `≅ R`. -/
lemma card_D : Nat.card (D f z p q) = Nat.card G * Nat.card (R f z p q) := by
  set π : D f z p q →* G := (MonoidHom.fst G G).comp (D f z p q).subtype
  have hsurj : Function.Surjective π := by
    intro g
    have hg : g ∈ (D f z p q).map (MonoidHom.fst G G) := by rw [map_fst_D hf hz htop hpq]; trivial
    obtain ⟨d, hd, rfl⟩ := hg
    exact ⟨⟨d, hd⟩, rfl⟩
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hsurj).toEquiv] at h1
  rw [h1]
  congr 1
  refine Nat.card_congr
    { toFun := fun d => ⟨d.1.1.2, by
        have h := d.2
        rw [MonoidHom.mem_ker] at h
        show ((1 : G), d.1.1.2) ∈ D f z p q
        have : ((1 : G), d.1.1.2) = d.1.1 := by ext; exact h.symm; rfl
        rw [this]; exact d.1.2⟩
      invFun := fun r => ⟨⟨(1, r.1), r.2⟩, by simp [π]⟩
      left_inv := fun d => by
        have h := d.2
        rw [MonoidHom.mem_ker] at h
        ext
        · exact h.symm
        · rfl
      right_inv := fun r => rfl }

/-- **Lemma 3 (abstract), MacAulay's conjecture.** Let `G = ⟨f, z⟩` be a finite group with
`f² = 1`, `z` of `2`-power order, and `q − p` odd. Put `a = f z^p`, `b = f z^q` and
`D = ⟨(a,b),(b,a)⟩ ≤ G × G`. Then `|G|² ≤ |D| · 2 ord(z)`: the common quotient `G/R` of the
subdirect product `D` is a quotient of the dihedral group of order `2 ord(z)`. -/
theorem card_sq_le : Nat.card G ^ 2 ≤ Nat.card (D f z p q) * (2 * orderOf z) := by
  have := R_normal hf hz htop hpq
  rw [card_D hf hz htop hpq, sq,
    Subgroup.card_eq_card_quotient_mul_card_subgroup (R f z p q)]
  have := card_quotient_le hf hz htop hpq
  calc Nat.card (G ⧸ R f z p q) * Nat.card (R f z p q) *
        (Nat.card (G ⧸ R f z p q) * Nat.card (R f z p q))
      = Nat.card (G ⧸ R f z p q) * Nat.card (R f z p q) * Nat.card (R f z p q) *
          Nat.card (G ⧸ R f z p q) := by ring
    _ ≤ Nat.card (G ⧸ R f z p q) * Nat.card (R f z p q) * Nat.card (R f z p q) *
          (2 * orderOf z) := Nat.mul_le_mul_left _ this

end Lemma3



/-- **Lemma 1, the stabiliser (abstract).** Let `σ : G →* ℤˣ` be the root-flip sign, `G = ⟨f, y⟩`
with `f² = 1`, `σ f = −1`, `σ y = 1`. Then `ker σ = ⟨y, f y f⟩`. -/
theorem ker_eq_closure (σ : G →* ℤˣ) {f y : G} (hf : f * f = 1) (hσf : σ f = -1) (hσy : σ y = 1)
    (htop : Subgroup.closure {f, y} = ⊤) : σ.ker = Subgroup.closure {y, f * y * f} := by
  set H := Subgroup.closure {y, f * y * f}
  have hy : y ∈ H := Subgroup.subset_closure (by simp)
  have hfyf : f * y * f ∈ H := Subgroup.subset_closure (by simp)
  have hfi : f⁻¹ = f := inv_eq_of_mul_eq_one_right hf
  apply le_antisymm
  · intro g hg
    have key : ∀ x ∈ Subgroup.closure ({f, y} : Set G), x ∈ H ∨ f⁻¹ * x ∈ H := by
      intro x hx
      induction hx using Subgroup.closure_induction_left with
      | one => exact Or.inl H.one_mem
      | mul_left a ha x _ ih =>
        rcases ha with rfl | rfl
        · rcases ih with h | h
          · right; rwa [← mul_assoc, inv_mul_cancel, one_mul]
          · left; rwa [hfi] at h
        · rcases ih with h | h
          · exact Or.inl (H.mul_mem hy h)
          · right
            have : f⁻¹ * (a * x) = (f * a * f) * (f⁻¹ * x) := by
              rw [hfi]; simp only [mul_assoc, ← mul_assoc f f x, hf, one_mul]
            rw [this]; exact H.mul_mem hfyf h
      | inv_mul_cancel a ha x _ ih =>
        rcases ha with rfl | rfl
        · rw [hfi]
          rcases ih with h | h
          · right; rwa [← mul_assoc, hf, one_mul]
          · left; rwa [hfi] at h
        · rcases ih with h | h
          · exact Or.inl (H.mul_mem (H.inv_mem hy) h)
          · right
            have : f⁻¹ * (a⁻¹ * x) = (f * a * f)⁻¹ * (f⁻¹ * x) := by
              rw [hfi]; simp only [mul_inv_rev, hfi, mul_assoc, ← mul_assoc f f x, hf, one_mul]
            rw [this]; exact H.mul_mem (H.inv_mem hfyf) h
    rcases key g (htop ▸ trivial) with h | h
    · exact h
    · exfalso
      have h1 : σ (f⁻¹ * g) = 1 := by
        have : H ≤ σ.ker := by
          rw [Subgroup.closure_le]
          rintro x (rfl | rfl)
          · exact hσy
          · simp [MonoidHom.mem_ker, hσf, hσy]
        exact this h
      rw [map_mul, MonoidHom.mem_ker.1 hg, mul_one, map_inv, hσf] at h1
      exact absurd h1 (by decide)
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact hσy
    · simp [MonoidHom.mem_ker, hσf, hσy]

/-- Consequently `|G| = 2 |ker σ|` (index 2). -/
theorem card_eq_two_mul_ker [Finite G] (σ : G →* ℤˣ) {f : G} (hσf : σ f = -1) :
    Nat.card G = 2 * Nat.card σ.ker := by
  have hsurj : Function.Surjective σ := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one σ⟩
    · exact ⟨f, hσf⟩
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup σ.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective σ hsurj).toEquiv]
  rw [Nat.card_eq_fintype_card, Fintype.card_units_int]


/-- `⌈(2^n + 3n)/6⌉`, the exponent of `|J_n| = |K_n|`. -/
def jexp (n : ℕ) : ℕ := (2 ^ n + 3 * n + 5) / 6

lemma two_pow_mod_three (n : ℕ) : 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp [h, show (n + 1) % 2 = 1 by omega]
    · simp [h, show (n + 1) % 2 = 0 by omega]

lemma jexp_ceil (n : ℕ) : 6 * jexp n ≥ 2 ^ n + 3 * n ∧ 6 * jexp n < 2 ^ n + 3 * n + 6 := by
  unfold jexp; generalize 2 ^ n = X; omega

/-- **MacAulay's order recursion in exponents.** `j₁ = 1`, `j₂ = 2`, and for `n ≥ 2`
`j_n = 2 j_{n−1} − ⌊(n−1)/2⌋` (i.e. `|J_n| = 2|J_{n−1}|² / 2^{⌊(n−1)/2⌋+1}`). -/
theorem jexp_rec (n : ℕ) (hn : 2 ≤ n) : jexp n + (n - 1) / 2 = 2 * jexp (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold jexp
  have h := two_pow_mod_three m
  have h0 : 2 ^ m % 2 = 0 := by
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    simp [pow_succ]
  rw [pow_succ]
  generalize 2 ^ m = X at h h0 ⊢
  split_ifs at h <;> omega

theorem jexp_one : jexp 1 = 1 := by decide
theorem jexp_two : jexp 2 = 2 := by decide

/-- **Theorem (counting step).** Suppose orders `k_n ≤ j_n` (MacAulay's `K_n ⊆ J_n`),
`j_n · 2^{c_n} = 2 j_{n−1}²` (MacAulay's Lemma 4) and `k_n · 2^{c_n} ≥ 2 k_{n−1}²` (Lemmas 1 and 3),
for `n ≥ 3`, and `k₂ = j₂`. Then `k_n = j_n` for all `n ≥ 2`. -/
theorem orders_eq (k j c : ℕ → ℕ) (hle : ∀ n, k n ≤ j n)
    (hJ : ∀ n, 3 ≤ n → j n * 2 ^ c n = 2 * j (n - 1) ^ 2)
    (hK : ∀ n, 3 ≤ n → 2 * k (n - 1) ^ 2 ≤ k n * 2 ^ c n) (h2 : k 2 = j 2) :
    ∀ n, 2 ≤ n → k n = j n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h2
  | succ n hn ih =>
    have h1 := hJ (n + 1) (by omega)
    have h2 := hK (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h1 h2
    rw [ih] at h2
    have : j (n + 1) * 2 ^ c (n + 1) ≤ k (n + 1) * 2 ^ c (n + 1) := h1 ▸ h2
    exact le_antisymm (hle _) (Nat.le_of_mul_le_mul_right this (by positivity))

/-- **Lemma 2, exponent recursion.** `e(m) ≤ 2 e(m−2)` with `e(1), e(2) ≤ 2` gives
`e(m) ≤ 2^{⌈m/2⌉}`; hence `ord(y_m) ≤ e(m−1) ≤ 2^{⌊m/2⌋}`. -/
theorem exponent_bound (e : ℕ → ℕ) (h1 : e 1 ≤ 2) (h2 : e 2 ≤ 2)
    (hrec : ∀ m, 3 ≤ m → e m ≤ 2 * e (m - 2)) : ∀ m, 1 ≤ m → e m ≤ 2 ^ ((m + 1) / 2) := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | h3
    · simpa using h1
    · simpa using h2
    · have := ih (m - 2) (by omega) (by omega)
      have hr := hrec m h3
      calc e m ≤ 2 * 2 ^ ((m - 2 + 1) / 2) := by omega
        _ = 2 ^ ((m + 1) / 2) := by
          rw [← pow_succ']; congr 1; omega

end Kol.MC
