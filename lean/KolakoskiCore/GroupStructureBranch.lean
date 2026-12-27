/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.GroupStructureRel3
import KolakoskiCore.SmoothHullGroupOrder

/-!
# group-structure, §3: Corollary 3.1 (weak regular branching over `K₀`)

`ab : H → ℤ²` is the abelianization of Proposition 1.3, with coordinates `(i, j)`
(`ai`, `aj`). `L₀ = ker(χ|_H)` and `K₀ = ker ab = H′`.

* `cor31_L0`, `cor31_L0_of_sec`, `cor31_L0_onto`: in section coordinates,
  `L₀ = {(g, h) ∈ H × H : ab(h) = −ab(g)}`.
* `cor31_K0`, `cor31_K0_of_sec`, `cor31_K0_onto`:
  `K₀ = {(g, h) ∈ L₀ × L₀ : ab(h) = −ab(g)}`; in particular `K₀ ⊇ K₀ × K₀` (`K0_prod`).
* (5): `f = [x, y] = x y x⁻¹ y⁻¹ = (w, w⁻¹)` with `w = [A, B] = A B A⁻¹ B⁻¹ = y x y⁻²`, and
  `K₀ = (K₀ × K₀) ⋊ ⟨f⟩` (`cor31_semidirect`, `cor31_semidirect_unique`); `K₀ ≠ 1`
  (`fc_ne_one`).
* Level-transitivity (`level_transitive`), for the faithful action `SHG.act` of `levG n`.
* Theorem 3.2, step 1, lower bound: `q(k) = l(k|₀) + 2m(k|₀) + 2m(k|₁) mod 4` is a
  homomorphism `K₀ → C₄` (`qHom`), invariant under conjugation by `H` (`qHom_conj_H`), with
  `q(f) = 1` (`qHom_fc`); so `B₀ = K₀/[H, K₀]` maps onto `C₄` (`B0_maps_onto_C4`).

Convention: `[a, b] = a⁻¹b⁻¹ab`; Lean's `gA, gB` are MacAulay's generators (the note's `A, B`
are their inverses), so the note's `w = yxy⁻²` appears here as `wc = [A, B] = x⁻¹y⁻¹x²`.
-/

namespace Kol.GS

open BinaryTreeAut

/-- `ab : H → ℤ²` (Proposition 1.3). -/
noncomputable def abH : H →* Multiplicative ℤ × Multiplicative ℤ :=
  abelianizationH.toMonoidHom.comp Group.Abelianization.of

/-- The coordinates `(i, j)` of `ab`. -/
noncomputable def ai (h : H) : ℤ := Multiplicative.toAdd (abH h).1
noncomputable def aj (h : H) : ℤ := Multiplicative.toAdd (abH h).2

lemma ab_ext {h h' : H} (hi : ai h = ai h') (hj : aj h = aj h') : abH h = abH h' :=
  Prod.ext (Multiplicative.toAdd.injective hi) (Multiplicative.toAdd.injective hj)

lemma ab_one {h : H} (hi : ai h = 0) (hj : aj h = 0) : abH h = 1 :=
  (ab_ext (h' := 1) (by simpa [ai] using hi) (by simpa [aj] using hj)).trans (map_one _)

lemma ai_mul (h h' : H) : ai (h * h') = ai h + ai h' := by simp [ai]
lemma aj_mul (h h' : H) : aj (h * h') = aj h + aj h' := by simp [aj]
lemma ai_inv (h : H) : ai h⁻¹ = -ai h := by simp [ai]
lemma aj_inv (h : H) : aj h⁻¹ = -aj h := by simp [aj]

/-- The section characters: `χ(h|₀) = i + 2j`, `χ(h|₁) = 2i + j`. -/
lemma sec_chi (h : H) : Multiplicative.toAdd (chi ((secG h).left 1)) = ai h + 2 * aj h ∧
    Multiplicative.toAdd (chi ((secG h).left fl)) = 2 * ai h + aj h := by
  have e : toAb (abH h) = Group.Abelianization.of h := by
    simp only [abH, abelianizationH, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    exact MulEquiv.apply_symm_apply (MulEquiv.ofBijective toAb _) _
  have := fromAb_toAb (abH h).1 (abH h).2
  rw [Prod.mk.eta, e] at this
  have h1 := congrArg (fun q => Multiplicative.toAdd q.1) this
  have h2 := congrArg (fun q => Multiplicative.toAdd q.2) this
  simp only [fromAb, Group.Abelianization.lift_apply_of, MonoidHom.comp_apply, secH,
    MonoidHom.coe_mk, OneHom.coe_mk] at h1 h2
  simp only [toAdd_mul, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat] at h1 h2
  constructor
  · exact h1
  · exact h2

lemma eta_range {h : G} (hh : h ∈ H) : ∃ w, eta w = h := by
  have hset : Set.range (fun c : Bool => if c then y else x) = {x, y} := by
    ext g; constructor
    · rintro ⟨c, rfl⟩; cases c <;> simp
    · rintro (rfl | rfl)
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  have hr : h ∈ eta.range := by
    rw [eta, FreeGroup.range_lift_eq_closure, hset, ← H_eq_closure]; exact hh
  exact hr

lemma chi_eta (w : F) : chi (eta w) = expX w * expY w := by
  have : chi.comp eta = expX * expY := by
    ext c; cases c <;> simp [eta, expX, expY, y]
  exact DFunLike.congr_fun this w

lemma ab_eta (w : F) : ai ⟨eta w, eta_mem_H w⟩ = Multiplicative.toAdd (expX w) ∧
    aj ⟨eta w, eta_mem_H w⟩ = Multiplicative.toAdd (expY w) := by
  obtain ⟨h0, h1⟩ := sec_chi ⟨eta w, eta_mem_H w⟩
  have s := secG_eta w
  simp only [s] at h0 h1
  simp only [wk, one_ne_fl.symm, ↓reduceIte] at h0 h1
  rw [(chi_secs w).1] at h0
  rw [(chi_secs w).2] at h1
  simp only [toAdd_mul, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat] at h0 h1
  constructor <;> omega

/-- `χ = i + j` on `H`. -/
lemma chi_H (h : H) : Multiplicative.toAdd (chi h) = ai h + aj h := by
  obtain ⟨w, hw⟩ := eta_range h.2
  have e : h = ⟨eta w, eta_mem_H w⟩ := Subtype.ext hw.symm
  rw [e, chi_eta, (ab_eta w).1, (ab_eta w).2]; simp

/-- The `D∞` part of `q` on `H` is `ρ^{i−j}`. -/
lemma qG_H (h : H) : (qG h).1 = rr (ai h - aj h) := by
  obtain ⟨w, hw⟩ := eta_range h.2
  have e : h = ⟨eta w, eta_mem_H w⟩ := Subtype.ext hw.symm
  rw [e, (ab_eta w).1, (ab_eta w).2]
  exact congrArg Prod.fst (qG_eta w)

/-- The `C₃` part of `q` is `χ mod 3`. -/
lemma qG_snd (g : G) :
    (qG g).2 = Multiplicative.ofAdd ((Multiplicative.toAdd (chi g) : ℤ) : ZMod 3) := rfl

lemma sec_mem_H_of_chi {g : G} (hg : Multiplicative.toAdd (chi g) % 2 = 0) (z : C2) :
    (secG g).left z ∈ H := by
  show rho _ = 1
  rw [rho_sec]
  have : ((Multiplicative.toAdd (chi g) : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (Int.dvd_of_emod_eq_zero hg)
  rw [this]; rfl

/-! ### `L₀` -/

/-- `L₀ = ker(χ|_H)`. -/
def L0 : Subgroup G := H ⊓ chi.ker

lemma mem_L0 {g : G} : g ∈ L0 ↔ g ∈ H ∧ Multiplicative.toAdd (chi g) = 0 := by
  simp [L0, MonoidHom.mem_ker]

lemma ab_opp {a b : H} (hi : ai b = -ai a) (hj : aj b = -aj a) : abH b = (abH a)⁻¹ := by
  rw [← map_inv]; exact ab_ext (by rw [ai_inv, hi]) (by rw [aj_inv, hj])

lemma ab_opp' {a b : H} (h : abH b = (abH a)⁻¹) : ai b = -ai a ∧ aj b = -aj a := by
  rw [← map_inv] at h
  have h1 := congrArg (fun q => Multiplicative.toAdd q.1) h
  have h2 := congrArg (fun q => Multiplicative.toAdd q.2) h
  exact ⟨by simpa [ai] using h1, by simpa [aj] using h2⟩

/-- **Corollary 3.1, `L₀`, ⊆.** -/
theorem cor31_L0 {g : G} (hg : g ∈ L0) :
    ∃ a b : H, secG g = wk (a : G) b 1 ∧ abH b = (abH a)⁻¹ := by
  rw [mem_L0] at hg
  obtain ⟨hH, hc⟩ := hg
  have h2 : Multiplicative.toAdd (chi g) % 2 = 0 := by omega
  refine ⟨⟨_, sec_mem_H_of_chi h2 1⟩, ⟨_, sec_mem_H_of_chi h2 fl⟩, secG_of_mem_H hH, ?_⟩
  set a : H := ⟨_, sec_mem_H_of_chi h2 1⟩
  set b : H := ⟨_, sec_mem_H_of_chi h2 fl⟩
  obtain ⟨s0, s1⟩ := sec_chi ⟨g, hH⟩
  have cg := chi_H ⟨g, hH⟩
  have ca := chi_H a
  have cb := chi_H b
  have hf := congrArg Prod.fst (sec_mem_fibre hH)
  change (qG b).1 = lamD (qG a).1 at hf
  rw [qG_H, qG_H, rr, rr] at hf
  simp only [lamD, MonoidHom.coe_mk, OneHom.coe_mk, lamDf] at hf
  have hd : (ai b - aj b : ℤ) = -(ai a - aj a) := DihedralGroup.r.inj hf
  change Multiplicative.toAdd (chi ((secG g).left 1)) = _ at ca
  change Multiplicative.toAdd (chi ((secG g).left fl)) = _ at cb
  dsimp only at cg s0 s1 ca cb
  clear_value a b
  have e0 := ca.symm.trans s0
  have e1 := cb.symm.trans s1
  have e2 := hc.symm.trans cg
  apply ab_opp <;> omega

/-- **Corollary 3.1, `L₀`, ⊇.** -/
theorem cor31_L0_of_sec {g : G} (a b : H) (hs : secG g = wk (a : G) b 1)
    (hab : abH b = (abH a)⁻¹) : g ∈ L0 := by
  have hH : g ∈ H := by show (secG g).right = 1; rw [hs]; rfl
  obtain ⟨s0, s1⟩ := sec_chi ⟨g, hH⟩
  simp only [hs, wk, one_ne_fl.symm, ↓reduceIte] at s0 s1
  have ca := chi_H a
  have cb := chi_H b
  have cg := chi_H ⟨g, hH⟩
  obtain ⟨hi, hj⟩ := ab_opp' hab
  rw [mem_L0]; refine ⟨hH, ?_⟩
  dsimp only at cg ca cb
  omega

/-- **Corollary 3.1, `L₀`, onto** (uses Theorem 2.1(b)). -/
theorem cor31_L0_onto (a b : H) (hab : abH b = (abH a)⁻¹) :
    ∃ g ∈ L0, secG g = wk (a : G) b 1 := by
  obtain ⟨hi, hj⟩ := ab_opp' hab
  have hq : qG b = lam (qG a) := by
    refine Prod.ext ?_ ?_
    · change (qG b).1 = lamD (qG a).1
      rw [qG_H, qG_H, rr, rr]
      simp only [lamD, MonoidHom.coe_mk, OneHom.coe_mk, lamDf]
      have hd : (ai b - aj b : ℤ) = -(ai a - aj a) := by omega
      rw [hd]; rfl
    · change (qG b).2 = ((qG a).2)⁻¹
      rw [qG_snd, qG_snd, chi_H, chi_H, ← ofAdd_neg]
      congr 1; rw [hi, hj]; push_cast; ring
  obtain ⟨g, -, hg⟩ := thm21b_uncond hq
  exact ⟨g, cor31_L0_of_sec a b hg hab, hg⟩

/-! ### `K₀ = H′` -/

/-- `K₀ = ker ab`, the commutator subgroup of `H`, as a subgroup of `G`. -/
noncomputable def K0 : Subgroup G := abH.ker.map H.subtype

lemma mem_K0 {g : G} : g ∈ K0 ↔ ∃ hg : g ∈ H, ai ⟨g, hg⟩ = 0 ∧ aj ⟨g, hg⟩ = 0 := by
  constructor
  · rintro ⟨h, hk, rfl⟩
    refine ⟨h.2, ?_, ?_⟩
    · show Multiplicative.toAdd (abH h).1 = 0
      rw [MonoidHom.mem_ker.1 hk]; rfl
    · show Multiplicative.toAdd (abH h).2 = 0
      rw [MonoidHom.mem_ker.1 hk]; rfl
  · rintro ⟨hg, hi, hj⟩
    exact ⟨⟨g, hg⟩, MonoidHom.mem_ker.2 (ab_one hi hj), rfl⟩

lemma mem_L0_H {a : H} : (a : G) ∈ L0 ↔ ai a + aj a = 0 := by
  rw [mem_L0, ← chi_H]; exact ⟨fun h => h.2, fun h => ⟨a.2, h⟩⟩

lemma K0_le_L0 : K0 ≤ L0 := by
  intro g hg
  obtain ⟨hH, hi, hj⟩ := mem_K0.1 hg
  exact mem_L0_H (a := ⟨g, hH⟩) |>.2 (by omega)

/-- **Corollary 3.1, `K₀`, ⊆.** -/
theorem cor31_K0 {g : G} (hg : g ∈ K0) : ∃ a b : H, secG g = wk (a : G) b 1 ∧
    (a : G) ∈ L0 ∧ (b : G) ∈ L0 ∧ abH b = (abH a)⁻¹ := by
  obtain ⟨a, b, hs, hab⟩ := cor31_L0 (K0_le_L0 hg)
  obtain ⟨hH, hi, hj⟩ := mem_K0.1 hg
  obtain ⟨s0, s1⟩ := sec_chi ⟨g, hH⟩
  dsimp only at s0 s1
  rw [hs] at s0 s1
  simp only [wk, one_ne_fl.symm, ↓reduceIte] at s0 s1
  have ca := chi_H a
  have cb := chi_H b
  refine ⟨a, b, hs, mem_L0_H.2 (by omega), mem_L0_H.2 (by omega), hab⟩

/-- **Corollary 3.1, `K₀`, ⊇.** -/
theorem cor31_K0_of_sec {g : G} (a b : H) (hs : secG g = wk (a : G) b 1)
    (ha : (a : G) ∈ L0) (hb : (b : G) ∈ L0) (_hab : abH b = (abH a)⁻¹) : g ∈ K0 := by
  have hH : g ∈ H := by show (secG g).right = 1; rw [hs]; rfl
  obtain ⟨s0, s1⟩ := sec_chi ⟨g, hH⟩
  dsimp only at s0 s1
  rw [hs] at s0 s1
  simp only [wk, one_ne_fl.symm, ↓reduceIte] at s0 s1
  have ca := chi_H a
  have cb := chi_H b
  have ha' := mem_L0_H.1 ha
  have hb' := mem_L0_H.1 hb
  exact mem_K0.2 ⟨hH, by omega, by omega⟩

/-- **Corollary 3.1, `K₀`, onto.** -/
theorem cor31_K0_onto (a b : H) (ha : (a : G) ∈ L0) (hb : (b : G) ∈ L0)
    (hab : abH b = (abH a)⁻¹) : ∃ g ∈ K0, secG g = wk (a : G) b 1 := by
  obtain ⟨g, -, hg⟩ := cor31_L0_onto a b hab
  exact ⟨g, cor31_K0_of_sec a b hg ha hb hab, hg⟩

lemma ab_K0 {k : G} (hk : k ∈ K0) : abH ⟨k, (mem_K0.1 hk).1⟩ = 1 := by
  obtain ⟨_, hi, hj⟩ := mem_K0.1 hk
  exact ab_one hi hj

/-- **Corollary 3.1:** `K₀ ⊇ K₀ × K₀`. -/
theorem K0_prod {k k' : G} (hk : k ∈ K0) (hk' : k' ∈ K0) : ∃ g ∈ K0, secG g = wk k k' 1 := by
  obtain ⟨g, hg, hs⟩ := cor31_K0_onto ⟨k, (mem_K0.1 hk).1⟩ ⟨k', (mem_K0.1 hk').1⟩
    (K0_le_L0 hk) (K0_le_L0 hk') (by rw [ab_K0 hk, ab_K0 hk', inv_one])
  exact ⟨g, hg, hs⟩

/-! ### (5): `K₀ = (K₀ × K₀) ⋊ ⟨f⟩` -/

/-- `f = [x, y] = x⁻¹ y⁻¹ x y`. -/
def fc : G := x⁻¹ * y⁻¹ * x * y
/-- `w = [A, B] = A⁻¹ B⁻¹ A B`; in terms of `x, y` it is `x⁻¹ y⁻¹ x²` (`w_eq`). -/
def wc : G := gA⁻¹ * gB⁻¹ * gA * gB

lemma secG_fc : secG fc = wk wc wc⁻¹ 1 := by
  simp only [fc, map_mul, map_inv, secG_x, secG_y, wk_inv_one, wk_mul_one]
  rw [wk_inj]; exact ⟨by simp only [wc], by simp only [wc]; group, rfl⟩

lemma w_eq : wc = x⁻¹ * y⁻¹ * x ^ 2 := by
  have hy : y = s * x * s := rfl
  rw [wc, A_eq, B_eq, hy]
  have := s_sq
  have hs : s⁻¹ = s := s_inv
  simp only [mul_inv_rev, hs, sq]
  calc x⁻¹ * s * (x⁻¹ * x⁻¹ * s) * (s * x) * (s * (x * x))
      = x⁻¹ * s * x⁻¹ * x⁻¹ * (s * s) * x * s * (x * x) := by group
    _ = x⁻¹ * (s * x⁻¹ * s) * (x * x) := by rw [this]; group

lemma ai_hx : ai hx = 1 := by simp [ai, abH, abelianizationH_x]
lemma aj_hx : aj hx = 0 := by simp [aj, abH, abelianizationH_x]
lemma ai_hy : ai hy = 0 := by simp [ai, abH, abelianizationH_y]
lemma aj_hy : aj hy = 1 := by simp [aj, abH, abelianizationH_y]

lemma ai_zpow (h : H) (n : ℤ) : ai (h ^ n) = n * ai h := by simp [ai]
lemma aj_zpow (h : H) (n : ℤ) : aj (h ^ n) = n * aj h := by simp [aj]

/-- `w ∈ H`, with `ab(w) = (1, −1)`. -/
def hw : H := hx⁻¹ * hy⁻¹ * hx ^ 2

lemma hw_coe : (hw : G) = wc := by rw [w_eq]; rfl

lemma ai_hw : ai hw = 1 := by
  simp only [hw, ai_mul, ai_inv, ai_hx, ai_hy, sq]; norm_num
lemma aj_hw : aj hw = -1 := by
  simp only [hw, aj_mul, aj_inv, aj_hx, aj_hy, sq]; norm_num

lemma fc_mem_K0 : fc ∈ K0 := by
  have hH : fc ∈ H := by show (secG fc).right = 1; rw [secG_fc]; rfl
  refine mem_K0.2 ⟨hH, ?_, ?_⟩
  · have : (⟨fc, hH⟩ : H) = hx⁻¹ * hy⁻¹ * hx * hy := rfl
    rw [this]; simp only [ai_mul, ai_inv, ai_hx, ai_hy]; ring
  · have : (⟨fc, hH⟩ : H) = hx⁻¹ * hy⁻¹ * hx * hy := rfl
    rw [this]; simp only [aj_mul, aj_inv, aj_hx, aj_hy]; ring

lemma wc_ne_one : wc ≠ 1 := by
  intro h
  have : hw = 1 := Subtype.ext (by rw [hw_coe, h]; rfl)
  have h1 := ai_hw
  rw [this] at h1
  simp [ai] at h1

/-- `K₀ ≠ 1`: `f ≠ 1`. -/
theorem fc_ne_one : fc ≠ 1 := by
  intro h
  have := secG_fc
  rw [h, map_one, wk_one, wk_inj] at this
  exact wc_ne_one this.1.symm

/-- **(5), existence.** Every `k ∈ K₀` is `fⁿ · (k₀, k₁)` with `k₀, k₁ ∈ K₀`, i.e.
`k = fⁿ g` with `g ∈ K₀`, `secG g = (k₀, k₁)`. -/
theorem cor31_semidirect {k : G} (hk : k ∈ K0) : ∃ n : ℤ, ∃ g ∈ K0, ∃ k0 ∈ K0, ∃ k1 ∈ K0,
    k = fc ^ n * g ∧ secG g = wk k0 k1 1 := by
  obtain ⟨a, b, hs, ha, hb, hab⟩ := cor31_K0 hk
  obtain ⟨hi, hj⟩ := ab_opp' hab
  have ha' := mem_L0_H.1 ha
  set n := ai a
  have hgK : fc ^ (-n) * k ∈ K0 := mul_mem (zpow_mem fc_mem_K0 _) hk
  have hsg : secG (fc ^ (-n) * k) = wk ((hw ^ (-n) * a : H) : G) ((hw ^ n * b : H) : G) 1 := by
    rw [map_mul, map_zpow, secG_fc, hs, wk_zpow, wk_mul_one, wk_inj]
    refine ⟨?_, ?_, rfl⟩
    · simp [hw_coe]
    · simp [hw_coe, inv_zpow']
  refine ⟨n, _, hgK, _, ?_, _, ?_, by group, hsg⟩
  · refine mem_K0.2 ⟨(hw ^ (-n) * a).2, ?_, ?_⟩
    · simp only [Subtype.coe_eta, ai_mul, ai_zpow, ai_hw]; ring
    · simp only [Subtype.coe_eta, aj_mul, aj_zpow, aj_hw]; omega
  · refine mem_K0.2 ⟨(hw ^ n * b).2, ?_, ?_⟩
    · simp only [Subtype.coe_eta, ai_mul, ai_zpow, ai_hw]; omega
    · simp only [Subtype.coe_eta, aj_mul, aj_zpow, aj_hw]; omega

/-- **(5), uniqueness.** `⟨f⟩ ∩ (K₀ × K₀) = 1` and `f` has infinite order: if
`fⁿ g = fᵐ g'` with `g, g' ∈ K₀ × K₀` then `n = m` (and so `g = g'`). -/
theorem cor31_semidirect_unique {n m : ℤ} {g g' k0 k1 k0' k1' : G}
    (hk0 : k0 ∈ K0) (hk0' : k0' ∈ K0) (hg : secG g = wk k0 k1 1) (hg' : secG g' = wk k0' k1' 1)
    (h : fc ^ n * g = fc ^ m * g') : n = m := by
  have := congrArg (fun q => (secG q).left 1) h
  rw [map_mul, map_mul, map_zpow, map_zpow, secG_fc, hg, hg', wk_zpow, wk_zpow, wk_mul_one,
    wk_mul_one] at this
  simp only [wk, ↓reduceIte] at this
  obtain ⟨hH, hi, -⟩ := mem_K0.1 hk0
  obtain ⟨hH', hi', -⟩ := mem_K0.1 hk0'
  have e : (hw ^ n * ⟨k0, hH⟩ : H) = hw ^ m * ⟨k0', hH'⟩ :=
    Subtype.ext (by simpa [hw_coe] using this)
  have := congrArg ai e
  simp only [ai_mul, ai_zpow, ai_hw] at this
  omega

/-! ### Level-transitivity

`G` acts on words of length `n` through `levG n` and the faithful action `SHG.act` of
`Aut(T_n)` (`true` is the left child `1`). -/

lemma flips_levG (n : ℕ) (g : G) :
    SHG.flips (levG (n + 1) g) = decide ((secG g).right = fl) := by
  have : rootFlip (levG (n + 1) g) = (secG g).right := by
    show (levG (n + 1) g : RegularWreathProduct (BinaryTreeAut n) C2).right = _
    rw [levG_succ, wmap_right]
  simp only [SHG.flips, this]

lemma sec_levG (n : ℕ) (g : G) (z : C2) :
    sec (levG (n + 1) g) z = levG n ((secG g).left z) := by
  show (levG (n + 1) g : RegularWreathProduct (BinaryTreeAut n) C2).left z = _
  rw [levG_succ, wmap_left]

/-- **Corollary 3.1 (level-transitivity), orbit form.** Every word of length `n` is in the
`G`-orbit of `1ⁿ`. -/
theorem orbit_all : ∀ (n : ℕ) (u : List Bool), u.length = n →
    ∃ g : G, SHG.act n (levG n g) (List.replicate n true) = u
  | 0, u, hu => ⟨1, by rw [List.length_eq_zero_iff.1 hu]; rfl⟩
  | n + 1, [], hu => by simp at hu
  | n + 1, d :: u, hu => by
    obtain ⟨g', hg'⟩ := orbit_all n u (by simpa using hu)
    obtain ⟨w, hw⟩ := phi0_surjective g'
    have h1 : SHG.act (n + 1) (levG (n + 1) (eta w)) (List.replicate (n + 1) true) =
        true :: u := by
      rw [List.replicate_succ, SHG.act_cons, flips_levG, sec_levG, secG_eta]
      simp only [wk]
      simp only [one_ne_fl, decide_false, Bool.xor_false, SHG.enc, ↓reduceIte, hw, hg']
    cases d
    · refine ⟨s * eta w, ?_⟩
      rw [map_mul, SHG.act_mul, h1, SHG.act_cons, flips_levG, sec_levG, secG_s]
      simp only [wk, ↓reduceIte, decide_true, Bool.true_xor, Bool.not_true, SHG.enc,
        Bool.false_eq_true, one_ne_fl.symm, map_one, SHG.act_one]
    · exact ⟨eta w, h1⟩

/-- **Corollary 3.1: `G` is level-transitive.** -/
theorem level_transitive (n : ℕ) (u v : List Bool) (hu : u.length = n) (hv : v.length = n) :
    ∃ g : G, SHG.act n (levG n g) u = v := by
  obtain ⟨g1, h1⟩ := orbit_all n u hu
  obtain ⟨g2, h2⟩ := orbit_all n v hv
  refine ⟨g2 * g1⁻¹, ?_⟩
  rw [← h1, ← SHG.act_mul, ← map_mul, inv_mul_cancel_right, h2]

/-! ### Theorem 3.2, step 1, lower bound: an `H`-invariant `q : K₀ → C₄` with `q(f) = 1` -/

/-- `ab` coordinates as functions on `G` (zero off `H`). -/
noncomputable def aiG (g : G) : ℤ := by
  classical exact if h : g ∈ H then ai ⟨g, h⟩ else 0
noncomputable def ajG (g : G) : ℤ := by
  classical exact if h : g ∈ H then aj ⟨g, h⟩ else 0

lemma aiG_mk {g : G} (hg : g ∈ H) : aiG g = ai ⟨g, hg⟩ := by simp [aiG, hg]
lemma ajG_mk {g : G} (hg : g ∈ H) : ajG g = aj ⟨g, hg⟩ := by simp [ajG, hg]

lemma aiG_mul {g h : G} (hg : g ∈ H) (hh : h ∈ H) : aiG (g * h) = aiG g + aiG h := by
  rw [aiG_mk hg, aiG_mk hh, aiG_mk (mul_mem hg hh), ← ai_mul]; rfl
lemma ajG_mul {g h : G} (hg : g ∈ H) (hh : h ∈ H) : ajG (g * h) = ajG g + ajG h := by
  rw [ajG_mk hg, ajG_mk hh, ajG_mk (mul_mem hg hh), ← aj_mul]; rfl
lemma aiG_inv {g : G} (hg : g ∈ H) : aiG g⁻¹ = -aiG g := by
  rw [aiG_mk hg, aiG_mk (inv_mem hg), ← ai_inv]; rfl
lemma ajG_inv {g : G} (hg : g ∈ H) : ajG g⁻¹ = -ajG g := by
  rw [ajG_mk hg, ajG_mk (inv_mem hg), ← aj_inv]; rfl

/-- `ab` is invariant under conjugation within `H`. -/
lemma aiG_conj {c g : G} (hc : c ∈ H) (hg : g ∈ H) : aiG (c * g * c⁻¹) = aiG g := by
  rw [aiG_mul (mul_mem hc hg) (inv_mem hc), aiG_mul hc hg, aiG_inv hc]; ring
lemma ajG_conj {c g : G} (hc : c ∈ H) (hg : g ∈ H) : ajG (c * g * c⁻¹) = ajG g := by
  rw [ajG_mul (mul_mem hc hg) (inv_mem hc), ajG_mul hc hg, ajG_inv hc]; ring

/-- The letter swap `x ↔ y` of `F`. -/
def swF : F →* F := FreeGroup.lift fun c => FreeGroup.of (!c)

lemma conj_s_eta (w : F) : s * eta w * s = eta (swF w) := by
  have : (MulAut.conj s).toMonoidHom.comp eta = eta.comp swF := FreeGroup.ext_hom _ _ fun c => by
    cases c
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, eta, swF,
        FreeGroup.lift_apply_of, Bool.not_false, ↓reduceIte, s_inv]
      rfl
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, eta, swF,
        FreeGroup.lift_apply_of, Bool.not_true, ↓reduceIte, s_inv, Bool.false_eq_true]
      exact s_y_s
  have h := DFunLike.congr_fun this w
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, s_inv] at h
  exact h

lemma expX_swF (w : F) : expX (swF w) = expY w := by
  have : expX.comp swF = expY := FreeGroup.ext_hom _ _ fun c => by
    cases c <;> simp [expX, expY, swF]
  exact DFunLike.congr_fun this w
lemma expY_swF (w : F) : expY (swF w) = expX w := by
  have : expY.comp swF = expX := FreeGroup.ext_hom _ _ fun c => by
    cases c <;> simp [expX, expY, swF]
  exact DFunLike.congr_fun this w

lemma aiG_eta (w : F) : aiG (eta w) = Multiplicative.toAdd (expX w) := by
  rw [aiG_mk (eta_mem_H w)]; exact (ab_eta w).1
lemma ajG_eta (w : F) : ajG (eta w) = Multiplicative.toAdd (expY w) := by
  rw [ajG_mk (eta_mem_H w)]; exact (ab_eta w).2

/-- Conjugation by `s` swaps the coordinates of `ab`. -/
lemma ab_s {g : G} (hg : g ∈ H) : aiG (s * g * s) = ajG g ∧ ajG (s * g * s) = aiG g := by
  obtain ⟨w, rfl⟩ := eta_range hg
  rw [conj_s_eta, aiG_eta, ajG_eta, aiG_eta, ajG_eta, expX_swF, expY_swF]; exact ⟨rfl, rfl⟩

lemma conj_mem_H' {c g : G} (hg : g ∈ H) : c * g * c⁻¹ ∈ H :=
  (inferInstance : H.Normal).conj_mem g hg c

/-- Conjugation by `A` or `B` swaps the coordinates of `ab`. -/
lemma ab_A {g : G} (hg : g ∈ H) :
    aiG (gA * g * gA⁻¹) = ajG g ∧ ajG (gA * g * gA⁻¹) = aiG g := by
  have e : gA * g * gA⁻¹ = s * (x * g * x⁻¹) * s := by rw [A_eq, mul_inv_rev, s_inv]; group
  rw [e, (ab_s (conj_mem_H' hg)).1, (ab_s (conj_mem_H' hg)).2, aiG_conj x_mem_H hg,
    ajG_conj x_mem_H hg]
  exact ⟨rfl, rfl⟩

lemma ab_B {g : G} (hg : g ∈ H) :
    aiG (gB * g * gB⁻¹) = ajG g ∧ ajG (gB * g * gB⁻¹) = aiG g := by
  have hx2 : x ^ 2 ∈ H := pow_mem x_mem_H 2
  have e : gB * g * gB⁻¹ = s * (x ^ 2 * g * (x ^ 2)⁻¹) * s := by
    rw [B_eq, mul_inv_rev, s_inv]; group
  rw [e, (ab_s (conj_mem_H' hg)).1, (ab_s (conj_mem_H' hg)).2, aiG_conj hx2 hg,
    ajG_conj hx2 hg]
  exact ⟨rfl, rfl⟩

lemma ai_B2 {g : G} (hg : g ∈ H) : aiG (gB ^ 2 * g * (gB ^ 2)⁻¹) = aiG g := by
  have e : gB ^ 2 * g * (gB ^ 2)⁻¹ = gB * (gB * g * gB⁻¹) * gB⁻¹ := by
    simp only [sq, mul_inv_rev, mul_assoc]
  rw [e, (ab_B (conj_mem_H' hg)).1, (ab_B hg).2]

/-! #### Sections -/

/-- The sections `g|₀`, `g|₁`. -/
def sc0 (g : G) : G := (secG g).left 1
def sc1 (g : G) : G := (secG g).left fl

lemma secG_H {g : G} (hg : g ∈ H) : secG g = wk (sc0 g) (sc1 g) 1 := secG_of_mem_H hg

lemma sc0_mul {g h : G} (hg : g ∈ H) : sc0 (g * h) = sc0 g * sc0 h := by
  have hb : (secG g).right = 1 := hg
  simp [sc0, RegularWreathProduct.mul_left, hb]
lemma sc1_mul {g h : G} (hg : g ∈ H) : sc1 (g * h) = sc1 g * sc1 h := by
  have hb : (secG g).right = 1 := hg
  simp [sc1, RegularWreathProduct.mul_left, hb]

lemma sc_conj {c g : G} (hc : c ∈ H) (hg : g ∈ H) :
    sc0 (c * g * c⁻¹) = sc0 c * sc0 g * (sc0 c)⁻¹ ∧
    sc1 (c * g * c⁻¹) = sc1 c * sc1 g * (sc1 c)⁻¹ := by
  have e : secG (c * g * c⁻¹) = wk (sc0 c * sc0 g * (sc0 c)⁻¹) (sc1 c * sc1 g * (sc1 c)⁻¹) 1 := by
    rw [map_mul, map_mul, map_inv, secG_H hc, secG_H hg, wk_inv_one, wk_mul_one, wk_mul_one]
  simp [sc0, sc1, e, wk]

lemma sc0_A {g : G} (hg : g ∈ H) : sc0 (gA * g * gA⁻¹) = gB * sc1 g * gB⁻¹ := by
  have e : secG (gA * g * gA⁻¹) = wk (gB * sc1 g * gB⁻¹) (gA * sc0 g * gA⁻¹) 1 := by
    rw [map_mul, map_mul, map_inv, secG_A, secG_H hg, wk_inv_fl, wk_mul_fl,
      show (fl : C2) * 1 = fl from mul_one _, wk_mul_fl, fl_mul_fl]
  simp only [sc0, e, wk, ↓reduceIte]

lemma sc0_B {g : G} (hg : g ∈ H) : sc0 (gB * g * gB⁻¹) = gB ^ 2 * sc1 g * (gB ^ 2)⁻¹ := by
  have e : secG (gB * g * gB⁻¹) =
      wk (gB ^ 2 * sc1 g * (gB ^ 2)⁻¹) (gA ^ 2 * sc0 g * (gA ^ 2)⁻¹) 1 := by
    rw [map_mul, map_mul, map_inv, secG_B, secG_H hg, wk_inv_fl, wk_mul_fl,
      show (fl : C2) * 1 = fl from mul_one _, wk_mul_fl, fl_mul_fl]
  simp only [sc0, e, wk, ↓reduceIte]

/-- On `L₀`: both sections lie in `H`, `ab(g|₁) = −ab(g|₀)`, and with `l = i(g)`,
`ab(g) = (l, −l)` and `i(g|₀) + j(g|₀) = −l`. -/
lemma L0_facts {g : G} (hg : g ∈ L0) :
    sc0 g ∈ H ∧ sc1 g ∈ H ∧ aiG (sc1 g) = -aiG (sc0 g) ∧ ajG (sc1 g) = -ajG (sc0 g) ∧
    ajG g = -aiG g ∧ aiG (sc0 g) + ajG (sc0 g) = -aiG g := by
  obtain ⟨a, b, hs, hab⟩ := cor31_L0 hg
  obtain ⟨hi, hj⟩ := ab_opp' hab
  have ha : sc0 g = a := by simp only [sc0, hs, wk, ↓reduceIte]
  have hb : sc1 g = b := by simp only [sc1, hs, wk, one_ne_fl.symm, ↓reduceIte]
  have hH := (mem_L0.1 hg).1
  have hc := (mem_L0.1 hg).2
  obtain ⟨s0, -⟩ := sec_chi ⟨g, hH⟩
  have ca := chi_H a
  change Multiplicative.toAdd (chi (sc0 g)) = _ at s0
  rw [ha] at s0
  have cg := chi_H ⟨g, hH⟩
  dsimp only at cg
  refine ⟨ha ▸ a.2, hb ▸ b.2, ?_, ?_, ?_, ?_⟩
  · rw [ha, hb, aiG_mk a.2, aiG_mk b.2]; exact hi
  · rw [ha, hb, ajG_mk a.2, ajG_mk b.2]; exact hj
  · rw [aiG_mk hH, ajG_mk hH]; omega
  · rw [ha, aiG_mk a.2, ajG_mk a.2, aiG_mk hH]; simp only [Subtype.coe_eta]; omega

lemma K0_secs {k : G} (hk : k ∈ K0) : sc0 k ∈ L0 ∧ sc1 k ∈ L0 := by
  obtain ⟨a, b, hs, ha, hb, -⟩ := cor31_K0 hk
  have e0 : sc0 k = a := by simp only [sc0, hs, wk, ↓reduceIte]
  have e1 : sc1 k = b := by simp only [sc1, hs, wk, one_ne_fl.symm, ↓reduceIte]
  exact ⟨e0 ▸ ha, e1 ▸ hb⟩

/-- `q(k) = l(k|₀) + 2 m(k|₀) + 2 m(k|₁)` (as an integer; reduced mod 4 below). -/
noncomputable def qf (k : G) : ℤ := aiG (sc0 k) + 2 * aiG (sc0 (sc0 k)) + 2 * aiG (sc0 (sc1 k))

lemma qf_mul {k k' : G} (hk : k ∈ K0) (hk' : k' ∈ K0) : qf (k * k') = qf k + qf k' := by
  have hH : k ∈ H := (mem_K0.1 hk).1
  obtain ⟨l0, l1⟩ := K0_secs hk
  obtain ⟨l0', l1'⟩ := K0_secs hk'
  have f0 := L0_facts l0
  have f1 := L0_facts l1
  have f0' := L0_facts l0'
  have f1' := L0_facts l1'
  simp only [qf, sc0_mul hH, sc1_mul hH, sc0_mul (mem_L0.1 l0).1, sc0_mul (mem_L0.1 l1).1,
    aiG_mul (mem_L0.1 l0).1 (mem_L0.1 l0').1, aiG_mul f0.1 f0'.1, aiG_mul f1.1 f1'.1]
  ring

/-- The homomorphism `q : K₀ → C₄`. -/
noncomputable def qHom : K0 →* Multiplicative (ZMod 4) where
  toFun k := Multiplicative.ofAdd ((qf k : ℤ) : ZMod 4)
  map_one' := by
    have : qf 1 = 0 := by
      have h := qf_mul (one_mem K0) (one_mem K0)
      rw [one_mul] at h; omega
    simp [this]
  map_mul' k k' := by
    simp only [Subgroup.coe_mul, qf_mul k.2 k'.2, Int.cast_add, ofAdd_add]

lemma sc_fc : sc0 fc = wc ∧ sc1 fc = wc⁻¹ := by
  simp [sc0, sc1, secG_fc, wk]

lemma A_iB_iA2 : gA⁻¹ * gB⁻¹ * gA ^ 2 = x⁻¹ * y⁻¹ * x := by
  have hy : y = s * x * s := rfl
  rw [A_eq, B_eq, hy]
  have := s_sq
  have hs : s⁻¹ = s := s_inv
  simp only [mul_inv_rev, hs, sq]
  calc x⁻¹ * s * (x⁻¹ * x⁻¹ * s) * (s * x * (s * x))
      = x⁻¹ * s * x⁻¹ * x⁻¹ * (s * s) * x * s * x := by group
    _ = x⁻¹ * (s * x⁻¹ * s) * x := by rw [this]; group

lemma sc0_wc : sc0 wc = x⁻¹ * y⁻¹ * x := by
  have e : secG wc = wk (gA⁻¹ * gB⁻¹ * gA ^ 2) (gB⁻¹ * gA⁻¹ * gB ^ 2) 1 := by
    simp only [wc, map_mul, map_inv, secG_A, secG_B, wk_inv_fl, wk_mul_fl, fl_mul_fl, wk_mul_one]
    rw [wk_inj]; refine ⟨?_, ?_, rfl⟩ <;> group
  simp only [sc0, e, wk, ↓reduceIte]
  exact A_iB_iA2

lemma sc0_inv {g : G} (hg : g ∈ H) : sc0 g⁻¹ = (sc0 g)⁻¹ := by
  have h := sc0_mul (h := g⁻¹) hg
  rw [mul_inv_cancel] at h
  have h1 : sc0 1 = 1 := by simp [sc0]
  rw [h1] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

lemma aiG_x : aiG x = 1 := by rw [aiG_mk x_mem_H]; exact ai_hx
lemma aiG_y : aiG y = 0 := by rw [aiG_mk y_mem_H]; exact ai_hy

lemma wc_mem_H : wc ∈ H := by rw [← hw_coe]; exact hw.2

/-- `q(f) = 1`. -/
lemma qf_fc : qf fc = 1 := by
  have h0 : aiG (x⁻¹ * y⁻¹ * x) = 0 := by
    rw [aiG_mul (mul_mem (inv_mem x_mem_H) (inv_mem y_mem_H)) x_mem_H,
      aiG_mul (inv_mem x_mem_H) (inv_mem y_mem_H), aiG_inv x_mem_H, aiG_inv y_mem_H, aiG_x, aiG_y]
    norm_num
  have h1 : aiG wc = 1 := by rw [aiG_mk wc_mem_H]; have := ai_hw; simp only [← hw_coe]; exact this
  have hm : x⁻¹ * y⁻¹ * x ∈ H := mul_mem (mul_mem (inv_mem x_mem_H) (inv_mem y_mem_H)) x_mem_H
  simp only [qf, sc_fc.1, sc_fc.2, sc0_inv wc_mem_H, sc0_wc, aiG_inv hm, h0, h1]
  norm_num

lemma mem_K0' {g : G} : g ∈ K0 ↔ g ∈ H ∧ aiG g = 0 ∧ ajG g = 0 := by
  rw [mem_K0]
  constructor
  · rintro ⟨hg, hi, hj⟩; exact ⟨hg, by rw [aiG_mk hg]; exact hi, by rw [ajG_mk hg]; exact hj⟩
  · rintro ⟨hg, hi, hj⟩; exact ⟨hg, by rw [← aiG_mk hg]; exact hi, by rw [← ajG_mk hg]; exact hj⟩

lemma conj_K0 {c k : G} (hc : c ∈ H) (hk : k ∈ K0) : c * k * c⁻¹ ∈ K0 := by
  obtain ⟨hH, hi, hj⟩ := mem_K0'.1 hk
  exact mem_K0'.2 ⟨conj_mem_H' hH, by rw [aiG_conj hc hH, hi], by rw [ajG_conj hc hH, hj]⟩

lemma sc_x : sc0 x = gA ∧ sc1 x = gB := by simp [sc0, sc1, secG_x, wk]
lemma sc_y : sc0 y = gB ∧ sc1 y = gA := by simp [sc0, sc1, secG_y, wk]

/-- `q` is invariant under conjugation by `x`. -/
lemma qf_conj_x {k : G} (hk : k ∈ K0) : ∃ c : ℤ, qf (x * k * x⁻¹) = qf k + 4 * c := by
  have hH := (mem_K0'.1 hk).1
  obtain ⟨l0, l1⟩ := K0_secs hk
  obtain ⟨a0, a1, -, h1, h2, h3⟩ := L0_facts l0
  obtain ⟨b0, b1, h4, -, -, -⟩ := L0_facts l1
  obtain ⟨e0, e1⟩ := sc_conj x_mem_H hH
  rw [sc_x.1] at e0
  rw [sc_x.2] at e1
  have q1 : aiG (sc0 (x * k * x⁻¹)) = ajG (sc0 k) := by rw [e0]; exact (ab_A (mem_L0.1 l0).1).1
  have q2 : aiG (sc0 (sc0 (x * k * x⁻¹))) = ajG (sc1 (sc0 k)) := by
    rw [e0, sc0_A (mem_L0.1 l0).1]; exact (ab_B a1).1
  have q3 : aiG (sc0 (sc1 (x * k * x⁻¹))) = aiG (sc1 (sc1 k)) := by
    rw [e1, sc0_B (mem_L0.1 l1).1]; exact ai_B2 b1
  refine ⟨-aiG (sc0 (sc1 k)), ?_⟩
  simp only [qf, q1, q2, q3]
  omega

/-- `q` is invariant under conjugation by `y`. -/
lemma qf_conj_y {k : G} (hk : k ∈ K0) : ∃ c : ℤ, qf (y * k * y⁻¹) = qf k + 4 * c := by
  have hH := (mem_K0'.1 hk).1
  obtain ⟨l0, l1⟩ := K0_secs hk
  obtain ⟨-, -, k1, -, -, -⟩ := L0_facts (K0_le_L0 hk)
  obtain ⟨a0, a1, h1, -, h2, h3⟩ := L0_facts l0
  obtain ⟨b0, b1, -, h4, -, h5⟩ := L0_facts l1
  obtain ⟨e0, e1⟩ := sc_conj y_mem_H hH
  rw [sc_y.1] at e0
  rw [sc_y.2] at e1
  have q1 : aiG (sc0 (y * k * y⁻¹)) = ajG (sc0 k) := by rw [e0]; exact (ab_B (mem_L0.1 l0).1).1
  have q2 : aiG (sc0 (sc0 (y * k * y⁻¹))) = aiG (sc1 (sc0 k)) := by
    rw [e0, sc0_B (mem_L0.1 l0).1]; exact ai_B2 a1
  have q3 : aiG (sc0 (sc1 (y * k * y⁻¹))) = ajG (sc1 (sc1 k)) := by
    rw [e1, sc0_A (mem_L0.1 l1).1]; exact (ab_B b1).1
  refine ⟨-aiG (sc0 k) - aiG (sc0 (sc0 k)), ?_⟩
  simp only [qf, q1, q2, q3]
  omega

lemma qHom_apply (k : K0) : qHom k = Multiplicative.ofAdd ((qf k : ℤ) : ZMod 4) := rfl

lemma qHom_conj_x {k : G} (hk : k ∈ K0) :
    qHom ⟨x * k * x⁻¹, conj_K0 x_mem_H hk⟩ = qHom ⟨k, hk⟩ := by
  obtain ⟨c, hc⟩ := qf_conj_x hk
  simp only [qHom_apply, hc]; congr 1; push_cast
  rw [show (4 : ZMod 4) = 0 from rfl]; ring

lemma qHom_conj_y {k : G} (hk : k ∈ K0) :
    qHom ⟨y * k * y⁻¹, conj_K0 y_mem_H hk⟩ = qHom ⟨k, hk⟩ := by
  obtain ⟨c, hc⟩ := qf_conj_y hk
  simp only [qHom_apply, hc]; congr 1; push_cast
  rw [show (4 : ZMod 4) = 0 from rfl]; ring

/-- **Theorem 3.2, step 1, lower bound.** `q : K₀ → C₄` is invariant under conjugation by
all of `H`, and `q(f) = 1`. Hence `[H, K₀] ≤ ker q` and `B₀ = K₀/[H, K₀]` maps onto `C₄`,
with `f ↦ 1`. -/
theorem qHom_conj_H {h : G} (hh : h ∈ H) {k : G} (hk : k ∈ K0) :
    qHom ⟨h * k * h⁻¹, conj_K0 hh hk⟩ = qHom ⟨k, hk⟩ := by
  have hc : h ∈ Subgroup.closure ({x, y} : Set G) := H_eq_closure ▸ hh
  induction hc using Subgroup.closure_induction generalizing k with
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact qHom_conj_x hk
    · exact qHom_conj_y hk
  | one => simp only [one_mul, inv_one, mul_one]
  | mul a b ha hb iha ihb =>
    have haH : a ∈ H := H_eq_closure.symm ▸ ha
    have hbH : b ∈ H := H_eq_closure.symm ▸ hb
    have e : a * b * k * (a * b)⁻¹ = a * (b * k * b⁻¹) * a⁻¹ := by group
    have h1 := iha haH (conj_K0 hbH hk)
    have h2 := ihb hbH hk
    simp only [e]
    rw [← h2, ← h1]
  | inv a ha iha =>
    have haH : a ∈ H := H_eq_closure.symm ▸ ha
    have hk' : a⁻¹ * k * a⁻¹⁻¹ ∈ K0 := conj_K0 (inv_mem haH) hk
    have h1 := iha haH hk'
    have e : a * (a⁻¹ * k * a⁻¹⁻¹) * a⁻¹ = k := by group
    simp only [e] at h1
    exact h1.symm

theorem qHom_fc : qHom ⟨fc, fc_mem_K0⟩ = Multiplicative.ofAdd 1 := by
  rw [qHom_apply]; simp only [qf_fc]; rfl

/-- **Theorem 3.2, step 1 (lower bound), packaged:** `[H, K₀] ≤ ker q` and `q(f) = 1`, so the
image of `f` in `B₀ = K₀/[H, K₀]` has order divisible by `4`. -/
theorem B0_maps_onto_C4 :
    (∀ h (hh : h ∈ H), ∀ k (hk : k ∈ K0),
      qHom ⟨h * k * h⁻¹ * k⁻¹, mul_mem (conj_K0 hh hk) (inv_mem hk)⟩ = 1) ∧
    qHom ⟨fc, fc_mem_K0⟩ = Multiplicative.ofAdd 1 := by
  refine ⟨fun h hh k hk => ?_, qHom_fc⟩
  have : (⟨h * k * h⁻¹ * k⁻¹, mul_mem (conj_K0 hh hk) (inv_mem hk)⟩ : K0) =
      ⟨h * k * h⁻¹, conj_K0 hh hk⟩ * (⟨k, hk⟩ : K0)⁻¹ := rfl
  rw [this, map_mul, map_inv, qHom_conj_H hh hk, mul_inv_cancel]

end Kol.GS

