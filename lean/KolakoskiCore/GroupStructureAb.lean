import KolakoskiCore.GroupStructureTheta

/-!
# group-structure, Theorem 3.2 steps 2–3: `(L₀)_ab`, `B₁` and `(K₀)_ab`

The note's proof, with the formula `(M ⋊ T)_ab = M/[M, M ⋊ T] ⊕ T_ab` taken from the library
(`Group.Abelianization.splitEquiv`, Foundations L13):

* step 2: `L₀ = ι₁(K₀) ⋊ θ(H)` (retraction `ℓ ↦ ℓ|₀`, section `θ`), and
  `ι₁(K₀)/[ι₁(K₀), L₀] ≅ K₀/[H, K₀] = B₀ ≅ C₄`; so `(L₀)_ab ≅ C₄ × ℤ²` (`abL0Equiv`);
* step 3: `L₀ = K₀ ⋊ ⟨w⟩` (retraction `l`, section `n ↦ wⁿ`), so `B₁ := K₀/[L₀, K₀]` embeds in
  `(L₀)_ab` as the kernel of `l`, and `B₁ ≅ C₄ × ℤ` (`B1Equiv`); then
  `K₀ = (K₀ × K₀) ⋊ ⟨f⟩` (formula (5)) gives `(K₀)_ab ≅ (B₁ × B₁) × ℤ ≅ ℤ³ ⊕ C₄²`
  (`abK0Equiv`).

The note uses `ι₀(K₀)`; the Lean proof uses `ι₁(K₀) = ker (ℓ ↦ ℓ|₀)`, which is the same
argument with the two children exchanged.
-/

namespace Kol.GS

open BinaryTreeAut Group.Abelianization
open scoped commutatorElement

/-! ### Small facts -/

lemma aiG_one : aiG 1 = 0 := by rw [aiG_mk (one_mem H)]; show ai 1 = 0; simp [ai]
lemma ajG_one : ajG 1 = 0 := by rw [ajG_mk (one_mem H)]; show aj 1 = 0; simp [aj]

lemma aiG_zpow {g : G} (hg : g ∈ H) (k : ℤ) : aiG (g ^ k) = k * aiG g := by
  rw [aiG_mk (zpow_mem hg k), aiG_mk hg]
  show ai (⟨g, hg⟩ ^ k) = _
  simp [ai]

lemma sc0_one : sc0 1 = 1 := by simp [sc0]
lemma sc1_one : sc1 1 = 1 := by simp [sc1]

lemma L0_le_H : L0 ≤ H := fun _ h => (mem_L0.1 h).1

/-- `ℓ ↦ ℓ|₀` on `H`. -/
noncomputable def sc0H : H →* G where
  toFun h := sc0 h
  map_one' := sc0_one
  map_mul' a _ := sc0_mul a.2

/-- `ℓ ↦ ℓ|₁` on `H`. -/
noncomputable def sc1H : H →* G where
  toFun h := sc1 h
  map_one' := sc1_one
  map_mul' a _ := sc1_mul a.2

lemma sc0_zpow {g : G} (hg : g ∈ H) (k : ℤ) : sc0 (g ^ k) = sc0 g ^ k :=
  map_zpow sc0H ⟨g, hg⟩ k

lemma comm_mem_M0' {k h : G} (hk : k ∈ K0) (hh : h ∈ H) : ⁅k, h⁆ ∈ M0 := by
  rw [← commutatorElement_inv]; exact inv_mem (Subgroup.commutator_mem_commutator hh hk)

lemma muG_mem_L0 {g : G} (hg : g ∈ L0) : muG g ∈ L0 := by
  have hH := L0_le_H hg
  have hm := muG_mem hH
  rw [← Subtype.coe_mk _ hm, mem_L0_H]
  rw [← Subtype.coe_mk _ hH, mem_L0_H] at hg
  have e := ab_mu hH
  rw [aiG_mk hH, ajG_mk hH, aiG_mk hm, ajG_mk hm] at e
  rw [e.1, e.2]; omega

lemma ab_muH (h : H) : abH ⟨muG h, muG_mem h.2⟩ = (abH h)⁻¹ := by
  have e := ab_mu h.2
  rw [aiG_mk h.2, ajG_mk h.2, aiG_mk (muG_mem h.2)] at e
  rw [ajG_mk (muG_mem h.2)] at e
  rw [abH_eq, abH_eq, e.1, e.2]; rfl

/-! ### Pairs `(k, k') ∈ K₀ × K₀` -/

lemma iotaP_exists (k : K0 × K0) : ∃ g ∈ K0, secG g = wk (k.1 : G) k.2 1 := K0_prod k.1.2 k.2.2

/-- The element of `K₀` with sections `(k, k')`. -/
noncomputable def iotaPF (k : K0 × K0) : G := Classical.choose (iotaP_exists k)

lemma iotaPF_spec (k : K0 × K0) : iotaPF k ∈ K0 ∧ secG (iotaPF k) = wk (k.1 : G) k.2 1 :=
  Classical.choose_spec (iotaP_exists k)

/-- **`K₀ × K₀ ≤ K₀`** as a homomorphism, `(k, k') ↦ (k, k')`. -/
noncomputable def iotaP : K0 × K0 →* K0 where
  toFun k := ⟨iotaPF k, (iotaPF_spec k).1⟩
  map_one' := Subtype.ext (secG_injective (by rw [(iotaPF_spec 1).2]; simp [wk_one]))
  map_mul' a b := Subtype.ext (secG_injective (by
    simp only [Subgroup.coe_mul, map_mul, (iotaPF_spec _).2, wk_mul_one, Prod.fst_mul,
      Prod.snd_mul]))

lemma secG_iotaP (k : K0 × K0) : secG (iotaP k : G) = wk (k.1 : G) k.2 1 := (iotaPF_spec k).2

lemma sc0_iotaP (k : K0 × K0) : sc0 (iotaP k : G) = k.1 := by simp [sc0, secG_iotaP, wk]
lemma sc1_iotaP (k : K0 × K0) : sc1 (iotaP k : G) = k.2 := by simp [sc1, secG_iotaP, wk]

/-! ### Step 2: `(L₀)_ab ≅ C₄ × ℤ²` -/

/-- The retraction `r₂ : L₀ → H`, `ℓ ↦ ℓ|₀`. -/
noncomputable def r2 : L0 →* H where
  toFun l := ⟨sc0 l, (L0_facts l.2).1⟩
  map_one' := Subtype.ext sc0_one
  map_mul' a _ := Subtype.ext (sc0_mul (L0_le_H a.2))

/-- The section `θ : H → L₀`. -/
noncomputable def i2 : H →* L0 := theta.codRestrict L0 theta_mem_L0

lemma hri2 (h : H) : r2 (i2 h) = h := Subtype.ext (sc0_theta h)

/-- `ℓ ↦ ℓ|₁` on `L₀`. -/
noncomputable def sc1L : L0 →* G := sc1H.comp (Subgroup.inclusion L0_le_H)

lemma sc1L_apply (l : L0) : sc1L l = sc1 l := rfl

lemma sc0_of_ker2 {m : L0} (hm : m ∈ r2.ker) : sc0 m = 1 :=
  congrArg Subtype.val (MonoidHom.mem_ker.1 hm)

lemma sc1_mem_K0 {m : G} (hm : m ∈ L0) (h0 : sc0 m = 1) : sc1 m ∈ K0 := by
  obtain ⟨-, h1H, hi, hj, -, -⟩ := L0_facts hm
  rw [mem_K0']
  refine ⟨h1H, ?_, ?_⟩
  · rw [hi, h0, aiG_one, neg_zero]
  · rw [hj, h0, ajG_one, neg_zero]

/-- `ι₁⁻¹ : ker r₂ → K₀`, `ℓ ↦ ℓ|₁`. -/
noncomputable def toK2 : r2.ker →* K0 where
  toFun m := ⟨sc1 m, sc1_mem_K0 m.1.2 (sc0_of_ker2 m.2)⟩
  map_one' := Subtype.ext sc1_one
  map_mul' a _ := Subtype.ext (sc1_mul (L0_le_H a.1.2))

/-- `ι₁ : K₀ → ker r₂`, `k ↦ (1, k)`. -/
noncomputable def j1 (k : K0) : r2.ker :=
  ⟨⟨iotaP (1, k), K0_le_L0 (iotaP (1, k)).2⟩, by
    rw [MonoidHom.mem_ker]; exact Subtype.ext (sc0_iotaP (1, k))⟩

lemma toK2_j1 (k : K0) : toK2 (j1 k) = k := Subtype.ext (sc1_iotaP (1, k))

/-- `q ∘ ι₁⁻¹ : ker r₂ → C₄`. -/
noncomputable def psi2 : r2.ker →* Multiplicative (ZMod 4) := qHom.comp toK2

theorem ker_psi2 : psi2.ker = (⁅r2.ker, (⊤ : Subgroup L0)⁆).subgroupOf r2.ker := by
  set C := ⁅r2.ker, (⊤ : Subgroup L0)⁆ with hCdef
  have hCS : C ≤ M0.comap sc1L := by
    rw [Subgroup.commutator_le]
    intro a ha b _
    rw [Subgroup.mem_comap, map_commutatorElement]
    exact comm_mem_M0' (toK2 ⟨a, ha⟩).2 (L0_facts b.2).2.1
  have hMC : M0 ≤ C.map sc1L := by
    rw [M0, Subgroup.commutator_le]
    intro h hh k hk
    refine ⟨(⁅((j1 ⟨k, hk⟩ : r2.ker) : L0), i2 ⟨muG h, muG_mem hh⟩⁆)⁻¹,
      inv_mem (Subgroup.commutator_mem_commutator (j1 _).2 (Subgroup.mem_top _)), ?_⟩
    rw [map_inv, map_commutatorElement, commutatorElement_inv, sc1L_apply, sc1L_apply]
    rw [show sc1 ((i2 ⟨muG h, muG_mem hh⟩ : L0) : G) = h from
      (sc1_theta ⟨muG h, muG_mem hh⟩).trans (muG_muG h)]
    rw [show sc1 (((j1 ⟨k, hk⟩ : r2.ker) : L0) : G) = k from sc1_iotaP (1, ⟨k, hk⟩)]
  have hCk : C ≤ r2.ker := Subgroup.commutator_le_left _ _
  ext m
  rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
  constructor
  · intro hm
    have h1 : toK2 m ∈ M0.subgroupOf K0 := by rw [← ker_qHom]; exact hm
    rw [Subgroup.mem_subgroupOf] at h1
    obtain ⟨c, hc, hce⟩ := hMC h1
    have e : (m : L0) = c := by
      apply Subtype.ext
      apply secG_injective
      rw [secG_H (L0_le_H m.1.2), secG_H (L0_le_H c.2), sc0_of_ker2 m.2, sc0_of_ker2 (hCk hc)]
      rw [sc1L_apply] at hce
      rw [hce]; rfl
    rw [e]; exact hc
  · intro hm
    have h1 : toK2 m ∈ M0.subgroupOf K0 := by
      rw [Subgroup.mem_subgroupOf]; exact hCS hm
    rw [← ker_qHom] at h1
    exact h1

lemma psi2_surjective : Function.Surjective psi2 := fun c => by
  obtain ⟨k, rfl⟩ := qHom_surjective c
  exact ⟨j1 k, by rw [psi2, MonoidHom.comp_apply, toK2_j1]⟩

/-- `ι₁(K₀)/[ι₁(K₀), L₀] ≅ C₄`. -/
noncomputable def coinv2Equiv : Coinv r2.ker ≃* Multiplicative (ZMod 4) :=
  (QuotientGroup.quotientMulEquivOfEq ker_psi2.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective psi2 psi2_surjective)

lemma coinv2Equiv_mk (m : r2.ker) : coinv2Equiv (Coinv.mk _ m) = psi2 m := rfl

/-- **Theorem 3.2, step 2: `(L₀)_ab ≅ C₄ × ℤ²`.** -/
noncomputable def abL0Equiv :
    Group.Abelianization L0 ≃* Multiplicative (ZMod 4) × (Multiplicative ℤ × Multiplicative ℤ) :=
  (splitEquiv i2 r2 hri2).trans (MulEquiv.prodCongr coinv2Equiv abelianizationH)

lemma abL0Equiv_of (l : L0) :
    abL0Equiv (of l) = (psi2 (toKer i2 r2 hri2 l), abH (r2 l)) := by
  simp only [abL0Equiv, MulEquiv.trans_apply, splitEquiv_of]
  rfl

/-! ### Step 3: `B₁ = K₀/[L₀, K₀] ≅ C₄ × ℤ` -/

/-- `l : L₀ → ℤ`, with `ab(ℓ) = (l, −l)`. -/
noncomputable def r3 : L0 →* Multiplicative ℤ where
  toFun l := Multiplicative.ofAdd (aiG l)
  map_one' := by rw [OneMemClass.coe_one, aiG_one]; rfl
  map_mul' a b := by rw [Subgroup.coe_mul, aiG_mul (L0_le_H a.2) (L0_le_H b.2)]; rfl

lemma wc_mem_L0 : wc ∈ L0 := sc_fc.1 ▸ (K0_secs fc_mem_K0).1

lemma aiG_wc : aiG wc = 1 := by
  rw [w_eq, aiG_mul (mul_mem (inv_mem x_mem_H) (inv_mem y_mem_H)) (pow_mem x_mem_H 2),
    aiG_mul (inv_mem x_mem_H) (inv_mem y_mem_H), aiG_inv x_mem_H, aiG_inv y_mem_H,
    show x ^ 2 = x ^ (2 : ℤ) from (zpow_natCast x 2).symm, aiG_zpow x_mem_H, aiG_x, aiG_y]
  norm_num

/-- The section `n ↦ wⁿ`. -/
noncomputable def i3 : Multiplicative ℤ →* L0 := zpowersHom L0 ⟨wc, wc_mem_L0⟩

lemma hri3 (n : Multiplicative ℤ) : r3 (i3 n) = n := by
  show Multiplicative.ofAdd (aiG (wc ^ Multiplicative.toAdd n)) = n
  rw [aiG_zpow (L0_le_H wc_mem_L0), aiG_wc, mul_one]; rfl

lemma mem_ker3 {l : L0} : l ∈ r3.ker ↔ aiG l = 0 := by
  rw [MonoidHom.mem_ker]
  exact ⟨fun h => Multiplicative.ofAdd.injective h, fun h => by
    show Multiplicative.ofAdd (aiG l) = 1; rw [h]; rfl⟩

lemma ker3_mem_K0 {l : L0} (hl : l ∈ r3.ker) : (l : G) ∈ K0 := by
  rw [mem_ker3] at hl
  have := (L0_facts l.2).2.2.2.2.1
  rw [mem_K0']; exact ⟨L0_le_H l.2, hl, by rw [this, hl, neg_zero]⟩

/-- `B₁ = K₀ / [L₀, K₀]` (`K₀ = ker l` in `L₀`). -/
abbrev B1 : Type _ := Coinv r3.ker

/-- `(L₀)_ab ≅ B₁ × ℤ`. -/
noncomputable def split3 := splitEquiv i3 r3 hri3

lemma ab_sc0_of_ker3 {l : L0} (hl : l ∈ r3.ker) : ajG (sc0 l) = -aiG (sc0 l) := by
  rw [mem_ker3] at hl
  have := (L0_facts l.2).2.2.2.2.2
  rw [hl] at this; omega

lemma abH_r2 (l : L0) : abH (r2 l) =
    (Multiplicative.ofAdd (aiG (sc0 l)), Multiplicative.ofAdd (ajG (sc0 l))) := by
  have h := (L0_facts l.2).1
  rw [abH_eq, aiG_mk h, ajG_mk h]; rfl

/-- `B₁ → C₄ × ℤ`: through `(L₀)_ab ≅ C₄ × ℤ²`, then the first `ℤ`. -/
noncomputable def phiB1 : B1 →* Multiplicative (ZMod 4) × Multiplicative ℤ :=
  ((MonoidHom.id _).prodMap (MonoidHom.fst _ _)).comp (abL0Equiv.toMonoidHom.comp Coinv.toAb)

lemma phiB1_mk (m : r3.ker) :
    phiB1 (Coinv.mk _ m) = (psi2 (toKer i2 r2 hri2 m), Multiplicative.ofAdd (aiG (sc0 m))) := by
  simp only [phiB1, MonoidHom.comp_apply, Coinv.toAb_mk, MulEquiv.coe_toMonoidHom,
    abL0Equiv_of, MonoidHom.prodMap, MonoidHom.prod_apply, MonoidHom.coe_fst,
    MonoidHom.id_apply, abH_r2]
  rfl

lemma toAb_injective3 : Function.Injective (Coinv.toAb : B1 →* Group.Abelianization L0) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  obtain ⟨m, rfl⟩ := Coinv.mk_surjective z
  rw [Coinv.toAb_mk] at hz
  have h := congrArg Prod.fst (congrArg split3 hz)
  rw [map_one] at h
  have e : split3 (of (m : L0)) = (Coinv.mk _ m, 1) := by
    rw [split3, ← splitEquiv_symm_mk i3 r3 hri3 m, MulEquiv.apply_symm_apply]
  rw [e] at h
  exact h

lemma phiB1_injective : Function.Injective phiB1 := by
  rw [injective_iff_map_eq_one]
  intro z hz
  obtain ⟨m, rfl⟩ := Coinv.mk_surjective z
  rw [phiB1_mk] at hz
  have h1 := congrArg Prod.fst hz
  have h2 : aiG (sc0 m) = 0 := Multiplicative.ofAdd.injective (congrArg Prod.snd hz)
  have h3 := ab_sc0_of_ker3 m.2
  rw [h2, neg_zero] at h3
  apply toAb_injective3
  rw [map_one, Coinv.toAb_mk]
  apply abL0Equiv.injective
  rw [map_one, abL0Equiv_of, abH_r2, h2, h3]
  exact Prod.ext h1 rfl

lemma phiB1_surjective : Function.Surjective phiB1 := by
  rintro ⟨c, a⟩
  obtain ⟨l, hl⟩ := surjective_of L0 (abL0Equiv.symm (c, (a, a⁻¹)))
  have h := congrArg abL0Equiv hl
  rw [MulEquiv.apply_symm_apply, abL0Equiv_of, abH_r2] at h
  have ha : Multiplicative.ofAdd (aiG (sc0 l)) = a := congrArg (fun p => p.2.1) h
  have hb : Multiplicative.ofAdd (ajG (sc0 l)) = a⁻¹ := congrArg (fun p => p.2.2) h
  have hk : l ∈ r3.ker := by
    rw [mem_ker3]
    have := (L0_facts l.2).2.2.2.2.2
    have e : ajG (sc0 l) = -aiG (sc0 l) := by
      apply Multiplicative.ofAdd.injective
      rw [hb, ← ha]; rfl
    omega
  refine ⟨Coinv.mk _ ⟨l, hk⟩, ?_⟩
  have hc : psi2 (toKer i2 r2 hri2 l) = c := congrArg Prod.fst h
  rw [phiB1_mk]
  exact Prod.ext hc ha

/-- **Theorem 3.2, step 3: `B₁ = K₀/[L₀, K₀] ≅ C₄ × ℤ`.** -/
noncomputable def B1Equiv : B1 ≃* Multiplicative (ZMod 4) × Multiplicative ℤ :=
  MulEquiv.ofBijective phiB1 ⟨phiB1_injective, phiB1_surjective⟩

/-! ### `(K₀)_ab = (B₁ × B₁) × ℤ` from `K₀ = (K₀ × K₀) ⋊ ⟨f⟩` -/

/-- `k ↦ ℓ(k|₀)` on `K₀`; its kernel is `K₀ × K₀`. -/
noncomputable def r5 : K0 →* Multiplicative ℤ where
  toFun k := Multiplicative.ofAdd (aiG (sc0 k))
  map_one' := by rw [OneMemClass.coe_one, sc0_one, aiG_one]; rfl
  map_mul' a b := by
    rw [Subgroup.coe_mul, sc0_mul (K0_le_L0 a.2 |> L0_le_H),
      aiG_mul (L0_facts (K0_le_L0 a.2)).1 (L0_facts (K0_le_L0 b.2)).1]; rfl

/-- The section `n ↦ fⁿ`. -/
noncomputable def i5 : Multiplicative ℤ →* K0 := zpowersHom K0 ⟨fc, fc_mem_K0⟩

lemma fc_mem_H : fc ∈ H := L0_le_H (K0_le_L0 fc_mem_K0)

lemma hri5 (n : Multiplicative ℤ) : r5 (i5 n) = n := by
  show Multiplicative.ofAdd (aiG (sc0 (fc ^ Multiplicative.toAdd n))) = n
  rw [sc0_zpow fc_mem_H, sc_fc.1, aiG_zpow (L0_le_H wc_mem_L0), aiG_wc, mul_one]; rfl

lemma mem_ker5 {k : K0} : k ∈ r5.ker ↔ aiG (sc0 k) = 0 := by
  rw [MonoidHom.mem_ker]
  exact ⟨fun h => Multiplicative.ofAdd.injective h, fun h => by
    show Multiplicative.ofAdd (aiG (sc0 k)) = 1; rw [h]; rfl⟩

/-- `k ↦ k|₀ ∈ L₀`. -/
noncomputable def s0K : K0 →* L0 where
  toFun k := ⟨sc0 k, (K0_secs k.2).1⟩
  map_one' := Subtype.ext sc0_one
  map_mul' a _ := Subtype.ext (sc0_mul (L0_le_H (K0_le_L0 a.2)))

/-- `k ↦ k|₁ ∈ L₀`. -/
noncomputable def s1K : K0 →* L0 where
  toFun k := ⟨sc1 k, (K0_secs k.2).2⟩
  map_one' := Subtype.ext sc1_one
  map_mul' a _ := Subtype.ext (sc1_mul (L0_le_H (K0_le_L0 a.2)))

lemma s0K_mem {k : K0} (hk : k ∈ r5.ker) : s0K k ∈ r3.ker := mem_ker3.2 (mem_ker5.1 hk)

lemma s1K_mem {k : K0} (hk : k ∈ r5.ker) : s1K k ∈ r3.ker := by
  rw [mem_ker3]
  show aiG (sc1 k) = 0
  rw [(L0_facts (K0_le_L0 k.2)).2.2.1, mem_ker5.1 hk, neg_zero]

/-- `K₀ × K₀ → B₁ × B₁`, `m ↦ (m|₀, m|₁)`. -/
noncomputable def psi5 : r5.ker →* B1 × B1 :=
  ((Coinv.mk r3.ker).comp ((s0K.comp r5.ker.subtype).codRestrict _ fun m => s0K_mem m.2)).prod
    ((Coinv.mk r3.ker).comp ((s1K.comp r5.ker.subtype).codRestrict _ fun m => s1K_mem m.2))

lemma psi5_apply (m : r5.ker) :
    psi5 m = (Coinv.mk _ ⟨s0K m, s0K_mem m.2⟩, Coinv.mk _ ⟨s1K m, s1K_mem m.2⟩) := rfl

lemma sc_of_sec {g a b : G} (hs : secG g = wk a b 1) : sc0 g = a ∧ sc1 g = b := by
  constructor <;> simp [sc0, sc1, hs, wk]

lemma lift0 (b : L0) : ∃ g ∈ K0, sc0 g = b ∧ sc1 g = muG b := by
  obtain ⟨g, hg, hs⟩ := cor31_K0_onto ⟨b, L0_le_H b.2⟩ ⟨muG b, muG_mem (L0_le_H b.2)⟩ b.2
    (muG_mem_L0 b.2) (ab_muH ⟨b, L0_le_H b.2⟩)
  exact ⟨g, hg, sc_of_sec hs⟩

lemma lift1 (b : L0) : ∃ g ∈ K0, sc0 g = muG b ∧ sc1 g = b := by
  obtain ⟨g, hg, hs⟩ := cor31_K0_onto ⟨muG b, muG_mem (L0_le_H b.2)⟩ ⟨b, L0_le_H b.2⟩
    (muG_mem_L0 b.2) b.2 (by rw [ab_muH ⟨(b : G), L0_le_H b.2⟩, inv_inv])
  exact ⟨g, hg, sc_of_sec hs⟩

/-- `k ↦ (k, 1)` and `k ↦ (1, k)` on `K₀`. -/
noncomputable def j0K : K0 →* K0 := iotaP.comp (MonoidHom.inl K0 K0)
noncomputable def j1K : K0 →* K0 := iotaP.comp (MonoidHom.inr K0 K0)

theorem ker_psi5 : psi5.ker = (⁅r5.ker, (⊤ : Subgroup K0)⁆).subgroupOf r5.ker := by
  set C := ⁅r5.ker, (⊤ : Subgroup K0)⁆ with hCdef
  set D := ⁅r3.ker, (⊤ : Subgroup L0)⁆ with hDdef
  have hCk : C ≤ r5.ker := Subgroup.commutator_le_left _ _
  have hDk : D ≤ r3.ker := Subgroup.commutator_le_left _ _
  have hCD : C ≤ D.comap s0K ⊓ D.comap s1K := by
    rw [Subgroup.commutator_le]
    intro a ha b _
    refine ⟨?_, ?_⟩
    · show s0K ⁅a, b⁆ ∈ D
      rw [map_commutatorElement]
      exact Subgroup.commutator_mem_commutator (s0K_mem ha) (Subgroup.mem_top _)
    · show s1K ⁅a, b⁆ ∈ D
      rw [map_commutatorElement]
      exact Subgroup.commutator_mem_commutator (s1K_mem ha) (Subgroup.mem_top _)
  -- every `(d, 1)` and `(1, d)` with `d ∈ D` lies in `C`
  have hD0 : D ≤ (C.comap j0K).map (Subgroup.inclusion K0_le_L0) := by
    rw [Subgroup.commutator_le]
    intro a ha b _
    have haK : (a : G) ∈ K0 := ker3_mem_K0 ha
    obtain ⟨g, hg, hg0, -⟩ := lift0 b
    have hlift : j0K ⟨a, haK⟩ ∈ r5.ker := by
      rw [mem_ker5]; show aiG (sc0 (iotaP (⟨a, haK⟩, 1) : G)) = 0
      rw [sc0_iotaP]; exact mem_ker3.1 ha
    have hcK : (⁅a, b⁆ : L0).1 ∈ K0 := by
      show ⁅(a : G), (b : G)⁆ ∈ K0
      exact M0_le_K0 (comm_mem_M0' haK (L0_le_H b.2))
    refine ⟨⟨_, hcK⟩, ?_, rfl⟩
    have e : j0K ⟨_, hcK⟩ = ⁅j0K ⟨a, haK⟩, (⟨g, hg⟩ : K0)⁆ := by
      apply Subtype.ext; apply secG_injective
      show secG (iotaP (⟨_, hcK⟩, 1) : G) = secG ⁅(iotaP (⟨a, haK⟩, 1) : G), g⁆
      rw [secG_iotaP, map_commutatorElement, secG_iotaP, secG_H (L0_le_H (K0_le_L0 hg)), hg0]
      simp only [commutatorElement_def, wk_mul_one, wk_inv_one, Subgroup.coe_mul,
        Subgroup.coe_inv, OneMemClass.coe_one, one_mul, mul_one, inv_one, mul_inv_cancel]
    show j0K _ ∈ C
    rw [e]
    exact Subgroup.commutator_mem_commutator hlift (Subgroup.mem_top _)
  have hD1 : D ≤ (C.comap j1K).map (Subgroup.inclusion K0_le_L0) := by
    rw [Subgroup.commutator_le]
    intro a ha b _
    have haK : (a : G) ∈ K0 := ker3_mem_K0 ha
    obtain ⟨g, hg, -, hg1⟩ := lift1 b
    have hlift : j1K ⟨a, haK⟩ ∈ r5.ker := by
      rw [mem_ker5]; show aiG (sc0 (iotaP (1, ⟨a, haK⟩) : G)) = 0
      rw [sc0_iotaP]; exact aiG_one
    have hcK : (⁅a, b⁆ : L0).1 ∈ K0 := by
      show ⁅(a : G), (b : G)⁆ ∈ K0
      exact M0_le_K0 (comm_mem_M0' haK (L0_le_H b.2))
    refine ⟨⟨_, hcK⟩, ?_, rfl⟩
    have e : j1K ⟨_, hcK⟩ = ⁅j1K ⟨a, haK⟩, (⟨g, hg⟩ : K0)⁆ := by
      apply Subtype.ext; apply secG_injective
      show secG (iotaP (1, ⟨_, hcK⟩) : G) = secG ⁅(iotaP (1, ⟨a, haK⟩) : G), g⁆
      rw [secG_iotaP, map_commutatorElement, secG_iotaP, secG_H (L0_le_H (K0_le_L0 hg)), hg1]
      simp only [commutatorElement_def, wk_mul_one, wk_inv_one, Subgroup.coe_mul,
        Subgroup.coe_inv, OneMemClass.coe_one, one_mul, mul_one, inv_one, mul_inv_cancel]
    show j1K _ ∈ C
    rw [e]
    exact Subgroup.commutator_mem_commutator hlift (Subgroup.mem_top _)
  ext m
  rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, psi5_apply, Prod.mk_eq_one,
    Coinv.mk_eq_one_iff, Coinv.mk_eq_one_iff]
  constructor
  · rintro ⟨h0, h1⟩
    obtain ⟨k0, hk0, e0⟩ := hD0 h0
    obtain ⟨k1, hk1, e1⟩ := hD1 h1
    have e : (m : K0) = j0K k0 * j1K k1 := by
      apply Subtype.ext; apply secG_injective
      show secG (m : G) = secG ((iotaP (k0, 1) : G) * iotaP (1, k1))
      rw [map_mul, secG_iotaP, secG_iotaP, wk_mul_one, secG_H (L0_le_H (K0_le_L0 m.1.2))]
      have f0 : sc0 (m : G) = k0 := (congrArg Subtype.val e0).symm
      have f1 : sc1 (m : G) = k1 := (congrArg Subtype.val e1).symm
      rw [f0, f1]; simp
    rw [e]; exact mul_mem hk0 hk1
  · intro hm
    exact ⟨(hCD hm).1, (hCD hm).2⟩

lemma psi5_surjective : Function.Surjective psi5 := by
  rintro ⟨z0, z1⟩
  obtain ⟨c0, rfl⟩ := Coinv.mk_surjective z0
  obtain ⟨c1, rfl⟩ := Coinv.mk_surjective z1
  set m := iotaP (⟨c0, ker3_mem_K0 c0.2⟩, ⟨c1, ker3_mem_K0 c1.2⟩)
  have hm : m ∈ r5.ker := by
    rw [mem_ker5]; show aiG (sc0 (m : G)) = 0
    rw [sc0_iotaP]; exact mem_ker3.1 c0.2
  refine ⟨⟨m, hm⟩, ?_⟩
  rw [psi5_apply]
  congr 2
  · exact Subtype.ext (Subtype.ext (sc0_iotaP _))
  · exact Subtype.ext (Subtype.ext (sc1_iotaP _))

/-- `(K₀ × K₀)/[K₀ × K₀, K₀] ≅ B₁ × B₁`. -/
noncomputable def coinv5Equiv : Coinv r5.ker ≃* B1 × B1 :=
  (QuotientGroup.quotientMulEquivOfEq ker_psi5.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective psi5 psi5_surjective)

/-- **Theorem 3.2, step 3: `(K₀)_ab ≅ (B₁ × B₁) × ℤ ≅ (C₄ × ℤ)² × ℤ = ℤ³ ⊕ C₄²`.** -/
noncomputable def abK0Equiv : Group.Abelianization K0 ≃*
    ((Multiplicative (ZMod 4) × Multiplicative ℤ) × (Multiplicative (ZMod 4) × Multiplicative ℤ))
      × Multiplicative ℤ :=
  (splitEquiv i5 r5 hri5).trans (MulEquiv.prodCongr
    (coinv5Equiv.trans (MulEquiv.prodCongr B1Equiv B1Equiv)) (equivOfComm.symm))

end Kol.GS
