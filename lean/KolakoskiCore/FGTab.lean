/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FGPred

/-!
# Four-guess tables (`four-guess-dichotomy`, §2, Steps 2-4)

For a law `μ`, an `h`-key `y` and `n = m + 3`, `tab μ h y m u v` is the mass of the sites with
`h`-key `y`, old phases `u` and last three phases `v`; `min4` is the sum of the four smallest of
eight numbers, and `FF μ h y m = Σ_u min4 (tab μ h y m u)`.

* `FF_le`: `FF` is at most the mass missed by any four-guess list;
* `FF_le_half`: `2 FF ≤ μ(Y_h = y)`;
* `exists_list` (**Step 2**): on a set as in `exists_two_sided_split` a four-guess list misses with
  mass tending to `0`;
* `exists_key` (**Steps 3, 4**): for a non-symmetric `μ` and `ε > 0` some fixed key `y` has
  `FF μ h y m ≤ ε μ(Y_h = y)` for all large `m`.
-/

namespace Kol
namespace FG

open TT TZ Set MeasureTheory Filter Topology SymbolicDynamics
open scoped ENNReal

variable {μ : Measure (ℤ → Bool)} {A B : Set (ℤ → Bool)}

/-- The last three phases. -/
abbrev V3 : Type := Bool × Bool × Bool

/-- The three phases as a word. -/
def l3 (v : V3) : List Bool := [v.1, v.2.1, v.2.2]

lemma l3_inj : Function.Injective l3 := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simp only [l3, List.cons.injEq, and_true] at h; simp [h]

/-- The sum of the four smallest of eight numbers. -/
noncomputable def min4 (f : V3 → ℝ) : ℝ :=
  ((Finset.univ : Finset V3).powersetCard 4).inf'
    (Finset.powersetCard_nonempty.mpr (by decide)) fun T => ∑ v ∈ T, f v

lemma min4_le (f : V3 → ℝ) {T : Finset V3} (hT : T.card = 4) : min4 f ≤ ∑ v ∈ T, f v :=
  Finset.inf'_le _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩)

lemma exists_min4 (f : V3 → ℝ) : ∃ T : Finset V3, T.card = 4 ∧ min4 f = ∑ v ∈ T, f v := by
  obtain ⟨T, hT, h⟩ := Finset.exists_mem_eq_inf' (Finset.powersetCard_nonempty.mpr
    (by decide : 4 ≤ (Finset.univ : Finset V3).card)) fun T : Finset V3 => ∑ v ∈ T, f v
  exact ⟨T, (Finset.mem_powersetCard.mp hT).2, h⟩

lemma min4_nonneg {f : V3 → ℝ} (hf : ∀ v, 0 ≤ f v) : 0 ≤ min4 f := by
  obtain ⟨T, -, h⟩ := exists_min4 f
  rw [h]; exact Finset.sum_nonneg fun v _ => hf v

lemma two_min4_le (f : V3 → ℝ) : 2 * min4 f ≤ ∑ v, f v := by
  obtain ⟨T, hT, h⟩ := exists_min4 f
  have h2 : Tᶜ.card = 4 := by rw [Finset.card_compl, hT]; rfl
  have := min4_le f h2
  have := Finset.sum_add_sum_compl T f
  linarith

/-- `min4` is `1`-Lipschitz. -/
lemma min4_sub_le (f g : V3 → ℝ) : min4 f - min4 g ≤ ∑ v, |f v - g v| := by
  obtain ⟨T, hT, h⟩ := exists_min4 g
  have h1 := min4_le f hT
  calc min4 f - min4 g ≤ ∑ v ∈ T, (f v - g v) := by rw [Finset.sum_sub_distrib]; linarith
    _ ≤ ∑ v ∈ T, |f v - g v| := Finset.sum_le_sum fun v _ => le_abs_self _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => abs_nonneg _

lemma abs_min4_sub_le (f g : V3 → ℝ) : |min4 f - min4 g| ≤ ∑ v, |f v - g v| := by
  refine abs_le.mpr ⟨?_, min4_sub_le f g⟩
  have := min4_sub_le g f
  simp only [abs_sub_comm (g _)] at this; linarith

lemma min4_const (c : ℝ) : min4 (fun _ => c) = 4 * c := by
  obtain ⟨T, hT, h⟩ := exists_min4 fun _ => c
  rw [h, Finset.sum_const, hT]; simp

lemma min4_div (f : V3 → ℝ) {c : ℝ} (hc : 0 ≤ c) : min4 (fun v => f v / c) = min4 f / c := by
  obtain ⟨T, hT, h⟩ := exists_min4 f
  obtain ⟨T', hT', h'⟩ := exists_min4 fun v => f v / c
  refine le_antisymm ?_ ?_
  · refine (min4_le _ hT).trans (le_of_eq ?_); rw [h, Finset.sum_div]
  · rw [h', ← Finset.sum_div]; exact div_le_div_of_nonneg_right (min4_le f hT') hc

/-! ### Tables of a law -/

/-- The old phases of the `m + 3`-key. -/
def uu (m : ℕ) (x : ℤ → Bool) : Fin m → Bool :=
  fun i => (ps m (DD (DD (DD x))))[i]'(by simp)

/-- The last three phases of the `m + 3`-key. -/
def vv (m : ℕ) (x : ℤ → Bool) : V3 := (ph (m + 1) (DD (DD x)), ph (m + 2) (DD x), ph (m + 3) x)

lemma ofFn_uu (m : ℕ) (x : ℤ → Bool) : List.ofFn (uu m x) = ps m (DD (DD (DD x))) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; rw [List.getElem_ofFn]; rfl

lemma ps_eq (m : ℕ) (x : ℤ → Bool) : ps (m + 3) x = List.ofFn (uu m x) ++ l3 (vv m x) := by
  rw [ofFn_uu]; simp [ps, l3, vv, ph]

/-- The seed. -/
def sd (m : ℕ) (x : ℤ → Bool) : Bool := DD^[m] (DD (DD (DD x))) 0

lemma kz3 (m : ℕ) (x : ℤ → Bool) : kz m (DD (DD (DD x))) = sd m x :: List.ofFn (uu m x) := by
  rw [ofFn_uu]; rfl

lemma kz_eq (m : ℕ) (x : ℤ → Bool) :
    kz (m + 3) x = sd m x :: (List.ofFn (uu m x) ++ l3 (vv m x)) := by
  rw [← ps_eq]; simp [kz, sd, Function.iterate_succ_apply]

lemma uv_iff (m : ℕ) (x : ℤ → Bool) (u : Fin m → Bool) (v : V3) :
    ps (m + 3) x = List.ofFn u ++ l3 v ↔ uu m x = u ∧ vv m x = v := by
  rw [ps_eq]
  constructor
  · intro h
    have := List.append_inj h (by simp)
    exact ⟨List.ofFn_injective this.1, l3_inj this.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- The event of one table entry. -/
def cell (h : ℕ) (y : List Bool) (m : ℕ) (u : Fin m → Bool) (v : V3) : Set (ℤ → Bool) :=
  {x | kz h x = y ∧ ps (m + 3) x = List.ofFn u ++ l3 v}

lemma isClopen_ps (n : ℕ) (w : List Bool) : IsClopen {x : ℤ → Bool | ps n x = w} := by
  have : {x : ℤ → Bool | ps n x = w} = {x | kz n x = false :: w} ∪ {x | kz n x = true :: w} := by
    ext x; simp only [kz, mem_union, Set.mem_ofPred_eq, List.cons.injEq]
    cases DD^[n] x 0 <;> simp
  rw [this]; exact (isClopen_kz _ _).union (isClopen_kz _ _)

lemma isClopen_cell (h : ℕ) (y : List Bool) (m : ℕ) (u : Fin m → Bool) (v : V3) :
    IsClopen (cell h y m u v) := (isClopen_kz h y).inter (isClopen_ps _ _)

/-- `M_y(u, v)`. -/
noncomputable def tab (μ : Measure (ℤ → Bool)) (h : ℕ) (y : List Bool) (m : ℕ) (u : Fin m → Bool)
    (v : V3) : ℝ := μ.real (cell h y m u v)

/-- `F(y) = Σ_u` (sum of the four smallest entries). -/
noncomputable def FF (μ : Measure (ℤ → Bool)) (h : ℕ) (y : List Bool) (m : ℕ) : ℝ :=
  ∑ u, min4 (tab μ h y m u)

lemma FF_nonneg (h : ℕ) (y : List Bool) (m : ℕ) : 0 ≤ FF μ h y m :=
  Finset.sum_nonneg fun _ _ => min4_nonneg fun _ => measureReal_nonneg

lemma measurable_uv (m : ℕ) : Measurable fun x => (uu m x, vv m x) := by
  refine measurable_to_countable' fun q => ?_
  have : (fun x => (uu m x, vv m x)) ⁻¹' {q} = {x | ps (m + 3) x = List.ofFn q.1 ++ l3 q.2} := by
    ext x
    change (uu m x, vv m x) = q ↔ ps (m + 3) x = List.ofFn q.1 ++ l3 q.2
    rw [uv_iff, Prod.ext_iff]
  rw [this]; exact (isClopen_ps _ _).isOpen.measurableSet

/-- Mass of an event of the phases, inside a fixed event. -/
lemma sum_uv [IsFiniteMeasure μ] (m : ℕ) (E : Set (ℤ → Bool)) (S : Finset ((Fin m → Bool) × V3)) :
    ∑ q ∈ S, μ.real (E ∩ {x | (uu m x, vv m x) = q}) = μ.real (E ∩ {x | (uu m x, vv m x) ∈ S}) := by
  have hm := measurable_uv m
  have h := sum_measureReal_preimage_singleton (μ := μ.restrict E) S (f := fun x => (uu m x, vv m x))
    fun q _ => hm (measurableSet_singleton q)
  rw [measureReal_restrict_apply (hm S.measurableSet)] at h
  have e : ((fun x => (uu m x, vv m x)) ⁻¹' (S : Set ((Fin m → Bool) × V3)) ∩ E) =
      E ∩ {x | (uu m x, vv m x) ∈ S} := by rw [inter_comm]; rfl
  rw [← e, ← h]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [measureReal_restrict_apply (hm (measurableSet_singleton q)), inter_comm]; rfl

lemma cell_eq (h : ℕ) (y : List Bool) (m : ℕ) (u : Fin m → Bool) (v : V3) :
    cell h y m u v = {x | kz h x = y} ∩ {x | (uu m x, vv m x) = (u, v)} := by
  ext x; simp only [cell, Set.mem_ofPred_eq, mem_inter_iff, uv_iff, Prod.mk.injEq]

/-- The marginal: `Σ_{u,v} M_y(u, v) = p_y`. -/
lemma sum_tab [IsFiniteMeasure μ] (h : ℕ) (y : List Bool) (m : ℕ) :
    ∑ u, ∑ v, tab μ h y m u v = μ.real {x | kz h x = y} := by
  rw [← Finset.sum_product', Finset.univ_product_univ]
  simp only [tab, cell_eq]
  rw [sum_uv]; simp

lemma two_FF_le [IsFiniteMeasure μ] (h : ℕ) (y : List Bool) (m : ℕ) :
    2 * FF μ h y m ≤ μ.real {x | kz h x = y} := by
  rw [← sum_tab h y m, FF, Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ => two_min4_le _

/-- `F` is at most the mass missed by a four-guess list; `T u` is the list of missed suffixes. -/
lemma FF_le [IsFiniteMeasure μ] (h : ℕ) (y : List Bool) (m : ℕ) (T : (Fin m → Bool) → Finset V3)
    (hT : ∀ u, (T u).card = 4) :
    FF μ h y m ≤ μ.real ({x | kz h x = y} ∩ {x | vv m x ∈ T (uu m x)}) := by
  classical
  let S : Finset ((Fin m → Bool) × V3) := Finset.univ.filter fun q => q.2 ∈ T q.1
  have e : {x : ℤ → Bool | vv m x ∈ T (uu m x)} = {x | (uu m x, vv m x) ∈ S} := by
    ext x; simp [S]
  rw [e, ← sum_uv, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product, FF]
  refine Finset.sum_le_sum fun u _ => (min4_le _ (hT u)).trans (le_of_eq ?_)
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, tab, cell_eq]

/-! ### Step 2: two predicted bits -/

/-- Four suffixes outside a list of four. -/
lemma exists_missed (L : Finset V3) (hL : L.card ≤ 4) :
    ∃ T : Finset V3, T.card = 4 ∧ ∀ v ∈ T, v ∉ L := by
  have : 4 ≤ Lᶜ.card := by
    rw [Finset.card_compl]; have : Fintype.card V3 = 8 := rfl; omega
  obtain ⟨T, h1, h2⟩ := Finset.exists_subset_card_eq this
  exact ⟨T, h2, fun v hv => Finset.mem_compl.mp (h1 hv)⟩

/-- **Step 2.** On the set of `exists_two_sided_split` a four-guess list misses with mass tending
to `0`. -/
theorem exists_list (hμ : μ ∈ MX) (hA : OneSided A) (hB : OneSided B)
    (hAB : A ⊆ pull B ∨ A ⊆ pull (pull B)) :
    ∃ T : (m : ℕ) → (Fin m → Bool) → Finset V3, (∀ m u, (T m u).card = 4) ∧
      Tendsto (fun m => μ.real (A ∩ {x | vv m x ∈ T m (uu m x)})) atTop (𝓝 0) := by
  classical
  have := MX.prob hμ
  have hP := MX.palm_mem hμ
  obtain ⟨g, hg⟩ := predictor hμ hA
  have hg := hg.comp (tendsto_add_atTop_nat 2)
  rcases hAB with h1 | h2
  · obtain ⟨g', hg'⟩ := predictor hP hB
    have hg' := (predictor_pull hμ hB.inv.meas g' hg').comp (tendsto_add_atTop_nat 1)
    let L : (m : ℕ) → (Fin m → Bool) → Finset V3 := fun m u =>
      (Finset.univ : Finset (Bool × Bool)).image fun q =>
        let w := q.1 :: (List.ofFn u ++ [q.2])
        (q.2, g' (m + 1) w, g (m + 2) (w ++ [g' (m + 1) w]))
    choose T hT1 hT2 using fun m u => exists_missed (L m u)
      (Finset.card_image_le.trans (by decide))
    refine ⟨T, hT1, squeeze_zero (fun _ => measureReal_nonneg) (fun m => ?_)
      (by simpa using hg.add hg')⟩
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    rintro x ⟨hxA, hx⟩
    by_contra hc
    simp only [mem_union, not_or, mem_inter_iff, Set.mem_ofPred_eq, not_and, not_not,
      mem_preimage] at hc
    have c1 := hc.1 hxA
    have c2 := hc.2 (h1 hxA).2
    refine hT2 m _ _ hx (Finset.mem_image.mpr ⟨(sd m x, ph (m + 1) (DD (DD x))), Finset.mem_univ _, ?_⟩)
    have e1 : kz (m + 1) (DD (DD x)) = sd m x :: (List.ofFn (uu m x) ++ [ph (m + 1) (DD (DD x))]) := by
      rw [kz_succ, kz3]; rfl
    have e2 : kz (m + 2) (DD x) = kz (m + 1) (DD (DD x)) ++ [ph (m + 2) (DD x)] := kz_succ _ _
    simp only [vv]
    rw [← e1, ← c2, ← e2, ← c1]
  · have hPP := MX.palm_mem hP
    obtain ⟨g', hg'⟩ := predictor hPP hB
    have hq : Tendsto (fun n => (Palm μ).real
        (pull B ∩ {x | ph (n + 1) (DD x) ≠ g' n (kz n (DD (DD x)))})) atTop (𝓝 0) := by
      have := MX.prob hP
      exact squeeze_zero (fun _ => measureReal_nonneg)
        (fun n => measureReal_mono (s₂ := DD ⁻¹' (B ∩ {x | ph (n + 1) x ≠ g' n (kz n (DD x))}))
          fun x hx => ⟨hx.1.2, hx.2⟩)
        (predictor_pull hP hB.inv.meas g' hg')
    have hq' : Tendsto (fun n => μ.real
        (DD ⁻¹' (pull B ∩ {x | ph (n + 1) (DD x) ≠ g' n (kz n (DD (DD x)))}))) atTop (𝓝 0) := by
      have h2 := hq.const_mul 2
      rw [mul_zero] at h2
      refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => DD_le hμ ?_) h2
      refine hB.inv.pull.meas.inter ?_
      exact measurable_DD (measurableSet_wrong g' n)
    let L : (m : ℕ) → (Fin m → Bool) → Finset V3 := fun m u =>
      (Finset.univ : Finset (Bool × Bool)).image fun q =>
        let w := q.1 :: List.ofFn u
        (g' m w, q.2, g (m + 2) (w ++ [g' m w] ++ [q.2]))
    choose T hT1 hT2 using fun m u => exists_missed (L m u)
      (Finset.card_image_le.trans (by decide))
    refine ⟨T, hT1, squeeze_zero (fun _ => measureReal_nonneg) (fun m => ?_)
      (by simpa using hg.add hq')⟩
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    rintro x ⟨hxA, hx⟩
    by_contra hc
    simp only [mem_union, not_or, mem_inter_iff, Set.mem_ofPred_eq, not_and, not_not,
      mem_preimage] at hc
    have c1 := hc.1 hxA
    have c2 := hc.2 (h2 hxA).2
    refine hT2 m _ _ hx (Finset.mem_image.mpr ⟨(sd m x, ph (m + 2) (DD x)), Finset.mem_univ _, ?_⟩)
    have e1 : kz (m + 1) (DD (DD x)) = kz m (DD (DD (DD x))) ++ [ph (m + 1) (DD (DD x))] := kz_succ _ _
    have e2 : kz (m + 2) (DD x) = kz (m + 1) (DD (DD x)) ++ [ph (m + 2) (DD x)] := kz_succ _ _
    simp only [vv]
    rw [← kz3, ← c2, ← e1, ← e2, ← c1]

/-! ### Steps 3 and 4: one fixed lower key -/

/-- **Step 4.** For an invariant set of positive mass some key sees almost only that set. -/
theorem exists_sel (hμ : μ ∈ MX) (hA : Inv A) (h0 : μ A ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ h, ∃ y ∈ KS h, 0 < μ.real {x | kz h x = y} ∧
      μ.real (Aᶜ ∩ {x | kz h x = y}) ≤ ε * μ.real {x | kz h x = y} := by
  have := MX.prob hμ
  wlog h1 : ε ≤ 1 generalizing ε
  · obtain ⟨h, y, hy, h2, h3⟩ := this (ε := 1) one_pos le_rfl
    exact ⟨h, y, hy, h2, h3.trans (mul_le_mul_of_nonneg_right (not_le.mp h1).le measureReal_nonneg)⟩
  have hA0 : 0 < μ.real A := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  obtain ⟨h, hh⟩ := ((key_approx hμ hA).eventually_lt_const (mul_pos hε hA0)).exists
  rw [kerr, ← sum_kz (μ := μ) h A, Finset.mul_sum] at hh
  obtain ⟨y, hy, hlt⟩ := Finset.exists_lt_of_sum_lt hh
  have hle : μ.real (A ∩ {x | kz h x = y}) ≤ μ.real {x | kz h x = y} :=
    measureReal_mono inter_subset_right
  have hn : 0 ≤ μ.real (A ∩ {x | kz h x = y}) := measureReal_nonneg
  have hn' : 0 ≤ μ.real (Aᶜ ∩ {x | kz h x = y}) := measureReal_nonneg
  have hpos : 0 < μ.real (A ∩ {x | kz h x = y}) := by
    rcases hn.eq_or_lt with e | e
    · rw [← e] at hlt; simp at hlt
    · exact e
  refine ⟨h, y, hy, hpos.trans_le hle, ?_⟩
  rcases min_lt_iff.mp hlt with h2 | h2
  · nlinarith
  · exact h2.le.trans (mul_le_mul_of_nonneg_left hle hε.le)

/-- **Steps 3 and 4.** A non-symmetric law has, for each `ε`, a fixed key at which the four-guess
error is at most `ε` for all large `m`. -/
theorem exists_key (hμ : μ ∈ MX) (h : ¬ Sym μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h, ∃ y ∈ KS h, 0 < μ.real {x | kz h x = y} ∧
      ∀ᶠ m in atTop, FF μ h y m ≤ ε * μ.real {x | kz h x = y} := by
  have := MX.prob hμ
  obtain ⟨A, B, hA, hB, h0, hAB⟩ := exists_two_sided_split hμ h
  obtain ⟨T, hT, hlim⟩ := exists_list hμ hA hB hAB
  obtain ⟨h, y, hy, hp, hs⟩ := exists_sel hμ hA.inv h0 (half_pos hε)
  refine ⟨h, y, hy, hp, ?_⟩
  filter_upwards [hlim.eventually_lt_const (mul_pos (half_pos hε) hp)] with m hm
  refine (FF_le h y m (T m) (hT m)).trans ?_
  calc μ.real ({x | kz h x = y} ∩ {x | vv m x ∈ T m (uu m x)})
      ≤ μ.real (Aᶜ ∩ {x | kz h x = y} ∪ A ∩ {x | vv m x ∈ T m (uu m x)}) :=
        measureReal_mono fun x hx => by
          by_cases hxA : x ∈ A
          · exact Or.inr ⟨hxA, hx.2⟩
          · exact Or.inl ⟨hxA, hx.1⟩
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

end FG
end Kol
