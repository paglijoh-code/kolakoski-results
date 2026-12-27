/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FGHalf
import KolakoskiCore.FGGen

/-!
# Theorem 1 and Corollary 2.1 of `four-guess-dichotomy`

The tables are read off `K` itself. `anc n s` is the cut whose `n`-tile contains the site `s`,
`keyAt n s` its typed `n`-key, `QK r h y` the mass of the sites of row `r` with `h`-key `y`,
`FK r h y m` the least mass missed by a list of four guesses for the last three of `n = m + 3`
phases, and `RK = FK / QK`.

* `theorem1`: exactly one of `G` and `P` holds, and under `G` every ratio tends to `1/2`;
* `corollary2_1`: `G` is equivalent to the finite test `(L4)`.
-/

namespace Kol
namespace FG

open TT TZ Set MeasureTheory Filter Topology SymbolicDynamics
open scoped ENNReal

variable {μ : Measure (ℤ → Bool)}

/-! ### Tables read off `K` -/

/-- The cut whose `n`-tile contains the site `s`. -/
def anc (n s : ℕ) : ℕ := Nat.findGreatest (fun a => P^[n] a ≤ s) s

lemma anc_spec (n s : ℕ) : P^[n] (anc n s) ≤ s ∧ s < P^[n] (anc n s + 1) := by
  have h0 : P^[n] 0 ≤ s := by rw [Function.iterate_fixed P_zero n]; exact Nat.zero_le _
  refine ⟨Nat.findGreatest_spec (P := fun a => P^[n] a ≤ s) (Nat.zero_le s) h0, ?_⟩
  by_contra hc; push Not at hc
  have h1 : anc n s + 1 ≤ s := (le_P_iter n _).trans hc
  have := Nat.le_findGreatest (P := fun a => P^[n] a ≤ s) h1 hc
  unfold anc at this; omega

/-- The typed `n`-key of the tile containing the site `s`. -/
def keyAt (n s : ℕ) : List Bool := keyK n (anc n s)

lemma kz_site (n s : ℕ) : kz n (zsh s Kz) = keyAt n s := (kz_Kz n (anc_spec n s)).1

open scoped Classical in
/-- `Q_r(Y_h = y)`. -/
noncomputable def QK (r h : ℕ) (y : List Bool) : ℝ :=
  ((row r).filter fun s => keyAt h s = y).card / N r

open scoped Classical in
/-- `M_y(u, v) = Q_r{Y_h = y, phases(Y_n) = uv}`, `n = m + 3`. -/
noncomputable def MK (r h : ℕ) (y : List Bool) (m : ℕ) (u : Fin m → Bool) (v : V3) : ℝ :=
  ((row r).filter fun s => keyAt h s = y ∧ (keyAt (m + 3) s).tail = List.ofFn u ++ l3 v).card / N r

/-- `F_{r,n}(y)`: the sum over `u` of the four smallest entries. -/
noncomputable def FK (r h : ℕ) (y : List Bool) (m : ℕ) : ℝ := ∑ u, min4 (MK r h y m u)

/-- `R_{r,n}(y) = F_{r,n}(y) / p_y`. -/
noncomputable def RK (r h : ℕ) (y : List Bool) (m : ℕ) : ℝ := FK r h y m / QK r h y

lemma QK_eq (r h : ℕ) (y : List Bool) : QK r h y = (rho r).real {x | kz h x = y} := by
  rw [rho_real r (measurableSet_kz_eq h y), QK]
  have : (row r).filter (fun s => keyAt h s = y) =
      (row r).filter fun s : ℕ => zsh s Kz ∈ {x | kz h x = y} :=
    Finset.filter_congr fun s _ => by rw [Set.mem_ofPred_eq, kz_site]
  rw [this]; congr!

open scoped Classical in
lemma MK_eq (r h : ℕ) (y : List Bool) (m : ℕ) (u : Fin m → Bool) (v : V3) :
    MK r h y m u v = tab (rho r) h y m u v := by
  rw [tab, rho_real r (isClopen_cell h y m u v).isOpen.measurableSet, MK]
  have : (row r).filter (fun s => keyAt h s = y ∧ (keyAt (m + 3) s).tail = List.ofFn u ++ l3 v) =
      (row r).filter fun s : ℕ => zsh s Kz ∈ cell h y m u v :=
    Finset.filter_congr fun (s : ℕ) _ => by
      have : ps (m + 3) (zsh s Kz) = (keyAt (m + 3) s).tail := by rw [← kz_site]; rfl
      rw [cell, Set.mem_ofPred_eq, kz_site, this]
  rw [this]

lemma FK_eq (r h : ℕ) (y : List Bool) (m : ℕ) : FK r h y m = FF (rho r) h y m := by
  unfold FK FF; exact Finset.sum_congr rfl fun u _ => congrArg min4 (funext fun v => MK_eq r h y m u v)

lemma QK_nonneg (r h : ℕ) (y : List Bool) : 0 ≤ QK r h y := by unfold QK; positivity

lemma QK_le_one (r h : ℕ) (y : List Bool) : QK r h y ≤ 1 := by
  rw [QK_eq]; exact measureReal_le_one

lemma FK_nonneg (r h : ℕ) (y : List Bool) (m : ℕ) : 0 ≤ FK r h y m := by
  rw [FK_eq]; exact FF_nonneg h y m

lemma FK_le (r h : ℕ) (y : List Bool) (m : ℕ) : 2 * FK r h y m ≤ QK r h y := by
  rw [FK_eq, QK_eq]; exact two_FF_le h y m

/-- Always `R ≤ 1/2`. -/
lemma RK_le (r h : ℕ) (y : List Bool) (m : ℕ) : RK r h y m ≤ 1 / 2 := by
  rcases (QK_nonneg r h y).eq_or_lt with h0 | h0
  · rw [RK, ← h0, div_zero]; norm_num
  · rw [RK, div_le_iff₀ h0]; linarith [FK_le r h y m]

lemma RK_nonneg (r h : ℕ) (y : List Bool) (m : ℕ) : 0 ≤ RK r h y m :=
  div_nonneg (FK_nonneg _ _ _ _) (QK_nonneg _ _ _)

/-- `F` is the least mass missed by a list of four guesses for the last three phases, chosen as a
function of the older phases: `T u` is the set of the four endings that are not on the list. -/
theorem FF_isLeast [IsFiniteMeasure μ] (h : ℕ) (y : List Bool) (m : ℕ) :
    IsLeast ((fun T : (Fin m → Bool) → Finset V3 =>
      μ.real ({x | kz h x = y} ∩ {x | vv m x ∈ T (uu m x)})) '' {T | ∀ u, (T u).card = 4})
      (FF μ h y m) := by
  classical
  constructor
  · choose T hT1 hT2 using fun u => exists_min4 (tab μ h y m u)
    refine ⟨T, hT1, ?_⟩
    let S : Finset ((Fin m → Bool) × V3) := Finset.univ.filter fun q => q.2 ∈ T q.1
    have e : {x : ℤ → Bool | vv m x ∈ T (uu m x)} = {x | (uu m x, vv m x) ∈ S} := by
      ext x; simp [S]
    change μ.real ({x | kz h x = y} ∩ {x | vv m x ∈ T (uu m x)}) = _
    rw [e, ← sum_uv, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product, FF]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hT2 u, ← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, tab, cell_eq]
  · rintro _ ⟨T, hT, rfl⟩; exact FF_le h y m T hT

/-! ### Continuity in the tables -/

lemma continuous_min4 : Continuous min4 := by
  unfold min4
  exact Continuous.finset_inf'_apply _ fun T _ => continuous_finsetSum _ fun v _ => continuous_apply v

lemma tendsto_min4 {ι : Type*} {l : Filter ι} {f : ι → V3 → ℝ} {g : V3 → ℝ}
    (h : Tendsto f l (𝓝 g)) : Tendsto (fun j => min4 (f j)) l (𝓝 (min4 g)) :=
  (continuous_min4.tendsto g).comp h

lemma tendsto_FK {ι : Type*} {l : Filter ι} {r : ι → ℕ} (h : ∀ S : Set (ℤ → Bool), IsClopen S →
    Tendsto (fun j => (rho (r j)).real S) l (𝓝 (μ.real S))) (i : ℕ) (y : List Bool) (m : ℕ) :
    Tendsto (fun j => FK (r j) i y m) l (𝓝 (FF μ i y m)) := by
  have e : (fun j => FK (r j) i y m) = fun j => FF (rho (r j)) i y m := funext fun j => FK_eq _ i y m
  rw [e]
  have h1 : ∀ u, Tendsto (fun j => tab (rho (r j)) i y m u) l (𝓝 (tab μ i y m u)) := fun u => by
    rw [tendsto_pi_nhds]; intro v; unfold tab
    exact h (cell i y m u v) (isClopen_cell i y m u v)
  have h2 : ∀ u, Tendsto (fun j => min4 (tab (rho (r j)) i y m u)) l (𝓝 (min4 (tab μ i y m u))) :=
    fun u => tendsto_min4 (h1 u)
  unfold FF
  exact tendsto_finsetSum _ fun u _ => h2 u

lemma tendsto_QK {ι : Type*} {l : Filter ι} {r : ι → ℕ} (h : ∀ S : Set (ℤ → Bool), IsClopen S →
    Tendsto (fun j => (rho (r j)).real S) l (𝓝 (μ.real S))) (i : ℕ) (y : List Bool) :
    Tendsto (fun j => QK (r j) i y) l (𝓝 (μ.real {x | kz i x = y})) := by
  simp only [QK_eq]; exact h _ (isClopen_kz i y)

/-- A row limit is a limit along a subsequence of rows. -/
lemma LL_subseq (h : μ ∈ LL) : ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ S : Set (ℤ → Bool), IsClopen S →
    Tendsto (fun i => (rho (r i)).real S) atTop (𝓝 (μ.real S)) := by
  obtain ⟨ν, rfl, hν⟩ := h
  obtain ⟨r, hr, ht⟩ := hν.tendsto_subseq
  exact ⟨r, hr, fun S hS => BD.tendsto_real ht hS⟩

/-! ### Theorem 1 -/

/-- The value of the test under `G`: for all `h, y`, `lim_n lim_r R = 1/2`, `p_y → H_h(y) > 0`. -/
def HalfTest : Prop := ∀ h, ∀ y ∈ KS h, 0 < HH h y ∧ Tendsto (fun r => QK r h y) atTop (𝓝 (HH h y)) ∧
  ∃ l : ℕ → ℝ, (∀ m, Tendsto (fun r => RK r h y m) atTop (𝓝 (l m))) ∧ Tendsto l atTop (𝓝 (1 / 2))

/-- **P.** For every `ε > 0` there are one fixed `h, y` and a subsequence of rows along which
`p_y → p > 0` and `limsup_n lim_i R ≤ ε`. -/
def PP : Prop := ∀ ε > (0 : ℝ), ∃ h, ∃ y ∈ KS h, ∃ r : ℕ → ℕ, StrictMono r ∧
  ∃ p > (0 : ℝ), Tendsto (fun i => QK (r i) h y) atTop (𝓝 p) ∧
  ∃ l : ℕ → ℝ, (∀ m, Tendsto (fun i => RK (r i) h y m) atTop (𝓝 (l m))) ∧ limsup l atTop ≤ ε

lemma HH_pos {h : ℕ} {y : List Bool} (hy : y ∈ KS h) : 0 < HH h y := by
  have : (0 : ℝ) < Lty y := by exact_mod_cast Lty_pos y (by rintro rfl; simp [mem_KS] at hy)
  unfold HH; positivity

/-- **Theorem 1, `G`.** -/
theorem halfTest_of_GG (h : GG) : HalfTest := by
  intro i y hy
  have hp := HH_pos hy
  have hQ := tendsto_QK (μ := nu) (l := atTop) (r := id) (fun S hS => h.tables hS) i y
  rw [nu_kz hy] at hQ
  refine ⟨hp, hQ, fun m => FF nu i y m / HH i y,
    fun m => (tendsto_FK (r := id) (fun S hS => h.tables hS) i y m).div hQ hp.ne', ?_⟩
  have := (tendsto_FF_nu h.2 i y).div_const (HH i y)
  rw [nu_kz hy] at this
  convert this using 2; field_simp

/-- **Theorem 1, `P`.** -/
theorem PP_of_not_GG (h : ¬ GG) : PP := by
  intro ε hε
  obtain ⟨μ, hμ, hs⟩ := exists_not_sym h
  obtain ⟨i, y, hy, hp, hF⟩ := exists_key (LL_subset_MX hμ) hs hε
  obtain ⟨r, hr, ht⟩ := LL_subseq hμ
  have hQ := tendsto_QK ht i y
  refine ⟨i, y, hy, r, hr, _, hp, hQ, fun m => FF μ i y m / μ.real {x | kz i x = y},
    fun m => (tendsto_FK ht i y m).div hQ hp.ne', ?_⟩
  · refine limsup_le_of_le ?_ ?_
    · exact isCoboundedUnder_le_of_le atTop fun m => div_nonneg (FF_nonneg i y m) hp.le
    · filter_upwards [hF] with m hm
      rwa [div_le_iff₀ hp]

/-- Under `P` with `ε < 1/2` the half test fails. -/
theorem not_PP_of_half (h : HalfTest) : ¬ PP := by
  intro hP
  obtain ⟨i, y, hy, r, hr, p, -, -, l, hl, hs⟩ := hP (1 / 4) (by norm_num)
  obtain ⟨-, -, l', hl', ht⟩ := h i y hy
  have : l = l' := funext fun m => tendsto_nhds_unique (hl m) ((hl' m).comp hr.tendsto_atTop)
  rw [this, ht.limsup_eq] at hs
  norm_num at hs

/-- **Theorem 1.** Exactly one of `G` and `P` holds; under `G` all ratios tend to `1/2`. -/
theorem theorem1 : (GG ∧ HalfTest ∧ ¬ PP) ∨ (¬ GG ∧ PP) := by
  by_cases h : GG
  · exact Or.inl ⟨h, halfTest_of_GG h, not_PP_of_half (halfTest_of_GG h)⟩
  · exact Or.inr ⟨h, PP_of_not_GG h⟩

/-! ### Corollary 2.1 -/

/-- **(L4).** -/
def L4 (δ : ℝ) : Prop := ∀ h, ∀ y ∈ KS h,
  liminf (fun m => limsup (fun r => max (δ * QK r h y - FK r h y m) 0) atTop) atTop = 0

/-- A subsequential limit of a bounded sequence is at most its limsup. -/
lemma le_limsup_subseq {a : ℕ → ℝ} {C c L : ℝ} (h1 : ∀ r, a r ≤ C) (h2 : ∀ r, c ≤ a r) {r : ℕ → ℕ}
    (hr : StrictMono r) (h : Tendsto (a ∘ r) atTop (𝓝 L)) : L ≤ limsup a atTop := by
  rw [← h.limsup_eq, ← Function.comp_id (a ∘ r)]
  have : limsup (a ∘ r) atTop = limsup a (map r atTop) := rfl
  rw [Function.comp_id, this]
  exact limsup_le_limsup_of_le hr.tendsto_atTop
    (isCoboundedUnder_le_of_le _ h2) (isBoundedUnder_of ⟨C, h1⟩)

lemma br_bounds {δ : ℝ} (h0 : 0 < δ) (r h : ℕ) (y : List Bool) (m : ℕ) :
    0 ≤ max (δ * QK r h y - FK r h y m) 0 ∧ max (δ * QK r h y - FK r h y m) 0 ≤ δ :=
  ⟨le_max_right _ _, max_le (by
    nlinarith [QK_le_one r h y, FK_nonneg r h y m]) h0.le⟩

/-- **Corollary 2.1.** For every fixed `0 < δ < 1/2`, `G` holds if and only if `(L4)` does. -/
theorem corollary2_1 {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) : GG ↔ L4 δ := by
  constructor
  · intro h i y hy
    have hp := HH_pos hy
    have hQ := tendsto_QK (μ := nu) (l := atTop) (r := id) (fun S hS => h.tables hS) i y
    rw [nu_kz hy] at hQ
    have e : ∀ m, limsup (fun r => max (δ * QK r i y - FK r i y m) 0) atTop =
        max (δ * HH i y - FF nu i y m) 0 := fun m =>
      (((hQ.const_mul δ).sub (tendsto_FK (r := id) (fun S hS => h.tables hS) i y m)).max
        tendsto_const_nhds).limsup_eq
    simp only [e]
    have ht := tendsto_FF_nu h.2 i y
    rw [nu_kz hy] at ht
    have := (((tendsto_const_nhds (x := δ * HH i y)).sub ht).max (tendsto_const_nhds (x := (0:ℝ))))
    rw [this.liminf_eq]
    exact max_eq_right (by nlinarith)
  · intro h
    by_contra hG
    obtain ⟨i, y, hy, r, hr, p, hp, hQ, l, hl, hs⟩ := PP_of_not_GG hG (δ / 2) (by linarith)
    have hF : ∀ m, Tendsto (fun j => FK (r j) i y m) atTop (𝓝 (l m * p)) := fun m => by
      refine ((hl m).mul hQ).congr' ?_
      filter_upwards [hQ.eventually_const_lt hp] with j hj
      rw [RK, div_mul_cancel₀ _ hj.ne']
    have hl1 : ∀ m, l m ≤ 1 / 2 := fun m => le_of_tendsto' (hl m) fun j => RK_le _ _ _ _
    have hev : ∀ᶠ m in atTop, l m < 3 * δ / 4 :=
      eventually_lt_of_limsup_lt (by linarith) (isBoundedUnder_of ⟨1 / 2, hl1⟩)
    have hle : δ / 4 * p ≤
        liminf (fun m => limsup (fun r => max (δ * QK r i y - FK r i y m) 0) atTop) atTop := by
      have hb : ∀ m, limsup (fun r => max (δ * QK r i y - FK r i y m) 0) atTop ≤ δ := fun m =>
        limsup_le_of_le (isCoboundedUnder_le_of_le _ fun r => (br_bounds h0 r i y m).1)
          (Eventually.of_forall fun r => (br_bounds h0 r i y m).2)
      refine le_liminf_of_le (isCoboundedUnder_ge_of_le _ hb) ?_
      filter_upwards [hev] with m hm
      refine le_trans ?_ (le_limsup_subseq (fun r => (br_bounds h0 r i y m).2)
        (fun r => (br_bounds h0 r i y m).1) hr
        (((hQ.const_mul δ).sub (hF m)).max tendsto_const_nhds))
      exact le_trans (by nlinarith) (le_max_left _ _)
    rw [h i y hy] at hle
    have : 0 < δ / 4 * p := by positivity
    linarith

end FG
end Kol
