/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.DekkingPhi
import KolakoskiCore.DekkingFiber
import KolakoskiCore.DekkingOmission
import KolakoskiCore.SwitchRate

/-!
# The fields `Y`, cells, and the vertical step

`nx H m i` is the window `(x_m(i), …, x_{m+H−1}(i))`. For a finite set `I` of cuts and a
conditioning label `Z`, `Y D I Z m i` is the field `Y^I_m(i) = R_{(x_m, x_{m+1})} Φ(√law)`, with
the law of the window given `Z`, read in the coordinates `O` of `exists_phi`.

* `exists_sec`: crossing one letter acts on the window by an element of the crossing group that
  depends only on the letter and on `X_m`.
* `Y_transport`: the field is unchanged along a bijection of fibers that acts on windows by one
  group element. The cell step and the vertical step are both instances.
* `Cells`, `cellTag`, `Y_cell`: for a partition of `I` into intervals, the field refined by
  (word of the cell, offset) is constant on cells. No second grid is needed: the
  cells can be the blocks themselves, because their length is bounded for fixed `k`.
* `cell_cost`: its total cost over all ages, `≤ C_H H |I| log #tags`.
* `Y_child`, `vert_cost`: the vertical step (8)–(9).
-/

namespace Kol.Dek

open Finset Multiplicative

-- `X_m(i+1) = cr_m(c_i, X_m(i))`
#guard (List.range 200).all fun i => (List.range 6).all fun m => cr m (k i) (phs m i) == phs m (i + 1)
-- the vertical step on windows: `X_{m+1}(i) = x_0(i) :: X_m(P i)`
#guard (List.range 60).all fun i => (List.range 5).all fun m => phs (m + 1) i == i.bodd :: phs m (P i)

/-! ### Windows and sections -/

/-- The window `(x_m(i), …, x_{m+H−1}(i))`. -/
def nx (H m i : ℕ) : Str H := ⟨phs H (P^[m] i), length_phs _ _⟩

lemma phs_add (m H i : ℕ) : phs (m + H) i = phs m i ++ (nx H m i).1 := by
  induction m generalizing i with
  | zero => simp [nx, phs]
  | succ m ih =>
    rw [show m + 1 + H = (m + H) + 1 by omega, phs_succ, phs_succ, ih]
    simp [nx, Function.iterate_succ_apply]

lemma phs_add_iff (H m i j : ℕ) :
    phs (m + H) j = phs (m + H) i ↔ phs m j = phs m i ∧ nx H m j = nx H m i := by
  rw [phs_add, phs_add, Subtype.ext_iff]
  exact ⟨fun h => List.append_inj h (by rw [length_phs, length_phs]), fun h => by rw [h.1, h.2]⟩

lemma cr_phs (n i : ℕ) : cr n (k i) (phs n i) = phs n (i + 1) := by
  induction n generalizing i with
  | zero => simp [phs]
  | succ n ih =>
    rw [phs_succ, phs_succ, P_succ, cr, Nat.bodd_succ]
    have h1 := ih (P i)
    rw [child_letter] at h1
    cases hk : k i with
    | false => simp [val, h1]
    | true =>
      have h2 := ih (P i + 1)
      rw [child_letter_second hk] at h2
      simp [val, h1, h2]

/-- The section of a crossing at a fixed prefix is a crossing-group element. -/
lemma exists_sec (H : ℕ) : ∀ (x : List Bool) (c : Bool), ∃ G : CG H, ∀ s : Str H,
    cr (x.length + H) c (x ++ s.1) = cr x.length c x ++ ((G : Equiv.Perm (Str H)) s).1
  | [], c => ⟨⟨crPerm H c, crPerm_mem_CG H c⟩, fun s => by simp [crPerm_val]⟩
  | b :: x, c => by
    obtain ⟨G, hG⟩ := exists_sec H x b
    have hsum : (b :: x).length + H = (x.length + H) + 1 := by simp; omega
    cases c with
    | false =>
      refine ⟨G, fun s => ?_⟩
      rw [hsum]; simp [hG]
    | true =>
      obtain ⟨G', hG'⟩ := exists_sec H (cr x.length b x) b
      rw [length_cr] at hG'
      refine ⟨G' * G, fun s => ?_⟩
      rw [hsum]
      simp only [List.cons_append, cr, List.length_cons, ite_true, hG, hG', Subgroup.coe_mul,
        Equiv.Perm.mul_apply]
  termination_by x => x.length
  decreasing_by all_goals simp [length_cr]

/-- One step along the source moves the window by a group element depending only on `(c, X_m)`. -/
lemma exists_step (H m : ℕ) (c : Bool) (x : List Bool) : ∃ G : CG H, ∀ j, k j = c → phs m j = x →
    nx H m (j + 1) = (G : Equiv.Perm (Str H)) (nx H m j) := by
  obtain ⟨G, hG⟩ := exists_sec H x c
  refine ⟨G, fun j hc hx => ?_⟩
  have hl : x.length = m := by rw [← hx, length_phs]
  have h1 := hG (nx H m j)
  rw [hl, ← hx, ← phs_add, ← hc, cr_phs, cr_phs, phs_add] at h1
  exact Subtype.ext (List.append_cancel_left h1)

/-- `q ≤ 1` steps. -/
lemma exists_steps (H m : ℕ) (c : Bool) (x : List Bool) (q : ℕ) (hq : q < 2) :
    ∃ G : CG H, ∀ j, k j = c → phs m j = x →
      nx H m (j + q) = (G : Equiv.Perm (Str H)) (nx H m j) := by
  interval_cases q
  · exact ⟨1, fun j _ _ => by simp⟩
  · exact exists_step H m c x

lemma phs_step_iff {m i j : ℕ} (hk : k j = k i) :
    phs m (j + 1) = phs m (i + 1) ↔ phs m j = phs m i := by
  rw [← cr_phs, ← cr_phs, hk]; exact (cr_injective m (k i)).eq_iff

/-! ### The field -/

/-- The coordinates of `exists_phi`, bundled. -/
structure PhiD (n : ℕ) where
  κ : Type
  fin : Fintype κ
  l : κ → ZMod 2 × ZMod 2
  Φ : (Str (n + 2) → ℝ) → κ → ℝ
  C : ℝ
  C_nonneg : 0 ≤ C
  l_ne : ∀ O, l O ≠ 0
  equi : ∀ (G : CG (n + 2)) (f : Str (n + 2) → ℝ) (O : κ),
    Φ (f ∘ (G : Equiv.Perm (Str (n + 2))).symm) O = sgn (dot2 (l O) (toAdd (cgPi n G))) * Φ f O
  unit : ∀ f, Good f → ∑ O, Φ f O ^ 2 = 1
  lip : ∀ f g, Good f → Good g → ∑ O, (Φ f O - Φ g O) ^ 2 ≤ C * ∑ s, (f s - g s) ^ 2

instance (n : ℕ) (D : PhiD n) : Fintype D.κ := D.fin

theorem nonempty_phiD (n : ℕ) : Nonempty (PhiD n) := by
  obtain ⟨κ, _, l, Φ, C, h1, h2, h3, h4, h5⟩ := exists_phi n
  exact ⟨⟨κ, _, l, Φ, C, h1, h2, h3, h4, h5⟩⟩

variable {n : ℕ} (D : PhiD n) {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The square root of the conditional law of the window. -/
noncomputable def fld (n : ℕ) (I : Finset ℕ) (Z : ℕ → α) (m i : ℕ) : Str (n + 2) → ℝ :=
  fun s => √(law I Z (nx (n + 2) m) i s)

/-- **The field `Y^{I,Z}_m(i)`**, coordinate `O`. -/
noncomputable def Y (I : Finset ℕ) (Z : ℕ → α) (m i : ℕ) (O : D.κ) : ℝ :=
  sgn (dot2 (D.l O) (vv (nx (n + 2) m i).1)) * D.Φ (fld n I Z m i) O

lemma nx_ne_omit (hom : Omitted n) (m i : ℕ) : (nx (n + 2) m i).1 ≠ omitWord n := by
  have h := window_avoid hom (m + (n + 2)) i m le_rfl
  rw [phs_add, List.drop_left' (length_phs _ _),
    List.take_of_length_le (by rw [(nx (n + 2) m i).2])] at h
  exact h

lemma good_fld (hom : Omitted n) (I : Finset ℕ) (Z : ℕ → α) (m : ℕ) {i : ℕ} (hi : i ∈ I) :
    Good (fld n I Z m i) := by
  refine ⟨fun _ => Real.sqrt_nonneg _, ?_, ⟨omitWord n, length_omitWord n⟩, ?_⟩
  · unfold fld
    simp_rw [Real.sq_sqrt (law_nonneg _ _ _ _ _)]
    exact law_sum Z _ hi
  · unfold fld law
    rw [filter_eq_empty_iff.2]
    · simp
    · rintro j - ⟨-, h⟩
      exact nx_ne_omit hom m j (congrArg Subtype.val h)

lemma sgn_sq' (a : ZMod 2) : sgn a ^ 2 = 1 := by rw [pow_two]; exact sgn_sq a

lemma Y_unit (hom : Omitted n) (I : Finset ℕ) (Z : ℕ → α) (m : ℕ) {i : ℕ} (hi : i ∈ I) :
    ∑ O, Y D I Z m i O ^ 2 = 1 := by
  rw [← D.unit _ (good_fld hom I Z m hi)]
  exact sum_congr rfl fun O _ => by rw [Y, mul_pow, sgn_sq', one_mul]

lemma Y_dist (hom : Omitted n) (I : Finset ℕ) (Z : ℕ → α) (W : ℕ → β) (m : ℕ) {i : ℕ}
    (hi : i ∈ I) : ∑ O, (Y D I Z m i O - Y D I W m i O) ^ 2 ≤
      D.C * ∑ s, (fld n I Z m i s - fld n I W m i s) ^ 2 := by
  refine le_trans (le_of_eq ?_) (D.lip _ _ (good_fld hom I Z m hi) (good_fld hom I W m hi))
  exact sum_congr rfl fun O _ => by rw [Y, Y, ← mul_sub, mul_pow, sgn_sq', one_mul]

/-- **Transport.** A bijection `φ` between the fiber of `i` and the fiber of `φ i`, acting on
windows by one group element, preserves the field. -/
theorem Y_transport {I I' : Finset ℕ} {Z : ℕ → α} {Z' : ℕ → β} {m m' i : ℕ} (φ : ℕ → ℕ)
    (G : CG (n + 2)) (hi : i ∈ I) (hinj : Function.Injective φ)
    (hφ : (I.filter fun j => Z j = Z i).image φ = I'.filter fun j => Z' j = Z' (φ i))
    (hG : ∀ j ∈ I, Z j = Z i → nx (n + 2) m' (φ j) = (G : Equiv.Perm _) (nx (n + 2) m j))
    (O : D.κ) : Y D I' Z' m' (φ i) O = Y D I Z m i O := by
  have hc : cnt I' Z' (φ i) = cnt I Z i := by
    unfold cnt; rw [← hφ, card_image_of_injective _ hinj]
  have hf : fld n I' Z' m' (φ i) = fld n I Z m i ∘ (G : Equiv.Perm (Str (n + 2))).symm := by
    funext s
    simp only [fld, law, hc, Function.comp]
    congr 3
    rw [← filter_filter, ← hφ, ← filter_filter]
    rw [filter_image, card_image_of_injective _ hinj]
    congr 1
    refine filter_congr fun j hj => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hj
    rw [hG j h1 h2, Equiv.eq_symm_apply]
  rw [Y, Y, hf, D.equi, hG i hi rfl, cg_trans n G, dot2_add, sgn_add]
  have : toAdd (cgPi n G) = vv ((G : Equiv.Perm (Str (n + 2))) (zeroStr (n + 2))).1 := rfl
  rw [this]
  have h1 := sgn_sq (dot2 (D.l O) (vv ((G : Equiv.Perm (Str (n + 2))) (zeroStr (n + 2))).1))
  linear_combination (sgn (dot2 (D.l O) (vv (nx (n + 2) m i).1)) * D.Φ (fld n I Z m i) O) * h1

/-! ### The cost of a tag -/

lemma condEnt_phs_anti {τ : Type*} [DecidableEq τ] (I : Finset ℕ) (J : ℕ → τ) (m : ℕ) :
    condEnt I J (phs (m + 1)) ≤ condEnt I J (phs m) := by
  refine le_trans (le_of_eq (condEnt_congr I J fun i _ j _ => ?_))
    (condEnt_anti I J (phs m) (nx 1 m))
  rw [phs_add_iff 1]; simp only [Prod.mk.injEq]

/-- **(4) on K.** Total cost of refining by a tag with values in `t`. -/
theorem tag_cost_K (hom : Omitted n) {τ : Type*} [DecidableEq τ] (I : Finset ℕ) (J : ℕ → τ)
    (t : Finset τ) (hJ : ∀ i ∈ I, J i ∈ t) (M : ℕ) :
    ∑ m ∈ range M, ∑ i ∈ I, ∑ O, (Y D I (fun j => (phs m j, J j)) m i O - Y D I (phs m) m i O) ^ 2
      ≤ D.C * ((n + 2 : ℕ) * (I.card * Real.log t.card)) := by
  have h := tag_cost I phs (nx (n + 2)) J (n + 2) (fun m i j => phs_add_iff (n + 2) m i j)
    (condEnt_phs_anti I J) t hJ M
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h D.C_nonneg)
  rw [mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun i hi => Y_dist D hom I _ _ m hi

/-! ### Cells -/

/-- A partition of `I` into intervals `[lo i, hi i)` of length at most `L`. -/
structure Cells (I : Finset ℕ) (L : ℕ) where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  lo_le : ∀ i ∈ I, lo i ≤ i
  lt_hi : ∀ i ∈ I, i < hi i
  len : ∀ i ∈ I, hi i ≤ lo i + L
  mem : ∀ i ∈ I, ∀ j, lo i ≤ j → j < hi i → j ∈ I ∧ lo j = lo i ∧ hi j = hi i

/-- The tag (word of the cell, offset). -/
def cellTag {I : Finset ℕ} {L : ℕ} (c : Cells I L) (i : ℕ) : List Bool × ℕ :=
  ((List.range (c.hi i - c.lo i)).map fun t => k (c.lo i + t), i - c.lo i)

lemma cellTag_spec {I : Finset ℕ} {L : ℕ} (c : Cells I L) {i j : ℕ} (_hi : i ∈ I) (_hj : j ∈ I)
    (h : cellTag c j = cellTag c i) :
    c.hi j - c.lo j = c.hi i - c.lo i ∧ j - c.lo j = i - c.lo i ∧
      ∀ t < c.hi i - c.lo i, k (c.lo j + t) = k (c.lo i + t) := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h3 : c.hi j - c.lo j = c.hi i - c.lo i := by simpa using congrArg List.length h1
  refine ⟨h3, h2, fun t ht => ?_⟩
  rw [h3] at h1
  exact List.map_inj_left.1 h1 t (List.mem_range.2 ht)

lemma cellTag_of {I : Finset ℕ} {L : ℕ} (c : Cells I L) {i j : ℕ}
    (h1 : c.hi j - c.lo j = c.hi i - c.lo i) (h2 : j - c.lo j = i - c.lo i)
    (h3 : ∀ t < c.hi i - c.lo i, k (c.lo j + t) = k (c.lo i + t)) :
    cellTag c j = cellTag c i := by
  refine Prod.ext ?_ h2
  simp only [cellTag, h1]
  exact List.map_congr_left fun t ht => h3 t (List.mem_range.1 ht)

/-- One step inside a cell. -/
lemma Y_cell_step {I : Finset ℕ} {L : ℕ} (c : Cells I L) (m : ℕ) {i : ℕ} (hi : i ∈ I)
    (hlt : i + 1 < c.hi i) (O : D.κ) :
    Y D I (fun j => (phs m j, cellTag c j)) m (i + 1) O =
      Y D I (fun j => (phs m j, cellTag c j)) m i O := by
  obtain ⟨G, hG⟩ := exists_step (n + 2) m (k i) (phs m i)
  have a1 := c.lo_le i hi
  obtain ⟨b1, b2, b3⟩ := c.mem i hi (i + 1) (by omega) hlt
  -- letters agree at equal tags
  have hkey : ∀ j ∈ I, cellTag c j = cellTag c i → k j = k i ∧ j + 1 < c.hi j := by
    intro j hj ht
    obtain ⟨h1, h2, h3⟩ := cellTag_spec c hi hj ht
    have a2 := c.lo_le j hj; have a3 := c.lt_hi j hj
    have := h3 (i - c.lo i) (by omega)
    rw [show c.lo i + (i - c.lo i) = i by omega, ← h2, show c.lo j + (j - c.lo j) = j by omega]
      at this
    exact ⟨this, by omega⟩
  refine Y_transport D (fun j => j + 1) G hi (add_left_injective 1) ?_ ?_ O
  · ext j'
    simp only [mem_image, mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨j, ⟨hj, hx, ht⟩, rfl⟩
      obtain ⟨h4, h5⟩ := hkey j hj ht
      obtain ⟨h1, h2, h3⟩ := cellTag_spec c hi hj ht
      have a2 := c.lo_le j hj
      obtain ⟨d1, d2, d3⟩ := c.mem j hj (j + 1) (by omega) h5
      refine ⟨d1, (phs_step_iff h4).2 hx, cellTag_of c ?_ ?_ ?_⟩
      · rw [d2, d3, b2, b3, h1]
      · rw [d2, b2]; omega
      · rw [d2, b2, b3]; exact h3
    · rintro ⟨hj', hx, ht⟩
      obtain ⟨h1, h2, h3⟩ := cellTag_spec c b1 hj' ht
      rw [b2, b3] at h1 h3; rw [b2] at h2
      have a2 := c.lo_le j' hj'; have a3 := c.lt_hi j' hj'
      obtain ⟨j, rfl⟩ : ∃ j, j' = j + 1 := ⟨j' - 1, by omega⟩
      obtain ⟨d1, d2, d3⟩ := c.mem _ hj' j (by omega) (by omega)
      have ht' : cellTag c j = cellTag c i := by
        refine cellTag_of c ?_ ?_ ?_
        · rw [d2, d3, h1]
        · rw [d2]; omega
        · rw [d2]; exact h3
      exact ⟨j, ⟨d1, (phs_step_iff (hkey j d1 ht').1).1 hx, ht'⟩, rfl⟩
  · intro j hj hZ
    obtain ⟨h1, h2⟩ := Prod.mk.inj hZ
    exact hG j (hkey j hj h2).1 h1

/-- **The refined field is constant on cells.** -/
theorem Y_cell {I : Finset ℕ} {L : ℕ} (c : Cells I L) (m : ℕ) {i : ℕ} (hi : i ∈ I) (O : D.κ) :
    Y D I (fun j => (phs m j, cellTag c j)) m i O =
      Y D I (fun j => (phs m j, cellTag c j)) m (c.lo i) O := by
  have a1 := c.lo_le i hi; have a2 := c.lt_hi i hi
  have key : ∀ d, c.lo i + d < c.hi i →
      Y D I (fun j => (phs m j, cellTag c j)) m (c.lo i + d) O =
        Y D I (fun j => (phs m j, cellTag c j)) m (c.lo i) O := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      obtain ⟨b1, b2, b3⟩ := c.mem i hi (c.lo i + d) (by omega) (by omega)
      rw [← ih (by omega), ← Y_cell_step D c m b1 (by rw [b3]; omega)]; rfl
  have := key (i - c.lo i) (by omega)
  rwa [show c.lo i + (i - c.lo i) = i by omega] at this

/-- A finite set holding every cell tag of cells of length at most `L`. -/
lemma exists_tags (L : ℕ) : ∃ t : Finset (List Bool × ℕ), 0 < t.card ∧
    ∀ (I : Finset ℕ) (c : Cells I L), ∀ i ∈ I, cellTag c i ∈ t := by
  refine ⟨insert ([], 0) ((List.finite_length_le Bool L).toFinset ×ˢ range L),
    card_pos.2 ⟨_, mem_insert_self _ _⟩, fun I c i hi => mem_insert_of_mem ?_⟩
  have a1 := c.lo_le i hi; have a2 := c.lt_hi i hi; have a3 := c.len i hi
  simp only [cellTag, mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, List.length_map,
    List.length_range, mem_range]
  omega

/-- **(5), for one partition into bounded cells.** -/
theorem cell_cost (hom : Omitted n) (L : ℕ) : ∃ K ≥ 0, ∀ (I : Finset ℕ) (c : Cells I L) (M : ℕ),
    ∑ m ∈ range M, ∑ i ∈ I, ∑ O,
      (Y D I (fun j => (phs m j, cellTag c j)) m i O - Y D I (phs m) m i O) ^ 2 ≤ K * I.card := by
  obtain ⟨t, ht, hmem⟩ := exists_tags L
  refine ⟨D.C * ((n + 2 : ℕ) * Real.log t.card), ?_, fun I c M => ?_⟩
  · have := D.C_nonneg
    have : 0 ≤ Real.log t.card := Real.log_natCast_nonneg _
    positivity
  · exact (tag_cost_K D hom I (cellTag c) t (hmem I c) M).trans (le_of_eq (by ring))

/-! ### The vertical step -/

/-- The child tag `(x_0(i), c_i, q)`. -/
def childTag (j : ℕ) : Bool × Bool × ℕ :=
  ((parent 1 j).bodd, k (parent 1 j), j - P (parent 1 j))

lemma childTag_child {i q : ℕ} (hq : q < val (k i)) : childTag (P i + q) = (i.bodd, k i, q) := by
  simp [childTag, parent_child hq]

/-- **(8) for the refined fields.** -/
theorem Y_child (a b m : ℕ) {i q : ℕ} (hi : i ∈ Ico a b) (hq : q < val (k i)) (O : D.κ) :
    Y D (Ico (P a) (P b)) (fun j => (phs m j, childTag j)) m (P i + q) O =
      Y D (Ico a b) (fun j => (phs (m + 1) j, k j)) (m + 1) i O := by
  have hq2 : q < 2 := lt_of_lt_of_le hq (val_le_two _)
  obtain ⟨G, hG⟩ := exists_steps (n + 2) m i.bodd (phs m (P i)) q hq2
  have hPmono : StrictMono P := strictMono_nat_of_lt_succ fun x => by
    rw [P_succ]; cases k x <;> simp [val]
  refine Y_transport D (fun j => P j + q) G hi (fun x y h => hPmono.injective (by simpa using h))
    ?_ ?_ O
  · ext j'
    simp only [mem_image, mem_filter, mem_Ico, Prod.mk.injEq]
    have hstep : ∀ j, j.bodd = i.bodd →
        (phs m (P j + q) = phs m (P i + q) ↔ phs m (P j) = phs m (P i)) := by
      intro j hb
      interval_cases q
      · simp
      · exact phs_step_iff (by rw [child_letter, child_letter, hb])
    constructor
    · rintro ⟨j, ⟨⟨h1, h2⟩, hx, hk⟩, rfl⟩
      rw [phs_succ, phs_succ, List.cons.injEq] at hx
      have hqj : q < val (k j) := hk ▸ hq
      have e1 := hPmono.monotone h1
      have e2 := hPmono.monotone (show j + 1 ≤ b from h2)
      rw [P_succ] at e2
      refine ⟨⟨by omega, by omega⟩, (hstep j hx.1).2 hx.2, ?_⟩
      rw [childTag_child hqj, childTag_child hq, hx.1, hk]
    · rintro ⟨⟨h1, h2⟩, hx, ht⟩
      rw [childTag_child hq] at ht
      simp only [childTag, Prod.mk.injEq] at ht
      obtain ⟨t1, t2, t3⟩ := ht
      have hs := parent_spec 1 j'
      have hl := lt_parent_succ 1 j'
      simp only [Function.iterate_one] at hs hl
      generalize parent 1 j' = j at *
      obtain rfl : j' = P j + q := by omega
      refine ⟨j, ⟨⟨?_, ?_⟩, ?_, t2⟩, rfl⟩
      · by_contra hh
        have := hPmono.monotone (show j + 1 ≤ a by omega); omega
      · by_contra hh
        have := hPmono.monotone (show b ≤ j by omega); omega
      · rw [phs_succ, phs_succ, t1, (hstep j t1).1 hx]
  · intro j _ hZ
    obtain ⟨hx, -⟩ := Prod.mk.inj hZ
    rw [phs_succ, phs_succ, List.cons.injEq] at hx
    rw [hG (P j) (by rw [child_letter, hx.1]) hx.2]
    rfl

/-- Sum over children. -/
lemma sum_children (a b : ℕ) (hab : a ≤ b) (F : ℕ → ℝ) :
    ∑ i ∈ Ico a b, ∑ q ∈ range (val (k i)), F (P i + q) = ∑ j ∈ Ico (P a) (P b), F j := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h1 : P a ≤ P b := P_mono hab
    rw [sum_Ico_succ_top hab, ih, ← sum_Ico_consecutive F h1 (P_mono (Nat.le_succ b)), P_succ,
      sum_Ico_eq_sum_range F (P b)]
    simp

/-- **(9).** The unrefined fields at a parent and its children, summed over all ages. -/
theorem vert_cost (hom : Omitted n) : ∃ K ≥ 0, ∀ a b, a ≤ b → ∀ M,
    ∑ m ∈ range M, ∑ i ∈ Ico a b, ∑ q ∈ range (val (k i)), ∑ O,
      (Y D (Ico a b) (phs (m + 1)) (m + 1) i O -
        Y D (Ico (P a) (P b)) (phs m) m (P i + q) O) ^ 2 ≤
      K * ((Ico (P a) (P b)).card : ℝ) := by
  set t1 : Finset Bool := univ
  set t2 : Finset (Bool × Bool × ℕ) := univ ×ˢ univ ×ˢ range 2 with ht2
  set c1 := D.C * ((n + 2 : ℕ) * Real.log t1.card)
  set c2 := D.C * ((n + 2 : ℕ) * Real.log t2.card)
  have hc := D.C_nonneg
  have l1 : 0 ≤ Real.log t1.card := Real.log_natCast_nonneg _
  have l2 : 0 ≤ Real.log t2.card := Real.log_natCast_nonneg _
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  refine ⟨4 * c1 + 2 * c2, by positivity, fun a b hab M => ?_⟩
  set I := Ico a b with hI
  set I' := Ico (P a) (P b) with hI'
  have hcard : (I.card : ℝ) ≤ I'.card := by
    have h := sum_children a b hab fun _ => 1
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h
    rw [← h, card_eq_sum_ones]
    push_cast
    exact sum_le_sum fun i _ => by cases k i <;> simp [val]
  have h1 := tag_cost_K D hom I k t1 (fun i _ => mem_univ _) (M + 1)
  have h2 := tag_cost_K D hom I' childTag t2 (fun j _ => by
    have hs := parent_spec 1 j
    have hl := lt_parent_succ 1 j
    simp only [Function.iterate_one, P_succ] at hs hl
    have := val_le_two (k (parent 1 j))
    simp only [ht2, childTag, mem_product, mem_univ, mem_range, true_and]; omega) M
  rw [sum_range_succ'] at h1
  have h1' := le_trans (le_add_of_nonneg_right
    (sum_nonneg fun i (_ : i ∈ I) => sum_nonneg fun O (_ : O ∈ univ) => sq_nonneg _)) h1
  have key : ∀ m, ∑ i ∈ I, ∑ q ∈ range (val (k i)), ∑ O,
      (Y D I (phs (m + 1)) (m + 1) i O - Y D I' (phs m) m (P i + q) O) ^ 2 ≤
      4 * ∑ i ∈ I, ∑ O, (Y D I (fun j => (phs (m + 1) j, k j)) (m + 1) i O -
          Y D I (phs (m + 1)) (m + 1) i O) ^ 2 +
      2 * ∑ j ∈ I', ∑ O, (Y D I' (fun j => (phs m j, childTag j)) m j O -
          Y D I' (phs m) m j O) ^ 2 := by
    intro m
    rw [← sum_children a b hab, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    set A := ∑ O, (Y D I (fun j => (phs (m + 1) j, k j)) (m + 1) i O -
          Y D I (phs (m + 1)) (m + 1) i O) ^ 2 with hA
    have hA0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
    have hv : ((val (k i) : ℕ) : ℝ) ≤ 2 := by exact_mod_cast val_le_two (k i)
    calc _ ≤ ∑ q ∈ range (val (k i)), (2 * A + 2 * ∑ O,
          (Y D I' (fun j => (phs m j, childTag j)) m (P i + q) O -
            Y D I' (phs m) m (P i + q) O) ^ 2) := by
          refine sum_le_sum fun q hq => ?_
          rw [hA, mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_le_sum fun O _ => ?_
          rw [Y_child D a b m hi (mem_range.1 hq) O]
          set x := Y D (Ico a b) (fun j => (phs (m + 1) j, k j)) (m + 1) i O
          set y := Y D I (phs (m + 1)) (m + 1) i O
          set z := Y D I' (phs m) m (P i + q) O
          nlinarith [sq_nonneg ((x - y) + (x - z))]
      _ ≤ _ := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
          nlinarith
  calc _ ≤ _ := sum_le_sum fun m (_ : m ∈ range M) => key m
    _ ≤ 4 * (c1 * I.card) + 2 * (c2 * I'.card) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        have e1 : D.C * ((n + 2 : ℕ) * (I.card * Real.log t1.card)) = c1 * I.card := by
          simp only [c1]; ring
        have e2 : D.C * ((n + 2 : ℕ) * (I'.card * Real.log t2.card)) = c2 * I'.card := by
          simp only [c2]; ring
        rw [e1] at h1'; rw [e2] at h2
        linarith
    _ ≤ _ := by nlinarith

end Kol.Dek
