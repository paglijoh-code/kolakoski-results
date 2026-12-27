import KolakoskiCore.BlockDiscLP

/-! Block discrepancy v3, §5. The 100 ppm input gives κ = 2.
Reuse the sparse rows, integer residual identity and sign tree of the 150 ppm proof.
Only the right sides, normalization and target depend on this choice. -/

namespace Kol.BD100

open Finset
open Kol.BD (qq Rhs Tree rowOf absSum lf Qs lin lf_identity sum_getD length_lf
  wsum zpt baseRow zx zv zu zu0 xs lin_xs wsum_z rowOf_idx wsum_neg)

/-- `r̃ = 2/(3 − c) = 40000/59998`. -/
def rt : ℚ := 40000 / 59998
/-- `A = Σ_{i<15} r̃ⁱ`. -/
def AA : ℚ := ((List.range 15).map fun i => rt ^ i).sum

def rvQ : Rhs → ℚ
  | .zero => 0
  | .a j => 20000 * rt ^ j
  | .b j => 2 * rt ^ j / AA

def cost (path : List (ℕ × Bool)) (ms : List (ℕ × ℕ)) : ℚ :=
  (ms.map fun p => (p.2 : ℚ) * rvQ (rowOf path p.1).1).sum

/-- The value of a leaf: `(Σ y_i rhs_i + 2 Σ |leftover|) / Q`. -/
def leafVal (path : List (ℕ × Bool)) (ms : List (ℕ × ℕ)) : ℚ :=
  (cost path ms + 2 * absSum (lf path ms)) / Qs

/-- The (22) factor `50 A (1 − q)/(1 − r̃²⁴)`. -/
def fac : ℚ := 50 * AA * (1 - qq) / (1 - rt ^ 24)

/-- `82.083822284`, the constant of (22). -/
def bnd : ℚ := 82083822284 / 1000000000

def leafOK (path : List (ℕ × Bool)) (ms : List (ℕ × ℕ)) : Bool :=
  decide (leafVal path ms * fac ≤ bnd)

/-- Every leaf passes `leafOK` under its branch signs. -/
def TreeOK : Tree → List (ℕ × Bool) → Prop
  | .leaf ms, p => leafOK p ms = true
  | .node c t f, p => c < 39 ∧ TreeOK t (p ++ [(c, true)]) ∧ TreeOK f (p ++ [(c, false)])

theorem leaf_sound (path : List (ℕ × Bool)) (ms : List (ℕ × ℕ)) (z : ℕ → ℝ)
    (hidx : ∀ i, ∀ p ∈ (rowOf path i).2, p.1 < 117)
    (hfeas : ∀ i, lin (rowOf path i).2 z ≤ (rvQ (rowOf path i).1 : ℝ))
    (hbox : ∀ k < 117, |z k| ≤ 2) :
    ∑ j ∈ range 24, z (39 + j) ≤ (leafVal path ms : ℝ) := by
  have hid := lf_identity path z hidx ms
  have hQ : (0 : ℝ) < Qs := by norm_num [Qs]
  have h1 : (ms.map fun p => (p.2 : ℝ) * lin (rowOf path p.1).2 z).sum ≤ (cost path ms : ℝ) := by
    rw [cost, Rat.cast_list_sum, List.map_map]
    apply List.sum_le_sum
    intro p _
    simp only [Function.comp, Rat.cast_mul, Rat.cast_natCast]
    exact mul_le_mul_of_nonneg_left (hfeas p.1) (Nat.cast_nonneg _)
  have h2 : ∑ k ∈ range 117, (((lf path ms).getD k 0 : ℤ) : ℝ) * z k ≤
      2 * (absSum (lf path ms) : ℝ) := by
    have e := sum_getD (lf path ms) (fun a => (Int.natAbs a : ℝ))
    rw [length_lf] at e
    rw [absSum, Nat.cast_list_sum, List.map_map,
      show (Nat.cast ∘ Int.natAbs : ℤ → ℝ) = fun a => (a.natAbs : ℝ) from rfl, ← e, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hb := hbox k (Finset.mem_range.mp hk)
    rw [Nat.cast_natAbs, Int.cast_abs]
    calc (((lf path ms).getD k 0 : ℤ) : ℝ) * z k ≤ |(((lf path ms).getD k 0 : ℤ) : ℝ)| * |z k| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |(((lf path ms).getD k 0 : ℤ) : ℝ)| * 2 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = _ := by ring
  rw [leafVal, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat,
    Rat.cast_natCast, le_div_iff₀ hQ]
  linarith

/-- The hypotheses of the one-cell problem, normalized as in (19)–(21). -/
structure Cell (x u : ℕ → ℝ) : Prop where
  hu : ∀ j, u j = |wsum x j|
  h19 : ∀ j ≤ 24, |x j| + (1 - 1 / 20000) * |x (j + 1)| + u j ≤ (rt : ℝ) ^ j
  h20 : ∀ j < 24, |x (j + 2)| ≤ |x (j + 15)| + u j + u (j + 1)
  h21 : ∀ j < 39, |x j| ≤ 2 * (rt : ℝ) ^ j / (AA : ℝ)

lemma rt_cast : ((rt : ℚ) : ℝ) = 40000 / 59998 := by norm_num [rt]

lemma rt_pow_le (j : ℕ) : ((rt : ℚ) : ℝ) ^ j ≤ 1 := by
  rw [rt_cast]; exact pow_le_one₀ (by norm_num) (by norm_num)

lemma AA_ge : (3 / 2 : ℝ) ≤ (AA : ℝ) := by
  have : (3 / 2 : ℚ) ≤ AA := by
    simp only [AA, rt, List.range_succ, List.range_zero]; norm_num
  calc (3 / 2 : ℝ) = ((3 / 2 : ℚ) : ℝ) := by norm_num
    _ ≤ (AA : ℝ) := Rat.cast_le.mpr this

lemma base_feas {x u : ℕ → ℝ} (hc : Cell x u) {i : ℕ} (hi : i < 255) :
    lin (baseRow i).2 (zpt x u) ≤ (rvQ (baseRow i).1 : ℝ) := by
  have hu0 : ∀ j, 0 ≤ u j := fun j => by rw [hc.hu j]; exact abs_nonneg _
  unfold baseRow
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · -- main row (19)
    have hj : i / 4 ≤ 24 := by omega
    simp only [lin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rvQ]
    rw [show 40 + i / 4 = 39 + (i / 4 + 1) by omega, zv (by omega), zv (by omega), zu hj]
    have := hc.h19 _ hj
    push_cast; linarith
  · -- +window
    have hj : i / 4 ≤ 24 := by omega
    simp only [lin, List.map_cons, List.sum_cons, rvQ] at *
    rw [show (List.map (fun p : ℕ × ℤ => (p.2 : ℝ) * zpt x u p.1) (xs (i / 4) 1)).sum =
      lin (xs (i / 4) 1) (zpt x u) from rfl, lin_xs, wsum_z hj, zu hj, hc.hu]
    push_cast
    have := le_abs_self (wsum x (i / 4)); linarith
  · -- −window
    have hj : i / 4 ≤ 24 := by omega
    simp only [lin, List.map_cons, List.sum_cons, rvQ] at *
    rw [show (List.map (fun p : ℕ × ℤ => (p.2 : ℝ) * zpt x u p.1) (xs (i / 4) (-1))).sum =
      lin (xs (i / 4) (-1)) (zpt x u) from rfl, lin_xs, wsum_z hj, zu hj, hc.hu]
    push_cast
    have := neg_abs_le (wsum x (i / 4)); linarith
  · -- (20)
    have hj : i / 4 < 24 := by omega
    simp only [lin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rvQ]
    rw [show 41 + i / 4 = 39 + (i / 4 + 2) by omega, show 54 + i / 4 = 39 + (i / 4 + 15) by omega,
      show 79 + i / 4 = 78 + (i / 4 + 1) by omega, zv (by omega), zv (by omega), zu (by omega),
      zu (by omega)]
    have := hc.h20 _ hj
    push_cast; linarith
  · have hj : (i - 99) / 4 < 39 := by omega
    simp only [lin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rvQ]
    rw [zx hj, zv hj]; push_cast; have := le_abs_self (x ((i - 99) / 4)); linarith
  · have hj : (i - 99) / 4 < 39 := by omega
    simp only [lin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rvQ]
    rw [zx hj, zv hj]; push_cast; have := neg_abs_le (x ((i - 99) / 4)); linarith
  · simp only [lin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rvQ]
    have := zu0 (x := x) hu0 ((i - 99) / 4); push_cast; linarith
  · have hj : (i - 99) / 4 < 39 := by omega
    simp only [lin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rvQ]
    rw [zv hj]
    have := hc.h21 _ hj
    push_cast; linarith

lemma box {x u : ℕ → ℝ} (hc : Cell x u) (k : ℕ) (hk : k < 117) : |zpt x u k| ≤ 2 := by
  have hA := AA_ge
  have hv : ∀ j < 39, |x j| ≤ 2 := by
    intro j hj
    have h := hc.h21 j hj
    have := rt_pow_le j
    have : 2 * ((rt : ℚ) : ℝ) ^ j / (AA : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  unfold zpt
  split_ifs with h1 h2 h3
  · exact hv k h1
  · rw [abs_abs]; exact hv _ (by omega)
  · have h := hc.h19 (k - 78) (by omega)
    have := rt_pow_le (k - 78)
    have e : 0 ≤ u (k - 78) := by rw [hc.hu]; exact abs_nonneg _
    rw [abs_of_nonneg e]
    have := abs_nonneg (x (k - 78)); have := abs_nonneg (x (k - 78 + 1))
    nlinarith
  · simp

lemma fac_pos : (0 : ℝ) < (fac : ℝ) := by
  have : (0 : ℚ) < fac := by
    simp only [fac, AA, rt, qq, List.range_succ, List.range_zero]; norm_num
  exact_mod_cast this

/-- **Tree soundness.** -/
theorem tree_sound {x u : ℕ → ℝ} (hc : Cell x u) :
    ∀ (t : Tree) (p : List (ℕ × Bool)), TreeOK t p →
      (∀ cs ∈ p, cs.1 < 39 ∧ (if cs.2 then 0 ≤ x cs.1 else x cs.1 ≤ 0)) →
      (∑ j ∈ range 24, |x j|) * (fac : ℝ) ≤ (bnd : ℝ) := by
  intro t
  induction t with
  | leaf ms =>
    intro p hT hp
    have hidx := rowOf_idx p (fun cs h => (hp cs h).1)
    have hfeas : ∀ i, lin (rowOf p i).2 (zpt x u) ≤ (rvQ (rowOf p i).1 : ℝ) := by
      intro i
      unfold rowOf
      split_ifs with h
      · exact base_feas hc h
      · split
        · rename_i c s hcs
          obtain ⟨hc39, hsgn⟩ := hp _ (List.mem_of_getElem? hcs)
          simp only [lin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rvQ]
          rw [zv hc39, zx hc39]
          cases s
          · simp at hsgn ⊢; have := abs_of_nonpos hsgn; linarith
          · simp at hsgn ⊢; have := abs_of_nonneg hsgn; linarith
        · simp [lin, rvQ]
    have hl := leaf_sound p ms (zpt x u) hidx hfeas (box hc)
    rw [Finset.sum_congr rfl (fun j hj => zv (x := x) (u := u)
      (by have := Finset.mem_range.mp hj; omega))] at hl
    have hok : leafVal p ms * fac ≤ bnd := by
      have h := hT
      simp only [TreeOK, leafOK] at h
      exact of_decide_eq_true h
    have hok' : ((leafVal p ms : ℚ) : ℝ) * (fac : ℝ) ≤ (bnd : ℝ) := by
      have := Rat.cast_le (K := ℝ) |>.mpr hok
      push_cast at this; exact this
    have := mul_le_mul_of_nonneg_right hl fac_pos.le
    linarith
  | node c t f iht ihf =>
    intro p hT hp
    obtain ⟨hc39, ht, hf⟩ := hT
    rcases le_or_gt 0 (x c) with h | h
    · exact iht _ ht (fun cs hcs => by
        rcases List.mem_append.mp hcs with h' | h'
        · exact hp cs h'
        · simp at h'; subst h'; exact ⟨hc39, by simpa using h⟩)
    · exact ihf _ hf (fun cs hcs => by
        rcases List.mem_append.mp hcs with h' | h'
        · exact hp cs h'
        · simp at h'; subst h'; exact ⟨hc39, by simpa using h.le⟩)

/-- **§5, the one-cell bound (22)**, given a certificate tree rooted at `x₀ ≥ 0`: every real
`x₀, …, x₃₈` satisfying (19)–(21) has `Σ_{j<24} |x_j| · 50A(1 − q)/(1 − r̃²⁴) ≤ 82.083822284`. -/
theorem one_cell_of (t : Tree) (ht : TreeOK t [(0, true)]) {x u : ℕ → ℝ} (hc : Cell x u) :
    (∑ j ∈ range 24, |x j|) * (fac : ℝ) ≤ (bnd : ℝ) := by
  rcases le_or_gt 0 (x 0) with h | h
  · exact tree_sound hc t _ ht (fun cs hcs => by simp at hcs; subst hcs; exact ⟨by norm_num, h⟩)
  · -- global sign reversal
    have hc' : Cell (fun j => - x j) u := by
      refine ⟨fun j => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rw [hc.hu j, wsum_neg, abs_neg]
      · simpa [abs_neg] using hc.h19 j hj
      · simpa [abs_neg] using hc.h20 j hj
      · simpa [abs_neg] using hc.h21 j hj
    have := tree_sound hc' t _ ht (fun cs hcs => by
      simp at hcs; subst hcs; exact ⟨by norm_num, by simp; linarith⟩)
    simpa [abs_neg] using this

end Kol.BD100
