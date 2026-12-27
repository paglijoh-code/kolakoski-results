import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# block-discrepancy §5: the one-cell linear program and its dual certificate (definitions)

Variables of the LP, indexed by `k < 117`: `x_j = j`, `v_j = 39 + j`, `u_j = 78 + j` (`j < 39`).
Rows mirror `code/verify_variation.py` exactly (same order, so the certificate's row indices apply).
-/

namespace Kol.BD

/-- `r̃ = 2/(3 − c) = 40000/59997`. -/
def rt : ℚ := 40000 / 59997
/-- `A = Σ_{i<15} r̃ⁱ`. -/
def AA : ℚ := ((List.range 15).map fun i => rt ^ i).sum
/-- `q = 2/(3 + b) = 40000/60001`. -/
def qq : ℚ := 40000 / 60001

/-- Right-hand sides: `0`, `20000 r̃ʲ`, `3 r̃ʲ / A`. -/
inductive Rhs
  | zero
  | a (j : ℕ)
  | b (j : ℕ)

def rvQ : Rhs → ℚ
  | .zero => 0
  | .a j => 20000 * rt ^ j
  | .b j => 3 * rt ^ j / AA

/-- `±(x_{j+2} + … + x_{j+14})`. -/
def xs (j : ℕ) (s : ℤ) : List (ℕ × ℤ) := (List.range 13).map fun i => (j + 2 + i, s)

/-- The 255 base rows `Σ coef · z ≤ rhs`, in the order of `verify_variation.py`. -/
def baseRow (i : ℕ) : Rhs × List (ℕ × ℤ) :=
  if i < 99 then
    if i % 4 = 0 then (.a (i / 4), [(39 + i / 4, 20000), (40 + i / 4, 19999), (78 + i / 4, 20000)])
    else if i % 4 = 1 then (.zero, (78 + i / 4, -1) :: xs (i / 4) 1)
    else if i % 4 = 2 then (.zero, (78 + i / 4, -1) :: xs (i / 4) (-1))
    else (.zero, [(41 + i / 4, 1), (54 + i / 4, -1), (78 + i / 4, -1), (79 + i / 4, -1)])
  else if i < 255 then
    if (i - 99) % 4 = 0 then (.zero, [((i - 99) / 4, 1), (39 + (i - 99) / 4, -1)])
    else if (i - 99) % 4 = 1 then (.zero, [((i - 99) / 4, -1), (39 + (i - 99) / 4, -1)])
    else if (i - 99) % 4 = 2 then (.zero, [(78 + (i - 99) / 4, -1)])
    else (.b ((i - 99) / 4), [(39 + (i - 99) / 4, 1)])
  else (.zero, [])

/-- Sign rows of a branch: `v_c − s·x_c ≤ 0` (`s = +1` for `true`). -/
def rowOf (path : List (ℕ × Bool)) (i : ℕ) : Rhs × List (ℕ × ℤ) :=
  if i < 255 then baseRow i
  else match path[i - 255]? with
    | some (c, s) => (.zero, [(39 + c, 1), (c, if s then -1 else 1)])
    | none => (.zero, [])

/-- Coefficient of variable `k` in a sparse row. -/
def coef (ts : List (ℕ × ℤ)) (k : ℕ) : ℤ := (ts.map fun p => if p.1 = k then p.2 else 0).sum

def Qs : ℕ := 10 ^ 12

/-- Objective `Q · Σ_{j<24} v_j`, as a dense vector. -/
def objD : List ℤ := (List.range 117).map fun k => if 39 ≤ k ∧ k < 63 then (Qs : ℤ) else 0

def subRow (y : ℤ) (ts : List (ℕ × ℤ)) (acc : List ℤ) : List ℤ :=
  List.zipWith (fun a k => a - y * coef ts k) acc (List.range 117)

/-- Leftover (reduced costs): objective minus `Σ y_i · row_i`, dense. -/
def lf (path : List (ℕ × Bool)) : List (ℕ × ℕ) → List ℤ
  | [] => objD
  | (i, y) :: ms => subRow y (rowOf path i).2 (lf path ms)

def cost (path : List (ℕ × Bool)) (ms : List (ℕ × ℕ)) : ℚ :=
  (ms.map fun p => (p.2 : ℚ) * rvQ (rowOf path p.1).1).sum

def absSum (l : List ℤ) : ℕ := (l.map Int.natAbs).sum

/-- The value of a leaf: `(Σ y_i rhs_i + 2 Σ |leftover|) / Q`. -/
def leafVal (path : List (ℕ × Bool)) (ms : List (ℕ × ℕ)) : ℚ :=
  (cost path ms + 2 * absSum (lf path ms)) / Qs

/-- The (22) factor `50 A (1 − q)/(1 − r̃²⁴)`. -/
def fac : ℚ := 50 * AA * (1 - qq) / (1 - rt ^ 24)

/-- `84.807700622`, the constant of (22). -/
def bnd : ℚ := 84807700622 / 1000000000

def leafOK (path : List (ℕ × Bool)) (ms : List (ℕ × ℕ)) : Bool :=
  decide (leafVal path ms * fac ≤ bnd)

/-- The sign-branching tree; a node splits on the sign of `x_c`. -/
inductive Tree
  | leaf (ms : List (ℕ × ℕ))
  | node (c : ℕ) (t f : Tree)

/-- Every leaf passes `leafOK` under its branch signs. -/
def TreeOK : Tree → List (ℕ × Bool) → Prop
  | .leaf ms, p => leafOK p ms = true
  | .node c t f, p => c < 39 ∧ TreeOK t (p ++ [(c, true)]) ∧ TreeOK f (p ++ [(c, false)])

/-! ### Soundness: weak duality over the reals -/

open Finset

/-- Value of a sparse row at a real point. -/
noncomputable def lin (ts : List (ℕ × ℤ)) (z : ℕ → ℝ) : ℝ :=
  (ts.map fun p => (p.2 : ℝ) * z p.1).sum

lemma lin_eq (ts : List (ℕ × ℤ)) (z : ℕ → ℝ) (h : ∀ p ∈ ts, p.1 < 117) :
    lin ts z = ∑ k ∈ range 117, (coef ts k : ℝ) * z k := by
  induction ts with
  | nil => simp [lin, coef]
  | cons p ts ih =>
    have h' := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [lin, coef, List.map_cons, List.sum_cons] at h' ⊢
    rw [h']
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_range, h p List.mem_cons_self, ite_true]

lemma length_objD : objD.length = 117 := by simp [objD]

lemma length_lf (path : List (ℕ × Bool)) (ms : List (ℕ × ℕ)) : (lf path ms).length = 117 := by
  induction ms with
  | nil => exact length_objD
  | cons p ms ih => obtain ⟨i, y⟩ := p; simp [lf, subRow, ih]

lemma lf_cons (path : List (ℕ × Bool)) (i y : ℕ) (ms : List (ℕ × ℕ)) {k : ℕ} (hk : k < 117) :
    (lf path ((i, y) :: ms)).getD k 0 = (lf path ms).getD k 0 - (y : ℤ) * coef (rowOf path i).2 k := by
  have hl := length_lf path ms
  simp only [lf, subRow, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_range hk]
  rw [List.getElem?_eq_getElem (by omega)]
  simp

lemma sum_getD (l : List ℤ) (f : ℤ → ℝ) : ∑ k ∈ range l.length, f (l.getD k 0) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih]
    simp [add_comm]

lemma objD_sum (z : ℕ → ℝ) :
    ∑ k ∈ range 117, ((objD.getD k 0 : ℤ) : ℝ) * z k = (Qs : ℝ) * ∑ j ∈ range 24, z (39 + j) := by
  have e : ∀ k < 117, objD.getD k 0 = if 39 ≤ k ∧ k < 63 then (Qs : ℤ) else 0 := by
    intro k hk
    simp [objD, List.getD_eq_getElem?_getD, List.getElem?_range hk]
  rw [Finset.sum_congr rfl (fun k hk => by rw [e k (Finset.mem_range.mp hk)])]
  rw [show (117 : ℕ) = 39 + (24 + 54) by norm_num, Finset.sum_range_add, Finset.sum_range_add,
    Finset.mul_sum]
  rw [Finset.sum_eq_zero (fun k hk => by
      have := Finset.mem_range.mp hk; rw [ite_eq_right (by omega)]; simp),
    Finset.sum_eq_zero (s := range 54) (fun k hk => by
      have := Finset.mem_range.mp hk; rw [ite_eq_right (by omega)]; simp)]
  simp only [zero_add, add_zero]
  exact Finset.sum_congr rfl (fun k hk => by
    have := Finset.mem_range.mp hk; rw [ite_eq_left (by omega)]; push_cast; ring)

/-- The duality identity, by induction on the multipliers. -/
lemma lf_identity (path : List (ℕ × Bool)) (z : ℕ → ℝ)
    (hidx : ∀ i, ∀ p ∈ (rowOf path i).2, p.1 < 117) (ms : List (ℕ × ℕ)) :
    ∑ k ∈ range 117, (((lf path ms).getD k 0 : ℤ) : ℝ) * z k +
      (ms.map fun p => (p.2 : ℝ) * lin (rowOf path p.1).2 z).sum =
      (Qs : ℝ) * ∑ j ∈ range 24, z (39 + j) := by
  induction ms with
  | nil => simpa [lf] using objD_sum z
  | cons p ms ih =>
    obtain ⟨i, y⟩ := p
    rw [← ih, Finset.sum_congr rfl (fun k hk => by rw [lf_cons path i y ms (Finset.mem_range.mp hk)]),
      List.map_cons, List.sum_cons, lin_eq _ z (hidx i)]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    ring

/-- **Weak duality at a leaf.** -/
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

/-! ### The one-cell problem -/

lemma baseRow_idx (i : ℕ) : ∀ p ∈ (baseRow i).2, p.1 < 117 := by
  intro ⟨a, c⟩ hp
  unfold baseRow at hp
  split_ifs at hp <;> simp [xs] at hp <;> omega

lemma rowOf_idx (path : List (ℕ × Bool)) (hp : ∀ cs ∈ path, cs.1 < 39) (i : ℕ) :
    ∀ p ∈ (rowOf path i).2, p.1 < 117 := by
  unfold rowOf
  split_ifs with h
  · exact baseRow_idx i
  · split
    · rename_i c s hcs
      have := hp _ (List.mem_of_getElem? hcs)
      intro ⟨a, b⟩ hab
      simp at hab
      omega
    · simp

/-- The window sum `x_{j+2} + … + x_{j+14}`. -/
def wsum (x : ℕ → ℝ) (j : ℕ) : ℝ := ((List.range 13).map fun i => x (j + 2 + i)).sum

lemma wsum_neg (x : ℕ → ℝ) (j : ℕ) : wsum (fun i => - x i) j = - wsum x j := by
  unfold wsum
  generalize List.range 13 = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- The LP point: `x_j`, `v_j = |x_j|`, `u_j` (`j ≤ 24`; zero beyond). -/
noncomputable def zpt (x u : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < 39 then x k else if k < 78 then |x (k - 39)| else if k < 103 then u (k - 78) else 0

lemma zx {x u : ℕ → ℝ} {j : ℕ} (h : j < 39) : zpt x u j = x j := by simp [zpt, h]
lemma zv {x u : ℕ → ℝ} {j : ℕ} (h : j < 39) : zpt x u (39 + j) = |x j| := by
  simp [zpt, show ¬ 39 + j < 39 by omega, show 39 + j < 78 by omega]
lemma zu {x u : ℕ → ℝ} {j : ℕ} (h : j ≤ 24) : zpt x u (78 + j) = u j := by
  simp [zpt, show ¬ 78 + j < 39 by omega, show ¬ 78 + j < 78 by omega, show 78 + j < 103 by omega]
lemma zu0 {x u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (j : ℕ) : 0 ≤ zpt x u (78 + j) := by
  unfold zpt; split_ifs <;> first | exact le_refl _ | exact hu _ | omega

lemma lin_xs (j : ℕ) (s : ℤ) (z : ℕ → ℝ) :
    lin (xs j s) z = s * ((List.range 13).map fun i => z (j + 2 + i)).sum := by
  simp only [lin, xs, List.map_map]
  rw [← List.sum_map_mul_left]
  rfl

lemma wsum_z {x u : ℕ → ℝ} {j : ℕ} (h : j ≤ 24) :
    ((List.range 13).map fun i => zpt x u (j + 2 + i)).sum = wsum x j := by
  unfold wsum; congr 1
  apply List.map_congr_left
  intro i hi; have := List.mem_range.mp hi; exact zx (by omega)

/-- The hypotheses of the one-cell problem, normalized as in (19)–(21). -/
structure Cell (x u : ℕ → ℝ) : Prop where
  hu : ∀ j, u j = |wsum x j|
  h19 : ∀ j ≤ 24, |x j| + (1 - 1 / 20000) * |x (j + 1)| + u j ≤ (rt : ℝ) ^ j
  h20 : ∀ j < 24, |x (j + 2)| ≤ |x (j + 15)| + u j + u (j + 1)
  h21 : ∀ j < 39, |x j| ≤ 3 * (rt : ℝ) ^ j / (AA : ℝ)

lemma rt_cast : ((rt : ℚ) : ℝ) = 40000 / 59997 := by norm_num [rt]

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
    have : 3 * ((rt : ℚ) : ℝ) ^ j / (AA : ℝ) ≤ 2 := by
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
`x₀, …, x₃₈` satisfying (19)–(21) has `Σ_{j<24} |x_j| · 50A(1 − q)/(1 − r̃²⁴) ≤ 84.807700622`. -/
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

end Kol.BD
