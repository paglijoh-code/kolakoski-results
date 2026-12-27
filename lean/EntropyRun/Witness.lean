import KolakoskiCore.EntropySearch

/-!
# The extremal examples of `entropy/entropy-bound`, Lemma 1

* `attained`: 5926 is attained in (4a), by the double the note names.
* `lower`: a type with `Σ m³V / V(e) = 25267/7 = 3609.57…`, so the best constant in (4b) lies in
  `[3609.57, 3650]`; `lower13`: ratio `17298/5` with 13 phases.
* `floor_four`: with `V = max(4, L₉)` the constant 3650 is too small.
* `max_L9`: the largest `L₉` of a double is 77.
-/

namespace Kol.EN
open Kol

/-- The labels along a word, computed in one walk. -/
def labs : List Bool → List Bool → List (List Bool)
  | [], _ => []
  | c :: w, y => (c :: y) :: labs w (Bf [c] y)

lemma Bf_nil (y : List Bool) : Bf [] y = y := by
  induction y with
  | nil => rfl
  | cons t ts ih => simpa [Bf, E] using ih

lemma labs_getD (w y : List Bool) (i : ℕ) (h : i < w.length) : (labs w y).getD i [] = lb w y i := by
  induction w generalizing y i with
  | nil => simp at h
  | cons c w ih =>
    cases i with
    | zero => rw [labs, List.getD_cons_zero, lb, List.take_zero, Bf_nil]; rfl
    | succ i =>
      rw [labs, List.getD_cons_succ, lb_cons_succ]
      exact ih _ _ (by simpa using h)

/-- `Σ m³ v`, computed from an array of labels. -/
def costF (v : List Bool → ℕ) (w y : List Bool) : ℕ :=
  let L := (labs w y).toArray
  let V := L.map v
  cost w.length (fun i => L.getD i []) fun i => V.getD i (v [])

lemma costF_eq (v : List Bool → ℕ) (w y : List Bool) :
    costF v w y = cost w.length (lb w y) fun i => v (lb w y i) := by
  have h : ∀ i < w.length, (labs w y).toArray.getD i [] = lb w y i := fun i hi => by
    rw [← labs_getD w y i hi]; simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have h' : ∀ i < w.length, ((labs w y).toArray.map v).getD i (v []) = v (lb w y i) :=
    fun i hi => by
      rw [← h i hi]
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
      cases (labs w y).toArray[i]? <;> rfl
  unfold costF cost
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  show _ * ((labs w y).toArray.map v).getD i (v []) = _
  rw [h' i hi']
  congr 3
  refine Finset.filter_congr fun j hj => ?_
  show (labs w y).toArray.getD j [] = (labs w y).toArray.getD i [] ↔ _
  rw [h i hi', h j (Finset.mem_range.1 hj)]

/-- The first `n` bits of `x`, lowest first. -/
def bits (n x : ℕ) : List Bool := (List.range n).map x.testBit

/-- **The constant 5926 of (4a) is attained**: the double with phases `99293` (18 bits) and `896`
(21 bits). -/
theorem attained : wcost false (W true (bits 18 99293)) (bits 21 896) = 5926 := by
  rw [wcost, ← costF_eq]; native_decide

/-- The tile of that type has 2770 positions. -/
theorem attained_length : (W true (bits 18 99293)).length = 2770 := by native_decide

/-- A type (unary, four zero phases, then a double with 14 phases `6010`) with
`Σ_f m(f)³ V(f) = 25267` and `V(e) = 7`. -/
theorem lower : wcost true (W false (bits 18 (6010 * 16 + 8))) (bits 18 18104) = 25267 ∧
    max 5 (W false ((bits 18 (6010 * 16 + 8)).take 9)).length = 7 := by
  constructor
  · rw [wcost, ← costF_eq]; native_decide
  · native_decide

/-- A type (unary, five zero phases, then a double with 13 phases `6110`): ratio `17298/5`. -/
theorem lower13 : wcost true (W false (bits 18 (6110 * 32 + 16))) (bits 18 13138) = 17298 ∧
    max 5 (W false ((bits 18 (6110 * 32 + 16)).take 9)).length = 5 := by
  constructor
  · rw [wcost, ← costF_eq]; native_decide
  · native_decide

/-- The weight with floor 4. -/
def wgt4 (f : List Bool) : ℕ := max 4 (Wty (f.take 10)).length

/-- With floor 4 in place of 5 in `V`, the bound with 3650 is false: `Σ_f m(f)³ V₄(f) = 15942` and
`V₄(e) = 4`. -/
theorem floor_four :
    cost (W false (bits 18 (1900 * 32 + 16))).length
      (lb (W false (bits 18 (1900 * 32 + 16))) (bits 18 3298))
      (fun i => wgt4 (lb (W false (bits 18 (1900 * 32 + 16))) (bits 18 3298) i)) = 15942 ∧
    max 4 (W false ((bits 18 (1900 * 32 + 16)).take 9)).length = 4 ∧ 3650 * 4 < 15942 := by
  refine ⟨?_, by native_decide, by norm_num⟩
  rw [← costF_eq]; native_decide

/-- The largest `L₉` of a double is 77. -/
theorem max_L9 : (∀ z < 512, (W true (bits 9 z)).length ≤ 77) ∧
    ∃ z < 512, (W true (bits 9 z)).length = 77 := by native_decide

end Kol.EN
