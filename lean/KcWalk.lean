/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KcSpec
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The signed walk on a weighted parent graph

`results/measures/keane-criteria`, Section 3.1 and Appendix B.2. A `Web` is a finite set of
children `κ` with parents `ι`, a weight on the children and signed return edges between children;
each child starts at most one edge and ends at most one edge, and the two ends of an edge have
the same weight.

* `Web.T`: from a parent choose a child in proportion to its weight, then its outgoing or its
  incoming edge with probability `1/2` each, and move along it keeping its sign; a missing
  neighbour is a positive hold.
* `Web.eta n A = 1 − Σ_B |(T^n)_{AB}|`, `Web.R n = Σ_A π_A η_n(A)`.
* `Web.F`: the least relative weight of violated edges over all signs of the parents.
* `b_one`: (B.1). `walk_bound`: `R_n ≤ 2 n F`. `walk_even`: `(1 − 2F)^n ≤ 1 − R_n`, `n` even.
-/

namespace Kol
namespace Kc

open Matrix Finset

/-- A weighted signed return graph. -/
structure Web (κ ι : Type*) where
  /-- the parent of a child -/
  par : κ → ι
  /-- the weight of a child -/
  w : κ → ℝ
  /-- the return edges -/
  E : Finset (κ × κ)
  /-- the sign of an edge; `true` is `−1` -/
  s : κ × κ → Bool
  w0 : ∀ i, 0 ≤ w i
  fst_inj : ∀ e ∈ E, ∀ e' ∈ E, e.1 = e'.1 → e = e'
  snd_inj : ∀ e ∈ E, ∀ e' ∈ E, e.2 = e'.2 → e = e'
  w_eq : ∀ e ∈ E, w e.1 = w e.2

/-- `±1`. -/
def si (b : Bool) : ℝ := if b then -1 else 1

lemma si_sq (b : Bool) : si b ^ 2 = 1 := by cases b <;> simp [si]

lemma si_xor (a b : Bool) : si (a ^^ b) = si a * si b := by cases a <;> cases b <;> simp [si]

namespace Web

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (G : Web κ ι)

/-- The unit mass at `a`. -/
def dl (a b : ι) : ℝ := if a = b then 1 else 0

/-- Move along the outgoing edge of `i` (a positive hold if there is none). -/
def nxt (i : κ) (B : ι) : ℝ :=
  ∑ e ∈ G.E with e.1 = i, si (G.s e) * dl (G.par e.2) B +
    if (G.E.filter fun e => e.1 = i) = ∅ then dl (G.par i) B else 0

/-- Move along the incoming edge of `i` (a positive hold if there is none). -/
def prv (i : κ) (B : ι) : ℝ :=
  ∑ e ∈ G.E with e.2 = i, si (G.s e) * dl (G.par e.1) B +
    if (G.E.filter fun e => e.2 = i) = ∅ then dl (G.par i) B else 0

/-- The mass of a parent. -/
def M (A : ι) : ℝ := ∑ i with G.par i = A, G.w i

/-- The total mass. -/
def W : ℝ := ∑ i, G.w i

/-- `M_A T_{AB}`. -/
noncomputable def Sy (A B : ι) : ℝ :=
  ∑ i with G.par i = A, G.w i * (1 / 2 * G.nxt i B + 1 / 2 * G.prv i B)

/-- **The signed walk**: positive minus negative transition probabilities. A parent of zero mass
has a zero row. -/
noncomputable def T : Matrix ι ι ℝ := fun A B =>
  ∑ i with G.par i = A, G.w i / G.M A * (1 / 2 * G.nxt i B + 1 / 2 * G.prv i B)

/-- `η_n(A) = 1 − Σ_B |(T^n)_{AB}|`. -/
noncomputable def eta (n : ℕ) (A : ι) : ℝ := 1 - ∑ B, |(G.T ^ n) A B|

/-- `R_n = Σ_A π_A η_n(A)`, `π_A = M_A/W`. -/
noncomputable def R (n : ℕ) : ℝ := ∑ A, G.M A / G.W * G.eta n A

/-- The weight of the edges violated by the parent signs `g`. -/
def viol (g : ι → Bool) : ℝ :=
  ∑ e ∈ G.E with g (G.par e.1) ≠ (G.s e ^^ g (G.par e.2)), G.w e.1

/-- The least relative violated weight. -/
noncomputable def F : ℝ := Finset.univ.inf' Finset.univ_nonempty G.viol / G.W

omit [Fintype ι] in
lemma T_eq (A B : ι) : G.T A B = G.Sy A B / G.M A := by
  rw [T, Sy, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq κ] [Fintype ι] in
lemma M_nonneg (A : ι) : 0 ≤ G.M A := Finset.sum_nonneg fun i _ => G.w0 i

omit [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
lemma W_nonneg : 0 ≤ G.W := Finset.sum_nonneg fun i _ => G.w0 i

omit [DecidableEq κ] in
lemma sum_M : ∑ A, G.M A = G.W := by
  unfold M W; exact Finset.sum_fiberwise _ _ _

/-- the hold indicator -/
def m1 (i : κ) : ℝ := if (G.E.filter fun e => e.1 = i) = ∅ then 1 else 0

/-- the hold indicator -/
def m2 (i : κ) : ℝ := if (G.E.filter fun e => e.2 = i) = ∅ then 1 else 0

omit [Fintype κ] [Fintype ι] [DecidableEq ι] in
lemma m1_nonneg (i : κ) : 0 ≤ G.m1 i := by unfold m1; split_ifs <;> norm_num

omit [Fintype κ] [Fintype ι] [DecidableEq ι] in
lemma m2_nonneg (i : κ) : 0 ≤ G.m2 i := by unfold m2; split_ifs <;> norm_num

lemma sum_dl (a : ι) (g : ι → ℝ) : ∑ B, dl a B * g B = g a := by simp [dl]

omit [Fintype κ] in
lemma sum_nxt (i : κ) (g : ι → ℝ) : ∑ B, G.nxt i B * g B =
    ∑ e ∈ G.E with e.1 = i, si (G.s e) * g (G.par e.2) + G.m1 i * g (G.par i) := by
  have h : ∀ B, G.nxt i B * g B = ∑ e ∈ G.E with e.1 = i, si (G.s e) * (dl (G.par e.2) B * g B)
      + G.m1 i * (dl (G.par i) B * g B) := by
    intro B
    rw [nxt, m1, add_mul, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun e _ => by ring
    · split_ifs <;> ring
  simp only [h]
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, sum_dl]
  congr 1
  exact Finset.sum_congr rfl fun e _ => by rw [← Finset.mul_sum, sum_dl]

omit [Fintype κ] in
lemma sum_prv (i : κ) (g : ι → ℝ) : ∑ B, G.prv i B * g B =
    ∑ e ∈ G.E with e.2 = i, si (G.s e) * g (G.par e.1) + G.m2 i * g (G.par i) := by
  have h : ∀ B, G.prv i B * g B = ∑ e ∈ G.E with e.2 = i, si (G.s e) * (dl (G.par e.1) B * g B)
      + G.m2 i * (dl (G.par i) B * g B) := by
    intro B
    rw [prv, m2, add_mul, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun e _ => by ring
    · split_ifs <;> ring
  simp only [h]
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, sum_dl]
  congr 1
  exact Finset.sum_congr rfl fun e _ => by rw [← Finset.mul_sum, sum_dl]

omit [Fintype ι] [DecidableEq ι] in
/-- Sum over children, then over the edges starting there. -/
lemma fib1 (φ : κ → ℝ) (ψ : κ × κ → ℝ) :
    ∑ i, φ i * ∑ e ∈ G.E with e.1 = i, ψ e = ∑ e ∈ G.E, φ e.1 * ψ e := by
  rw [← Finset.sum_fiberwise G.E (fun e => e.1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2]

omit [Fintype ι] [DecidableEq ι] in
/-- Sum over children, then over the edges ending there. -/
lemma fib2 (φ : κ → ℝ) (ψ : κ × κ → ℝ) :
    ∑ i, φ i * ∑ e ∈ G.E with e.2 = i, ψ e = ∑ e ∈ G.E, φ e.2 * ψ e := by
  rw [← Finset.sum_fiberwise G.E (fun e => e.2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2]

/-- The bilinear form of `M T`. -/
lemma form (f g : ι → ℝ) : ∑ A, ∑ B, G.Sy A B * (f A * g B) =
    1 / 2 * ∑ e ∈ G.E, G.w e.1 * si (G.s e) *
      (f (G.par e.1) * g (G.par e.2) + f (G.par e.2) * g (G.par e.1)) +
    1 / 2 * ∑ i, G.w i * (G.m1 i + G.m2 i) * (f (G.par i) * g (G.par i)) := by
  have h1 : ∀ A, ∑ B, G.Sy A B * (f A * g B) = ∑ i with G.par i = A,
      G.w i * f (G.par i) * (1 / 2 * ∑ B, G.nxt i B * g B + 1 / 2 * ∑ B, G.prv i B * g B) := by
    intro A
    simp only [Sy, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun B _ => by ring
  simp only [h1]
  rw [Finset.sum_fiberwise]
  simp only [sum_nxt, sum_prv]
  have h2 : ∀ i, G.w i * f (G.par i) *
      (1 / 2 * (∑ e ∈ G.E with e.1 = i, si (G.s e) * g (G.par e.2) + G.m1 i * g (G.par i)) +
        1 / 2 * (∑ e ∈ G.E with e.2 = i, si (G.s e) * g (G.par e.1) + G.m2 i * g (G.par i))) =
      1 / 2 * (G.w i * f (G.par i) * ∑ e ∈ G.E with e.1 = i, si (G.s e) * g (G.par e.2)) +
      1 / 2 * (G.w i * f (G.par i) * ∑ e ∈ G.E with e.2 = i, si (G.s e) * g (G.par e.1)) +
      1 / 2 * (G.w i * (G.m1 i + G.m2 i) * (f (G.par i) * g (G.par i))) := fun i => by ring
  simp only [h2]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, G.fib1 (fun i => G.w i * f (G.par i)),
    G.fib2 (fun i => G.w i * f (G.par i)), ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← G.w_eq e he]; ring

omit [Fintype κ] [Fintype ι] [DecidableEq ι] in
lemma one1 (i : κ) : (∑ e ∈ G.E with e.1 = i, (1 : ℝ)) + G.m1 i = 1 := by
  unfold m1
  split_ifs with h
  · rw [h]; simp
  · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 h
    have : (G.E.filter fun e => e.1 = i) = {e} := by
      ext e'
      refine ⟨fun h' => ?_, fun h' => by rw [Finset.mem_singleton.1 h']; exact he⟩
      have a := Finset.mem_filter.1 he
      have b := Finset.mem_filter.1 h'
      exact Finset.mem_singleton.2 (G.fst_inj _ b.1 _ a.1 (b.2.trans a.2.symm))
    rw [this]; simp

omit [Fintype κ] [Fintype ι] [DecidableEq ι] in
lemma one2 (i : κ) : (∑ e ∈ G.E with e.2 = i, (1 : ℝ)) + G.m2 i = 1 := by
  unfold m2
  split_ifs with h
  · rw [h]; simp
  · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 h
    have : (G.E.filter fun e => e.2 = i) = {e} := by
      ext e'
      refine ⟨fun h' => ?_, fun h' => by rw [Finset.mem_singleton.1 h']; exact he⟩
      have a := Finset.mem_filter.1 he
      have b := Finset.mem_filter.1 h'
      exact Finset.mem_singleton.2 (G.snd_inj _ b.1 _ a.1 (b.2.trans a.2.symm))
    rw [this]; simp

/-- The mass form, split along the edges. -/
lemma mass_form (f : ι → ℝ) : ∑ A, G.M A * f A ^ 2 =
    1 / 2 * ∑ e ∈ G.E, G.w e.1 * (f (G.par e.1) ^ 2 + f (G.par e.2) ^ 2) +
    1 / 2 * ∑ i, G.w i * (G.m1 i + G.m2 i) * f (G.par i) ^ 2 := by
  have h1 : ∑ A, G.M A * f A ^ 2 = ∑ i, G.w i * f (G.par i) ^ 2 := by
    rw [← Finset.sum_fiberwise Finset.univ G.par]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [M, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  have h2 : ∀ i, G.w i * f (G.par i) ^ 2 =
      1 / 2 * (G.w i * f (G.par i) ^ 2 * ∑ e ∈ G.E with e.1 = i, (1 : ℝ)) +
      1 / 2 * (G.w i * f (G.par i) ^ 2 * ∑ e ∈ G.E with e.2 = i, (1 : ℝ)) +
      1 / 2 * (G.w i * (G.m1 i + G.m2 i) * f (G.par i) ^ 2) := by
    intro i
    have a := G.one1 i
    have b := G.one2 i
    rw [← eq_sub_iff_add_eq] at a b
    rw [a, b]; ring
  rw [h1, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    G.fib1 (fun i => G.w i * f (G.par i) ^ 2) (fun _ => 1),
    G.fib2 (fun i => G.w i * f (G.par i) ^ 2) (fun _ => 1), ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← G.w_eq e he]; ring

/-- `Σ_edges w (f_A − τ f_B)²`. -/
def dir (f : ι → ℝ) : ℝ :=
  ∑ e ∈ G.E, G.w e.1 * (f (G.par e.1) - si (G.s e) * f (G.par e.2)) ^ 2

lemma dir_eq (f : ι → ℝ) :
    ∑ A, G.M A * f A ^ 2 - ∑ A, ∑ B, G.Sy A B * (f A * f B) = 1 / 2 * G.dir f := by
  rw [mass_form, form, dir]
  have : ∀ e, G.w e.1 * (f (G.par e.1) - si (G.s e) * f (G.par e.2)) ^ 2 =
      G.w e.1 * (f (G.par e.1) ^ 2 + f (G.par e.2) ^ 2) - G.w e.1 * si (G.s e) *
        (f (G.par e.1) * f (G.par e.2) + f (G.par e.2) * f (G.par e.1)) := by
    intro e
    linear_combination G.w e.1 * f (G.par e.2) ^ 2 * si_sq (G.s e)
  simp only [this]
  rw [Finset.sum_sub_distrib]
  simp only [← pow_two]
  ring

lemma form_abs (f : ι → ℝ) :
    |∑ A, ∑ B, G.Sy A B * (f A * f B)| ≤ ∑ A, G.M A * f A ^ 2 := by
  have h1 := G.dir_eq f
  have h2 : 0 ≤ G.dir f := Finset.sum_nonneg fun e _ => mul_nonneg (G.w0 _) (sq_nonneg _)
  refine abs_le.2 ⟨?_, by linarith⟩
  rw [mass_form, form]
  have h3 : 0 ≤ ∑ e ∈ G.E, G.w e.1 * (f (G.par e.1) + si (G.s e) * f (G.par e.2)) ^ 2 :=
    Finset.sum_nonneg fun e _ => mul_nonneg (G.w0 _) (sq_nonneg _)
  have h4 : 0 ≤ ∑ i, G.w i * (G.m1 i + G.m2 i) * f (G.par i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (G.w0 _) (add_nonneg (G.m1_nonneg i) (G.m2_nonneg i))) (sq_nonneg _)
  have : ∀ e, G.w e.1 * (f (G.par e.1) + si (G.s e) * f (G.par e.2)) ^ 2 =
      G.w e.1 * (f (G.par e.1) ^ 2 + f (G.par e.2) ^ 2) + G.w e.1 * si (G.s e) *
        (f (G.par e.1) * f (G.par e.2) + f (G.par e.2) * f (G.par e.1)) := by
    intro e
    linear_combination G.w e.1 * f (G.par e.2) ^ 2 * si_sq (G.s e)
  simp only [this] at h3
  rw [Finset.sum_add_distrib] at h3
  simp only [← pow_two]
  linarith

lemma Sy_symm (A B : ι) : G.Sy A B = G.Sy B A := by
  have h : ∀ A B, ∑ A', ∑ B', G.Sy A' B' * (dl A A' * dl B B') = G.Sy A B := by
    intro A B
    simp [dl]
  rw [← h A B, ← h B A, form, form]
  congr 2
  · exact Finset.sum_congr rfl fun e _ => by ring
  · exact Finset.sum_congr rfl fun e _ => by ring

omit [Fintype ι] in
lemma Sy_zero {A : ι} (h : G.M A = 0) (B : ι) : G.Sy A B = 0 := by
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => G.w0 i).1 h
  exact Finset.sum_eq_zero fun i hi => by rw [h0 i hi, zero_mul]

/-! ### `0 ≤ η_n ≤ 1` -/

lemma abs_si (b : Bool) : |si b| = 1 := by cases b <;> simp [si]

lemma sum_abs_dl (a : ι) : ∑ B, |dl a B| = 1 := by
  have : ∀ B, |dl a B| = dl a B * 1 := fun B => by unfold dl; split_ifs <;> simp
  simp only [this]; exact sum_dl a _

omit [Fintype κ] in
lemma sum_abs_nxt (i : κ) : ∑ B, |G.nxt i B| ≤ 1 := by
  have h : ∀ B, |G.nxt i B| ≤ ∑ e ∈ G.E with e.1 = i, |dl (G.par e.2) B|
      + G.m1 i * |dl (G.par i) B| := by
    intro B
    refine (abs_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun e _ => by rw [abs_mul, abs_si, one_mul]
    · unfold m1; split_ifs <;> simp
  refine (Finset.sum_le_sum fun B _ => h B).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, sum_abs_dl, mul_one,
    ← G.one1 i]
  congr 1
  exact Finset.sum_congr rfl fun e _ => sum_abs_dl _

omit [Fintype κ] in
lemma sum_abs_prv (i : κ) : ∑ B, |G.prv i B| ≤ 1 := by
  have h : ∀ B, |G.prv i B| ≤ ∑ e ∈ G.E with e.2 = i, |dl (G.par e.1) B|
      + G.m2 i * |dl (G.par i) B| := by
    intro B
    refine (abs_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun e _ => by rw [abs_mul, abs_si, one_mul]
    · unfold m2; split_ifs <;> simp
  refine (Finset.sum_le_sum fun B _ => h B).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, sum_abs_dl, mul_one,
    ← G.one2 i]
  congr 1
  exact Finset.sum_congr rfl fun e _ => sum_abs_dl _

lemma sum_abs_T (A : ι) : ∑ B, |G.T A B| ≤ 1 := by
  have h : ∀ B, |G.T A B| ≤ ∑ i with G.par i = A,
      G.w i / G.M A * (1 / 2 * |G.nxt i B| + 1 / 2 * |G.prv i B|) := by
    intro B
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h0 : 0 ≤ G.w i / G.M A := div_nonneg (G.w0 i) (G.M_nonneg A)
    rw [abs_mul, abs_of_nonneg h0]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (le_of_eq ?_)) h0
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine (Finset.sum_le_sum fun B _ => h B).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ i ∈ Finset.univ.filter fun i => G.par i = A, ∑ B,
      G.w i / G.M A * (1 / 2 * |G.nxt i B| + 1 / 2 * |G.prv i B|) ≤ G.w i / G.M A := by
    intro i _
    have h0 : 0 ≤ G.w i / G.M A := div_nonneg (G.w0 i) (G.M_nonneg A)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine mul_le_of_le_one_right h0 ?_
    linarith [G.sum_abs_nxt i, G.sum_abs_prv i]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.sum_div]
  exact div_self_le_one _

lemma sum_abs_pow (n : ℕ) (A : ι) : ∑ B, |(G.T ^ n) A B| ≤ 1 := by
  induction n with
  | zero =>
    refine le_of_eq ?_
    have : ∀ B, |((1 : Matrix ι ι ℝ)) A B| = |dl A B| := fun B => by rw [Matrix.one_apply, dl]
    simp only [pow_zero, this]; exact sum_abs_dl A
  | succ n ih =>
    have h : ∀ B, |(G.T ^ (n + 1)) A B| ≤ ∑ C, |(G.T ^ n) A C| * |G.T C B| := by
      intro B
      rw [pow_succ, Matrix.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun C _ => abs_mul _ _
    refine (Finset.sum_le_sum fun B _ => h B).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun C _ => ?_).trans ih
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (abs_nonneg _) (G.sum_abs_T C)

lemma eta_nonneg (n : ℕ) (A : ι) : 0 ≤ G.eta n A := sub_nonneg.2 (G.sum_abs_pow n A)

lemma eta_le_one (n : ℕ) (A : ι) : G.eta n A ≤ 1 :=
  sub_le_self _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma R_nonneg (n : ℕ) : 0 ≤ G.R n := Finset.sum_nonneg fun A _ =>
  mul_nonneg (div_nonneg (G.M_nonneg A) G.W_nonneg) (G.eta_nonneg n A)

/-! ### Negative cycles -/

/-- `l` is a route from `A` to `B` along edges; `true` marks an edge travelled backwards. -/
def Route : ι → List ((κ × κ) × Bool) → ι → Prop
  | A, [], B => A = B
  | A, (e, b) :: l, B => e ∈ G.E ∧ A = G.par (if b then e.2 else e.1) ∧
      Route (G.par (if b then e.1 else e.2)) l B

/-- The sign product along a route. -/
def rs (l : List ((κ × κ) × Bool)) : Bool := l.foldr (fun e b => G.s e.1 ^^ b) false

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
lemma route_sign (g : ι → Bool) : ∀ (l : List ((κ × κ) × Bool)) (A B : ι), G.Route A l B →
    (∀ e ∈ l, g (G.par e.1.1) = (G.s e.1 ^^ g (G.par e.1.2))) → g A = (G.rs l ^^ g B)
  | [], A, B, h, _ => by obtain rfl : A = B := h; simp [rs]
  | (e, b) :: l, A, B, ⟨_, h1, h2⟩, h => by
    have ih := route_sign g l _ B h2 fun e' he' => h e' (List.mem_cons_of_mem _ he')
    have h3 := h (e, b) List.mem_cons_self
    simp only at h3
    have h4 : G.rs ((e, b) :: l) = (G.s e ^^ G.rs l) := rfl
    rw [h4, h1, Bool.xor_assoc, ← ih]
    cases b
    · simpa using h3
    · simp only [ite_true]
      revert h3
      generalize g (G.par e.1) = a
      generalize g (G.par e.2) = c
      generalize G.s e = f
      revert a c f; decide

/-- A closed route with negative sign product. -/
def NegCycle (l : List ((κ × κ) × Bool)) : Prop := (∃ A, G.Route A l A) ∧ G.rs l = true

omit [Fintype κ] [Fintype ι] [DecidableEq ι] in
/-- **Every fractional packing of negative cycles bounds the violated weight from below.** -/
theorem packing {J : Type*} (Js : Finset J) (C : J → List ((κ × κ) × Bool)) (lam : J → ℝ)
    (h0 : ∀ j ∈ Js, 0 ≤ lam j) (hC : ∀ j ∈ Js, G.NegCycle (C j))
    (hp : ∀ e ∈ G.E, ∑ j ∈ Js with e ∈ (C j).map Prod.fst, lam j ≤ G.w e.1) (g : ι → Bool) :
    ∑ j ∈ Js, lam j ≤ G.viol g := by
  have hE : ∀ l A B, G.Route A l B → ∀ e ∈ l, e.1 ∈ G.E := by
    intro l
    induction l with
    | nil => intro _ _ _ e he; simp at he
    | cons a l ih =>
      intro A B h e he
      obtain ⟨h1, -, h3⟩ := h
      rcases List.mem_cons.1 he with rfl | he
      · exact h1
      · exact ih _ _ h3 e he
  set V := G.E.filter fun e => g (G.par e.1) ≠ (G.s e ^^ g (G.par e.2)) with hV
  have h1 : ∀ j ∈ Js, lam j ≤ ∑ e ∈ V, if e ∈ (C j).map Prod.fst then lam j else 0 := by
    intro j hj
    obtain ⟨⟨A, hA⟩, hs⟩ := hC j hj
    have : ∃ e ∈ C j, g (G.par e.1.1) ≠ (G.s e.1 ^^ g (G.par e.1.2)) := by
      by_contra hc
      push Not at hc
      have := G.route_sign g _ A A hA hc
      rw [hs] at this
      revert this; cases g A <;> decide
    obtain ⟨e, he, hv⟩ := this
    have hm : e.1 ∈ V := Finset.mem_filter.2 ⟨hE _ _ _ hA e he, hv⟩
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun e =>
      if e ∈ (C j).map Prod.fst then lam j else 0) (fun e _ => ?_) hm)
    · simp only [ite_eq_left (List.mem_map_of_mem he)]
    · split_ifs
      · exact h0 j hj
      · exact le_rfl
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun e he => ?_
  rw [← Finset.sum_filter]
  exact hp e (Finset.mem_filter.1 he).1

/-! ### Symmetrization -/

/-- `√M_A T_{AB} / √M_B`. -/
noncomputable def Hm : Matrix ι ι ℝ := fun A B => G.Sy A B / (√(G.M A) * √(G.M B))

lemma Hm_herm : G.Hm.IsHermitian := by
  ext A B
  simp only [conjTranspose_apply, Hm, star_trivial]
  rw [G.Sy_symm B A, mul_comm √(G.M B)]

omit [DecidableEq κ] [Fintype ι] in
lemma sq_div (A : ι) (x : ℝ) : G.M A * (x / √(G.M A)) ^ 2 ≤ x ^ 2 := by
  rw [div_pow, Real.sq_sqrt (G.M_nonneg A)]
  rcases (G.M_nonneg A).lt_or_eq with h | h
  · rw [mul_div_cancel₀ _ h.ne']
  · rw [← h, zero_mul]; exact sq_nonneg x

lemma qf_Hm (x : ι → ℝ) :
    qf G.Hm x = ∑ A, ∑ B, G.Sy A B * (x A / √(G.M A) * (x B / √(G.M B))) := by
  simp only [qf, dotProduct, mulVec, Finset.mul_sum, Hm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by
    rw [div_mul_div_comm]; ring

lemma Hm_contr (x : ι → ℝ) : |qf G.Hm x| ≤ x ⬝ᵥ x := by
  rw [qf_Hm]
  refine (G.form_abs fun A => x A / √(G.M A)).trans ?_
  refine Finset.sum_le_sum fun A _ => ?_
  rw [← pow_two]; exact G.sq_div A _

lemma inter : diagonal (fun A => √(G.M A)) * G.T = G.Hm * diagonal (fun A => √(G.M A)) := by
  ext A B
  rw [diagonal_mul, mul_diagonal, T_eq, Hm]
  rcases (G.M_nonneg A).lt_or_eq with h | h
  · rcases (G.M_nonneg B).lt_or_eq with h' | h'
    · have a := (Real.sqrt_pos.2 h).ne'
      have b := (Real.sqrt_pos.2 h').ne'
      have c := Real.sq_sqrt h.le
      have e : G.Sy A B / G.M A = G.Sy A B / √(G.M A) ^ 2 := by rw [c]
      rw [e]; field_simp
    · rw [G.Sy_symm, G.Sy_zero h'.symm]; simp
  · rw [G.Sy_zero h.symm]; simp

lemma inter_pow (n : ℕ) :
    diagonal (fun A => √(G.M A)) * G.T ^ n = G.Hm ^ n * diagonal (fun A => √(G.M A)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, inter, ← mul_assoc, ← pow_succ]

lemma M_pow (n : ℕ) (A B : ι) :
    G.M A * (G.T ^ n) A B = √(G.M A) * (G.Hm ^ n) A B * √(G.M B) := by
  have h := congrFun (congrFun (G.inter_pow n) A) B
  rw [diagonal_mul, mul_diagonal] at h
  nth_rw 1 [← Real.mul_self_sqrt (G.M_nonneg A)]
  rw [mul_assoc, h]; ring

/-- `T` is reversible, with all its powers. -/
lemma rev_pow (n : ℕ) (A B : ι) : G.M A * (G.T ^ n) A B = G.M B * (G.T ^ n) B A := by
  rw [M_pow, M_pow]
  have := (G.Hm_herm.pow n).apply A B
  rw [star_trivial] at this
  rw [this]; ring

lemma qf_pow (n : ℕ) (f : ι → ℝ) : qf (G.Hm ^ n) (fun A => √(G.M A) * f A) =
    ∑ A, ∑ B, G.M A * (G.T ^ n) A B * (f A * f B) := by
  simp only [qf, dotProduct, mulVec, Finset.mul_sum, M_pow]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

omit [DecidableEq κ] in
lemma dot_eq (f : ι → ℝ) : (fun A => √(G.M A) * f A) ⬝ᵥ (fun A => √(G.M A) * f A) =
    ∑ A, G.M A * f A ^ 2 := by
  refine Finset.sum_congr rfl fun A _ => ?_
  linear_combination f A ^ 2 * Real.mul_self_sqrt (G.M_nonneg A)

lemma loss_one (f : ι → ℝ) : (fun A => √(G.M A) * f A) ⬝ᵥ (fun A => √(G.M A) * f A)
    - qf G.Hm (fun A => √(G.M A) * f A) = 1 / 2 * G.dir f := by
  have h := G.qf_pow 1 f
  rw [pow_one, pow_one] at h
  rw [dot_eq, h, ← dir_eq]
  congr 1
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [T_eq]
  rcases (G.M_nonneg A).lt_or_eq with h | h
  · rw [mul_div_cancel₀ _ h.ne']
  · rw [G.Sy_zero h.symm]; simp

/-- The first inequality of (B.1): `Σ π_A η_n(A) f_A² ≤ ⟨f, (1 − T^n) f⟩`. -/
lemma eta_form (n : ℕ) (f : ι → ℝ) : ∑ A, G.M A * G.eta n A * f A ^ 2 ≤
    ∑ A, G.M A * f A ^ 2 - ∑ A, ∑ B, G.M A * (G.T ^ n) A B * (f A * f B) := by
  have h1 : ∑ A, G.M A * G.eta n A * f A ^ 2 =
      ∑ A, G.M A * f A ^ 2 - ∑ A, ∑ B, G.M A * |(G.T ^ n) A B| * f A ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [eta, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  have h2 : ∀ A B, G.M A * |(G.T ^ n) A B| = |G.M A * (G.T ^ n) A B| := fun A B => by
    rw [abs_mul, abs_of_nonneg (G.M_nonneg A)]
  have h3 : ∑ A, ∑ B, G.M A * |(G.T ^ n) A B| * f A ^ 2 =
      ∑ A, ∑ B, |G.M A * (G.T ^ n) A B| * f B ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by
      rw [h2, G.rev_pow n B A]
  have h4 : ∑ A, ∑ B, G.M A * (G.T ^ n) A B * (f A * f B) ≤
      1 / 2 * ∑ A, ∑ B, |G.M A * (G.T ^ n) A B| * f A ^ 2 +
      1 / 2 * ∑ A, ∑ B, |G.M A * (G.T ^ n) A B| * f B ^ 2 := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun A _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun B _ => ?_
    set c := G.M A * (G.T ^ n) A B
    have h5 : c * (f A * f B) ≤ |c| * |f A * f B| := by
      rw [← abs_mul]; exact le_abs_self _
    have h6 : |f A * f B| ≤ 1 / 2 * (f A ^ 2 + f B ^ 2) := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (f A - f B), sq_nonneg (f A + f B)]
    nlinarith [mul_le_mul_of_nonneg_left h6 (abs_nonneg c)]
  simp only [← h2] at h4 h3
  rw [h1]
  linarith

/-- **(B.1)**, multiplied by `W`: `Σ_A M_A η_n(A) f_A² ≤ (n/2) Σ_edges w (f_A − τ f_B)²`. -/
theorem b_one (n : ℕ) (f : ι → ℝ) :
    ∑ A, G.M A * G.eta n A * f A ^ 2 ≤ n * (1 / 2 * G.dir f) := by
  refine (G.eta_form n f).trans ?_
  rw [← qf_pow, ← dot_eq, ← loss_one]
  exact pow_loss G.Hm_herm G.Hm_contr _ n

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
lemma dir_sign (g : ι → Bool) : G.dir (fun A => si (g A)) = 4 * G.viol g := by
  rw [dir, viol, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  cases g (G.par e.1) <;> cases g (G.par e.2) <;> cases G.s e <;> simp [si] <;> ring

omit [DecidableEq κ] in
lemma exists_min : ∃ g : ι → Bool, G.F = G.viol g / G.W := by
  obtain ⟨g, -, hg⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι → Bool)) G.viol
  exact ⟨g, by rw [F, hg]⟩

omit [DecidableEq κ] in
lemma F_nonneg : 0 ≤ G.F := by
  obtain ⟨g, hg⟩ := G.exists_min
  rw [hg]
  exact div_nonneg (Finset.sum_nonneg fun e _ => G.w0 _) G.W_nonneg

/-- **`R_n ≤ 2 n F`.** -/
theorem walk_bound (n : ℕ) : G.R n ≤ 2 * n * G.F := by
  obtain ⟨g, hg⟩ := G.exists_min
  have h := G.b_one n fun A => si (g A)
  rw [dir_sign] at h
  simp only [si_sq, mul_one] at h
  have e : G.R n = (∑ A, G.M A * G.eta n A) / G.W := by
    rw [R, Finset.sum_div]; exact Finset.sum_congr rfl fun A _ => by ring
  rw [e, hg, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) G.W_nonneg

/-- **`F ≥ R_n/(2n)`.** -/
theorem walk_bound' {n : ℕ} (hn : 1 ≤ n) : G.R n / (2 * n) ≤ G.F := by
  have : (0 : ℝ) < 2 * n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [div_le_iff₀ this]
  linarith [G.walk_bound n]

/-- `(1 − 2F)^n ≤ 1 − R_n` for even `n`. -/
theorem walk_even {n : ℕ} (hn : Even n) (hW : 0 < G.W) : (1 - 2 * G.F) ^ n ≤ 1 - G.R n := by
  obtain ⟨g, hg⟩ := G.exists_min
  set f : ι → ℝ := fun A => si (g A) / √G.W with hf
  have hs : √G.W ^ 2 = G.W := Real.sq_sqrt hW.le
  have hf2 : ∀ A, f A ^ 2 = 1 / G.W := fun A => by
    rw [hf]; simp only [div_pow, si_sq, hs]
  have hx : (fun A => √(G.M A) * f A) ⬝ᵥ (fun A => √(G.M A) * f A) = 1 := by
    rw [dot_eq]; simp only [hf2]
    rw [← Finset.sum_mul, sum_M, mul_one_div, div_self hW.ne']
  have hd : G.dir f = 4 * G.F := by
    have : G.dir f = G.dir (fun A => si (g A)) / G.W := by
      rw [dir, dir, Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hf]; simp only
      rw [← mul_div_assoc, ← sub_div, div_pow, hs, mul_div_assoc]
    rw [this, dir_sign, hg, mul_div_assoc]
  have h1 := pow_jensen G.Hm_herm hx hn
  have h2 := G.loss_one f
  rw [hx, hd] at h2
  have h3 : qf G.Hm (fun A => √(G.M A) * f A) = 1 - 2 * G.F := by linarith
  rw [h3, qf_pow] at h1
  have h4 := G.eta_form n f
  have h5 : ∑ A, G.M A * f A ^ 2 = 1 := by rw [← dot_eq, hx]
  have h6 : ∑ A, G.M A * G.eta n A * f A ^ 2 = G.R n := by
    rw [R]; exact Finset.sum_congr rfl fun A _ => by rw [hf2]; ring
  rw [h5, h6] at h4
  linarith

/-- **`F ≥ [1 − (1 − R_n)^{1/n}]/2` for even `n ≥ 2`.** -/
theorem walk_even' {n : ℕ} (hn : Even n) (h0 : n ≠ 0) (hW : 0 < G.W) :
    (1 - (1 - G.R n) ^ (1 / (n : ℝ))) / 2 ≤ G.F := by
  have h1 := G.walk_even hn hW
  have h2 : 0 ≤ (1 - 2 * G.F) ^ n := hn.pow_nonneg _
  have h3 : |1 - 2 * G.F| ≤ (1 - G.R n) ^ (1 / (n : ℝ)) := by
    rw [← hn.pow_abs] at h1
    have := Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) n) h1 (z := 1 / (n : ℝ)) (by positivity)
    rwa [one_div, Real.pow_rpow_inv_natCast (abs_nonneg _) h0, ← one_div] at this
  have h4 := (le_abs_self _).trans h3
  linarith

end Web

end Kc
end Kol
