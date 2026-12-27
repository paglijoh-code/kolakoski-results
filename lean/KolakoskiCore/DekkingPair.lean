/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.DekkingField
import KolakoskiCore.DekkingReturn
import KolakoskiCore.Reversal

/-!
# The pair inequality (13)

* `ret_top`, `ret_low`: (7). Along a return of index `M`, the coordinates `ℓ = (1,0)` of `Y_M` and
  the coordinates `ℓ₂ = 1` of `Y_{M−1}` are carried with the return's own sign.
* `rowsum_g`, `rowsum_g1`: the two rows, before the vertical comparison.
* `tilt_row`: the cell step with cells of length in `[J, 2J)`; the bound tends to `tau0`.
* `pairBoundU`: `Omitted n → PairBoundU k` for every `k`. This is (13), with the errors summed over
  ages for one large generation at a time.
-/

namespace Kol.Dek

open Finset Kol.Tgt Filter Topology

variable {n : ℕ} (D : PhiD n)

-- `N_{g+1} = Σ_{I_g} val`, and `N_g ≥ g` from `g = 3` on
#guard (List.range 14).all fun g => ((List.range' (u g) (N g)).map fun i => val (k i)).sum == N (g + 1)
#guard (List.range 14).all fun g => g + 3 ≤ N (g + 3)

/-! ### (7) -/

lemma vv_nx (H m i : ℕ) : vv (nx (H + 2) m i).1 = (b2z (zb m i), b2z (zb (m + 1) i)) := by
  simp only [vv, nx, phs, zb, Function.iterate_succ_apply']
  simp

lemma sgn_b2z (a b : Bool) : sgn (b2z a) * sgn (b2z b) = if a = b then 1 else -1 := by
  cases a <;> cases b <;> simp [sgn, b2z]

lemma law_congr {α σ : Type*} [DecidableEq α] [DecidableEq σ] (I : Finset ℕ) (Z : ℕ → α)
    (S : ℕ → σ) {i j : ℕ} (h : Z j = Z i) (s : σ) : law I Z S j s = law I Z S i s := by
  simp only [law, cnt, h]

lemma fld_congr {α : Type*} [DecidableEq α] (I : Finset ℕ) (Z : ℕ → α) (m : ℕ) {i j : ℕ}
    (h : Z j = Z i) : fld n I Z m j = fld n I Z m i := by
  funext s; rw [fld, fld, law_congr I Z _ h]

lemma phs_eq_succ {M i j : ℕ} (h : phs (M + 1) j = phs (M + 1) i) :
    phs M j = phs M i ∧ zb M j = zb M i := by
  rw [phs_snoc, phs_snoc] at h
  have := List.append_inj h (by rw [length_phs, length_phs])
  exact ⟨this.1, by simpa using this.2⟩

/-- (7), coordinates `ℓ = (1,0)`. -/
lemma ret_top (I : Finset ℕ) {M i j : ℕ} (h : phs M j = phs M i) {O : D.κ} (hO : D.l O = (1, 0)) :
    Y D I (phs M) M i O = (if zb M i = zb M j then 1 else -1) * Y D I (phs M) M j O := by
  rw [Y, Y, fld_congr I _ M h, vv_nx, vv_nx, hO, ← sgn_b2z]
  simp only [dot2, one_mul, zero_mul, add_zero]
  linear_combination (-(sgn (b2z (zb M i)) * D.Φ (fld n I (phs M) M i) O)) * sgn_sq (b2z (zb M j))

/-- (7), coordinates with `ℓ₂ = 1`. -/
lemma ret_low (I : Finset ℕ) {M i j : ℕ} (h : phs (M + 1) j = phs (M + 1) i) {O : D.κ}
    (hO : (D.l O).2 = 1) :
    Y D I (phs M) M i O =
      (if zb (M + 1) i = zb (M + 1) j then 1 else -1) * Y D I (phs M) M j O := by
  obtain ⟨h1, h2⟩ := phs_eq_succ h
  rw [Y, Y, fld_congr I _ M h1, vv_nx, vv_nx, ← sgn_b2z]
  simp only [dot2, hO, one_mul, h2, sgn_add]
  linear_combination (-(sgn ((D.l O).1 * b2z (zb M i)) * sgn (b2z (zb (M + 1) i)) *
    D.Φ (fld n I (phs M) M i) O)) * sgn_sq (b2z (zb (M + 1) j))

/-- The coordinates with `ℓ₂ = 1`. -/
noncomputable def low : Finset D.κ := univ.filter fun O => (D.l O).2 = 1

lemma l_top {O : D.κ} (hO : ¬(D.l O).2 = 1) : D.l O = (1, 0) := by
  have h := D.l_ne O
  revert hO h; generalize D.l O = x; revert x; decide

lemma esgn_ret {g m : ℕ} {e : ℕ × Bool} :
    (esgn g m e : ℝ) = if zb m e.1 = zb m (mate g m e).1 then 1 else -1 := by
  unfold esgn; show ((if zb m e.1 = zb m (mate g m e).1 then (1 : ℚ) else -1 : ℚ) : ℝ) = _
  split_ifs <;> simp

lemma mate_phs {g m : ℕ} {e : ℕ × Bool} (he : e ∈ hedges g) :
    phs m (mate g m e).1 = phs m e.1 := (List.cons.inj (mate_key he)).2

/-! ### Blocks as cells -/

/-- The `k`-blocks of `I_g` as cells. -/
noncomputable def blockCells (g k : ℕ) (hk : k ≤ g) : Cells (row g) (2 ^ k) where
  lo i := P^[k] (parent k i)
  hi i := P^[k] (parent k i + 1)
  lo_le i _ := parent_spec k i
  lt_hi i _ := lt_parent_succ k i
  len i _ := by have := P_iter_sub_le k (parent k i) 1; omega
  mem i hi j h1 h2 := by
    have hp : parent k j = parent k i := parent_eq h1 h2
    refine ⟨?_, by rw [hp], by rw [hp]⟩
    have h3 := row_sub hk hi
    rw [row, mem_Ico] at h3
    have hr := row_eq_Ico k (g - k)
    rw [Nat.sub_add_cancel hk] at hr
    rw [hr, mem_Ico]
    exact ⟨(P_iter_mono k h3.1).trans h1, h2.trans_le (P_iter_mono k h3.2)⟩

/-- `Y'` at `i` equals a function of the block of `i`. -/
lemma Y_block {g k : ℕ} (hk : k ≤ g) (M : ℕ) {i : ℕ} (hi : i ∈ row g) (O : D.κ) :
    Y D (row g) (fun j => (phs M j, cellTag (blockCells g k hk) j)) M i O =
      Y D (row g) (fun j => (phs M j, cellTag (blockCells g k hk) j)) M
        (P^[k] (u (g - k) + blockOf g k i)) O := by
  rw [Y_cell D (blockCells g k hk) M hi O]
  have h3 := row_sub hk hi
  rw [row, mem_Ico] at h3
  have : u (g - k) + blockOf g k i = parent k i := by unfold blockOf; omega
  rw [this]; rfl

/-- Block-cell cost at age `M`. -/
noncomputable def eB (g k M : ℕ) (hk : k ≤ g) : ℝ :=
  ∑ i ∈ row g, ∑ O, (Y D (row g) (fun j => (phs M j, cellTag (blockCells g k hk) j)) M i O -
    Y D (row g) (phs M) M i O) ^ 2

lemma eB_nonneg (g k M : ℕ) (hk : k ≤ g) : 0 ≤ eB D g k M hk :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- (6) for a set of coordinates of the field, given the sign rule (7). -/
lemma ret_coords {g m k M : ℕ} (hk : k ≤ g) (A : Finset D.κ)
    (h7 : ∀ O ∈ A, ∀ e ∈ hedges g, Y D (row g) (phs M) M e.1 O =
      (esgn g m e : ℝ) * Y D (row g) (phs M) M (mate g m e).1 O) :
    ∑ i ∈ row g, rc g m k i * ∑ O ∈ A, Y D (row g) (phs M) M i O ^ 2 ≤
      6 * (m + 1) * eB D g k M hk := by
  have h1 : ∀ O ∈ A, _ := fun O hO => return_est (m := m) hk
    (fun i => Y D (row g) (phs M) M i O)
    (fun a => Y D (row g) (fun j => (phs M j, cellTag (blockCells g k hk) j)) M
        (P^[k] (u (g - k) + a)) O) (h7 O hO)
  calc _ = ∑ O ∈ A, ∑ i ∈ row g, rc g m k i * Y D (row g) (phs M) M i O ^ 2 := by
        simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ _ := sum_le_sum h1
    _ ≤ _ := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [eB, sum_comm]
        refine sum_le_sum fun i hi => ?_
        refine (sum_le_univ_sum_of_nonneg fun O => sq_nonneg _).trans (sum_le_sum fun O _ => ?_)
        rw [← Y_block D hk M hi O]
        exact le_of_eq (by ring)

/-! ### The two rows -/

/-- `θ(i)`: the mass of `Y_M(i)` in the coordinates `ℓ₂ = 1`. -/
noncomputable def th (I : Finset ℕ) (M i : ℕ) : ℝ := ∑ O ∈ low D, Y D I (phs M) M i O ^ 2

lemma split_unit (hom : Omitted n) {α : Type*} [DecidableEq α] (I : Finset ℕ) (Z : ℕ → α) (M : ℕ)
    {i : ℕ} (hi : i ∈ I) : ∑ O ∈ low D, Y D I Z M i O ^ 2 +
      ∑ O ∈ univ.filter (fun O => ¬(D.l O).2 = 1), Y D I Z M i O ^ 2 = 1 := by
  rw [low, sum_filter_add_sum_filter_not]; exact Y_unit D hom I Z M hi

/-- Row `g`: `Σ r ≤ Σ θ + 6(M+1) e`. -/
lemma rowsum_g (hom : Omitted n) {g k : ℕ} (hk : k ≤ g) (M : ℕ) :
    ∑ i ∈ row g, rc g M k i ≤ ∑ i ∈ row g, th D (row g) M i + 6 * (M + 1) * eB D g k M hk := by
  have h := ret_coords D (m := M) (M := M) hk (univ.filter fun O => ¬(D.l O).2 = 1)
    (fun O hO e he => by
      rw [esgn_ret]
      exact ret_top D (row g) (mate_phs he) (l_top D (mem_filter.1 hO).2))
  refine le_trans ?_ (add_le_add_right h _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have h1 := split_unit D hom (row g) (phs M) M hi
  have h2 : 0 ≤ th D (row g) M i := sum_nonneg fun _ _ => sq_nonneg _
  have h3 := rc_le_one g M k i
  unfold th at *
  nlinarith

/-- Row `g+1`, at the lower age: `Σ r ≤ Σ (1 − v²) + 6(M+2) e`. -/
lemma rowsum_g1 (hom : Omitted n) {g k : ℕ} (hk : k ≤ g) (M : ℕ) :
    ∑ i ∈ row g, rc g (M + 1) k i ≤
      ∑ i ∈ row g, (1 - th D (row g) M i) + 6 * (M + 2) * eB D g k M hk := by
  have h := ret_coords D (m := M + 1) (M := M) hk (low D)
    (fun O hO e he => by
      rw [esgn_ret]
      exact ret_low D (row g) (mate_phs he) (mem_filter.1 hO).2)
  push_cast at h
  rw [show (M : ℝ) + 1 + 1 = M + 2 by ring] at h
  refine le_trans ?_ (add_le_add_right h _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have h1 := split_unit D hom (row g) (phs M) M hi
  have h2 : 0 ≤ ∑ O ∈ univ.filter (fun O => ¬(D.l O).2 = 1), Y D (row g) (phs M) M i O ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have h3 := rc_le_one g (M + 1) k i
  unfold th at *
  nlinarith

/-- Partial masses of two unit fields. -/
lemma mass_close {κ : Type*} [Fintype κ] (A : Finset κ) (x y : κ → ℝ) (hx : ∑ O, x O ^ 2 = 1)
    (hy : ∑ O, y O ^ 2 = 1) {δ : ℝ} (hδ : 0 < δ) :
    |∑ O ∈ A, x O ^ 2 - ∑ O ∈ A, y O ^ 2| ≤ δ + (∑ O, (x O - y O) ^ 2) / δ := by
  have e : ∑ O ∈ A, x O ^ 2 - ∑ O ∈ A, y O ^ 2 = ∑ O ∈ A, (x O - y O) * (x O + y O) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun O _ => by ring
  have key : ∀ O, |(x O - y O) * (x O + y O)| ≤
      (x O - y O) ^ 2 / δ + δ / 2 * (x O ^ 2 + y O ^ 2) := by
    intro O
    have h2 : |(x O - y O) * (x O + y O)| ≤ (x O - y O) ^ 2 / δ + δ / 4 * (x O + y O) ^ 2 := by
      have a1 : (x O - y O) ^ 2 / δ + δ / 4 * (x O + y O) ^ 2 - (x O - y O) * (x O + y O) =
          ((x O - y O) - δ / 2 * (x O + y O)) ^ 2 / δ := by field_simp; ring
      have a2 : (x O - y O) ^ 2 / δ + δ / 4 * (x O + y O) ^ 2 + (x O - y O) * (x O + y O) =
          ((x O - y O) + δ / 2 * (x O + y O)) ^ 2 / δ := by field_simp; ring
      have a3 := div_nonneg (sq_nonneg ((x O - y O) - δ / 2 * (x O + y O))) hδ.le
      have a4 := div_nonneg (sq_nonneg ((x O - y O) + δ / 2 * (x O + y O))) hδ.le
      rw [abs_le]; constructor <;> linarith
    nlinarith [sq_nonneg (x O - y O)]
  calc _ ≤ ∑ O ∈ A, |(x O - y O) * (x O + y O)| := by rw [e]; exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ O, |(x O - y O) * (x O + y O)| := sum_le_univ_sum_of_nonneg fun O => abs_nonneg _
    _ ≤ ∑ O, ((x O - y O) ^ 2 / δ + δ / 2 * (x O ^ 2 + y O ^ 2)) := sum_le_sum fun O _ => key O
    _ = _ := by
        rw [sum_add_distrib, ← sum_div, ← mul_sum, sum_add_distrib, hx, hy]; ring

/-- Vertical cost at the lower age `M`. -/
noncomputable def eV (g M : ℕ) : ℝ :=
  ∑ i ∈ row g, ∑ q ∈ range (val (k i)), ∑ O,
    (Y D (row g) (phs (M + 1)) (M + 1) i O - Y D (row (g + 1)) (phs M) M (P i + q) O) ^ 2

lemma row_succ_eq (g : ℕ) : row (g + 1) = Ico (P (u g)) (P (u (g + 1))) := by
  rw [row, u_succ (g + 1)]; congr 1; exact u_succ g

lemma u_le_succ (g : ℕ) : u g ≤ u (g + 1) := (u_lt_succ g).le

lemma card_row (g : ℕ) : (row g).card = N g := by simp [row, N]

lemma sum_val_row (g : ℕ) : ∑ i ∈ row g, ((val (k i) : ℕ) : ℝ) = N (g + 1) := by
  have h := sum_children (u g) (u (g + 1)) (u_le_succ g) fun _ => 1
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h
  rw [← row_succ_eq, card_row] at h
  exact h

/-- **The vertical comparison.** `Σ_{I_{g+1}} v² ≥ Σ c θ − ε N − e/ε`. -/
lemma vert_low (hom : Omitted n) (g M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∑ i ∈ row g, (val (k i) : ℝ) * th D (row g) (M + 1) i ≤
      ∑ j ∈ row (g + 1), th D (row (g + 1)) M j + δ * N (g + 1) + eV D g M / δ := by
  have h1 := sum_children (u g) (u (g + 1)) (u_le_succ g) fun j => th D (row (g + 1)) M j
  rw [← row_succ_eq] at h1
  change ∑ i ∈ row g, _ = _ at h1
  rw [← h1, ← sum_val_row g, eV, mul_sum, sum_div, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← nsmul_eq_mul, ← card_range (val (k i)), ← sum_const, sum_div, card_range]
  have e : δ * (val (k i) : ℝ) = ∑ q ∈ range (val (k i)), δ := by simp [mul_comm]
  rw [e, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hj : P i + q ∈ row (g + 1) := by
    rw [row, mem_Ico] at hi
    have a1 := P_mono hi.1
    have a2 := P_mono (show i + 1 ≤ u (g + 1) from hi.2)
    have a3 := mem_range.1 hq
    rw [P_succ] at a2
    rw [row_succ_eq, mem_Ico]; omega
  have := (abs_le.1 (mass_close (low D) _ _ (Y_unit D hom (row g) (phs (M + 1)) (M + 1) hi)
    (Y_unit D hom (row (g + 1)) (phs M) M hj) hδ)).2
  unfold th
  linarith

/-! ### The tilt cells -/

/-- Mean of `val ∘ k` over the cell of `i`. -/
noncomputable def lbar {I : Finset ℕ} {L : ℕ} (c : Cells I L) (i : ℕ) : ℝ :=
  (∑ j ∈ Ico (c.lo i) (c.hi i), (val (k j) : ℝ)) / (c.hi i - c.lo i : ℕ)

/-- Averaging the letters over cells does not change the pairing with a cell-constant function. -/
lemma sum_lbar {I : Finset ℕ} {L : ℕ} (c : Cells I L) (G : ℕ → ℝ)
    (hG : ∀ i ∈ I, G i = G (c.lo i)) :
    ∑ i ∈ I, lbar c i * G i = ∑ i ∈ I, (val (k i) : ℝ) * G i := by
  have hcell : ∀ i ∈ I, Ico (c.lo i) (c.hi i) = I.filter fun j => c.lo j = c.lo i := by
    intro i hi
    ext j
    rw [mem_Ico, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; obtain ⟨a, b, -⟩ := c.mem i hi j h1 h2; exact ⟨a, b⟩
    · rintro ⟨hj, h⟩
      have a1 := c.lo_le i hi; have a2 := c.lt_hi i hi
      have a3 := c.lo_le j hj; have a4 := c.lt_hi j hj
      have b1 := (c.mem i hi (c.lo i) le_rfl (by omega)).2.2
      have b2 := (c.mem j hj (c.lo j) le_rfl (by omega)).2.2
      rw [h] at b2 a3
      exact ⟨a3, by rw [← b1, b2]; exact a4⟩
  have hcard : ∀ i ∈ I, ((c.hi i - c.lo i : ℕ) : ℝ) =
      ((I.filter fun j => c.lo j = c.lo i).card : ℝ) := by
    intro i hi; rw [← hcell i hi, Nat.card_Ico]
  have h1 : ∀ i ∈ I, lbar c i * G i = ∑ j ∈ I, if c.lo j = c.lo i then
      (val (k j) : ℝ) * G j / ((I.filter fun t => c.lo t = c.lo j).card : ℝ) else 0 := by
    intro i hi
    rw [lbar, hcard i hi, hcell i hi, ← sum_filter, div_mul_eq_mul_div, sum_mul, sum_div]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
    rw [hG i hi, hG j hj1, hj2]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have h2 : ∀ i, (if c.lo j = c.lo i then
      (val (k j) : ℝ) * G j / ((I.filter fun t => c.lo t = c.lo j).card : ℝ) else 0) =
      if c.lo i = c.lo j then
        (val (k j) : ℝ) * G j / ((I.filter fun t => c.lo t = c.lo j).card : ℝ) else 0 :=
    fun i => if_congr eq_comm rfl rfl
  rw [sum_congr rfl fun i _ => h2 i, ← sum_filter, sum_const, nsmul_eq_mul]
  have : ((I.filter fun t => c.lo t = c.lo j).card : ℝ) ≠ 0 := by
    have : j ∈ I.filter fun t => c.lo t = c.lo j := mem_filter.2 ⟨hj, rfl⟩
    exact_mod_cast (card_pos.2 ⟨j, this⟩).ne'
  field_simp

/-- Cells of length in `[J, 2J)` on an interval of length at least `J`. -/
noncomputable def longCells (a s J : ℕ) (hJ : 0 < J) (hs : J ≤ s) : Cells (Ico a (a + s)) (2 * J) where
  lo i := a + J * min ((i - a) / J) (s / J - 1)
  hi i := if (i - a) / J < s / J - 1 then a + J * ((i - a) / J + 1) else a + s
  lo_le i hi := by
    rw [mem_Ico] at hi
    have h1 := Nat.mul_div_le (i - a) J
    have h2 := Nat.mul_le_mul_left J (min_le_left ((i - a) / J) (s / J - 1))
    omega
  lt_hi i hi := by
    rw [mem_Ico] at hi
    have h1 := Nat.lt_mul_div_succ (i - a) hJ
    split_ifs <;> omega
  len i _ := by
    have h3 : 1 ≤ s / J := (Nat.one_le_div_iff hJ).2 hs
    have h4 := Nat.lt_mul_div_succ s hJ
    split_ifs with h
    · rw [min_eq_left h.le, Nat.mul_succ]; omega
    · rw [min_eq_right (by omega)]
      obtain ⟨t, ht⟩ : ∃ t, s / J = t + 1 := ⟨s / J - 1, by omega⟩
      rw [ht] at h4 ⊢
      rw [Nat.mul_succ, Nat.mul_succ] at h4
      simp only [Nat.add_sub_cancel]; omega
  mem i hi j h1 h2 := by
    rw [mem_Ico] at hi
    have h3 : 1 ≤ s / J := (Nat.one_le_div_iff hJ).2 hs
    have h5 := Nat.mul_div_le s J
    split_ifs at h2 with h
    · rw [min_eq_left h.le] at h1
      have hd : (j - a) / J = (i - a) / J := by
        refine Nat.div_eq_of_lt_le ?_ ?_
        · rw [mul_comm]; omega
        · rw [mul_comm]; omega
      have h6 := Nat.mul_le_mul_left J (show (i - a) / J + 1 ≤ s / J by omega)
      exact ⟨mem_Ico.2 ⟨by omega, by omega⟩, by rw [hd], by rw [hd]⟩
    · rw [min_eq_right (by omega)] at h1
      have hd : s / J - 1 ≤ (j - a) / J := by
        rw [Nat.le_div_iff_mul_le hJ, mul_comm]; omega
      refine ⟨mem_Ico.2 ⟨by omega, h2⟩, ?_, ?_⟩
      · rw [min_eq_right hd, min_eq_right (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

lemma longCells_len {a s J : ℕ} (hJ : 0 < J) (hs : J ≤ s) {i : ℕ} :
    (longCells a s J hJ hs).lo i + J ≤ (longCells a s J hJ hs).hi i := by
  have h3 : 1 ≤ s / J := (Nat.one_le_div_iff hJ).2 hs
  have h5 := Nat.mul_div_le s J
  simp only [longCells]
  split_ifs with h
  · rw [min_eq_left h.le, Nat.mul_succ]; omega
  · rw [min_eq_right (by omega)]
    obtain ⟨t, ht⟩ : ∃ t, s / J = t + 1 := ⟨s / J - 1, by omega⟩
    rw [ht, Nat.mul_succ] at h5
    rw [ht, Nat.add_sub_cancel]; omega

lemma sum_val_Ico {a b : ℕ} (h : a ≤ b) : ∑ j ∈ Ico a b, val (k j) = P b - P a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have := P_mono hab
    rw [sum_Ico_succ_top hab, ih, P_succ]; omega

lemma lbar_band {I : Finset ℕ} {L J : ℕ} (c : Cells I L) (hJ : 0 < J) {i : ℕ}
    (hlen : c.lo i + J ≤ c.hi i) :
    (4 / 3 - 1 / J : ℝ) ≤ lbar c i ∧ lbar c i ≤ 5 / 3 + 1 / J := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, c.hi i = c.lo i + ℓ := ⟨c.hi i - c.lo i, by omega⟩
  have hJℓ : J ≤ ℓ := by omega
  have hb := mean_band (c.lo i) ℓ
  rw [RO.valsum_seg (Nat.le_add_right _ _), ← sum_val_Ico (Nat.le_add_right _ _)] at hb
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hJ.trans_le hJℓ
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have h1 : (1 : ℝ) ≤ ℓ / J := by rw [le_div_iff₀ hJ0, one_mul]; exact_mod_cast hJℓ
  unfold lbar
  rw [hℓ, Nat.add_sub_cancel_left]
  set S := ∑ j ∈ Ico (c.lo i) (c.lo i + ℓ), val (k j) with hS
  have e : ∑ j ∈ Ico (c.lo i) (c.lo i + ℓ), (val (k j) : ℝ) = (S : ℝ) := by rw [hS]; push_cast; rfl
  rw [e]
  have b1 : (4 : ℝ) * ℓ ≤ 3 * S + 2 := by exact_mod_cast hb.1
  have b2 : (3 : ℝ) * S ≤ 5 * ℓ + 2 := by exact_mod_cast hb.2
  have e2 : 1 / (J : ℝ) * ℓ = ℓ / J := by ring
  constructor
  · rw [le_div_iff₀ hℓ0, sub_mul, e2]; linarith
  · rw [div_le_iff₀ hℓ0, add_mul, e2]; linarith

/-- The tilt bound on the band widened by `1/J` tends to `tau0`. -/
lemma exists_J {ε : ℝ} (hε : 0 < ε) : ∃ J : ℕ, 0 < J ∧ (0 : ℝ) < 4 / 3 - 1 / J ∧
    (√(5 / 3 + 1 / J : ℝ) - √(4 / 3 - 1 / J)) / (√(5 / 3 + 1 / J) + √(4 / 3 - 1 / J)) ≤
      tau0 + ε := by
  have hf : ContinuousAt (fun x : ℝ =>
      (√(5 / 3 + x) - √(4 / 3 - x)) / (√(5 / 3 + x) + √(4 / 3 - x))) 0 := by
    have c1 : Continuous fun x : ℝ => √(5 / 3 + x) := Real.continuous_sqrt.comp (by fun_prop)
    have c2 : Continuous fun x : ℝ => √(4 / 3 - x) := Real.continuous_sqrt.comp (by fun_prop)
    have h0 : 0 < √(5 / 3 + 0 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have h1 : 0 ≤ √(4 / 3 - 0 : ℝ) := Real.sqrt_nonneg _
    exact (c1.sub c2).continuousAt.div (c1.add c2).continuousAt (ne_of_gt (by linarith))
  have ht : Tendsto (fun J : ℕ => (1 : ℝ) / J) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h1 := hf.tendsto.comp ht
  have e0 : (√(5 / 3 + 0 : ℝ) - √(4 / 3 - 0)) / (√(5 / 3 + 0) + √(4 / 3 - 0)) = tau0 := by
    rw [add_zero, sub_zero, tau_band.2, tau0]
  rw [e0] at h1
  have h2 := h1.eventually (gt_mem_nhds (show tau0 < tau0 + ε by linarith))
  have h3 := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨J, a1, a2, a3⟩ := (h2.and (h3.and (eventually_gt_atTop 0))).exists
  exact ⟨J, a3, by linarith, a1.le⟩

/-- **The cell step on a row.** -/
lemma tilt_row {I : Finset ℕ} {L J : ℕ} (c : Cells I L) (hJ : 0 < J)
    (hJ1 : (0 : ℝ) < 4 / 3 - 1 / J) (hlen : ∀ i ∈ I, c.lo i + J ≤ c.hi i) (hI : 0 < I.card)
    (G : ℕ → ℝ) (hG : ∀ i ∈ I, G i = G (c.lo i)) (h01 : ∀ i ∈ I, 0 ≤ G i ∧ G i ≤ 1) :
    (∑ i ∈ I, G i) / I.card - (∑ i ∈ I, (val (k i) : ℝ) * G i) / ∑ i ∈ I, (val (k i) : ℝ) ≤
      (√(5 / 3 + 1 / J : ℝ) - √(4 / 3 - 1 / J)) / (√(5 / 3 + 1 / J) + √(4 / 3 - 1 / J)) := by
  have hc : (0 : ℝ) < I.card := by exact_mod_cast hI
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hpos : (0 : ℝ) < 1 / J := by positivity
  have h := tilt_le I (fun _ => 1 / (I.card : ℝ)) (lbar c) G hJ1
    (show (4 / 3 - 1 / J : ℝ) < 5 / 3 + 1 / J by linarith) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul]; field_simp) (fun i hi => lbar_band c hJ (hlen i hi)) h01
  have e1 : ∑ i ∈ I, 1 / (I.card : ℝ) * lbar c i * G i =
      1 / (I.card : ℝ) * ∑ i ∈ I, (val (k i) : ℝ) * G i := by
    rw [← sum_lbar c G hG, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ I, 1 / (I.card : ℝ) * lbar c i =
      1 / (I.card : ℝ) * ∑ i ∈ I, (val (k i) : ℝ) := by
    have := sum_lbar c (fun _ => 1) fun _ _ => rfl
    simp only [mul_one] at this
    rw [← this, mul_sum]
  rw [e1, e2, mul_div_mul_left _ _ (by positivity), ← mul_sum, one_div_mul_eq_div] at h
  exact h

/-! ### (13) -/

/-- Cost of a cell partition at age `M`. -/
noncomputable def eC {I : Finset ℕ} {L : ℕ} (c : Cells I L) (M : ℕ) : ℝ :=
  ∑ i ∈ I, ∑ O, (Y D I (fun j => (phs M j, cellTag c j)) M i O - Y D I (phs M) M i O) ^ 2

lemma N_mono_succ (g : ℕ) : (N g : ℝ) ≤ N (g + 1) := by
  rw [← sum_val_row g, ← card_row, card_eq_sum_ones]
  push_cast
  exact sum_le_sum fun i _ => by cases k i <;> simp [val]

lemma row_eq_add (g : ℕ) : row g = Ico (u g) (u g + N g) := by
  have := u_le_succ g
  rw [row, N, Nat.add_sub_cancel' this]

/-- **(13) on K**, one generation and one age, with every error term explicit. -/
theorem pair_ineq (hom : Omitted n) {g k : ℕ} (hk : k ≤ g) (M : ℕ) {δ : ℝ} (hδ : 0 < δ) {L J : ℕ}
    (c : Cells (row g) L) (hJ : 0 < J) (hJ1 : (0 : ℝ) < 4 / 3 - 1 / J)
    (hlen : ∀ i ∈ row g, c.lo i + J ≤ c.hi i)
    (hJ2 : (√(5 / 3 + 1 / J : ℝ) - √(4 / 3 - 1 / J)) / (√(5 / 3 + 1 / J) + √(4 / 3 - 1 / J)) ≤
      tau0 + δ) :
    (Rgm g (M + 1) k : ℝ) + Rgm (g + 1) (M + 1) k ≤ 1 + tau0 + 5 * δ +
      (3 * (eC D c (M + 1) / N g) / δ + (eV D g M / N (g + 1)) / δ +
        6 * (M + 2) * (eB D g k (M + 1) hk / N g + eB D (g + 1) k M (by omega) / N (g + 1))) := by
  have hn : (0 : ℝ) < N g := by exact_mod_cast N_pos g
  have hn' : (0 : ℝ) < N (g + 1) := by exact_mod_cast N_pos (g + 1)
  have hnn := N_mono_succ g
  rw [Rgm_eq_rc hk, Rgm_eq_rc (show k ≤ g + 1 by omega)]
  have h1 := rowsum_g D hom hk (M + 1)
  have h2 := rowsum_g1 D hom (show k ≤ g + 1 by omega) M
  have h3 := vert_low D hom g M hδ
  push_cast at h1
  rw [show (M : ℝ) + 1 + 1 = M + 2 by ring] at h1
  rw [sum_sub_distrib, sum_const, card_row, nsmul_eq_mul, mul_one] at h2
  -- the cell-constant version of `θ`
  set G : ℕ → ℝ := fun i =>
    ∑ O ∈ low D, Y D (row g) (fun j => (phs (M + 1) j, cellTag c j)) (M + 1) i O ^ 2 with hGdef
  have hG : ∀ i ∈ row g, G i = G (c.lo i) := fun i hi =>
    sum_congr rfl fun O _ => by rw [Y_cell D c (M + 1) hi O]
  have hG01 : ∀ i ∈ row g, 0 ≤ G i ∧ G i ≤ 1 := fun i hi =>
    ⟨sum_nonneg fun _ _ => sq_nonneg _, (sum_le_univ_sum_of_nonneg fun O => sq_nonneg _).trans
      (Y_unit D hom (row g) _ (M + 1) hi).le⟩
  have h4 := (tilt_row c hJ hJ1 hlen (by rw [card_row]; exact N_pos g) G hG hG01).trans hJ2
  rw [card_row, sum_val_row] at h4
  have hd : ∀ i ∈ row g, |G i - th D (row g) (M + 1) i| ≤ δ + (∑ O,
      (Y D (row g) (fun j => (phs (M + 1) j, cellTag c j)) (M + 1) i O -
        Y D (row g) (phs (M + 1)) (M + 1) i O) ^ 2) / δ := fun i hi =>
    mass_close (low D) _ _ (Y_unit D hom _ _ _ hi) (Y_unit D hom _ _ _ hi) hδ
  have hs : ∑ i ∈ row g, (δ + (∑ O,
      (Y D (row g) (fun j => (phs (M + 1) j, cellTag c j)) (M + 1) i O -
        Y D (row g) (phs (M + 1)) (M + 1) i O) ^ 2) / δ) = δ * N g + eC D c (M + 1) / δ := by
    rw [sum_add_distrib, sum_const, card_row, nsmul_eq_mul, ← sum_div, eC, mul_comm]
  have h5 : ∑ i ∈ row g, th D (row g) (M + 1) i ≤
      ∑ i ∈ row g, G i + (δ * N g + eC D c (M + 1) / δ) := by
    rw [← hs, ← sum_add_distrib]
    exact sum_le_sum fun i hi => by have := (abs_le.1 (hd i hi)).1; linarith
  have h6 : ∑ i ∈ row g, (val (Kol.k i) : ℝ) * G i ≤
      ∑ i ∈ row g, (val (Kol.k i) : ℝ) * th D (row g) (M + 1) i +
        2 * (δ * N g + eC D c (M + 1) / δ) := by
    rw [← hs, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have a1 := (abs_le.1 (hd i hi)).2
    have a2 := (abs_nonneg _).trans (hd i hi)
    have a3 : ((val (Kol.k i) : ℕ) : ℝ) ≤ 2 := by exact_mod_cast val_le_two (Kol.k i)
    have a4 : (0 : ℝ) ≤ val (Kol.k i) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left a1 a4, mul_le_mul_of_nonneg_right a3 a2]
  have hC0 : 0 ≤ eC D c (M + 1) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  set A := ∑ i ∈ row g, G i
  set B := ∑ i ∈ row g, (val (Kol.k i) : ℝ) * G i
  set ec := eC D c (M + 1)
  set ev := eV D g M
  set b1 := eB D g k (M + 1) hk
  set b2 := eB D (g + 1) k M (by omega)
  set n1 := (N g : ℝ)
  set n2 := (N (g + 1) : ℝ)
  -- row `g`
  have r1 : (∑ i ∈ row g, rc g (M + 1) k i) / n1 ≤
      A / n1 + δ + ec / n1 / δ + 6 * (M + 2) * (b1 / n1) := by
    rw [div_le_iff₀ hn]
    have e : (A / n1 + δ + ec / n1 / δ + 6 * (M + 2) * (b1 / n1)) * n1 =
        A + δ * n1 + ec / δ + 6 * (M + 2) * b1 := by field_simp
    rw [e]; linarith
  -- row `g+1`
  have r2 : (∑ i ∈ row (g + 1), rc (g + 1) (M + 1) k i) / n2 ≤
      1 - B / n2 + 3 * δ + 2 * (ec / n1) / δ + ev / n2 / δ + 6 * (M + 2) * (b2 / n2) := by
    rw [div_le_iff₀ hn']
    have e : (1 - B / n2 + 3 * δ + 2 * (ec / n1) / δ + ev / n2 / δ + 6 * (M + 2) * (b2 / n2)) * n2 =
        n2 - B + 3 * δ * n2 + 2 * (ec / δ) * (n2 / n1) + ev / δ + 6 * (M + 2) * b2 := by field_simp
    rw [e]
    have q1 : 1 ≤ n2 / n1 := by rw [le_div_iff₀ hn, one_mul]; exact hnn
    have q2 : 0 ≤ ec / δ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left q1 q2, mul_le_mul_of_nonneg_left hnn hδ.le]
  have e3 : 3 * (ec / n1) / δ = ec / n1 / δ + 2 * (ec / n1) / δ := by ring
  rw [e3, mul_add (6 * ((M : ℝ) + 2))]
  linarith

lemma N_step (g : ℕ) (h : 3 ≤ N g) : N g + 1 ≤ N (g + 1) := by
  have h1 := (mean_band (u g) (N g)).1
  rw [RO.valsum_seg (Nat.le_add_right _ _)] at h1
  have h2 : u g + N g = u (g + 1) := by have := u_le_succ g; unfold N; omega
  rw [h2, ← u_succ (g + 1), ← u_succ g] at h1
  change 4 * N g ≤ 3 * N (g + 1) + 2 at h1
  omega

lemma N_ge (g : ℕ) : g + 3 ≤ N (g + 3) := by
  induction g with
  | zero => decide
  | succ g ih => have := N_step (g + 3) (by omega); rw [show g + 1 + 3 = g + 3 + 1 by ring]; omega

/-- **(13) on K, uniform form.** An omitted anchor gives the pair bound at every block depth. -/
theorem pairBoundU (hom : Omitted n) (k : ℕ) : PairBoundU k := by
  obtain ⟨D⟩ := nonempty_phiD n
  refine ⟨fun m => Rgm_bdd m k, fun ε hε => ?_⟩
  set δ := ε / 5 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨J, hJ, hJ1, hJ2⟩ := exists_J hδ
  obtain ⟨K1, hK1, h1⟩ := cell_cost D hom (2 * J)
  obtain ⟨K2, hK2, h2⟩ := cell_cost D hom (2 ^ k)
  obtain ⟨K3, hK3, h3⟩ := vert_cost D hom
  refine ⟨3 * K1 / δ + K3 / δ + 6 * (K2 + K2), ?_⟩
  filter_upwards [eventually_ge_atTop (k + J + 3)] with g hg T
  have hk : k ≤ g := by omega
  have hNJ : J ≤ N g := by
    obtain ⟨t, rfl⟩ : ∃ t, g = t + 3 := ⟨g - 3, by omega⟩
    have := N_ge t; omega
  have hn : (0 : ℝ) < N g := by exact_mod_cast N_pos g
  have hn' : (0 : ℝ) < N (g + 1) := by exact_mod_cast N_pos (g + 1)
  obtain ⟨c, hlen⟩ : ∃ c : Cells (row g) (2 * J), ∀ i ∈ row g, c.lo i + J ≤ c.hi i := by
    rw [row_eq_add]; exact ⟨longCells _ _ J hJ hNJ, fun i _ => longCells_len hJ hNJ⟩
  -- the four total costs
  have s1 : ∑ m ∈ range T, eC D c (m + 1) ≤ K1 * N g := by
    have h := h1 (row g) c (T + 1)
    rw [card_row, sum_range_succ'] at h
    exact (le_add_of_nonneg_right
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans h
  have s2 : ∑ m ∈ range T, eB D g k (m + 1) hk ≤ K2 * N g := by
    have h := h2 (row g) (blockCells g k hk) (T + 1)
    rw [card_row, sum_range_succ'] at h
    exact (le_add_of_nonneg_right
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans h
  have s3 : ∑ m ∈ range T, eB D (g + 1) k m (by omega) ≤ K2 * N (g + 1) := by
    have h := h2 (row (g + 1)) (blockCells (g + 1) k (by omega)) T
    rw [card_row] at h; exact h
  have s4 : ∑ m ∈ range T, eV D g m ≤ K3 * N (g + 1) := by
    have h := h3 (u g) (u (g + 1)) (u_le_succ g) T
    rw [← row_succ_eq, card_row] at h; exact h
  have hC0 : ∀ m, 0 ≤ eC D c m := fun _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hV0 : ∀ m, 0 ≤ eV D g m := fun _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have key : ∀ m : ℕ, max 0 ((Rgm g (m + 1) k : ℝ) + Rgm (g + 1) (m + 1) k - 1 - tau0 - ε) /
      (m + 2) ≤ 3 * (eC D c (m + 1) / N g) / δ + (eV D g m / N (g + 1)) / δ +
        6 * (eB D g k (m + 1) hk / N g + eB D (g + 1) k m (by omega) / N (g + 1)) := by
    intro m
    have h := pair_ineq D hom hk m hδ c hJ hJ1 hlen hJ2
    have hm : (0 : ℝ) < m + 2 := by positivity
    have a1 : 0 ≤ 3 * (eC D c (m + 1) / N g) / δ := by have := hC0 (m + 1); positivity
    have a2 : 0 ≤ (eV D g m / N (g + 1)) / δ := by have := hV0 m; positivity
    have a3 : 0 ≤ eB D g k (m + 1) hk / N g + eB D (g + 1) k m (by omega) / N (g + 1) := by
      have := eB_nonneg D g k (m + 1) hk
      have := eB_nonneg D (g + 1) k m (by omega)
      positivity
    have hm1 : (1 : ℝ) ≤ m + 2 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith
    rw [div_le_iff₀ hm]
    refine max_le (by positivity) ?_
    have e5 : 5 * δ = ε := by rw [hδdef]; ring
    rw [e5] at h
    nlinarith [mul_le_mul_of_nonneg_left hm1 a1, mul_le_mul_of_nonneg_left hm1 a2]
  refine (sum_le_sum fun m _ => key m).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← mul_sum, ← mul_sum, sum_add_distrib,
    ← sum_div, ← sum_div, ← sum_div, ← sum_div]
  have t1 := (div_le_iff₀ hn).2 s1
  have t2 := (div_le_iff₀ hn).2 s2
  have t3 := (div_le_iff₀ hn').2 s3
  have t4 := (div_le_iff₀ hn').2 s4
  gcongr

/-! ### The unconditional targets -/

/-- **`RawScore → Dekking`**, no hypothesis left. -/
theorem dekking_of_rawScore' (hS : RawScore) : Dekking :=
  dekking_of_rawScore (fun _ hh k => pairBoundU hh k) hS

/-- **Unconditional: the trace test (10′) proves Dekking.** -/
theorem dekking_of_traceTest (hT : TraceTest10') : Dekking :=
  dekking_of_traceTest10' (fun _ hh k => pairBoundU hh k) hT

end Kol.Dek
