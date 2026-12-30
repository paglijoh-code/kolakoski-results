/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.KeaneFlip

/-!
# Switches after independent parent flips: the displayed forms of Theorem 12

`results/measures/keane-criteria`, Section 3. The basic objects `EV r d = N_r V_{r,d}`,
`Fk r d k = F_{r,d,k}` and `qrd r d = q_{r,d}` are those of `KolakoskiCore/KeaneFlip.lean`.
-/

namespace Kol
namespace Kc

open Finset Filter Topology Kol.Keane

/-- The squared mean energy `V_{r,d}`. -/
def Vr (r d : ℕ) : ℚ := EV r d / N r

lemma Nq (r : ℕ) : (0 : ℚ) < N r := by exact_mod_cast N_pos r

lemma Vr_nonneg (r d : ℕ) : 0 ≤ Vr r d := div_nonneg (EV_nonneg r d) (Nq r).le

/-- `V` is nonincreasing in the age. -/
theorem Vr_anti {r d d' : ℕ} (h : d ≤ d') (h' : d' ≤ r) : Vr r d' ≤ Vr r d :=
  div_le_div_of_nonneg_right (EV_anti h h') (Nq r).le

lemma Vr_le_one {r d : ℕ} (h : d ≤ r) : Vr r d ≤ 1 := by
  rw [Vr, div_le_one (Nq r)]; exact EV_le_N h

/-- (3.3), second half. -/
theorem three_three {r d k : ℕ} (hd : 1 ≤ d) (hk : d + k ≤ r) :
    Vr r (d + k) ≤ (1 - Fk r d k / 2) * Vr r d := by
  have h := F_mul_EV_le hd hk
  unfold Vr
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nq r).le
  linarith

/-- `F ≤ 2`, so the factors in (3.3) are nonnegative; in fact `F ≤ q ≤ 1`. -/
lemma Fk_le_two {r d k : ℕ} (hd : 1 ≤ d) (hk : d + k ≤ r) : Fk r d k ≤ 2 := by
  rcases (EV_nonneg r d).lt_or_eq with h | h
  · have h1 := F_mul_EV_le hd hk
    have h2 := EV_nonneg r (d + k)
    by_contra hc
    have : 2 * EV r d < Fk r d k * EV r d := mul_lt_mul_of_pos_right (not_le.1 hc) h
    linarith
  · rw [Fk, ← h, div_zero]; norm_num

/-! ### The signs at larger parents -/

lemma parent_add (k l x : ℕ) : parent (k + l) x = parent l (parent k x) := by
  refine parent_eq ?_ ?_
  · rw [Function.iterate_add_apply]
    exact ((Piter_strictMono_sr k).monotone (parent_spec l _)).trans (parent_spec k x)
  · rw [Function.iterate_add_apply]
    exact (lt_parent_succ k x).trans_le
      ((Piter_strictMono_sr k).monotone (Nat.succ_le_of_lt (lt_parent_succ l _)))

lemma ofs_add (n k l x : ℕ) :
    ofs n (k + l) x = xor (ofs n k x) (ofs (n + k) l (parent k x)) := by
  have h1 := hb_split n k x
  have h2 := hb_split (n + k) l (parent k x)
  have h3 := hb_split n (k + l) x
  rw [parent_add, ← add_assoc] at h3
  rw [h2] at h1
  rw [h1] at h3
  revert h3
  generalize hb (n + k + l) (parent l (parent k x)) = a
  generalize ofs n k x = b
  generalize ofs (n + k) l (parent k x) = c
  generalize ofs n (k + l) x = e
  revert a b c e; decide

/-- **`F_{r,d,k}` is nondecreasing in `k`.** -/
theorem Fk_mono {r d k l : ℕ} (hd : 1 ≤ d) (h : d + (k + l) ≤ r) :
    Fk r d k ≤ Fk r d (k + l) := by
  refine div_le_div_of_nonneg_right ?_ (EV_nonneg r d)
  obtain ⟨n, q, rfl, rfl⟩ := split_rd hd h
  have e2 : q + (k + l) + (n + 1) - (n + 1) = q + l + k := by omega
  have e1 : q + (k + l) + (n + 1) - (n + 1) - k = q + l := by omega
  refine Finset.le_inf' _ _ fun S _ => ?_
  set S' := (row (q + l)).filter fun A => xor (decide (parent l A ∈ S)) (ofs (n + k) l A) = true
    with hS'
  refine (FW_le (S := S') (by rw [e1]; exact Finset.filter_subset _ _)).trans (le_of_eq ?_)
  rw [e2, show n + 1 - 1 = n from rfl]
  unfold cost
  congr 1
  refine Finset.filter_congr fun e he => ?_
  obtain ⟨h1, h2, -⟩ := mem_redges.1 he
  have key : ∀ x ∈ row (q + l + k), guess n k S' x = guess n (k + l) S x := by
    intro x hx
    rw [guess, guess, ofs_add, parent_add]
    have : decide (parent k x ∈ S') = xor (decide (parent l (parent k x) ∈ S))
        (ofs (n + k) l (parent k x)) := by
      rw [hS']
      simp only [Finset.mem_filter, parent_mem_row hx, true_and, Bool.decide_eq_true]
    rw [this]
    generalize decide (parent l (parent k x) ∈ S) = a
    generalize ofs n k x = b
    generalize ofs (n + k) l (parent k x) = c
    revert a b c; decide
  rw [key _ h1, key _ h2]

/-- **`F_{r,d,r−d} = q_{r,d}`**: a single parent carries no sign information. -/
theorem Fk_top {r d : ℕ} (hd : 1 ≤ d) (h : d ≤ r) : Fk r d (r - d) = qrd r d := by
  refine le_antisymm (F_le_q hd (by omega)) ?_
  refine div_le_div_of_nonneg_right ?_ (EV_nonneg r d)
  obtain ⟨n, q, rfl, hq⟩ := split_rd (r := r) (k := r - d) hd (by omega)
  obtain rfl : q = 0 := by omega
  generalize r - (n + 1) = k at *
  subst hq
  have e2 : 0 + k + (n + 1) - (n + 1) = 0 + k := by omega
  refine Finset.le_inf' _ _ fun S _ => ?_
  unfold ES
  rw [e2, show n + 1 - 1 = n from rfl, sw_sum, ← cost_true]
  unfold cost
  refine le_of_eq ?_
  congr 1
  refine Finset.filter_congr fun e he => ?_
  obtain ⟨h1, h2, -⟩ := mem_redges.1 he
  have one : ∀ x ∈ row (0 + k), parent k x = u 0 := by
    intro x hx
    have := parent_mem_row hx
    simp only [row, Finset.mem_Ico] at this
    have h1 : u (0 + 1) = 3 := by decide
    have h0 : u 0 = 2 := rfl
    omega
  simp only [guess, one _ h1, one _ h2]
  generalize decide (u 0 ∈ S) = a
  generalize decide (u 0 ∈ (row 0).filter fun A => hb (n + k) A = true) = a'
  generalize ofs n k e.1 = b
  generalize ofs n k e.2 = c
  revert a a' b c; decide

/-! ### (3.4): packings with varying `k` -/

/-- A packing of disjoint integer intervals `[d, d+k) ⊆ [1, H)`, listed from left to right,
starting at or after `a`. -/
def Pack (H : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | a, [] => a ≤ H
  | a, e :: l => a ≤ e.1 ∧ 1 ≤ e.2 ∧ Pack H (e.1 + e.2) l

/-- The weight of a packing. -/
def packSum (r : ℕ) (l : List (ℕ × ℕ)) : ℚ := (l.map fun e => Fk r e.1 e.2).sum

lemma Pack.le {H : ℕ} : ∀ {l : List (ℕ × ℕ)} {a : ℕ}, Pack H a l → a ≤ H
  | [], _, h => h
  | _ :: _, _, h => by have := Pack.le h.2.2; have := h.1; omega

lemma pack_bound {r H : ℕ} (hH : H ≤ r) : ∀ (l : List (ℕ × ℕ)) (a : ℕ), 1 ≤ a → Pack H a l →
    (Vr r H : ℝ) ≤ Real.exp (-(packSum r l : ℝ) / 2) * Vr r a
  | [], a, _, h => by
    have : (Vr r H : ℝ) ≤ Vr r a := by exact_mod_cast Vr_anti h hH
    simpa [packSum] using this
  | e :: l, a, ha, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have h4 := h3.le
    have ih := pack_bound hH l (e.1 + e.2) (by omega) h3
    have h5 : (Vr r (e.1 + e.2) : ℝ) ≤ (1 - (Fk r e.1 e.2 : ℝ) / 2) * Vr r e.1 := by
      exact_mod_cast three_three (r := r) (d := e.1) (k := e.2) (by omega) (by omega)
    have h6 : (Vr r e.1 : ℝ) ≤ Vr r a := by exact_mod_cast Vr_anti h1 (by omega)
    have h7 : (0 : ℝ) ≤ Vr r e.1 := by exact_mod_cast Vr_nonneg r e.1
    have h8 : 1 - (Fk r e.1 e.2 : ℝ) / 2 ≤ Real.exp (-(Fk r e.1 e.2 : ℝ) / 2) := by
      have := Real.add_one_le_exp (-(Fk r e.1 e.2 : ℝ) / 2); linarith
    have h9 : (packSum r (e :: l) : ℝ) = Fk r e.1 e.2 + packSum r l := by
      simp [packSum]
    rw [h9, show -((Fk r e.1 e.2 : ℝ) + packSum r l) / 2
      = -(packSum r l : ℝ) / 2 + -(Fk r e.1 e.2 : ℝ) / 2 by ring, Real.exp_add, mul_assoc]
    refine ih.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact h5.trans ((mul_le_mul_of_nonneg_right h8 h7).trans
      (mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le))

/-- (3.1): the discrepancy of an initial segment of the row, from the energy at age `d`. -/
theorem three_one {r d j : ℕ} (hd : d ≤ r) (hj : j ≤ N r) :
    |(Kol.d (seg (u r) (u r + j)) : ℝ)| / N r ≤ √(Vr r d : ℝ) + 2 ^ d / N r := by
  have hN : (0 : ℝ) < N r := by exact_mod_cast N_pos r
  have h := prefix_bound d (r - d) j (by rw [Nat.sub_add_cancel hd]; exact hj)
  rw [Nat.sub_add_cancel hd] at h
  have h' : (max (|(Kol.d (seg (u r) (u r + j)) : ℝ)| - 2 ^ d) 0) ^ 2
      ≤ (N r : ℝ) ^ 2 * (Vr r d : ℝ) := by
    have e : (N r : ℚ) * Ent d (r - d) = (N r : ℚ) ^ 2 * Vr r d := by
      rw [Vr, EV]; field_simp
    rw [e] at h
    exact_mod_cast h
  have h2 : |(Kol.d (seg (u r) (u r + j)) : ℝ)| - 2 ^ d ≤ N r * √(Vr r d : ℝ) := by
    refine (le_max_left _ (0:ℝ)).trans ?_
    rw [← Real.sqrt_sq hN.le, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le h'
  rw [div_le_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne']
  linarith

/-- **(3.4).** For every packing of disjoint intervals `[d, d+k) ⊆ [1, H_r)` with total weight `B`:
the normalized discrepancy of every initial part of the row is at most
`2^{H_r}/N_r + exp(−B/4)`. -/
theorem three_four {r j : ℕ} (hr : 4 ≤ r) (hj : j ≤ N r) {l : List (ℕ × ℕ)}
    (hl : Pack (r / 4) 1 l) :
    |(Kol.d (seg (u r) (u r + j)) : ℝ)| / N r
      ≤ 2 ^ (r / 4) / N r + Real.exp (-(packSum r l : ℝ) / 4) := by
  have hH : r / 4 ≤ r := Nat.div_le_self _ _
  refine (three_one hH hj).trans ?_
  rw [add_comm]
  refine add_le_add_right ?_ _
  have h1 := pack_bound hH l 1 le_rfl hl
  have h2 : (Vr r 1 : ℝ) ≤ 1 := by exact_mod_cast Vr_le_one (r := r) (d := 1) (by omega)
  refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, h1.trans ?_⟩
  rw [← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_one]; congr 1; push_cast; ring

/-! ### (3.5) and its liminf form -/

/-- **(3.5).** -/
theorem three_five {k : ℕ} (hk : 1 ≤ k)
    (h : Tendsto (fun r => ∑ d ∈ Icc 1 (r / 4 - k), (Fk r d k : ℝ)) atTop atTop) : KeaneProp := by
  refine keane_of_flipRobust hk ?_
  unfold FlipRobustDiverges Fsum
  simpa only [Rat.cast_sum] using h

/-- A lower bound by partial sums of `liminf`s: divergence of `Σ_d liminf_r G_{r,d}` gives
divergence of the finite sums. -/
theorem sum_liminf {G : ℕ → ℕ → ℝ} {k : ℕ} (h0 : ∀ r d, 0 ≤ G r d)
    (h : Tendsto (fun D => ∑ d ∈ Icc 1 D, liminf (fun r => G r d) atTop) atTop atTop) :
    Tendsto (fun r => ∑ d ∈ Icc 1 (r / 4 - k), G r d) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨D, hD⟩ := (tendsto_atTop.1 h (b + 1)).exists
  have ev : ∀ d ∈ Icc 1 D, ∀ᶠ r in atTop,
      liminf (fun r => G r d) atTop - 1 / (D + 1) < G r d := by
    intro d hd
    refine eventually_lt_of_lt_liminf (sub_lt_self _ (by positivity)) ?_
    exact isBoundedUnder_of ⟨0, fun r => h0 r d⟩
  filter_upwards [(Finset.eventually_all _).2 ev, eventually_ge_atTop (4 * (D + k))] with r h1 h2
  have h3 : Icc 1 D ⊆ Icc 1 (r / 4 - k) := Finset.Icc_subset_Icc le_rfl (by omega)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg h3 fun d _ _ => h0 r d)
  have h4 := Finset.sum_le_sum fun d hd => (h1 d hd).le
  rw [Finset.sum_sub_distrib] at h4
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h4
  have h5 : (D : ℝ) * (1 / (D + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  linarith

/-- **`Σ_d liminf_r F_{r,d,k} = ∞` suffices.** -/
theorem three_five_liminf {k : ℕ} (hk : 1 ≤ k)
    (h : Tendsto (fun D => ∑ d ∈ Icc 1 D, liminf (fun r => (Fk r d k : ℝ)) atTop) atTop atTop) :
    KeaneProp :=
  three_five hk (sum_liminf (fun r d => by exact_mod_cast Fk_nonneg r d k) h)

end Kc
end Kol
