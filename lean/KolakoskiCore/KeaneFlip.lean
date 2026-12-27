/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.KeanePsi

/-!
# Flip-robust switches `⇒ Keane`

Public note `results/measures/keane-criteria`, §3, Theorem 12. The hypothesis is (3.5): for fixed
`k`, `Σ_{1 ≤ d ≤ ⌊r/4⌋ − k} F_{r,d,k} → ∞`. The numbers (8), (9), (10) below stand for (3.2), the
second part of (3.3), and (3.4).

Indexing as in `SwitchRate.lean`: age `d = n + 1`, occurrences are the cuts `x ∈ row s`,
`s = r − d`, of depth-`n` type `keyK n x`; their `(d+k)`-parents are the cuts of
`row q`, `q = s − k`, through `parent k`. Everything is finite; no measure theory.

* `ofs n k x`: the parity of the offset of `P^n x` inside the parent's `P^{n+k}`-interval
  (the note's `σ_i`); `hb_split`: `hidden phase = parent phase xor offset` (`z_i = a_A σ_i`).
* `redges s n`: all consecutive returns to a type in `row s` (not only switched ones).
* `cost s n k S`: the weight of the returns violated by the parent signs `g_A = [A ∈ S]`
  (violated iff `g_A σ_i ≠ g_B σ_j`, i.e. `g_A ≠ τ g_B`); `FW r d k`: its minimum over all
  `S ⊆ row q`; `Fk r d k = FW / (N_r V_{r,d})` is the note's `F_{r,d,k}` (8).
* `F_le_q`: `F_{r,d,k} ≤ q_{r,d}` (take `g = a`).
* `F_mul_EV_le`: `F_{r,d,k} · N_r V_{r,d} ≤ 2 N_r (V_{r,d} − V_{r,d+k})` (9).
* `window_bound`, `keane_of_window`: for any scores `F ≥ 0` satisfying (9),
  `(Σ_{1 ≤ d ≤ ⌊r/4⌋ − k} F_{r,d}) · (|#2(J) − #1(J)| − 2^{⌊r/4⌋})_+² ≤ 2k N_r²` for every
  initial part `J` of `I_r`, and divergence of the plain sum gives Keane.
* `keane_of_flipRobust : FlipRobustDiverges k → Keane` for each `k ≥ 1`.

The note's (10) (`exp(−B_r/4)` through a packing) is a sharper form; the plain-sum target only
needs the telescope `Σ_d (V_d − V_{d+k}) ≤ k V_1`, which is what is proved here.
-/

namespace Kol
namespace Keane

open Finset Filter Topology

/-- `σ_i`: parity of the offset of the `n`-image of `x` inside its `k`-parent's
`(n+k)`-interval. -/
def ofs (n k x : ℕ) : Bool := (P^[n] x - P^[n + k] (parent k x)).bodd

/-- All consecutive returns to a depth-`n` type among the cuts of `row s`. -/
def redges (s n : ℕ) : Finset (ℕ × ℕ) :=
  (row s ×ˢ row s).filter fun e => IsNext s n e.1 e.2

/-- The phase predicted at `x` by the parent signs `g_A = [A ∈ S]`: `g_{A(x)} σ_x`. -/
def guess (n k : ℕ) (S : Finset ℕ) (x : ℕ) : Bool := xor (decide (parent k x ∈ S)) (ofs n k x)

/-- Weight of the returns violated by the parent signs `S` (unnormalized `(8)`). -/
def cost (s n k : ℕ) (S : Finset ℕ) : ℚ :=
  ∑ e ∈ (redges s n).filter (fun e => guess n k S e.1 ≠ guess n k S e.2), tQ (n + 1) e.1

/-- `N_r V_{r,d} F_{r,d,k}`: the minimum violated weight over all parent signs. -/
def FW (r d k : ℕ) : ℚ :=
  ((row (r - d - k)).powerset).inf' ⟨∅, Finset.empty_mem_powerset _⟩ (cost (r - d) (d - 1) k)

/-- `F_{r,d,k}` of (8) (`0` when `V_{r,d} = 0`). -/
def Fk (r d k : ℕ) : ℚ := FW r d k / EV r d

/-- `Σ_{1 ≤ d ≤ ⌊r/4⌋ − k} F_{r,d,k}`. -/
def Fsum (k r : ℕ) : ℚ := ∑ d ∈ Icc 1 (r / 4 - k), Fk r d k

/-- The flip-robust switch hypothesis (3.5) of keane-criteria at a fixed `k`. -/
def FlipRobustDiverges (k : ℕ) : Prop := Tendsto (fun r => (Fsum k r : ℝ)) atTop atTop

-- the phase split `z_i = a_A σ_i`
#guard (List.range 4).all fun n => (List.range 4).all fun k => (List.range 40).all fun x =>
  hb n x == xor (hb (n + k) (parent k x)) (ofs n k x)
-- (9): `F ≤ q` and `F · W ≤ 2 (W_d − W_{d+k})`, `r ≤ 7`
#guard (List.range 8).all fun r => (List.range (r + 1)).all fun d => (List.range r).all fun k =>
  !(1 ≤ d ∧ 1 ≤ k ∧ d + k ≤ r) || decide (Fk r d k ≤ qrd r d)
#guard (List.range 8).all fun r => (List.range (r + 1)).all fun d => (List.range r).all fun k =>
  !(1 ≤ d ∧ 1 ≤ k ∧ d + k ≤ r) || decide (FW r d k ≤ 2 * (EV r d - EV r (d + k)))
-- some values of `F_{r,d,k}` (rows up to `r = 7`)
#guard [Fk 6 1 1, Fk 7 1 1, Fk 7 2 1, Fk 7 1 2] == [4/11, 1/4, 0, 5/16]

/-! ### The phase split and the return edges -/

/-- `z_i = a_A σ_i`: the hidden phase of `x` is its parent's phase `xor` the offset parity. -/
lemma hb_split (n k x : ℕ) : hb n x = xor (hb (n + k) (parent k x)) (ofs n k x) := by
  have h1 : P^[n + k] (parent k x) = P^[n] (P^[k] (parent k x)) :=
    Function.iterate_add_apply P n k _
  have h2 : P^[n] (P^[k] (parent k x)) ≤ P^[n] x :=
    (Piter_strictMono_sr n).monotone (parent_spec k x)
  unfold hb ofs
  rw [h1]
  conv_lhs => rw [show P^[n] x = P^[n] (P^[k] (parent k x))
    + (P^[n] x - P^[n] (P^[k] (parent k x))) by omega]
  rw [Nat.bodd_add]

lemma edges_eq (s n : ℕ) : edges s n = (redges s n).filter fun e => hb n e.1 ≠ hb n e.2 := by
  ext e; simp [edges, redges, Finset.mem_filter, and_assoc]

lemma mem_redges {s n : ℕ} {e : ℕ × ℕ} : e ∈ redges s n ↔
    e.1 ∈ row s ∧ e.2 ∈ row s ∧ IsNext s n e.1 e.2 := by
  simp [redges, Finset.mem_product, and_assoc]

lemma rnext_le {s n : ℕ} {e : ℕ × ℕ} (he : e ∈ redges s n) {y : ℕ} (hy : y ∈ row s)
    (ht : keyK n y = keyK n e.1) (hlt : e.1 < y) : e.2 ≤ y := by
  obtain ⟨-, -, ⟨-, -, h⟩⟩ := mem_redges.1 he
  by_contra hc
  exact h y hy hlt (by omega) ht

lemma rnext_unique {s n : ℕ} {e e' : ℕ × ℕ} (he : e ∈ redges s n) (he' : e' ∈ redges s n)
    (h : e.1 = e'.1) : e = e' := by
  obtain ⟨-, h2, ⟨l1, t1, -⟩⟩ := mem_redges.1 he
  obtain ⟨-, h2', ⟨l1', t1', -⟩⟩ := mem_redges.1 he'
  have a := rnext_le he h2' (by rw [t1', h]) (by omega)
  have b := rnext_le he' h2 (by rw [t1, h]) (by omega)
  exact Prod.ext h (by omega)

lemma rprev_unique {s n : ℕ} {e e' : ℕ × ℕ} (he : e ∈ redges s n) (he' : e' ∈ redges s n)
    (h : e.2 = e'.2) : e = e' := by
  obtain ⟨h1, -, ⟨l1, t1, -⟩⟩ := mem_redges.1 he
  obtain ⟨h1', -, ⟨l1', t1', -⟩⟩ := mem_redges.1 he'
  rcases lt_trichotomy e.1 e'.1 with c | c | c
  · have := rnext_le he h1' (by rw [← t1', ← h, t1]) c; omega
  · exact rnext_unique he he' c
  · have := rnext_le he' h1 (by rw [← t1, h, t1']) c; omega

lemma cost_nonneg (s n k : ℕ) (S : Finset ℕ) : 0 ≤ cost s n k S :=
  Finset.sum_nonneg fun _ _ => tQ_nonneg _ _

lemma FW_nonneg (r d k : ℕ) : 0 ≤ FW r d k :=
  Finset.le_inf' _ _ fun S _ => cost_nonneg _ _ _ S

lemma FW_le {r d k : ℕ} {S : Finset ℕ} (hS : S ⊆ row (r - d - k)) :
    FW r d k ≤ cost (r - d) (d - 1) k S :=
  Finset.inf'_le _ (Finset.mem_powerset.2 hS)

lemma Fk_nonneg (r d k : ℕ) : 0 ≤ Fk r d k := div_nonneg (FW_nonneg r d k) (EV_nonneg r d)

lemma Fk_mul_le (r d k : ℕ) : Fk r d k * EV r d ≤ FW r d k := by
  unfold Fk
  rcases (EV_nonneg r d).lt_or_eq with h | h
  · rw [div_mul_cancel₀ _ h.ne']
  · rw [← h, mul_zero]; exact FW_nonneg r d k

/-- Write `d = n + 1`, `r = q + k + d`. -/
lemma split_rd {r d k : ℕ} (hd : 1 ≤ d) (hk : d + k ≤ r) :
    ∃ n q, d = n + 1 ∧ r = q + k + (n + 1) := ⟨d - 1, r - d - k, by omega, by omega⟩

/-! ### `F ≤ q` -/

/-- The true parent signs `g = a` violate exactly the switched returns. -/
lemma cost_true (n k q : ℕ) :
    cost (q + k) n k ((row q).filter fun A => hb (n + k) A)
      = ∑ e ∈ edges (q + k) n, tQ (n + 1) e.1 := by
  have hg : ∀ x ∈ row (q + k), guess n k ((row q).filter fun A => hb (n + k) A) x = hb n x := by
    intro x hx
    rw [guess, hb_split n k x]
    simp [Finset.mem_filter, parent_mem_row hx]
  unfold cost
  rw [edges_eq]
  congr 1
  refine Finset.filter_congr fun e he => ?_
  obtain ⟨h1, h2, -⟩ := mem_redges.1 he
  rw [hg _ h1, hg _ h2]

/-- **Theorem 2, first half of (9):** `F_{r,d,k} ≤ q_{r,d}`. -/
theorem F_le_q {r d k : ℕ} (hd : 1 ≤ d) (hk : d + k ≤ r) : Fk r d k ≤ qrd r d := by
  have hFW : FW r d k ≤ ES r d := by
    obtain ⟨n, q, rfl, rfl⟩ := split_rd hd hk
    have e1 : q + k + (n + 1) - (n + 1) - k = q := by omega
    have e2 : q + k + (n + 1) - (n + 1) = q + k := by omega
    have := FW_le (r := q + k + (n + 1)) (d := n + 1) (k := k)
      (S := (row q).filter fun A => hb (n + k) A) (by rw [e1]; exact Finset.filter_subset _ _)
    rw [e2, show n + 1 - 1 = n from rfl, cost_true] at this
    unfold ES
    rw [e2, show n + 1 - 1 = n from rfl, sw_sum]
    exact this
  exact div_le_div_of_nonneg_right hFW (EV_nonneg r d)

/-! ### `F · W ≤ 2 (W_d − W_{d+k})` -/

/-- `±1` for a phase. -/
def sg (b : Bool) : ℚ := if b then -1 else 1

lemma TD_succ_sg (n x : ℕ) :
    (TD (n + 1) x : ℚ) = sg (hb n x) * (d (Wty (keyK n x ++ [false])) : ℚ) := by
  rw [TD, keyK_snoc]
  cases hb n x
  · simp [sg]
  · rw [d_flip (keyK_ne_nil n x)]; simp [sg]

/-- The sign argument: if the predicted phases `z sign(b)` of two copies with charges
`±X` disagree, one copy has `y b ≤ 0`, so its loss `(y − b)²` is at least `X²`. -/
lemma viol_core (X cA cB : ℚ) (sx sy : Bool)
    (h : xor sx (decide (cA < 0)) ≠ xor sy (decide (cB < 0))) :
    X ^ 2 ≤ (sg sx * X - cA) ^ 2 + (sg sy * X - cB) ^ 2 := by
  by_cases hA : cA < 0 <;> by_cases hB : cB < 0 <;> cases sx <;> cases sy <;>
    simp [sg, hA, hB] at h ⊢ <;> (try simp only [not_lt] at hA) <;>
    (try simp only [not_lt] at hB) <;> rcases le_total 0 X with hX | hX <;>
    nlinarith [sq_nonneg (X - cA), sq_nonneg (X + cA), sq_nonneg (X - cB), sq_nonneg (X + cB),
      sq_nonneg cA, sq_nonneg cB]

/-- The parent signs `g_A = a_A sign(b_A)`. -/
def Sb (n k q : ℕ) : Finset ℕ :=
  (row q).filter fun A => xor (hb (n + k) A) (decide (TD (n + 1 + k) A < 0))

lemma guess_Sb {n k q x : ℕ} (hx : x ∈ row (q + k)) :
    guess n k (Sb n k q) x = xor (hb n x) (decide (TD (n + 1 + k) (parent k x) < 0)) := by
  rw [guess, hb_split n k x]
  simp only [Sb, Finset.mem_filter, parent_mem_row hx, true_and]
  by_cases hT : TD (n + 1 + k) (parent k x) < 0 <;>
    cases hb (n + k) (parent k x) <;> cases ofs n k x <;> simp [hT]

lemma sign_mean (m y : ℕ) :
    decide (TD m y < 0) = decide ((TD m y : ℚ) / TL m y < 0) := by
  have hpos : (0 : ℚ) < TL m y := by exact_mod_cast TL_pos m y
  refine decide_eq_decide.2 ⟨fun h => div_neg_of_neg_of_pos (by exact_mod_cast h) hpos,
    fun h => ?_⟩
  by_contra h'
  rw [not_lt] at h'
  exact absurd h (not_lt.2 (div_nonneg (by exact_mod_cast h') hpos.le))

/-- A return violated by `g = a sign(b)` costs at most the losses of its two ends. -/
lemma edge_viol {n k q : ℕ} {e : ℕ × ℕ} (he : e ∈ redges (q + k) n)
    (hv : guess n k (Sb n k q) e.1 ≠ guess n k (Sb n k q) e.2) :
    tQ (n + 1) e.1 ≤ wl (n + 1) k e.1 + wl (n + 1) k e.2 := by
  obtain ⟨h1, h2, ⟨-, ht, -⟩⟩ := mem_redges.1 he
  rw [guess_Sb h1, guess_Sb h2, sign_mean, sign_mean] at hv
  have hℓ : (0 : ℚ) < lw (keyK n e.1) := by
    have := TL_pos (n + 1) e.1; rw [TL_succ] at this; exact_mod_cast this
  have hTLx : (TL (n + 1) e.1 : ℚ) = lw (keyK n e.1) := by rw [TL_succ]
  have hTLy : (TL (n + 1) e.2 : ℚ) = lw (keyK n e.1) := by rw [TL_succ, ht]
  have hTDy : (TD (n + 1) e.2 : ℚ) = sg (hb n e.2) * (d (Wty (keyK n e.1 ++ [false])) : ℚ) := by
    rw [TD_succ_sg, ht]
  unfold wl
  rw [tQ_succ, hTLx, hTLy, TD_succ_sg, hTDy]
  set ℓ : ℚ := (lw (keyK n e.1) : ℚ)
  set D : ℚ := (d (Wty (keyK n e.1 ++ [false])) : ℚ)
  set cA := (TD (n + 1 + k) (parent k e.1) : ℚ) / TL (n + 1 + k) (parent k e.1)
  set cB := (TD (n + 1 + k) (parent k e.2) : ℚ) / TL (n + 1 + k) (parent k e.2)
  have core := viol_core (D / ℓ) cA cB _ _ hv
  have e1 : D ^ 2 / ℓ = ℓ * (D / ℓ) ^ 2 := by field_simp
  have e2 : ∀ b : Bool, sg b * D / ℓ = sg b * (D / ℓ) := fun b => by ring
  rw [e1, e2, e2]
  nlinarith

/-- `Σ_returns (w(e.1) + w(e.2)) ≤ 2 · loss`: each copy starts at most one return and ends at
most one. -/
lemma sum_ends_le (n k q : ℕ) :
    ∑ e ∈ redges (q + k) n, (wl (n + 1) k e.1 + wl (n + 1) k e.2) ≤ 2 * lossQ (n + 1) k q := by
  have hfst : ∑ e ∈ redges (q + k) n, wl (n + 1) k e.1 ≤ lossQ (n + 1) k q := by
    rw [← Finset.sum_image (f := wl (n + 1) k) (g := Prod.fst)
      (fun e he e' he' h => rnext_unique he he' h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
        exact (mem_redges.1 he).1)
      (fun x _ _ => wl_nonneg _ _ _)
  have hsnd : ∑ e ∈ redges (q + k) n, wl (n + 1) k e.2 ≤ lossQ (n + 1) k q := by
    rw [← Finset.sum_image (f := wl (n + 1) k) (g := Prod.snd)
      (fun e he e' he' h => rprev_unique he he' h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
        exact (mem_redges.1 he).2.1)
      (fun x _ _ => wl_nonneg _ _ _)
  rw [Finset.sum_add_distrib]
  linarith

lemma cost_Sb_le (n k q : ℕ) :
    cost (q + k) n k (Sb n k q) ≤ 2 * (Ent (n + 1) (q + k) - Ent (n + 1 + k) q) := by
  rw [← var_identity]
  refine le_trans ?_ (sum_ends_le n k q)
  unfold cost
  calc ∑ e ∈ (redges (q + k) n).filter
          (fun e => guess n k (Sb n k q) e.1 ≠ guess n k (Sb n k q) e.2), tQ (n + 1) e.1
      ≤ ∑ e ∈ (redges (q + k) n).filter
          (fun e => guess n k (Sb n k q) e.1 ≠ guess n k (Sb n k q) e.2),
          (wl (n + 1) k e.1 + wl (n + 1) k e.2) :=
        Finset.sum_le_sum fun e he =>
          edge_viol (Finset.mem_filter.1 he).1 (Finset.mem_filter.1 he).2
    _ ≤ ∑ e ∈ redges (q + k) n, (wl (n + 1) k e.1 + wl (n + 1) k e.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun e _ _ => add_nonneg (wl_nonneg _ _ _) (wl_nonneg _ _ _))

/-- **Theorem 2, second half of (9):** `F_{r,d,k} N_r V_d ≤ 2 N_r (V_d − V_{d+k})`, i.e.
`V_{d+k} ≤ (1 − F/2) V_d`. -/
theorem FW_le_two {r d k : ℕ} (hd : 1 ≤ d) (hk : d + k ≤ r) :
    FW r d k ≤ 2 * (EV r d - EV r (d + k)) := by
  obtain ⟨n, q, rfl, rfl⟩ := split_rd hd hk
  have e1 : q + k + (n + 1) - (n + 1) - k = q := by omega
  have e2 : q + k + (n + 1) - (n + 1) = q + k := by omega
  have := FW_le (r := q + k + (n + 1)) (d := n + 1) (k := k) (S := Sb n k q)
    (by rw [e1]; exact Finset.filter_subset _ _)
  rw [e2, show n + 1 - 1 = n from rfl] at this
  refine this.trans ((cost_Sb_le n k q).trans (le_of_eq ?_))
  unfold EV
  rw [e2, show q + k + (n + 1) - (n + 1 + k) = q by omega]

theorem F_mul_EV_le {r d k : ℕ} (hd : 1 ≤ d) (hk : d + k ≤ r) :
    Fk r d k * EV r d ≤ 2 * (EV r d - EV r (d + k)) :=
  (Fk_mul_le r d k).trans (FW_le_two hd hk)

/-! ### The plain sum and Keane -/

/-- `Σ_{1 ≤ d ≤ D} (V_d − V_{d+k}) ≤ k V_1 ≤ k` (in `N_r` units), for `D + k ≤ r`. -/
lemma sum_window_le (r k D : ℕ) (hD : D + k ≤ r) :
    ∑ d ∈ Icc 1 D, (EV r d - EV r (d + k)) ≤ k * N r := by
  rcases Nat.eq_zero_or_pos D with h0 | hDpos
  · subst h0; simp; positivity
  have hsplit : ∀ d, EV r d - EV r (d + k) = ∑ i ∈ range k, (EV r (d + i) - EV r (d + (i + 1))) :=
    fun d => by rw [Finset.sum_range_sub' (fun i => EV r (d + i)) k]; simp
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  have hi : ∀ i ∈ range k, ∑ d ∈ Icc 1 D, (EV r (d + i) - EV r (d + (i + 1))) ≤ N r := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have ht := telescope (fun j => EV r (j + i)) (show 1 ≤ D + 1 by omega)
    rw [Finset.Ico_add_one_right_eq_Icc] at ht
    have : ∑ d ∈ Icc 1 D, (EV r (d + i) - EV r (d + (i + 1)))
        = EV r (1 + i) - EV r (D + 1 + i) := by
      rw [ht]; refine Finset.sum_congr rfl fun d _ => ?_; congr 2; ring
    rw [this]
    linarith [EV_nonneg r (D + 1 + i), EV_le_N (r := r) (d := 1 + i) (by omega)]
  calc ∑ i ∈ range k, ∑ d ∈ Icc 1 D, (EV r (d + i) - EV r (d + (i + 1)))
      ≤ ∑ _i ∈ range k, (N r : ℚ) := Finset.sum_le_sum hi
    _ = k * N r := by simp

/-- **(9) ⇒ (5) for the plain sum.** For any scores `F r d ≥ 0` with
`F_{r,d} · N_r V_{r,d} ≤ 2 N_r (V_{r,d} − V_{r,d+k})` (Theorem 2's (9)):
`(Σ_{1 ≤ d ≤ ⌊r/4⌋−k} F_{r,d}) · (|#2(J) − #1(J)| − 2^{⌊r/4⌋})_+² ≤ 2k N_r²` for every initial
part `J` of `I_r`. -/
theorem window_bound (k : ℕ) (F : ℕ → ℕ → ℚ) (hF0 : ∀ r d, 0 ≤ F r d)
    (hF : ∀ r d, 1 ≤ d → d + k ≤ r → F r d * EV r d ≤ 2 * (EV r d - EV r (d + k)))
    (r j : ℕ) (hj : j ≤ N r) :
    (∑ d ∈ Icc 1 (r / 4 - k), F r d) * (max ((|d (seg (u r) (u r + j))| : ℚ) - 2 ^ (r / 4)) 0) ^ 2
      ≤ (2 * k) * N r ^ 2 := by
  set H := r / 4
  have hH : 4 * H ≤ r := Nat.mul_div_le r 4
  set Φ := ∑ d ∈ Icc 1 (H - k), F r d
  set X := (max ((|d (seg (u r) (u r + j))| : ℚ) - 2 ^ H) 0) ^ 2
  have hX : X ≤ N r * EV r H := by
    have := prefix_bound H (r - H) j (by rw [show r - H + H = r by omega]; exact hj)
    rw [show r - H + H = r by omega] at this
    exact this
  have hterm : ∀ d ∈ Icc 1 (H - k), F r d * EV r H ≤ 2 * (EV r d - EV r (d + k)) := by
    intro d hd
    have hd' := Finset.mem_Icc.1 hd
    calc F r d * EV r H ≤ F r d * EV r d :=
          mul_le_mul_of_nonneg_left (EV_anti (by omega) (by omega)) (hF0 r d)
      _ ≤ _ := hF r d hd'.1 (by omega)
  have hFE : Φ * EV r H ≤ 2 * k * N r := by
    calc Φ * EV r H = ∑ d ∈ Icc 1 (H - k), F r d * EV r H := by rw [Finset.sum_mul]
      _ ≤ ∑ d ∈ Icc 1 (H - k), 2 * (EV r d - EV r (d + k)) := Finset.sum_le_sum hterm
      _ = 2 * ∑ d ∈ Icc 1 (H - k), (EV r d - EV r (d + k)) := by rw [Finset.mul_sum]
      _ ≤ 2 * (k * N r) := by
          gcongr
          rcases Nat.eq_zero_or_pos (H - k) with h0 | hpos
          · rw [h0]; simp; positivity
          · exact sum_window_le r k (H - k) (by omega)
      _ = 2 * k * N r := by ring
  have hF0' : 0 ≤ Φ := Finset.sum_nonneg fun d _ => hF0 r d
  calc Φ * X ≤ Φ * (N r * EV r H) := by gcongr
    _ = N r * (Φ * EV r H) := by ring
    _ ≤ N r * (2 * k * N r) := by gcongr
    _ = 2 * k * N r ^ 2 := by ring

/-- **(9) ⇒ Keane.** If scores `F ≥ 0` satisfy (9) at a fixed `k ≥ 1` and their plain sums
`Σ_{1 ≤ d ≤ ⌊r/4⌋−k} F_{r,d}` tend to infinity, then Keane holds. -/
theorem keane_of_window {k : ℕ} (hk : 1 ≤ k) (F : ℕ → ℕ → ℚ) (hF0 : ∀ r d, 0 ≤ F r d)
    (hF : ∀ r d, 1 ≤ d → d + k ≤ r → F r d * EV r d ≤ 2 * (EV r d - EV r (d + k)))
    (hdiv : Tendsto (fun r => ((∑ d ∈ Icc 1 (r / 4 - k), F r d : ℚ) : ℝ)) atTop atTop) :
    KeaneProp :=
  keane_of_bound (fun r => ∑ d ∈ Icc 1 (r / 4 - k), F r d) (2 * k)
    (by have : (1 : ℚ) ≤ k := (by exact_mod_cast hk); linarith) hdiv
    (window_bound k F hF0 hF)

/-- The plain-sum bound for this file's `F_{r,d,k}`. -/
theorem theorem2_bound (k r j : ℕ) (hj : j ≤ N r) :
    Fsum k r * (max ((|d (seg (u r) (u r + j))| : ℚ) - 2 ^ (r / 4)) 0) ^ 2
      ≤ (2 * k) * N r ^ 2 :=
  window_bound k (fun r d => Fk r d k) (fun r d => Fk_nonneg r d k)
    (fun _ _ hd hk => F_mul_EV_le hd hk) r j hj

/-- **keane-criteria, Theorem 12, (3.5)**: for a fixed `k ≥ 1`,
`Σ_{1 ≤ d ≤ ⌊r/4⌋ − k} F_{r,d,k} → ∞` implies Keane. -/
theorem keane_of_flipRobust {k : ℕ} (hk : 1 ≤ k) (h : FlipRobustDiverges k) : KeaneProp :=
  keane_of_window hk (fun r d => Fk r d k) (fun r d => Fk_nonneg r d k)
    (fun _ _ hd hk => F_mul_EV_le hd hk) h

end Keane
end Kol
