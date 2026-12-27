import KolakoskiCore.BlockDiscLemma2
import KolakoskiCore.DensityBound
import KolakoskiCore.FGThm

/-!
# Published note `density/block-discrepancy`: the inputs on `K` and one cell

* `J` is the predecessor map, `J n = max {i | P i ≤ n}`, and `h n = #₂ − #₁` in the first `n` letters.
* `tower`: (10) for the four choices of the last two phases, from Theorem A of density-bound (a
  hypothesis here, `DB.ThmA`), hence Lemma 2 for the exact tower over a segment of `K`.
* `lemma2_K`: **Lemma 2** for every interval, with the rounding constants.
* `lemma3_K`: **Lemma 3**, `|D(I)| ≤ 3b|I| + O(1)` for every interval.
* `cell_K`: §5, one cell: `Σ_{j<24} |D(Jʲ C)| ≤ κ (|C| + O(1))`.
-/

namespace Kol
namespace BDK

open List

/-- The predecessor map `J n = max {i | P i ≤ n}`. -/
def J (n : ℕ) : ℕ := FG.anc 1 n

lemma J_spec (n : ℕ) : P (J n) ≤ n ∧ n < P (J n + 1) := FG.anc_spec 1 n

lemma P_step (n : ℕ) : P (n + 1) ≤ P n + 2 := by rw [P_succ]; cases k n <;> simp [val]
lemma P_step' (n : ℕ) : P n + 1 ≤ P (n + 1) := by rw [P_succ]; cases k n <;> simp [val]

lemma P_lt {a b : ℕ} (h : a < b) : P a < P b := by
  have := P_mono (show a + 1 ≤ b from h); have := P_step' a; omega

lemma le_J {i n : ℕ} (h : P i ≤ n) : i ≤ J n := by
  by_contra hc; push Not at hc
  have := P_mono (show J n + 1 ≤ i from hc); have := (J_spec n).2; omega

lemma J_mono : Monotone J := fun _ _ h => le_J ((J_spec _).1.trans h)

lemma J_P (n : ℕ) : J (P n) = n := by
  refine le_antisymm ?_ (le_J le_rfl)
  by_contra hc; push Not at hc
  have := P_lt hc; have := (J_spec (P n)).1; omega

lemma J_le (n : ℕ) : J n ≤ n := (le_P _).trans (J_spec n).1

lemma J_zero : J 0 = 0 := Nat.le_zero.1 (J_le 0)

lemma Ji_mono (j : ℕ) : Monotone J^[j] := J_mono.iterate j

lemma Ji_P (j n : ℕ) : J^[j] (P^[j] n) = n :=
  Function.LeftInverse.iterate (g := J) (f := P) J_P j n

lemma Ji_zero (j : ℕ) : J^[j] 0 = 0 := Function.iterate_fixed J_zero j

lemma Ji_le (j n : ℕ) : J^[j] n ≤ n := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply']; exact (J_le _).trans ih

/-- Rounding: `Pʲ(Jʲ n) ∈ (n − 2ʲ, n]`. -/
lemma PJ (j : ℕ) : ∀ n, P^[j] (J^[j] n) ≤ n ∧ n + 1 ≤ P^[j] (J^[j] n) + 2 ^ j := by
  induction j with
  | zero => intro n; simp
  | succ j ih =>
    intro n
    rw [Function.iterate_succ_apply J, Function.iterate_succ_apply' P]
    obtain ⟨h1, h2⟩ := ih (J n)
    obtain ⟨h3, h4⟩ := J_spec n
    have h5 := P_step (J n)
    have h6 := P_mono h1
    have h7 := P_sub_le h1
    refine ⟨by omega, ?_⟩
    rw [pow_succ]; omega

/-! ### Discrepancy of prefixes -/

/-- `#₂ − #₁` among the first `n` letters. -/
def h (n : ℕ) : ℝ := (d (pre n) : ℝ)

lemma h_zero : h 0 = 0 := by simp [h, d, pre, kpUntil]

lemma d_seg_h {a b : ℕ} (hab : a ≤ b) : ((d (seg a b) : ℤ) : ℝ) = h b - h a := by
  rw [DB.d_seg hab]; simp [h]

lemma h_lip {a b : ℕ} (hab : a ≤ b) : |h b - h a| ≤ (b : ℝ) - a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have e : |h (b + 1) - h b| ≤ 1 := by
      rw [h, h, pre_succ, d_append]
      rcases DB.d_single (k b) with h1 | h1 <;> rw [h1] <;> simp
    have := abs_sub_le (h (b + 1)) (h b) (h a)
    push_cast; linarith

/-- `2 P(n) = 3 n + h(n)`. -/
lemma P_h (n : ℕ) : 2 * (P n : ℝ) = 3 * n + h n := by
  have h1 := BD.d_add_length (pre n)
  have h2 := BD.d_eq (pre n)
  rw [length_pre] at h1 h2
  have : (2 * (P n : ℤ)) = 3 * n + d (pre n) := by rw [show (P n : ℤ) = valsum (pre n) from rfl]; omega
  rw [h]; exact_mod_cast this

/-- Discrepancy of the `j`-th predecessor of `(u, v]`. -/
def D (u v j : ℕ) : ℝ := h (J^[j] v) - h (J^[j] u)
/-- Length of the `j`-th predecessor of `(u, v]`. -/
def L (u v j : ℕ) : ℝ := (J^[j] v : ℝ) - J^[j] u

lemma D_shift (u v i j : ℕ) : D (J^[i] u) (J^[i] v) j = D u v (i + j) := by
  simp only [D, ← Function.iterate_add_apply]; rw [add_comm]
lemma L_shift (u v i j : ℕ) : L (J^[i] u) (J^[i] v) j = L u v (i + j) := by
  simp only [L, ← Function.iterate_add_apply]; rw [add_comm]

variable {u v : ℕ}

lemma L_nonneg (huv : u ≤ v) (j : ℕ) : 0 ≤ L u v j :=
  sub_nonneg.2 (Nat.cast_le.2 (Ji_mono j huv))

lemma D_le_L (huv : u ≤ v) (j : ℕ) : |D u v j| ≤ L u v j := h_lip (Ji_mono j huv)

/-! ### Lemma 2 -/

lemma Wf_two (w ts : List Bool) (a b : Bool) :
    Wf w (ts ++ [a, b]) = E b (E a (Wf w ts)) := by
  induction ts generalizing w with
  | nil => rfl
  | cons t ts ih => exact ih _

lemma Wf_one (w ts : List Bool) (a : Bool) : Wf w (ts ++ [a]) = E a (Wf w ts) := by
  induction ts generalizing w with
  | nil => rfl
  | cons t ts ih => exact ih _

set_option maxHeartbeats 1000000 in
/-- Lemma 2 for the exact tower over `K(a, b]`. -/
lemma tower {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂) {a b : ℕ} (hab : a ≤ b) :
    |h (P^[28] b) - h (P^[28] a)| + |h (P^[27] b) - h (P^[27] a)| +
      |∑ i ∈ Finset.range 13, (h (P^[14 + i] b) - h (P^[14 + i] a))| ≤
    1 / 20000 * (((P^[28] b : ℝ) - P^[28] a) + ((P^[27] b : ℝ) - P^[27] a) +
        ∑ i ∈ Finset.range 13, ((P^[14 + i] b : ℝ) - P^[14 + i] a)) +
      1 / 20000 * |h (P^[27] b) - h (P^[27] a)| + (B₁ + B₂) / 1000000 + 3 := by
  have hm : ∀ j, P^[j] a ≤ P^[j] b := fun j => P_iter_mono j hab
  have hlen : ∀ j, ((seg (P^[j] a) (P^[j] b)).length : ℝ) = (P^[j] b : ℝ) - P^[j] a := by
    intro j; rw [length_seg, Nat.cast_sub (hm j)]
  have r27 : E (P^[26] a).bodd (seg (P^[26] a) (P^[26] b)) = seg (P^[27] a) (P^[27] b) := by
    rw [E_seg (hm 26), Function.iterate_succ_apply' P 26 a, Function.iterate_succ_apply' P 26 b]
  have r28 : E (P^[27] a).bodd (seg (P^[27] a) (P^[27] b)) = seg (P^[28] a) (P^[28] b) := by
    rw [E_seg (hm 27), Function.iterate_succ_apply' P 27 a, Function.iterate_succ_apply' P 27 b]
  have hB1 : (0 : ℝ) ≤ B₁ := by exact_mod_cast DB.ThmA_nonneg h₁
  have hB2 : (0 : ℝ) ≤ B₂ := by exact_mod_cast DB.ThmA_nonneg h₂
  have key := BD.lemma2 (1 / 20000) ((B₁ + B₂) / 1000000)
    (∑ i ∈ Finset.range 13, (h (P^[14 + i] b) - h (P^[14 + i] a)))
    (∑ i ∈ Finset.range 13, ((P^[14 + i] b : ℝ) - P^[14 + i] a)) (by norm_num)
    (seg (P^[26] a) (P^[26] b)) (P^[26] a).bodd (P^[27] a).bodd ?_
  · rw [r27, r28, hlen, hlen, d_seg_h (hm _), d_seg_h (hm _)] at key
    exact key
  intro q1 q0 σ hσ
  set w := seg (P^[26] a) (P^[26] b) with hw
  -- the machine in the state with the last two phases replaced
  have hts : (phs 26 a ++ [q1, q0]).length = 28 := by simp [length_phs]
  have cst : ∀ s : ℤ, ((DB.cost s (phs 26 a ++ [q1, q0]) (seg a b) : ℤ) : ℝ) =
      1000000 * (s * ((d (E q0 (E q1 w)) : ℝ) + d (E q1 w) +
        ∑ i ∈ Finset.range 13, (h (P^[14 + i] b) - h (P^[14 + i] a)))) -
      50 * ((E q0 (E q1 w)).length + (E q1 w).length +
        ∑ i ∈ Finset.range 13, ((P^[14 + i] b : ℝ) - P^[14 + i] a)) := by
    intro s
    have t28 : Wf (seg a b) ((phs 26 a ++ [q1, q0]).take 28) = E q0 (E q1 w) := by
      rw [take_of_length_le (by rw [hts]), Wf_two, Wf_seg 26 hab]
    have t27 : Wf (seg a b) ((phs 26 a ++ [q1, q0]).take 27) = E q1 w := by
      have : (phs 26 a ++ [q1, q0]).take 27 = phs 26 a ++ [q1] := by
        rw [take_append, take_of_length_le (by rw [length_phs]; omega), length_phs]; rfl
      rw [this, Wf_one, Wf_seg 26 hab]
    have tj : ∀ i ∈ Finset.range 13, Wf (seg a b) ((phs 26 a ++ [q1, q0]).take (14 + i)) =
        seg (P^[14 + i] a) (P^[14 + i] b) := by
      intro i hi
      have hi := Finset.mem_range.1 hi
      rw [take_append_of_le_length (by rw [length_phs]; omega), take_phs (by omega), Wf_seg _ hab]
    rw [DB.cost, Finset.sum_Ico_eq_sum_range, show 29 - 14 = 13 + 1 + 1 from rfl,
      Finset.sum_range_succ, Finset.sum_range_succ, show 14 + (13 + 1) = 28 from rfl,
      show 14 + 13 = 27 from rfl, t27, t28, Finset.sum_congr rfl fun i hi => by rw [tj i hi]]
    push_cast
    have e : ∑ x ∈ Finset.range 13, (1000000 * (s : ℝ) * (d (seg (P^[14 + x] a) (P^[14 + x] b)) : ℝ)
        - 50 * ((seg (P^[14 + x] a) (P^[14 + x] b)).length : ℝ)) =
        1000000 * s * ∑ i ∈ Finset.range 13, (h (P^[14 + i] b) - h (P^[14 + i] a)) -
        50 * ∑ i ∈ Finset.range 13, ((P^[14 + i] b : ℝ) - P^[14 + i] a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [d_seg_h (hm _), hlen]
    rw [e]; ring
  have hs : ∀ s : ℤ, ∀ B : ℤ, DB.ThmA s B →
      ((DB.cost s (phs 26 a ++ [q1, q0]) (seg a b) : ℤ) : ℝ) ≤ B := fun s B hA =>
    by exact_mod_cast DB.lemma2 hA _ hts _ (DB.smooth_seg a b)
  have k1 := (cst 1).symm.trans_le (hs 1 B₁ h₁)
  have k2 := (cst (-1)).symm.trans_le (hs (-1) B₂ h₂)
  clear cst hs
  generalize (∑ i ∈ Finset.range 13, (h (P^[14 + i] b) - h (P^[14 + i] a))) = X at *
  generalize (∑ i ∈ Finset.range 13, ((P^[14 + i] b : ℝ) - P^[14 + i] a)) = Y at *
  generalize E q0 (E q1 w) = w0 at *
  generalize E q1 w = w1 at *
  push_cast at k1 k2
  rcases hσ with rfl | rfl <;> linarith

/-- Rounding of the rows. -/
lemma round (_ : u ≤ v) {i j : ℕ} (hij : j + i ≤ 28) :
    |D u v j - (h (P^[i] (J^[j + i] v)) - h (P^[i] (J^[j + i] u)))| ≤ 2 ^ 29 ∧
    |L u v j - ((P^[i] (J^[j + i] v) : ℝ) - P^[i] (J^[j + i] u))| ≤ 2 ^ 29 := by
  have hp : (2 : ℝ) ^ i ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) (by omega)
  have key : ∀ y : ℕ, (P^[i] (J^[j + i] y) : ℝ) ≤ J^[j] y ∧
      (J^[j] y : ℝ) - P^[i] (J^[j + i] y) ≤ 2 ^ 28 ∧ |h (J^[j] y) - h (P^[i] (J^[j + i] y))| ≤ 2 ^ 28 := by
    intro y
    rw [add_comm j i, Function.iterate_add_apply]
    obtain ⟨h1, h2⟩ := PJ i (J^[j] y)
    have h3 := h_lip h1
    have h2' : (J^[j] y : ℝ) + 1 ≤ P^[i] (J^[i] (J^[j] y)) + 2 ^ i := by exact_mod_cast h2
    exact ⟨by exact_mod_cast h1, by linarith, by linarith⟩
  obtain ⟨a1, a2, a3⟩ := key u
  obtain ⟨b1, b2, b3⟩ := key v
  rw [abs_le] at a3 b3
  constructor
  · rw [D, abs_le]; constructor <;> linarith [a3.1, a3.2, b3.1, b3.2]
  · rw [L, abs_le]; constructor <;> linarith

/-- **Lemma 2 (two orientations)** for every interval of `K`: (11). -/
theorem lemma2_K {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : ℕ, u ≤ v →
      |D u v 0| + |D u v 1| + |∑ i ∈ Finset.range 13, D u v (2 + i)| ≤
        1 / 20000 * ∑ i ∈ Finset.range 15, L u v i + 1 / 20000 * |D u v 1| + C := by
  have hB1 : (0 : ℝ) ≤ B₁ := by exact_mod_cast DB.ThmA_nonneg h₁
  have hB2 : (0 : ℝ) ≤ B₂ := by exact_mod_cast DB.ThmA_nonneg h₂
  refine ⟨(B₁ + B₂) / 1000000 + 3 + 100 * 2 ^ 29, by positivity, fun u v huv => ?_⟩
  have T := tower h₁ h₂ (Ji_mono 28 huv)
  obtain ⟨x0, y0⟩ := round huv (i := 28) (j := 0) (by norm_num)
  obtain ⟨x1, y1⟩ := round huv (i := 27) (j := 1) (by norm_num)
  simp only [zero_add] at x0 y0
  rw [show 1 + 27 = 28 from rfl] at x1 y1
  have sD : |∑ i ∈ Finset.range 13, D u v (2 + i) - ∑ i ∈ Finset.range 13,
      (h (P^[14 + i] (J^[28] v)) - h (P^[14 + i] (J^[28] u)))| ≤ 13 * 2 ^ 29 := by
    rw [← Finset.sum_range_reflect (fun i => h (P^[14 + i] (J^[28] v)) - h (P^[14 + i] (J^[28] u))),
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => (2 : ℝ) ^ 29)
      fun i hi => ?_).trans (by simp))
    have hi := Finset.mem_range.1 hi
    have := (round huv (i := 14 + (13 - 1 - i)) (j := 2 + i) (by omega)).1
    rwa [show 2 + i + (14 + (13 - 1 - i)) = 28 by omega] at this
  have sL : |∑ i ∈ Finset.range 13, L u v (2 + i) - ∑ i ∈ Finset.range 13,
      ((P^[14 + i] (J^[28] v) : ℝ) - P^[14 + i] (J^[28] u))| ≤ 13 * 2 ^ 29 := by
    rw [← Finset.sum_range_reflect (fun i => (P^[14 + i] (J^[28] v) : ℝ) - P^[14 + i] (J^[28] u)),
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => (2 : ℝ) ^ 29)
      fun i hi => ?_).trans (by simp))
    have hi := Finset.mem_range.1 hi
    have := (round huv (i := 14 + (13 - 1 - i)) (j := 2 + i) (by omega)).2
    rwa [show 2 + i + (14 + (13 - 1 - i)) = 28 by omega] at this
  have eL : ∑ i ∈ Finset.range 15, L u v i = L u v 0 + L u v 1 +
      ∑ i ∈ Finset.range 13, L u v (2 + i) := by
    rw [show 15 = 2 + 13 from rfl, Finset.sum_range_add]; simp [Finset.sum_range_succ]
  rw [eL]
  have tri : ∀ {x y e : ℝ}, |x - y| ≤ e → |x| ≤ |y| + e ∧ |y| ≤ |x| + e := by
    intro x y e hxy
    have t1 := abs_sub_abs_le_abs_sub x y
    have t2 := abs_sub_abs_le_abs_sub y x
    rw [abs_sub_comm y x] at t2
    constructor <;> linarith
  have p0 := tri x0
  have p1 := tri x1
  have p2 := tri sD
  rw [abs_le] at y0 y1 sL
  linarith [y0.1, y1.1, sL.1, p0.1, p1.1, p1.2, p2.1]

/-! ### (E), the expansion identity, Lemma 3 -/

lemma L_succ (huv : u ≤ v) (j : ℕ) : L u v (j + 1) ≤ 3 / 4 * L u v j + 4 := by
  rw [← L_shift u v j 1, ← add_zero j, ← L_shift u v j 0]
  have huv' := Ji_mono j huv
  simp only [add_zero]
  set x := J^[j] u; set y := J^[j] v
  simp only [L, Function.iterate_one, Function.iterate_zero, id]
  have hJ := J_mono huv'
  have h1 := (J_spec y).1
  have h2 := (J_spec x).2
  have h3 := P_step (J x)
  have h4 := FC.run_grow (J x) (J y - J x)
  rw [Nat.add_sub_cancel' hJ] at h4
  have h5 := P_mono hJ
  have : 4 * (J y : ℤ) - 4 * J x ≤ 3 * y - 3 * x + 16 := by omega
  have : 4 * (J y : ℝ) - 4 * J x ≤ 3 * y - 3 * x + 16 := by exact_mod_cast this
  linarith

lemma L_id (_ : u ≤ v) (j : ℕ) : |2 * L u v j - 3 * L u v (j + 1) - D u v (j + 1)| ≤ 4 := by
  rw [← L_shift u v j 1, ← D_shift u v j 1, ← add_zero j, ← L_shift u v j 0]
  simp only [add_zero]
  set x := J^[j] u; set y := J^[j] v
  simp only [L, D, Function.iterate_one, Function.iterate_zero, id]
  have key : ∀ z : ℕ, (P (J z) : ℝ) ≤ z ∧ (z : ℝ) ≤ P (J z) + 1 := by
    intro z
    have h1 := (J_spec z).1
    have h2 := (J_spec z).2
    have h3 := P_step (J z)
    exact ⟨by exact_mod_cast h1, by exact_mod_cast (show z ≤ P (J z) + 1 by omega)⟩
  have h1 := P_h (J x)
  have h2 := P_h (J y)
  obtain ⟨a1, a2⟩ := key x
  obtain ⟨b1, b2⟩ := key y
  rw [abs_le]; constructor <;> linarith

/-- **Lemma 3 (every block).** `|D(I)| ≤ 150·10⁻⁶ |I| + O(1)` for every interval `I`. -/
theorem lemma3_K {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : ℕ, u ≤ v → ∀ j, |D u v j| ≤ 3 * (1 / 20000) * L u v j + C := by
  obtain ⟨C, hC, H⟩ := lemma2_K h₁ h₂
  obtain ⟨C', H'⟩ := BD.lemma3_core (C + 4) (by linarith)
  refine ⟨|C'|, abs_nonneg _, fun u v huv j => ?_⟩
  have huv' := Ji_mono j huv
  have := H' (L (J^[j] u) (J^[j] v)) (D (J^[j] u) (J^[j] v)) (L_nonneg huv') (fun i _ => ?_)
    (fun i => by linarith [L_succ huv' i]) (fun i => by linarith [L_id huv' i])
  · rw [L_shift, D_shift, add_zero] at this
    linarith [le_abs_self C']
  · have := H _ _ (Ji_mono i huv')
    simp only [D_shift, L_shift, add_zero] at this ⊢
    simp only [add_assoc] at this ⊢
    have a1 := abs_nonneg (D u v (j + (i + 1)))
    have a2 := abs_nonneg (∑ i_1 ∈ Finset.range 13, D u v (j + (i + (2 + i_1))))
    linarith

/-! ### One cell -/

lemma rt_pos : (0 : ℝ) < (BD.rt : ℝ) := by rw [BD.rt_cast]; norm_num

/-- `Lⱼ ≤ r̃ʲ L₀ + O(1)`. -/
theorem L_geo {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : ℕ, u ≤ v → ∀ j, L u v j ≤ (BD.rt : ℝ) ^ j * L u v 0 + C := by
  obtain ⟨C, hC, H⟩ := lemma3_K h₁ h₂
  refine ⟨2 * (C + 4), by linarith, fun u v huv j => ?_⟩
  induction j with
  | zero => simp; linarith
  | succ j ih =>
    have a := H u v huv (j + 1)
    have b := L_id huv j
    rw [abs_le] at a b
    have c : (3 - 3 / 20000) * L u v (j + 1) ≤ 2 * L u v j + (C + 4) := by linarith [a.1, b.1]
    have e : L u v (j + 1) ≤ (BD.rt : ℝ) * L u v j + (C + 4) / 2 := by
      rw [BD.rt_cast]; linarith
    have hr := mul_le_mul_of_nonneg_left ih rt_pos.le
    have hr2 : (BD.rt : ℝ) * (2 * (C + 4)) ≤ 3 / 2 * (C + 4) := by rw [BD.rt_cast]; linarith
    rw [pow_succ]; linarith

/-- `κ = 10⁻⁶ · 84.807700622 · (1 − r̃²⁴)/(1 − q)`. -/
noncomputable def kap : ℝ := (BD.bnd : ℝ) / 1000000 * (1 - (BD.rt : ℝ) ^ 24) / (1 - (BD.qq : ℝ))

lemma wsum_eq (x : ℕ → ℝ) (j : ℕ) : BD.wsum x j = ∑ i ∈ Finset.range 13, x (j + (2 + i)) := by
  simp only [BD.wsum, List.range_succ, List.range_zero, Finset.sum_range_succ,
    Finset.sum_range_zero, List.nil_append, List.cons_append, List.map, List.sum_cons,
    List.sum_nil, add_assoc]
  ring

/-- **§5, one cell.** `Σ_{j<24} |D(Jʲ C)| ≤ κ (|C| + O(1))`. -/
theorem cell_K {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℕ, u ≤ v →
      ∑ j ∈ Finset.range 24, |D u v j| ≤ kap * (L u v 0 + C) := by
  obtain ⟨C2, hC2, H2⟩ := lemma2_K h₁ h₂
  obtain ⟨C3, hC3, H3⟩ := lemma3_K h₁ h₂
  obtain ⟨C4, hC4, H4⟩ := L_geo h₁ h₂
  set r : ℝ := (BD.rt : ℝ) with hr
  have hr0 : 0 < r := rt_pos
  have hr1 : r ≤ 1 := by rw [hr, BD.rt_cast]; norm_num
  have hA := BD.AA_ge
  set A : ℝ := (BD.AA : ℝ) with hAdef
  have hAsum : A = ∑ i ∈ Finset.range 15, r ^ i := by
    rw [hAdef, hr, BD.AA]
    simp only [List.range_succ, List.range_zero, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [List.nil_append, List.cons_append, List.map, List.sum_cons, List.sum_nil]
    push_cast; ring
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 / 20000 := ⟨_, rfl⟩
  -- the constant, large enough for every row up to depth 38
  set C : ℝ := (C4 * 15 + 20000 * (C2 + C3) + 1) / r ^ 38 with hCdef
  have hp38 : 0 < r ^ 38 := by positivity
  have hC : 0 < C := by positivity
  have hrow : ∀ j ≤ 38, C4 * 15 + 20000 * (C2 + C3) + 1 ≤ r ^ j * C := by
    intro j hj
    have : r ^ 38 ≤ r ^ j := pow_le_pow_of_le_one hr0.le hr1 hj
    calc _ = r ^ 38 * C := by rw [hCdef]; field_simp
      _ ≤ r ^ j * C := mul_le_mul_of_nonneg_right this hC.le
  refine ⟨C, hC, fun u v huv => ?_⟩
  have hL := L_nonneg huv 0
  set M := L u v 0 + C with hM
  have hMpos : 0 < M := by linarith
  have hN : 0 < b * A * M := by positivity
  have shift2 : ∀ j ≤ 24, |D u v j| + (1 - b) * |D u v (j + 1)| +
      |∑ i ∈ Finset.range 13, D u v (j + (2 + i))| ≤ b * A * r ^ j * M := by
    intro j hj
    have h2 := H2 _ _ (Ji_mono j huv)
    simp only [D_shift, L_shift, add_zero] at h2
    have s : ∑ i ∈ Finset.range 15, L u v (j + i) ≤ A * r ^ j * L u v 0 + 15 * C4 := by
      calc _ ≤ ∑ i ∈ Finset.range 15, (r ^ (j + i) * L u v 0 + C4) :=
            Finset.sum_le_sum fun i _ => H4 u v huv (j + i)
        _ = _ := by
            rw [Finset.sum_add_distrib, hAsum, Finset.sum_mul, Finset.sum_mul]
            simp [pow_add, mul_comm]
    have hc := hrow j (by omega)
    have h3 : 1 * (r ^ j * C) ≤ A * (r ^ j * C) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e : b * A * r ^ j * M = b * (A * r ^ j * L u v 0) + b * (A * (r ^ j * C)) := by
      rw [hM]; ring
    rw [e, hb]
    linarith
  have h21 : ∀ j < 39, |D u v j| ≤ 3 * b * r ^ j * M := by
    intro j hj
    have a1 := H3 u v huv j
    have a2 := H4 u v huv j
    have hc := hrow j (by omega)
    rw [hM, hb]; linarith
  have key := BD.one_cell (x := fun j => D u v j / (b * A * M))
    (u := fun j => |BD.wsum (fun j => D u v j / (b * A * M)) j|) ?_
  · have hf : (BD.fac : ℝ) = 50 * A * (1 - (BD.qq : ℝ)) / (1 - r ^ 24) := by
      rw [BD.fac]; push_cast; rfl
    have q1 : 0 < 1 - (BD.qq : ℝ) := by rw [BD.qq]; norm_num
    have q2 : 0 < 1 - r ^ 24 := by rw [hr, BD.rt_cast]; norm_num
    simp only [abs_div, abs_of_pos hN] at key
    rw [← Finset.sum_div, hf, div_mul_div_comm, div_le_iff₀ (by positivity)] at key
    rw [kap, ← hr, div_mul_eq_mul_div, le_div_iff₀ q1]
    have hA0 : 0 < A := by linarith
    have : 50 * A * ((∑ j ∈ Finset.range 24, |D u v j|) * (1 - (BD.qq : ℝ))) ≤
        50 * A * ((BD.bnd : ℝ) / 1000000 * (1 - r ^ 24) * M) := by
      rw [hb] at key; linarith
    exact le_of_mul_le_mul_left this (by positivity)
  · have wd : ∀ j, BD.wsum (fun j => D u v j / (b * A * M)) j =
        (∑ i ∈ Finset.range 13, D u v (j + (2 + i))) / (b * A * M) := by
      intro j; rw [wsum_eq, Finset.sum_div]
    refine ⟨fun j => rfl, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · simp only [wd, abs_div, abs_of_pos hN]
      rw [← hb, mul_div_assoc', ← add_div, ← add_div, div_le_iff₀ hN]
      have := shift2 j hj
      calc _ ≤ _ := this
        _ = _ := by ring
    · simp only [wd, abs_div, abs_of_pos hN]
      rw [← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hN.le
      have e : D u v (j + 2) = ∑ i ∈ Finset.range 13, D u v (j + (2 + i)) -
          ∑ i ∈ Finset.range 13, D u v (j + 1 + (2 + i)) + D u v (j + 15) := by
        rw [Finset.sum_range_succ' _ 12, Finset.sum_range_succ (fun i => D u v (j + 1 + (2 + i))) 12]
        have : ∀ i, j + 1 + (2 + i) = j + (2 + (i + 1)) := fun i => by ring
        simp only [this]; ring_nf
      rw [e]
      have t1 := abs_add_le (∑ i ∈ Finset.range 13, D u v (j + (2 + i)) -
          ∑ i ∈ Finset.range 13, D u v (j + 1 + (2 + i))) (D u v (j + 15))
      have t2 := abs_sub (∑ i ∈ Finset.range 13, D u v (j + (2 + i)))
          (∑ i ∈ Finset.range 13, D u v (j + 1 + (2 + i)))
      linarith
    · simp only [abs_div, abs_of_pos hN]
      rw [div_le_div_iff₀ hN (by linarith)]
      have := mul_le_mul_of_nonneg_right (h21 j hj) (show 0 ≤ A by linarith)
      calc _ ≤ _ := this
        _ = _ := by ring

end BDK
end Kol
