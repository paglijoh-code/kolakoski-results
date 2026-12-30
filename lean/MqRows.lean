/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import MqTower
import Mathlib.Data.ZMod.Basic

/-!
# Periodic towers

For `results/discrepancy/mean-square`, Lemma 5: for every choice of first colours there is exactly
one periodic tower of one-sided words, and its rows are right halves of smooth words. The index
set of the rows is arbitrary, with a map `prv` that names the row below. The Kolakoski sequence
is the case of one row with first colour `1`.
-/

namespace Kol
namespace Mq

open Finset

/-- The number of complete runs before place `m` of the expansion of `w`. -/
def idx (w : ℕ → Bool) (m : ℕ) : ℕ := ((range m).filter fun i => sm w (i+1) ≤ m).card

lemma idx_congr {w w' : ℕ → Bool} {m : ℕ} (h : ∀ i < m, w i = w' i) : idx w m = idx w' m := by
  rw [idx, idx]
  congr 1
  refine filter_congr fun i hi => ?_
  have hi := mem_range.1 hi
  have : sm w (i+1) = sm w' (i+1) := sum_congr rfl fun t ht => by
    rw [h t (by have := mem_range.1 ht; omega)]
  rw [this]

lemma idx_eq {w : ℕ → Bool} {a m : ℕ} (h1 : sm w a ≤ m) (h2 : m < sm w (a+1)) : idx w m = a := by
  have : (range m).filter (fun i => sm w (i+1) ≤ m) = range a := by
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨-, h⟩
      by_contra hc
      have := (sm_strictMono w).monotone (show a+1 ≤ i+1 by omega)
      omega
    · intro h
      have g := (sm_strictMono w).monotone (show i+1 ≤ a by omega)
      have := (sm_strictMono w).le_apply (x := i+1)
      omega
  rw [idx, this, card_range]

lemma runs_iff {w v : ℕ → Bool} : Runs w v ↔ ∀ m, v m = (v 0 ^^ (idx w m).bodd) := by
  constructor
  · intro h m
    obtain ⟨a, h1, h2⟩ := exists_place w m
    rw [idx_eq h1 h2, h.at h1 h2]
  · intro h a i hi
    rw [h (sm w a + i), idx_eq (a := a) (by omega) (by rw [sm_succ]; omega)]

section rows
variable {ι : Type*} (prv : ι → ι) (c : ι → Bool)

/-- Approximations of the rows: after `n` steps the first `n+1` letters are right. -/
def ap : ℕ → ι → ℕ → Bool
  | 0, a, _ => c a
  | n+1, a, m => c a ^^ (idx (ap n (prv a)) m).bodd

lemma ap_stable : ∀ n a m, m ≤ n → ap prv c (n+1) a m = ap prv c n a m := by
  intro n
  induction n with
  | zero => intro a m h; obtain rfl : m = 0 := by omega
            simp [ap, idx]
  | succ n ih =>
    intro a m h
    rw [ap, ap, idx_congr fun i hi => ih (prv a) i (by omega)]

/-- The rows of the tower with first colours `c`. -/
def row (a : ι) (m : ℕ) : Bool := ap prv c m a m

lemma ap_eq_row {n m : ℕ} (a : ι) (h : m ≤ n) : ap prv c n a m = row prv c a m := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih => rw [ap_stable prv c n a m h, ih]

lemma row_zero (a : ι) : row prv c a 0 = c a := rfl

theorem row_runs (a : ι) : Runs (row prv c (prv a)) (row prv c a) := by
  rw [runs_iff]
  intro m
  rw [row_zero, ← ap_eq_row prv c a (Nat.le_succ m), ap,
    idx_congr fun i hi => ap_eq_row prv c (prv a) hi.le]

theorem row_unique {x : ι → ℕ → Bool} (h0 : ∀ a, x a 0 = c a)
    (hr : ∀ a, Runs (x (prv a)) (x a)) : x = row prv c := by
  have key : ∀ m a, x a m = row prv c a m := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro a
      rw [runs_iff.1 (hr a), runs_iff.1 (row_runs prv c a), h0, row_zero,
        idx_congr fun i hi => ih i hi (prv a)]
  funext a m; exact key m a

/-- The two-sided word with right half the row `a` and left half the row `a` of the tower with
all first colours exchanged. -/
def zz (a : ι) (i : ℤ) : Bool :=
  if 0 ≤ i then row prv c a i.toNat else row prv (fun a => !c a) a (-1-i).toNat

lemma zz_nat (a : ι) (i : ℕ) : row prv c a i = zz prv c a i := by simp [zz]

lemma zz_neg (a : ι) (i : ℕ) : row prv (fun a => !c a) a i = zz prv c a (-1-i) := by
  rw [zz, ite_eq_right (by omega)]
  congr 1; omega

lemma PZ_neg {l : ℕ → Bool} {y : ℤ → Bool} (h : ∀ i : ℕ, l i = y (-1-i)) (n : ℕ) :
    FC.PZ y (-(n:ℤ)) = -(sm l n : ℤ) := by
  induction n with
  | zero => simp [sm_zero]
  | succ n ih =>
    have := FC.PZ_succ y (-1-(n:ℤ))
    rw [show -1-(n:ℤ)+1 = -n by ring, ih, ← h n] at this
    rw [sm_succ]; push_cast
    rw [show -((n:ℤ)+1) = -1-n by ring]
    omega

theorem zz_exp (a : ι) : ∃ R, FC.ExpZ (zz prv c a) (zz prv c (prv a)) R := by
  set y := zz prv c (prv a) with hy
  have E := (FC.expZ_Ex (c a) y).translate (-1)
  have e : (fun i => FC.Ex (c a) y (-1+i)) = zz prv c a := by
    funext i
    rcases le_or_gt 0 i with hi | hi
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      obtain ⟨n, h1, h2⟩ := exists_place (row prv c (prv a)) m
      have g1 := PZ_eq (y := y) (fun i => zz_nat prv c (prv a) i) n
      have g2 := PZ_eq (y := y) (fun i => zz_nat prv c (prv a) i) (n+1)
      have := E.col (a := n) (i := m) (by omega) (by push_cast at g2; omega)
      rw [this, ← zz_nat, (row_runs prv c a).at h1 h2]
      simp only [FC.PZ_zero, zero_sub, sub_self, add_zero]
      rw [FC.Ex_neg_one, Int.bodd_coe, row_zero]
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -1-i by omega)
      obtain rfl : i = -1-m := by omega
      obtain ⟨n, h1, h2⟩ := exists_place (row prv (fun a => !c a) (prv a)) m
      have g1 := PZ_neg (y := y) (fun i => zz_neg prv c (prv a) i) n
      have g2 := PZ_neg (y := y) (fun i => zz_neg prv c (prv a) i) (n+1)
      have := E.col (a := -((n+1:ℕ):ℤ)) (i := -1-m) (by omega)
        (by rw [show -((n+1:ℕ):ℤ)+1 = -(n:ℤ) by push_cast; ring]; omega)
      rw [this, ← zz_neg, (row_runs prv (fun a => !c a) a).at h1 h2]
      simp only [FC.PZ_zero, zero_sub, sub_self, add_zero]
      rw [FC.Ex_neg_one, Int.bodd_neg, Int.bodd_coe, row_zero, Nat.bodd_succ]
      cases c a <;> cases n.bodd <;> rfl
  rw [← e]; exact ⟨_, E⟩

theorem zz_inX (a : ι) : FC.InX (zz prv c a) := by
  choose R hR using zz_exp prv c
  refine ⟨fun n => zz prv c (prv^[n] a), fun n => R (prv^[n] a), rfl, fun n => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact hR _

theorem row_half (a : ι) : Half (row prv c a) := ⟨_, zz_inX prv c a, zz_nat prv c a⟩

end rows

/-- A `p`-periodic tower: the row `a+1` is made from the row `a`, indices modulo `p`. -/
def Per (p : ℕ) (x : ZMod p → ℕ → Bool) : Prop := ∀ a, Runs (x a) (x (a+1))

/-- **Lemma 5.** -/
theorem lemma_five (p : ℕ) (c : ZMod p → Bool) :
    (∃! x : ZMod p → ℕ → Bool, (∀ a, x a 0 = c a) ∧ Per p x) ∧
      ∀ x : ZMod p → ℕ → Bool, Per p x → ∀ a, Half (x a) := by
  have hp : ∀ x : ZMod p → ℕ → Bool, Per p x → ∀ a, Runs (x (a-1)) (x a) := fun x h a => by
    have := h (a-1); rwa [sub_add_cancel] at this
  refine ⟨⟨row (fun a => a-1) c, ⟨fun a => rfl, fun a => ?_⟩, fun x hx => ?_⟩, fun x h a => ?_⟩
  · have := row_runs (fun a : ZMod p => a-1) c (a+1)
    simpa using this
  · exact row_unique _ c hx.1 (hp x hx.2)
  · rw [row_unique (fun a : ZMod p => a-1) (fun a => x a 0) (fun _ => rfl) (hp x h)]
    exact row_half _ _ _

/-- The aligned tower of a periodic tower. -/
def Per.tow {p : ℕ} {x : ZMod p → ℕ → Bool} (h : Per p x) : Tow where
  x j := x (j : ZMod p)
  half := (lemma_five p fun a => x a 0).2 x h _
  runs j := by have := h (j : ZMod p); push_cast; exact this

/-! ### The Kolakoski sequence -/

lemma k_runs : Runs k k := tw_runs (FC.kTower 1) (n := 0) (by norm_num)

lemma k_per : Per 1 fun _ => k := fun _ => k_runs

/-- `K` is the right half of a smooth word. -/
theorem k_half : Half k := (lemma_five 1 fun _ => false).2 _ k_per 0

/-- The tower with every row equal to `K`. -/
def kTow : Tow where
  x _ := k
  half := k_half
  runs _ := k_runs

lemma sm_k (m : ℕ) : sm k m = P m := by
  induction m with
  | zero => rw [sm_zero, P_zero]
  | succ m ih => rw [sm_succ, ih, P_succ]

lemma kTow_F (l m : ℕ) : kTow.F l m = P^[l] m := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Tow.F, ih, Function.iterate_succ_apply']; exact sm_k _

/-- `K` without its first letter equals its own sequence of run lengths, and begins with `2`. -/
theorem k_tail_runs : Runs (fun i => k (i+1)) (fun i => k (i+1)) ∧ k 1 = true := by
  have k0 : k 0 = false := by decide
  have k1 : k 1 = true := by decide
  refine ⟨fun a i hi => ?_, k1⟩
  have e : sm k (a+1) = sm (fun i => k (i+1)) a + 1 := by
    rw [sm, sum_range_succ', k0]; rfl
  have := k_runs (a+1) i hi
  rw [e, k0, Nat.bodd_succ] at this
  simp only [zero_add, k1]
  rw [show sm (fun i => k (i+1)) a + i + 1 = sm (fun i => k (i+1)) a + 1 + i by ring, this]
  cases a.bodd <;> rfl

/-- A two-sided smooth word with right half `K` and, read leftwards, left half `K` without its
first letter. -/
theorem k_two_sided : ∃ y : ℤ → Bool, FC.InX y ∧ (∀ i : ℕ, k i = y i) ∧
    ∀ i : ℕ, k (i+1) = y (-1-i) := by
  have k0 : k 0 = false := by decide
  have h1 := row_unique (ι := Unit) id (fun _ => false) (x := fun _ => k) (fun _ => k0)
    fun _ => k_runs
  have h2 := row_unique (ι := Unit) id (fun _ => !false) (x := fun _ i => k (i+1))
    (fun _ => k_tail_runs.2) fun _ => k_tail_runs.1
  refine ⟨_, zz_inX (ι := Unit) id (fun _ => false) (), fun i => ?_, fun i => ?_⟩
  · rw [← zz_nat, ← h1]
  · rw [← zz_neg, ← h2]

end Mq
end Kol
