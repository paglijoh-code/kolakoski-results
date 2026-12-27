/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.SRWord
import Mathlib.Tactic

/-!
# The self-reader over `{5, 10, 15}`: the word

A variant of the word of the note *self-reader-control* (Theorem D). Run `i` has length `X i`
and letter `col (i % 5) (i / 5 + Z i)`; `φ i m` says that the height-`m` ancestor of `i` is the
last child of its run, and `Z i` counts the `j` for which the heights
`4^(j+1), …, 2·4^(j+1)` are all last.
-/

namespace Kol
namespace CT
open Finset
open SR (P P_succ P_zero)

/-- The letter of a run of class `c` with bit `e`. -/
def col (c e : ℕ) : ℕ :=
  if c = 0 then 5 else if c = 1 then 10 else if c = 2 then (if e % 2 = 1 then 15 else 5)
  else if c = 3 then (if e % 2 = 1 then 5 else 15) else 10

/-- Pattern `j`: the heights `4^(j+1), …, 2·4^(j+1)` are all last. -/
def pat (j : ℕ) (φ : ℕ → Bool) : Prop := ∀ m ∈ Finset.Icc (4 ^ (j + 1)) (2 * 4 ^ (j + 1)), φ m = true

instance (j φ) : Decidable (pat j φ) := by unfold pat; infer_instance

/-- The number of patterns of index below `N`. -/
def Zn (N : ℕ) (φ : ℕ → Bool) : ℕ := ((range N).filter fun j => pat j φ).card

def zl (l : List Bool) : ℕ := Zn l.length fun m => l.getD m false

/-- The records (letter, last-child history) of the children of `k`. -/
def kids (k : ℕ) (r : ℕ × List Bool) : List (ℕ × List Bool) :=
  (List.range r.1).map fun d => (col (k % 5) (k / 5 + zl r.2), decide (d + 1 = r.1) :: r.2)

/-- What is written after runs `0, …, k`. -/
def W : ℕ → List (ℕ × List Bool)
  | 0 => (List.range 5).map fun d => (5, [decide (d + 1 = 5)])
  | k + 1 => W k ++ kids (k + 1) ((W k).getD (k + 1) (5, []))

def rcd (k : ℕ) : ℕ × List Bool := (W k).getD k (5, [])

/-- The word. -/
def X (k : ℕ) : ℕ := (rcd k).1

/-- `φ k m`: the height-`m` ancestor of `k` is the last child of its run. -/
def φ (k m : ℕ) : Bool := (rcd k).2.getD m false

/-- The mark of index `k`. -/
def Z (k : ℕ) : ℕ := zl (rcd k).2

#guard (List.range 40).map X = [5, 5, 5, 5, 5, 10, 10, 10, 10, 10, 5, 5, 5, 5, 5, 15, 15, 15, 15,
  15, 10, 10, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 10, 10, 10, 10, 10]

lemma col_pos (c e : ℕ) : col c e = 5 ∨ col c e = 10 ∨ col c e = 15 := by
  unfold col; split_ifs <;> simp

lemma W_prefix (k n : ℕ) : W k <+: W (k + n) := by
  induction n with
  | zero => exact List.prefix_rfl
  | succ n ih => exact ih.trans (by rw [← add_assoc, W]; exact List.prefix_append _ _)

lemma W_letter (k : ℕ) : ∀ r ∈ W k, r.1 = 5 ∨ r.1 = 10 ∨ r.1 = 15 := by
  induction k with
  | zero => intro r hr; simp only [W, List.mem_map] at hr; obtain ⟨_, _, rfl⟩ := hr; simp
  | succ k ih =>
    intro r hr; rw [W, List.mem_append] at hr
    rcases hr with hr | hr
    · exact ih r hr
    · simp only [kids, List.mem_map] at hr; obtain ⟨_, _, rfl⟩ := hr; exact col_pos _ _

lemma W_len (k : ℕ) : k + 1 < (W k).length := by
  induction k with
  | zero => simp [W]
  | succ k ih =>
    rw [W, List.length_append, kids, List.length_map, List.length_range,
      List.getD_eq_getElem _ _ ih]
    have := W_letter k _ (List.getElem_mem ih)
    omega

lemma getD_prefix' {l l' : List (ℕ × List Bool)} (h : l <+: l') {y : ℕ} (hy : y < l.length) (d) :
    l.getD y d = l'.getD y d := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hy]

lemma W_getD {k j : ℕ} (hj : j < (W k).length) : (W k).getD j (5, []) = rcd j := by
  rcases Nat.le_total k j with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h; exact getD_prefix' (W_prefix k n) hj _
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (getD_prefix' (W_prefix j n) (by have := W_len j; omega) _).symm

lemma X_val (k : ℕ) : X k = 5 ∨ X k = 10 ∨ X k = 15 := by
  have h : k < (W k).length := by have := W_len k; omega
  have := W_letter k _ (List.getElem_mem h)
  rwa [← List.getD_eq_getElem _ (5, []) h] at this

lemma X_pos (k : ℕ) : 1 ≤ X k := by have := X_val k; omega

lemma X_zero : X 0 = 5 := by decide

lemma W_length (k : ℕ) : (W k).length = P X (k + 1) := by
  induction k with
  | zero => rw [P_succ, P_zero, X_zero]; simp [W]
  | succ k ih =>
    rw [W, List.length_append, kids, List.length_map, List.length_range, W_getD (W_len k), ih,
      P_succ X (k + 1)]; rfl

/-- Records of children. -/
lemma rcd_child {i d : ℕ} (hd : d < X i) :
    rcd (P X i + d) = (col (i % 5) (i / 5 + Z i),
      decide (d + 1 = X i) :: (if i = 0 then [] else (rcd i).2)) := by
  have hl : P X i + d < (W i).length := by rw [W_length, P_succ]; omega
  rw [← W_getD hl]
  cases i with
  | zero =>
    rw [X_zero] at hd
    rw [P_zero, zero_add, W, List.getD_eq_getElem _ _ (by simpa using hd)]
    simp [col, X_zero]
  | succ i =>
    rw [W, W_getD (W_len i), List.getD_append_right _ _ _ _ (by rw [W_length]; omega), W_length,
      Nat.add_sub_cancel_left, kids, List.getD_eq_getElem _ _ (by simpa [X] using hd)]
    simp only [List.getElem_map, List.getElem_range, X, Z, Nat.succ_ne_zero, ite_false]
    congr

lemma X_child {i d : ℕ} (hd : d < X i) : X (P X i + d) = col (i % 5) (i / 5 + Z i) := by
  rw [X, rcd_child hd]

lemma φ_zero (m : ℕ) : φ 0 m = false := by
  have h : (rcd 0).2 = [false] := by
    have := rcd_child (i := 0) (d := 0) (by rw [X_zero]; norm_num)
    rw [P_zero] at this; rw [this, X_zero]; simp
  unfold φ; rw [h]; rcases m with _ | m <;> simp

lemma φ_child_zero {i d : ℕ} (hd : d < X i) : φ (P X i + d) 0 = decide (d + 1 = X i) := by
  rw [φ, rcd_child hd]; rfl

lemma φ_child_succ {i d : ℕ} (hd : d < X i) (m : ℕ) : φ (P X i + d) (m + 1) = φ i m := by
  rw [φ, rcd_child hd]
  by_cases h : i = 0
  · subst h; rw [φ_zero]; simp
  · simp [h, φ]

/-- Histories are not longer than the index. -/
lemma rcd_len (k : ℕ) : (rcd k).2.length ≤ k + 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨i, hi, h1, h2⟩ := SR.exists_par X_pos k
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    have hd : d < X i := by rw [P_succ] at h2; omega
    rw [rcd_child hd]
    by_cases h : i = 0
    · simp [h]
    · have h3 := SR.P_add_ge X_pos 1 (i - 1)
      rw [show 1 + (i - 1) = i by omega] at h3
      have : P X 1 = 5 := by rw [P_succ, P_zero, X_zero]
      have := ih i (by omega)
      simp only [h, ite_false, List.length_cons]; omega

lemma φ_high {k m : ℕ} (h : k < m) : φ k m = false := by
  rw [φ, List.getD_eq_default]; have := rcd_len k; omega

lemma lt_four_pow (j : ℕ) : j + 1 < 4 ^ (j + 1) := Nat.lt_pow_self (by norm_num)

lemma pat_high {k j : ℕ} (h : k ≤ j) : ¬ pat j (φ k) := fun hp => by
  have := hp (4 ^ (j + 1)) (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
  rw [φ_high (by have := lt_four_pow j; omega)] at this; exact absurd this (by simp)

lemma Z_eq {k N : ℕ} (h : k ≤ N) : Z k = Zn N (φ k) := by
  have key : ∀ M, (rcd k).2.length ≤ M → Zn M (φ k) = Z k := by
    intro M hM
    unfold Z zl Zn
    congr 1; ext j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨-, hp⟩
      refine ⟨?_, hp⟩
      by_contra hc
      have := hp (4 ^ (j + 1)) (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
      rw [φ, List.getD_eq_default _ _ (by have := lt_four_pow j; omega)] at this
      exact absurd this (by simp)
    · rintro ⟨h, hp⟩; exact ⟨by omega, hp⟩
  rw [← key (k + 1 + N) (by have := rcd_len k; omega)]
  unfold Zn; congr 1; ext j
  simp only [mem_filter, mem_range]
  exact ⟨fun ⟨_, hp⟩ => ⟨by by_contra hc; exact pat_high (by omega) hp, hp⟩,
    fun ⟨h, hp⟩ => ⟨by omega, hp⟩⟩

/-! ### Self-reading -/

/-- The letter of run `i`. -/
def cl (i : ℕ) : ℕ := col (i % 5) (i / 5 + Z i)

lemma X_run {i d : ℕ} (hd : d < X i) : X (P X i + d) = cl i := X_child hd

lemma cl_eq (i : ℕ) : cl i = X (P X i) := (X_run (d := 0) (X_pos i)).symm

/-- The marks only see heights at least 4, so they are constant on a run. -/
lemma pat_congr {φ ψ : ℕ → Bool} (h : ∀ m, 4 ≤ m → φ m = ψ m) (j : ℕ) : pat j φ ↔ pat j ψ := by
  have : 4 ≤ 4 ^ (j + 1) := by rw [pow_succ]; have := Nat.pow_pos (n := j) (show 0 < 4 by norm_num); omega
  unfold pat
  exact forall₂_congr fun m hm => by rw [h m (by have := (Finset.mem_Icc.1 hm).1; omega)]

lemma Zn_congr {φ ψ : ℕ → Bool} (h : ∀ m, 4 ≤ m → φ m = ψ m) (N : ℕ) : Zn N φ = Zn N ψ := by
  unfold Zn; congr 1; ext j; simp only [mem_filter, pat_congr h j]

lemma Z_run {i d d' : ℕ} (hd : d < X i) (hd' : d' < X i) : Z (P X i + d) = Z (P X i + d') := by
  rw [Z_eq (N := P X i + d + d') (by omega), Z_eq (N := P X i + d + d') (by omega)]
  refine Zn_congr (fun m hm => ?_) _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 4 + m = (3 + m) + 1 by ring, φ_child_succ hd, φ_child_succ hd']

lemma five_dvd_P (i : ℕ) : 5 ∣ P X i := by
  induction i with
  | zero => simp
  | succ i ih => rw [P_succ]; have := X_val i; omega

/-- The five indices of a block carry the same mark. -/
lemma Z_block (q : ℕ) {r : ℕ} (hr : r < 5) : Z (5 * q + r) = Z (5 * q) := by
  obtain ⟨i, hi, h1, h2⟩ := SR.exists_par X_pos (5 * q)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
  have h5 := five_dvd_P i
  have := X_val i
  rw [P_succ] at h2
  rw [hd, add_assoc]
  exact Z_run (by omega) (by omega)

lemma cl_block (q : ℕ) : cl (5 * q) = 5 ∧ cl (5 * q + 1) = 10 ∧
    cl (5 * q + 2) = (if (q + Z (5 * q)) % 2 = 1 then 15 else 5) ∧
    cl (5 * q + 3) = (if (q + Z (5 * q)) % 2 = 1 then 5 else 15) ∧ cl (5 * q + 4) = 10 := by
  unfold cl
  rw [Z_block q (r := 1) (by omega), Z_block q (r := 2) (by omega), Z_block q (r := 3) (by omega),
    Z_block q (r := 4) (by omega)]
  simp only [show 5 * q % 5 = 0 by omega, show (5 * q + 1) % 5 = 1 by omega,
    show (5 * q + 2) % 5 = 2 by omega, show (5 * q + 3) % 5 = 3 by omega,
    show (5 * q + 4) % 5 = 4 by omega, show (5 * q + 2) / 5 = q by omega,
    show (5 * q + 3) / 5 = q by omega]
  simp [col]

/-- Adjacent runs carry different letters. -/
theorem cl_ne (i : ℕ) : cl (i + 1) ≠ cl i := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := cl_block (i / 5)
  have h5 := (cl_block (i / 5 + 1)).1
  have hm : i % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hi : i = 5 * (i / 5) + i % 5 := by omega
  rcases (by omega : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4) with
    e | e | e | e | e <;> rw [e] at hi <;> rw [hi]
  · rw [show 5 * (i / 5) + 0 + 1 = 5 * (i / 5) + 1 by ring, h1, add_zero, h0]; norm_num
  · rw [show 5 * (i / 5) + 1 + 1 = 5 * (i / 5) + 2 by ring, h2, h1]; split_ifs <;> norm_num
  · rw [show 5 * (i / 5) + 2 + 1 = 5 * (i / 5) + 3 by ring, h2, h3]; split_ifs <;> norm_num
  · rw [show 5 * (i / 5) + 3 + 1 = 5 * (i / 5) + 4 by ring, h3, h4]; split_ifs <;> norm_num
  · rw [show 5 * (i / 5) + 4 + 1 = 5 * (i / 5 + 1) by ring, h5, h4]; norm_num

/-- **Exact self-reading.** `X` is constant on `[P i, P (i+1))`, consecutive intervals carry
different letters, and the `i`-th interval has length `X i`: the maximal runs of `X` have lengths
`X 0, X 1, …`. -/
theorem self_reading : (∀ i d, d < X i → X (P X i + d) = X (P X i)) ∧
    (∀ i, X (P X (i + 1)) ≠ X (P X i)) ∧ (∀ i, P X (i + 1) = P X i + X i) ∧ P X 0 = 0 :=
  ⟨fun i d hd => by rw [X_run hd, cl_eq], fun i => by rw [← cl_eq, ← cl_eq]; exact cl_ne i,
    fun i => P_succ X i, rfl⟩

/-! ### The square identity `P³ = 9 P²` -/

lemma P_run {i d : ℕ} (hd : d ≤ X i) : P X (P X i + d) = P X (P X i) + d * cl i := by
  induction d with
  | zero => simp
  | succ d ih => rw [← add_assoc, P_succ, ih (by omega), X_run (by omega)]; ring

lemma PP_succ (i : ℕ) : P X (P X (i + 1)) = P X (P X i) + X i * cl i := by
  rw [P_succ X i, P_run le_rfl]

lemma PP_block (q : ℕ) (L : ℕ) (h : ∀ r < 5, X (5 * q + r) = L) :
    P X (P X (5 * q + 5)) = P X (P X (5 * q)) + 45 * L := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := cl_block q
  rw [show 5 * q + 5 = 5 * q + 4 + 1 by ring, PP_succ, show 5 * q + 4 = 5 * q + 3 + 1 by ring,
    PP_succ, show 5 * q + 3 = 5 * q + 2 + 1 by ring, PP_succ,
    show 5 * q + 2 = 5 * q + 1 + 1 by ring, PP_succ, PP_succ]
  have e0 := h 0 (by omega)
  rw [add_zero] at e0
  rw [show 5 * q + 1 + 1 = 5 * q + 2 by ring, show 5 * q + 2 + 1 = 5 * q + 3 by ring,
    show 5 * q + 3 + 1 = 5 * q + 4 by ring, h0, h1, h2, h3, h4, e0, h 1 (by omega), h 2 (by omega),
    h 3 (by omega), h 4 (by omega)]
  split_ifs <;> ring

theorem PPP (i : ℕ) : P X (P X (P X i)) = 9 * P X (P X i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have key : ∀ n, 5 * n ≤ X i →
        P X (P X (P X i + 5 * n)) = P X (P X (P X i)) + 45 * cl i * n := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        intro hn
        obtain ⟨q, hq⟩ := five_dvd_P i
        have := PP_block (q + n) (cl i) fun r hr => by
          rw [show 5 * (q + n) + r = P X i + (5 * n + r) by omega]; exact X_run (by omega)
        rw [show 5 * (q + n) + 5 = P X i + 5 * (n + 1) by omega,
          show 5 * (q + n) = P X i + 5 * n by omega, ihn (by omega)] at this
        rw [this]; ring
    obtain ⟨n, hn⟩ : ∃ n, X i = 5 * n := by have := X_val i; exact ⟨X i / 5, by omega⟩
    rw [P_succ X i]
    have h1 := key n (by omega)
    rw [← hn] at h1
    rw [h1, ih, ← P_succ X i, PP_succ, hn]; ring

/-- Tile boundaries at every height. -/
theorem P_iter (n i : ℕ) : (P X)^[n + 2] i = 9 ^ n * P X (P X i) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, Function.iterate_succ_apply, ih, PPP]; ring

end CT
end Kol
