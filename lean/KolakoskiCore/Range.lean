import Mathlib

/-!
# The range theorem, abstract form: basic layer

Public note: `results/discrepancy/range-theorem`.

A system is a 0/1 sequence `x` (positions zero-based; `true` is the letter 2) with height
`h n = Σ_{i<n} ±1` (+1 for the letter 2) and a block-end map `σ`, satisfying
- (S) `2σ(n) = 3n + ε·h(n)` with ε = ±1;
- (E) equal words from equal heights have equal expansions.

This file: σ facts (F2, F3(i), F3(ii)), the top of a window, and the relative-top lemma.
-/

namespace Kol
namespace RG

open Finset

def sgn (b : Bool) : ℤ := if b then 1 else -1

def ht (x : ℕ → Bool) (n : ℕ) : ℤ := ∑ i ∈ range n, sgn (x i)

/-- `x` agrees on `[a, a+n)` and `[a', a'+n)`. -/
def Agree (x : ℕ → Bool) (a a' n : ℕ) : Prop := ∀ i < n, x (a + i) = x (a' + i)

structure Sys where
  x : ℕ → Bool
  σ : ℕ → ℕ
  ε : ℤ
  hε : ε = 1 ∨ ε = -1
  hS : ∀ n, 2 * (σ n : ℤ) = 3 * n + ε * ht x n
  hE : ∀ a a' n, Agree x a a' n → ht x a = ht x a' → Agree x (σ a) (σ a') (σ (a + n) - σ a)

variable (S : Sys)

namespace Sys

def h (n : ℕ) : ℤ := ht S.x n

lemma h_zero : S.h 0 = 0 := by simp [h, ht]

lemma h_succ (n : ℕ) : S.h (n + 1) = S.h n + sgn (S.x n) := by
  simp [h, ht, sum_range_succ]

lemma sgn_cases (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]

lemma h_add (a t : ℕ) : S.h (a + t) - S.h a = ∑ i ∈ range t, sgn (S.x (a + i)) := by
  induction t with
  | zero => simp
  | succ t ih => rw [← add_assoc, h_succ, sum_range_succ]; linarith

/-- F2: `2(σ b − σ a) = 3(b − a) + ε(h b − h a)`. -/
lemma F2 (a b : ℕ) : 2 * ((S.σ b : ℤ) - S.σ a) = 3 * ((b : ℤ) - a) + S.ε * (S.h b - S.h a) := by
  have := S.hS a; have := S.hS b; simp only [h]; linarith

lemma σ_zero : S.σ 0 = 0 := by
  have := S.hS 0; simp [ht] at this; exact_mod_cast this

lemma σ_succ (n : ℕ) : S.σ n + 1 ≤ S.σ (n + 1) ∧ S.σ (n + 1) ≤ S.σ n + 2 := by
  have h2 := S.F2 n (n + 1)
  rw [h_succ] at h2
  push_cast at h2
  rcases S.hε with he | he <;> rcases sgn_cases (S.x n) with hs | hs <;> rw [he, hs] at h2 <;>
    constructor <;> omega

lemma σ_strictMono : StrictMono S.σ := strictMono_nat_of_lt_succ fun n => by
  have := S.σ_succ n; omega

/-- F3(i): `b − a ≤ σ b − σ a ≤ 2(b − a)`. -/
lemma F3i {a b : ℕ} (hab : a ≤ b) : b - a + S.σ a ≤ S.σ b ∧ S.σ b ≤ S.σ a + 2 * (b - a) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction t with
  | zero => simp
  | succ t ih =>
    have := S.σ_succ (a + t); have := ih (by omega)
    rw [← add_assoc]; constructor <;> omega

def it (j n : ℕ) : ℕ := S.σ^[j] n

lemma it_zero_left (n : ℕ) : S.it 0 n = n := rfl
lemma it_succ (j n : ℕ) : S.it (j + 1) n = S.σ (S.it j n) := by
  simp [it, Function.iterate_succ_apply']

lemma it_strictMono (j : ℕ) : StrictMono (S.it j) := S.σ_strictMono.iterate j

lemma it_mono (j : ℕ) : Monotone (S.it j) := (S.it_strictMono j).monotone

lemma it_zero (j : ℕ) : S.it j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [it_succ, ih, σ_zero]

/-- F3(i) iterated. -/
lemma it_F3i (j : ℕ) {a b : ℕ} (hab : a ≤ b) :
    b - a + S.it j a ≤ S.it j b ∧ S.it j b ≤ S.it j a + 2 ^ j * (b - a) := by
  induction j with
  | zero => simp [it]; omega
  | succ j ih =>
    rw [it_succ, it_succ]
    have hm := S.it_mono j hab
    have := S.F3i hm
    constructor
    · omega
    · have h2 : 2 * (S.it j b - S.it j a) ≤ 2 * (2 ^ j * (b - a)) := by omega
      rw [pow_succ]; nlinarith

/-- F3(ii), integer form: if `|h(σ^i b) − h(σ^i a)| ≤ B` for `i < j`, then
`3^j(b−a) − B(3^j − 2^j) ≤ 2^j(σ^j b − σ^j a) ≤ 3^j(b−a) + B(3^j − 2^j)`. -/
lemma F3ii (B : ℤ) (a b j : ℕ) (hB : ∀ i < j, |S.h (S.it i b) - S.h (S.it i a)| ≤ B) :
    3 ^ j * ((b : ℤ) - a) - B * (3 ^ j - 2 ^ j) ≤ 2 ^ j * ((S.it j b : ℤ) - S.it j a) ∧
    2 ^ j * ((S.it j b : ℤ) - S.it j a) ≤ 3 ^ j * ((b : ℤ) - a) + B * (3 ^ j - 2 ^ j) := by
  induction j with
  | zero => simp [it]
  | succ j ih =>
    have ih := ih fun i hi => hB i (by omega)
    have hj := hB j (by omega)
    have f2 := S.F2 (S.it j a) (S.it j b)
    rw [← it_succ, ← it_succ] at f2
    have he : |S.ε| = 1 := by rcases S.hε with h | h <;> simp [h]
    have hb := abs_le.mp hj
    have hp : (0 : ℤ) ≤ 2 ^ j := by positivity
    have key : |S.ε * (S.h (S.it j b) - S.h (S.it j a))| ≤ B := by rw [abs_mul, he, one_mul]; exact hj
    have k2 := abs_le.mp key
    set e := S.ε * (S.h (S.it j b) - S.h (S.it j a))
    set Dj := (S.it j b : ℤ) - S.it j a
    have hD : 2 ^ (j + 1) * ((S.it (j + 1) b : ℤ) - S.it (j + 1) a) = 3 * (2 ^ j * Dj) + 2 ^ j * e := by
      rw [pow_succ]; linear_combination (2 ^ j : ℤ) * f2
    have q1 := mul_le_mul_of_nonneg_left k2.1 hp
    have q2 := mul_le_mul_of_nonneg_left k2.2 hp
    rw [hD]
    constructor
    · have : (3 : ℤ) ^ (j + 1) * ((b : ℤ) - a) - B * (3 ^ (j + 1) - 2 ^ (j + 1)) =
          3 * (3 ^ j * ((b : ℤ) - a) - B * (3 ^ j - 2 ^ j)) - 2 ^ j * B := by ring
      rw [this]; nlinarith [ih.1]
    · have : (3 : ℤ) ^ (j + 1) * ((b : ℤ) - a) + B * (3 ^ (j + 1) - 2 ^ (j + 1)) =
          3 * (3 ^ j * ((b : ℤ) - a) + B * (3 ^ j - 2 ^ j)) + 2 ^ j * B := by ring
      rw [this]; nlinarith [ih.2]

/-! ### Top of a window -/

/-- The maximum of h on `[a, a + len]`. -/
def top (a len : ℕ) : ℤ := (range (len + 1)).sup' nonempty_range_add_one fun t => S.h (a + t)

lemma le_top {a len t : ℕ} (ht : t ≤ len) : S.h (a + t) ≤ S.top a len :=
  le_sup' (f := fun t => S.h (a + t)) (mem_range.mpr (by omega))

lemma top_attained (a len : ℕ) : ∃ t ≤ len, S.top a len = S.h (a + t) := by
  obtain ⟨t, ht, he⟩ := exists_mem_eq_sup' (nonempty_range_add_one (n := len)) fun t => S.h (a + t)
  exact ⟨t, by simp at ht; omega, he⟩

/-- Windows: `[a, a+len] ⊆ [a', a'+len']` gives `top a len ≤ top a' len'`. -/
lemma top_mono {a len a' len' : ℕ} (h1 : a' ≤ a) (h2 : a + len ≤ a' + len') :
    S.top a len ≤ S.top a' len' := by
  obtain ⟨t, ht, he⟩ := S.top_attained a len
  rw [he, show a + t = a' + (a - a' + t) by omega]
  exact S.le_top (by omega)

lemma h_shift {a a' n : ℕ} (hg : Agree S.x a a' n) {t : ℕ} (ht : t ≤ n) :
    S.h (a + t) - S.h a = S.h (a' + t) - S.h a' := by
  rw [h_add, h_add]
  exact sum_congr rfl fun i hi => by rw [hg i (by simp at hi; omega)]

/-- The relative top depends only on the word. -/
lemma top_rel {a a' n : ℕ} (hg : Agree S.x a a' n) :
    S.top a n - S.h a = S.top a' n - S.h a' := by
  have side : ∀ {a a'}, Agree S.x a a' n → S.top a n - S.h a ≤ S.top a' n - S.h a' := by
    intro a a' hg
    obtain ⟨t, ht, he⟩ := S.top_attained a n
    have := S.h_shift hg ht
    have := S.le_top (a := a') ht
    linarith
  exact le_antisymm (side hg) (side fun i hi => (hg i hi).symm)

/-- The block lengths over a word depend only on the word. -/
lemma σ_len {a a' n : ℕ} (hg : Agree S.x a a' n) :
    S.σ (a + n) - S.σ a = S.σ (a' + n) - S.σ a' := by
  have f1 := S.F2 a (a + n); have f2 := S.F2 a' (a' + n)
  have := S.h_shift hg le_rfl
  have m1 := S.σ_strictMono.monotone (Nat.le_add_right a n)
  have m2 := S.σ_strictMono.monotone (Nat.le_add_right a' n)
  push_cast at f1 f2
  have : 2 * ((S.σ (a + n) : ℤ) - S.σ a) = 2 * ((S.σ (a' + n) : ℤ) - S.σ a') := by
    rw [f1, f2, this]; ring
  omega

end Sys
end RG
end Kol
