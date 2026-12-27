import KolakoskiCore.RangeMain
import KolakoskiCore.Kseq

/-!
# The range theorem for the Kolakoski sequence, with a tower-type bound

K is an instance of the abstract system, with x = k, σ = P, ε = 1:
- (S) holds because 2·val b = 3 + sgn b;
- (E) holds because P maps seg a b onto seg (P a) (P b) through E a.bodd (`E_seg`), and the
  height h(a) = #2 − #1 on [0, a) has the parity of a, so equal heights force equal phases.

Conclusion: the discrepancy D(n) = #2 − #1 among the first n letters is unbounded; the range of D
on [0, N_B] exceeds B for the explicit tower-type N_B = `RG.Nbd B`.
-/

namespace Kol
namespace RG

open Finset

lemma ht_succ (x : ℕ → Bool) (n : ℕ) : ht x (n + 1) = ht x n + sgn (x n) := by
  simp [ht, sum_range_succ]

lemma ht_parity (x : ℕ → Bool) (n : ℕ) : (ht x n - n) % 2 = 0 := by
  induction n with
  | zero => simp [ht]
  | succ n ih =>
    rw [ht_succ]
    rcases Sys.sgn_cases (x n) with h | h <;> rw [h] <;> push_cast <;> omega

lemma seg_eq_map (a n : ℕ) : seg a (a + n) = (List.range n).map fun i => k (a + i) := by
  induction n with
  | zero => simp [seg_self]
  | succ n ih => rw [← add_assoc, seg_snoc (by omega), ih, List.range_succ, List.map_append]; rfl

lemma agree_iff (a a' n : ℕ) : Agree k a a' n ↔ seg a (a + n) = seg a' (a' + n) := by
  rw [seg_eq_map, seg_eq_map]
  constructor
  · intro hg
    exact List.map_congr_left fun i hi => hg i (List.mem_range.mp hi)
  · intro he i hi
    have := congrArg (fun l => l[i]?) he
    simpa [List.getElem?_map, hi] using this

lemma two_P (n : ℕ) : 2 * (P n : ℤ) = 3 * n + 1 * ht k n := by
  induction n with
  | zero => simp [P_zero, ht]
  | succ n ih =>
    rw [P_succ, ht_succ]
    cases hk : k n <;> simp [val, sgn] <;> linarith

lemma bodd_of_mod {a a' : ℕ} (h : a % 2 = a' % 2) : a.bodd = a'.bodd := by
  have e1 := Nat.mod_two_of_bodd a
  have e2 := Nat.mod_two_of_bodd a'
  cases ha : a.bodd <;> cases ha' : a'.bodd <;> simp_all

/-- The Kolakoski sequence as a system with (S) and (E). -/
def KSys : Sys where
  x := k
  σ := P
  ε := 1
  hε := Or.inl rfl
  hS := two_P
  hE := by
    intro a a' n hg hh
    have p1 := ht_parity k a
    have p2 := ht_parity k a'
    have hmod : a % 2 = a' % 2 := by omega
    have hb := bodd_of_mod hmod
    have hs := (agree_iff a a' n).mp hg
    have hP : seg (P a) (P (a + n)) = seg (P a') (P (a' + n)) := by
      rw [← E_seg (by omega), ← E_seg (by omega), hb, hs]
    have hl := congrArg List.length hP
    rw [length_seg, length_seg] at hl
    have m1 := P_mono (show a ≤ a + n by omega)
    have m2 := P_mono (show a' ≤ a' + n by omega)
    rw [agree_iff, show P a + (P (a + n) - P a) = P (a + n) by omega,
      show P a' + (P (a + n) - P a) = P (a' + n) by omega]
    exact hP

/-- Discrepancy of K: #2 − #1 among the first n letters. -/
def D (n : ℕ) : ℤ := ht k n

/-- **Range theorem for K.** For every B, the range of D on [0, N_B] exceeds B. -/
theorem K_range (B : ℕ) : ∃ p ≤ Nbd B, ∃ q ≤ Nbd B, (B : ℤ) < D p - D q :=
  Sys.range_gt (S := KSys) B

/-- **The discrepancy of K is unbounded.** -/
theorem K_unbounded (B : ℕ) : ∃ n, (B : ℤ) < |D n| :=
  Sys.unbounded (S := KSys) B

end RG
end Kol
