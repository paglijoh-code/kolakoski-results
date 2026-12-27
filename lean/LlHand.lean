import FinFreq

/-! limit-laws (1.4): letter sums of factors of K, by hand. -/
namespace Kol.Ll
open List
open Kol.FS (Band)

/-- Three odd runs of the same length among five consecutive ones do not occur. -/
lemma no_five (a : ℕ) : ¬ (k a = k (a+2) ∧ k (a+2) = k (a+4)) := by
  rintro ⟨h1,h2⟩
  have t1 := no_111 a
  have t2 := no_111 (a+2)
  have n1 := FC.no_222 a
  have n2 := FC.no_222 (a+2)
  have e1 : k a ≠ k (a+1) := by
    intro e
    cases h : k a <;> simp_all
  have e2 : k (a+3) ≠ k (a+2) := by
    intro e
    cases h : k (a+2) <;> simp_all [Nat.add_assoc]
  obtain ⟨j,j1,j2⟩ := exists_run (a+1)
  have s0 := P_succ j
  have s1 : P (j+2) = _ := P_succ (j+1)
  have s2 : P (j+3) = _ := P_succ (j+2)
  have r0 := fun i (h : P j ≤ i) (h' : i < P (j+1)) => k_run h h'
  have r1 := fun i (h : P (j+1) ≤ i) (h' : i < P (j+2)) => k_run (c := j+1) h h'
  have r2 := fun i (h : P (j+2) ≤ i) (h' : i < P (j+3)) => k_run (c := j+2) h h'
  have ea : P j = a+1 := by
    by_contra ne
    exact e1 ((r0 a (by omega) (by omega)).trans (r0 (a+1) j1 j2).symm)
  have e3 : k (a+1) ≠ k (a+2) := h1 ▸ e1.symm
  have v0 : k j = false := by
    cases h : k j
    · rfl
    · rw [h] at s0; simp only [val_true] at s0
      exact absurd ((r0 (a+1) (by omega) (by omega)).trans (r0 (a+2) (by omega) (by omega)).symm) e3
  rw [v0] at s0; simp only [val_false] at s0
  have v1 : k (j+1) = false := by
    cases h : k (j+1)
    · rfl
    · rw [h] at s1; simp only [val_true] at s1
      exact absurd ((r1 (a+2) (by omega) (by omega)).trans (r1 (a+3) (by omega) (by omega)).symm)
        e2.symm
  rw [v1] at s1; simp only [val_false] at s1
  have v2 : k (j+2) = false := by
    cases h : k (j+2)
    · rfl
    · rw [h] at s2; simp only [val_true] at s2
      refine absurd ((r2 (a+3) (by omega) (by omega)).trans
        (r2 (a+4) (by omega) (by omega)).symm) ?_
      rw [← h2]; exact e2
  have := no_111 j
  simp_all

lemma three (a : ℕ) : 4 ≤ val (k a)+val (k (a+2))+val (k (a+4)) ∧
    val (k a)+val (k (a+2))+val (k (a+4)) ≤ 5 := by
  have := no_five a
  cases h1 : k a <;> cases h2 : k (a+2) <;> cases h3 : k (a+4) <;> simp_all

/-- Six consecutive complete runs. -/
lemma six_runs (a : ℕ) : P a+8 ≤ P (a+6) ∧ P (a+6) ≤ P a+10 ∧
    13*(P (a+6)-P a) ≤ 9*(P (P (a+6))-P (P a)) ∧
    9*(P (P (a+6))-P (P a)) ≤ 14*(P (a+6)-P a) := by
  have o := three a
  have e := three (a+1)
  have s (i : ℕ) : P (a+i+1) = P (a+i)+val (k (a+i)) := P_succ _
  have q (i : ℕ) : P (P (a+i+1)) = P (P (a+i))+val (k (a+i))*val ((a+i).bodd) := by
    rw [s]
    have h0 := k_P (a+i)
    cases h : k (a+i)
    · simp only [val_false,one_mul]; rw [P_succ,h0]
    · have h1 : k (P (a+i)+1) = (a+i).bodd := by
        rw [k_run (c := a+i) (by omega) (by rw [s,h]; simp)]
      simp only [val_true]
      rw [show P (a+i)+2 = P (a+i)+1+1 from rfl,P_succ,P_succ,h0,h1]; ring
  have s0 := s 0; have s1 := s 1; have s2 := s 2; have s3 := s 3; have s4 := s 4; have s5 := s 5
  have q0 := q 0; have q1 := q 1; have q2 := q 2; have q3 := q 3; have q4 := q 4; have q5 := q 5
  simp only [Nat.add_assoc,Nat.reduceAdd,Nat.add_zero] at *
  cases h : a.bodd <;> simp [h] at q0 q1 q2 q3 q4 q5 <;> omega

lemma many_runs (a n : ℕ) : P a+n ≤ P (a+6*n) ∧
    13*(P (a+6*n)-P a) ≤ 9*(P (P (a+6*n))-P (P a)) ∧
    9*(P (P (a+6*n))-P (P a)) ≤ 14*(P (a+6*n)-P a) ∧ P (P a) ≤ P (P (a+6*n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := six_runs (a+6*n)
    have m := P_mono (show P (a+6*n) ≤ P (a+6*n+6) by omega)
    rw [show a+6*(n+1) = a+6*n+6 by ring]
    omega

/-- **(1.4).** The letter sum of a factor of K is between 13/9 and 14/9 of its length, up to a
constant. -/
theorem band_hand : Band (13/9) (14/9) 40 := by
  intro u v uv
  have key : 13*(v-u) ≤ 9*(P v-P u)+360 ∧ 9*(P v-P u) ≤ 14*(v-u)+360 ∧ P u ≤ P v := by
    obtain ⟨a,a1,a2⟩ := exists_run u
    have s := P_succ a
    have w : val (k a) ≤ 2 := by cases k a <;> decide
    have L (x n : ℕ) : P x+n ≤ P (x+n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have := P_succ (x+n)
        have : 1 ≤ val (k (x+n)) := by cases k (x+n) <;> decide
        rw [← Nat.add_assoc x]; omega
    have H (x n : ℕ) : P (x+n) ≤ P x+2*n := by
      induction n with
      | zero => simp
      | succ n ih =>
        have := P_succ (x+n)
        have : val (k (x+n)) ≤ 2 := by cases k (x+n) <;> decide
        rw [← Nat.add_assoc]; omega
    have uvm := P_mono uv
    by_cases c : v < P a+12
    · have h1 := L u (v-u)
      have h2 := H u (v-u)
      rw [show u+(v-u) = v by omega] at h1 h2
      omega
    have ex : ∃ n, v < P (a+6*(n+1)) := ⟨v,by have := (many_runs a (v+1)).1; omega⟩
    classical
    obtain ⟨n,hn,mn⟩ : ∃ n, v < P (a+6*(n+1)) ∧ P (a+6*n) ≤ v := by
      refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
      rcases e : Nat.find ex with _ | m
      · simp only [Nat.mul_zero,Nat.add_zero]; omega
      · exact not_lt.1 (Nat.find_min ex (show m < _ by omega))
    have x := six_runs (a+6*n)
    rw [show a+6*(n+1) = a+6*n+6 by ring] at hn
    obtain ⟨m0,m1,m2,m3⟩ := many_runs a n
    have h1 := L (P (a+6*n)) (v-P (a+6*n))
    have h2 := H (P (a+6*n)) (v-P (a+6*n))
    rw [show P (a+6*n)+(v-P (a+6*n)) = v by omega] at h1 h2
    have h3 := L (P a) (u-P a)
    have h4 := H (P a) (u-P a)
    rw [show P a+(u-P a) = u by omega] at h3 h4
    omega
  obtain ⟨h1,h2,h3⟩ := key
  zify [uv,h3] at h1 h2
  have r1 : (13 : ℝ)*(v-u) ≤ 9*(P v-P u)+360 := by exact_mod_cast h1
  have r2 : (9 : ℝ)*(P v-P u) ≤ 14*(v-u)+360 := by exact_mod_cast h2
  constructor <;> linarith

end Kol.Ll
#print axioms Kol.Ll.band_hand
