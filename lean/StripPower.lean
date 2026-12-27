import StripPack

namespace Kol.Strips
open Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z h g u v k t : ℕ}

noncomputable def exponent (m : ℕ) : ℝ := ((↑(2*m : ℕ) : ℝ))⁻¹

lemma uBound (n : ℕ) : Kol.u n ≤ 2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [u_succ,pow_succ]
    have := PR.P_le_two (Kol.u n)
    omega

lemma power (hm : 0 < m) (h : x ≤ 2^(b*(2*m))) :
    (x:ℝ)^exponent m ≤ ((2^b : ℕ):ℝ) := by
  have e : (x:ℝ) ≤ (↑(2^b : ℕ) : ℝ)^(2*m) := by
    rw [pow_mul] at h
    exact_mod_cast h
  unfold exponent
  exact (Real.rpow_le_rpow (by positivity) e (by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast (by positivity) (by omega))

lemma chooseHeight (hm : 0 < m) (A : ℕ) :
    ∃ B, ∀ x ≥ B, ∃ b, Kol.u (A+b*m) ≤ x ∧ (x:ℝ)^exponent m ≤ ((2^b : ℕ):ℝ) := by
  let F (j : ℕ) := Kol.u (A+j*m)
  have mono : StrictMono F := by
    intro l r h
    exact (strictMono_nat_of_lt_succ u_lt_succ)
      (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h hm) A)
  let C := A+m+1
  refine ⟨F C,?_⟩
  intro x hx
  have p : ∃ j, x < F j := ⟨x+1,(Nat.lt_succ_self x).trans_le (mono.id_le (x+1))⟩
  have hi := Nat.find_spec p
  have less := mono.lt_iff_lt.mp (hx.trans_lt hi)
  let b := Nat.find p-1
  have hb : C ≤ b := by unfold b; omega
  have r : x < F (b+1) := by rwa [show b+1 = Nat.find p by unfold b; omega]
  refine ⟨b,le_of_not_gt (Nat.find_min p (show b < Nat.find p by unfold b; omega)),power hm ?_⟩
  have h := r.le.trans (uBound _)
  apply h.trans
  apply Nat.pow_le_pow_right (by decide)
  have z := Nat.le_mul_of_pos_right b hm
  unfold C at hb
  rw [Nat.succ_mul,← Nat.mul_assoc,Nat.mul_comm b 2,Nat.mul_assoc]
  omega

def Abundant (a m : ℕ) := ∀ i c : ℕ, ∃ B : ℕ, ∀ x ≥ B, ∃ N : ℕ,
    (x:ℝ)^exponent m ≤ (N:ℝ) ∧ Pack a i x (N*2^c)

theorem abundant (s : a = 3 ∨ a = 5) (ax : a < x) (tie : Tie a x) :
    ∃ m > 0, 0 < exponent m ∧ Abundant a m := by
  obtain ⟨m,hm,p⟩ := fork s ax tie
  obtain ⟨D,w⟩ := window s ax tie
  obtain ⟨K,h⟩ := occupied s ax tie
  refine ⟨m,hm,by unfold exponent; positivity,?_⟩
  intro i c
  let A := D+i+(K+1)+c*m
  obtain ⟨B,t⟩ := chooseHeight hm A
  refine ⟨B,?_⟩
  intro y hy
  obtain ⟨b,lo,r⟩ := t y hy
  obtain ⟨d,j⟩ := w (A+b*m) (by unfold A; omega) y lo
  obtain ⟨z,q⟩ := h (K+1) (by omega)
  rw [show A+b*m-D = i+(b+c)*m+(K+1) by unfold A; rw [Nat.add_mul]; omega] at j
  refine ⟨2^b,r,?_⟩
  rw [← pow_add]
  exact many p (b+c) (inside (by omega) (by omega) q j)

#print axioms abundant
end Kol.Strips
