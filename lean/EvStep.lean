import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# structure/even-spreading, §8.1–8.2: the rules of the first imitation

The states of the length trees below an even state, the choice of the difference T, and a function Φ of
the state whose mean over the two children is at most 99/100 of its value. It replaces the return times
of the note: Φ is r^{v₂(s)} + 100·s^{−1/4} at an even state, with r² = 1/2.
-/

namespace Kol.Ev

/-- The exponent of 2 in s. -/
noncomputable abbrev v2 (s : ℕ) : ℕ := multiplicity 2 s

lemma v2_eq {m t : ℕ} (ht : Odd t) : v2 (2^m*t) = m := by
  have a : ¬2 ∣ t := by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.2 ht
  refine multiplicity_eq_of_dvd_of_not_dvd (Dvd.intro _ rfl) fun h => a ?_
  rw [pow_succ] at h
  exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h

lemma v2_pos {z : ℕ} (h : 2 ∣ z) (h0 : z ≠ 0) : 1 ≤ v2 z := one_le_multiplicity_of_dvd h0 h

/-- The states: an even state, an odd state, and the two children of an even state. -/
inductive Nd
  | E (s : ℕ)
  | O (s : ℕ)
  | M (s : ℕ) (b : Bool)

/-- The difference T at the first child of an even state of length s. The first case is the capped one. -/
noncomputable def Tt (s : ℕ) : ℤ :=
  if 3*s/2 < (8*2^v2 s)^2 then (if v2 s = 1 then 1 else if v2 s = 2 then 2 else 0)
  else (3*(3*s/2):ℤ)%(16*2^v2 s)-8*2^v2 s

/-- The lengths of the grandchildren. -/
noncomputable def zz (s : ℕ) (e : Bool) : ℕ := ((3*(3*s/2)+if e then Tt s else -Tt s:ℤ)/2).toNat

/-- The shape of T and of the grandchildren. -/
lemma forms {s : ℕ} (h : 2 ∣ s) (h0 : 2 ≤ s) : ∃ m t : ℕ, Odd t ∧ s = 2^(m+1)*t ∧ v2 s = m+1 ∧
    ((((8*2^(m+1))^2 ≤ 3*s/2 ∧ |Tt s| ≤ 8*2^(m+1)) ∧ (∃ o, Odd o ∧ (zz s false) = 2^(m+3)*o) ∧
        (∃ o, Odd o ∧ (zz s true) = 2^m*o) ∧
        ∀ e, 2*(zz s e:ℤ) = 3*(3*s/2:ℕ)+if e then Tt s else -Tt s) ∨
      (3*s/2 < (8*2^(m+1))^2 ∧ Tt s = if m = 0 then 1 else if m = 1 then 2 else 0)) := by
  obtain ⟨k,t,ht,e⟩ := Nat.exists_eq_two_pow_mul_odd (n := s) (by omega)
  obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := by
    cases k with
    | zero =>
      rw [pow_zero,one_mul] at e
      subst e
      exact absurd h (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.2 ht)
    | succ m => exact ⟨m,rfl⟩
  have hv : v2 s = m+1 := by rw [e]; exact v2_eq ht
  refine ⟨m,t,ht,e,hv,?_⟩
  by_cases c : 3*s/2 < (8*2^(m+1))^2
  · right
    refine ⟨c,?_⟩
    rw [Tt,hv]
    simp [c]
  · left
    have T1 : Tt s = (3*(3*s/2):ℤ)%(16*2^(m+1))-8*2^(m+1) := by rw [Tt,hv]; simp [c]
    obtain ⟨P,hP⟩ : ∃ P : ℕ, P = 2^m := ⟨_,rfl⟩
    have P0 : 0 < P := by rw [hP]; positivity
    have es : s = 2*(P*t) := by rw [e,pow_succ,hP]; ring
    have y1 : 3*s/2 = 3*(P*t) := by omega
    have y2 : (3*s/2:ℤ) = 3*(P*t) := by rw [es]; push_cast; omega
    have p1 : (2:ℤ)^(m+1) = 2*P := by rw [hP,pow_succ]; push_cast; ring
    rw [y2,p1] at T1
    obtain ⟨j,hj⟩ : ∃ j : ℤ, j = (3*(3*(P*t)):ℤ)/(16*(2*P)) := ⟨_,rfl⟩
    have T2 : Tt s = P*(9*t-32*j-16) := by
      rw [T1,Int.emod_def,← hj]; ring
    have P0' : (0:ℤ) < P := by exact_mod_cast P0
    have b1 := Int.emod_nonneg (3*(3*(P*t)):ℤ) (show (16*(2*P):ℤ) ≠ 0 by omega)
    have b2 := Int.emod_lt_of_pos (3*(3*(P*t)):ℤ) (show (0:ℤ) < 16*(2*P) by omega)
    have bT : |Tt s| ≤ 16*P := by rw [T1,abs_le]; constructor <;> omega
    have big : (16*P)^2 ≤ 3*(P*t) := by
      rw [← y1,show 16*P = 8*2^(m+1) by rw [hP,pow_succ]; ring]; exact not_lt.1 c
    have big' : (16*P:ℤ) ≤ 3*(P*t) := by
      have : 16*P ≤ (16*P)^2 := by nlinarith
      exact_mod_cast this.trans big
    have z0 : (3*(3*s/2)+(if false then Tt s else -Tt s):ℤ) = 2*(P*(16*j+8)) := by
      rw [y2,T2]; simp; ring
    have z1 : (3*(3*s/2)+(if true then Tt s else -Tt s):ℤ) = 2*(P*(9*t-16*j-8)) := by
      rw [y2,T2]; simp; ring
    rw [abs_le] at bT
    have q0 : 0 < 16*j+8 := by
      have : (0:ℤ) < P*(16*j+8) := by
        have : 2*(P*(16*j+8)) = 3*(3*(P*t):ℤ)-Tt s := by rw [T2]; ring
        linarith [bT.2]
      exact (mul_pos_iff_of_pos_left P0').1 this
    have q1 : 0 < 9*(t:ℤ)-16*j-8 := by
      have : (0:ℤ) < P*(9*t-16*j-8) := by
        have : 2*(P*(9*t-16*j-8)) = 3*(3*(P*t):ℤ)+Tt s := by rw [T2]; ring
        linarith [bT.1]
      exact (mul_pos_iff_of_pos_left P0').1 this
    obtain ⟨n0,hn0⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 2*j+1 by omega)
    obtain ⟨n1,hn1⟩ := Int.eq_ofNat_of_zero_le q1.le
    have w0 : zz s false = 2^(m+3)*n0 := by
      rw [zz,z0,Int.mul_ediv_cancel_left _ two_ne_zero,show (P*(16*j+8):ℤ) = ((8*P*n0:ℕ):ℤ) by
        push_cast; rw [← hn0]; ring,Int.toNat_natCast,hP]; ring
    have w1 : zz s true = 2^m*n1 := by
      rw [zz,z1,Int.mul_ediv_cancel_left _ two_ne_zero,hn1,show (P*(n1:ℤ)) = ((P*n1:ℕ):ℤ) by
        push_cast; ring,Int.toNat_natCast,hP]
    refine ⟨⟨not_lt.1 c,?_⟩,⟨n0,?_,w0⟩,⟨n1,?_,w1⟩,fun x => ?_⟩
    · rw [p1,abs_le]; constructor <;> linarith [bT.1,bT.2]
    · rw [Nat.odd_iff]; omega
    · rw [Nat.odd_iff] at *; omega
    · have y3 : ((3*s/2:ℕ):ℤ) = 3*s/2 := by push_cast; rfl
      rw [y3]
      cases x
      · rw [z0,w0]; push_cast; rw [← hn0,hP]; push_cast; ring
      · rw [z1,w1]; push_cast; rw [← hn1,hP]; push_cast; ring

/-- What the rules need: integer lengths, small differences, and the parities of the grandchildren. -/
lemma rules_ok {s : ℕ} (h : 2 ∣ s) (h0 : 2 ≤ s) :
    (∀ e, 2*(zz s e:ℤ) = 3*(3*s/2:ℕ)+if e then Tt s else -Tt s) ∧ Tt s^2 ≤ 9*(3*s/2:ℕ) ∧
    5*|Tt s| ≤ 3*(3*s/2:ℕ) ∧ (2 ∣ 3*s/2 → ∀ e, 2 ∣ zz s e) ∧
    (¬2 ∣ 3*s/2 → ∀ e, (2 ∣ zz s e ↔ ¬2 ∣ zz s (!e))) := by
  obtain ⟨m,t,ht,e,-,c | c⟩ := forms h h0
  · obtain ⟨⟨c1,c2⟩,⟨o,ho,z0⟩,⟨o',ho',z1⟩,c3⟩ := c
    have P0 : 1 ≤ 2^(m+1) := Nat.one_le_two_pow
    have c1' : (8*2^(m+1):ℤ)^2 ≤ (3*s/2:ℕ) := by exact_mod_cast c1
    have P1 : (1:ℤ) ≤ 2^(m+1) := by exact_mod_cast P0
    have c4 : Tt s^2 ≤ (8*2^(m+1):ℤ)^2 := sq_le_sq.2 (by rwa [abs_of_pos (show (0:ℤ) < 8*2^(m+1) by omega)])
    have y : 3*s/2 = 2^m*(3*t) := by
      have : s = 2*(2^m*t) := by rw [e,pow_succ]; ring
      rw [show 2^m*(3*t) = 3*(2^m*t) by ring]; omega
    refine ⟨c3,by linarith [sq_nonneg (Tt s)],by nlinarith,fun a x => ?_,fun a => ?_⟩
    · have m0 : m ≠ 0 := by
        rintro rfl
        rw [y] at a; rw [Nat.odd_iff] at ht; omega
      have : 2 ∣ 2^m := dvd_pow_self 2 m0
      cases x
      · rw [z0,pow_add]; exact ((this.mul_right _).mul_right _)
      · rw [z1]; exact this.mul_right _
    · have m0 : m = 0 := by
        by_contra m0
        exact a (by rw [y]; exact (dvd_pow_self 2 m0).mul_right _)
      subst m0
      have a0 : 2 ∣ zz s false := by rw [z0]; exact ⟨4*o,by ring⟩
      have a1 : ¬2 ∣ zz s true := by rw [z1]; rw [Nat.odd_iff] at ho'; omega
      intro x
      cases x <;> simp [a0,a1]
  · obtain ⟨-,c⟩ := c
    obtain ⟨u,hu⟩ : ∃ u, u = 2^m*t := ⟨_,rfl⟩
    have es : s = 2*u := by rw [e,hu,pow_succ]; ring
    have y : 3*s/2 = 3*u := by omega
    have y' : (3*s/2:ℤ) = 3*u := by rw [es]; push_cast; omega
    rw [Nat.odd_iff] at ht
    unfold zz
    rw [y,y']
    rcases Nat.lt_or_ge m 2 with hm | hm
    · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      · have hu : u = t := by omega
        have c : Tt s = 1 := c
        rw [c]
        refine ⟨fun x => ?_,by push_cast; omega,by push_cast; rw [abs_one]; omega,fun a => by omega,
          fun _ x => ?_⟩
        · cases x <;> simp <;> omega
        · cases x <;> simp <;> omega
      · have hu : u = 2*t := by omega
        have c : Tt s = 2 := c
        rw [c]
        refine ⟨fun x => ?_,by push_cast; omega,by push_cast; rw [abs_two]; omega,fun _ x => ?_,
          fun a => by omega⟩
        · cases x <;> simp <;> omega
        · cases x <;> simp <;> omega
    · have c : Tt s = 0 := by rw [c]; simp [show m ≠ 0 by omega,show m ≠ 1 by omega]
      have hu : 4 ∣ u := by
        rw [hu]; exact (pow_dvd_pow 2 hm).mul_right _
      rw [c]
      refine ⟨fun x => ?_,by push_cast; omega,by push_cast; rw [abs_zero]; omega,fun _ x => ?_,
          fun a => by omega⟩
      · cases x <;> simp <;> omega
      · cases x <;> simp <;> omega

end Kol.Ev
#print axioms Kol.Ev.forms
#print axioms Kol.Ev.rules_ok
