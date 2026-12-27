import FinExp

/-! finitely-many-subsystems, section 4.3, first part: under (CR_K) every long word of L(X_K)
contains a word of a minimal subsystem of a fixed positive proportion. -/
namespace Kol.FS
open List Set TT TZ OM FG DZ Function Filter Topology
variable {a b n S : ℕ} {w : List Bool}

/-- A word of X_K occurs arbitrarily late in K. -/
lemma late_word (h : w ∈ Lg FC.Yh) (B : ℕ) : ∃ a ≥ B, seg a (a+w.length) = w := by
  obtain ⟨x,hx,z,hz⟩ := h
  obtain ⟨p,hp⟩ := hx (z-B) (B+w.length)
  refine ⟨p+B,Nat.le_add_left B p,?_⟩
  have e : wd x (z-B) (B+w.length) = seg p (p+B)++seg (p+B) (p+(B+w.length)) := by
    rw [hp,seg_append (by omega) (by omega)]
  rw [wd_add] at e
  have := (append_inj e (by rw [length_wd,length_seg]; omega)).2
  rw [show z-(B : ℤ)+B = z by omega,hz] at this
  rw [show p+B+w.length = p+(B+w.length) by omega]
  exact this.symm

/-- The runs that meet the sites (a,b]. -/
lemma parents (h : a < b) : ∃ c d, c < d ∧ P c ≤ a ∧ a < P (c+1) ∧ b ≤ P d ∧ P (d-1) < b := by
  classical
  have ea : ∃ c, a < P (c+1) := ⟨a,(Nat.lt_succ_self a).trans_le (le_P _)⟩
  have eb : ∃ d, b ≤ P d := ⟨b,le_P b⟩
  have d0 : 0 < Nat.find eb := by
    by_contra q
    have := Nat.find_spec eb
    rw [show Nat.find eb = 0 by omega,P_zero] at this; omega
  have d1 : P (Nat.find eb-1) < b := not_le.1 (Nat.find_min eb (by omega))
  have c1 : P (Nat.find ea) ≤ a := by
    rcases Nat.eq_zero_or_pos (Nat.find ea) with q | q
    · rw [q,P_zero]; exact Nat.zero_le _
    · have := not_lt.1 (Nat.find_min ea (show Nat.find ea-1 < _ by omega))
      rwa [Nat.sub_add_cancel q] at this
  refine ⟨Nat.find ea,Nat.find eb,?_,c1,Nat.find_spec ea,Nat.find_spec eb,d1⟩
  by_contra q
  have := P_mono (not_lt.1 q)
  have := Nat.find_spec eb
  omega

lemma P_len (h : a ≤ b) : P b ≤ P a+2*(b-a) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  induction n with
  | zero => simp
  | succ n ih =>
    have := P_succ (a+n)
    have w3 : val (k (a+n)) ≤ 2 := by cases k (a+n) <;> decide
    have := ih (Nat.le_add_right a n)
    rw [show a+(n+1) = a+n+1 from rfl]; omega

/-- Walk back from the sites (a,b] to an interval of between B and 2B sites. -/
lemma walk_back {B : ℕ} (B5 : 5 ≤ B) : ∀ n a b, b-a = n → B ≤ n → P^[n] S ≤ a →
    ∃ h c d, S ≤ c ∧ c+B ≤ d ∧ d < c+2*B ∧ P^[h] c ≤ a ∧ a < P^[h] (c+1) ∧ b ≤ P^[h] d ∧
      P^[h] (d-1) < b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b e l late
    have big (n : ℕ) : S ≤ P^[n] S := by
      induction n with
      | zero => exact le_rfl
      | succ n ih => rw [iterate_succ_apply']; exact ih.trans (le_P _)
    by_cases q : n < 2*B
    · exact ⟨0,a,b,(big n).trans late,by omega,by omega,le_rfl,Nat.lt_succ_self a,le_rfl,
        show b-1 < b by omega⟩
    obtain ⟨c,d,cd,h1,h2,h3,h4⟩ := parents (show a < b by omega)
    have t := P_len cd.le
    have lo : B ≤ d-c := by omega
    have grow := Kol.PR.P_add3 (c+1)
    have mono := P_step_ge (show c+1+3 ≤ d-1 by omega)
    have less : d-c < n := by omega
    have l2 : P^[d-c] S ≤ c := by
      by_contra! z
      have m := P_mono (show c+1 ≤ P^[d-c] S from z)
      rw [← iterate_succ_apply' P (d-c) S] at m
      have m2 : P^[(d-c).succ] S ≤ P^[n] S := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show (d-c).succ ≤ n from less)
        rw [Nat.add_comm,iterate_add_apply]
        generalize P^[(d-c).succ] S = y
        clear * -
        induction j with
        | zero => exact le_rfl
        | succ j ih => rw [iterate_succ_apply']; exact ih.trans (le_P _)
      omega
    obtain ⟨h,c',d',r1,r2,r3,r4,r5,r6,r7⟩ := ih (d-c) less c d rfl lo l2
    refine ⟨h+1,c',d',r1,r2,r3,?_,?_,?_,?_⟩ <;> rw [iterate_succ_apply']
    · exact (P_mono r4).trans h1
    · exact h2.trans_le (P_mono r5)
    · exact h3.trans (P_mono r6)
    · exact (P_mono (show P^[h] (d'-1) ≤ d-1 by omega)).trans_lt h4

/-- Section 4.3: a long stay in every long word of L(X_K). -/
theorem long_stay (fin : Finite (Ms FC.Yh)) (h : CRK) : ∃ C n₀, 0 < C ∧ ∀ w ∈ Lg FC.Yh,
    n₀ ≤ w.length → ∃ (Y : Ms FC.Yh) (m : List Bool), m <:+: w ∧ m ∈ Lg Y.1 ∧
      w.length ≤ C*m.length := by
  obtain ⟨S,hS⟩ := local_share h
  obtain ⟨L,hL⟩ := stays fin
  obtain ⟨G,hG⟩ := visits (L+3)
  obtain ⟨C,hC⟩ := hS (2*(G+L+10))
  refine ⟨C+1,G+L+10,Nat.succ_pos C,fun w hw l => ?_⟩
  obtain ⟨a,la,ha⟩ := late_word hw (P^[w.length] S)
  obtain ⟨n,c,d,r1,r2,r3,r4,r5,r6,r7⟩ := walk_back (B := G+L+10) (by omega) w.length a
    (a+w.length) (Nat.add_sub_cancel_left a _) l la
  obtain ⟨i,i1,i2,Y,hY⟩ := hG (c+1)
  have st := (hL Y i (i+(L+3)) (by omega) hY).1 n
  have q1 := iter_mono i1 n
  have q2 := iter_mono (show i ≤ i+(L+3) by omega) n
  have q3 := iter_mono (show i+(L+3) ≤ d-1 by omega) n
  refine ⟨(plus fin)^[n] Y,_,?_,st,?_⟩
  · rw [← ha]; exact seg_infix (by omega) q2 (by omega)
  obtain ⟨t,t1,t2,two⟩ : ∃ t, i ≤ t ∧ t < i+3 ∧ k t = true := by
    rcases no_111 i with q | q | q
    · exact ⟨i,le_rfl,by omega,q⟩
    · exact ⟨i+1,by omega,by omega,q⟩
    · exact ⟨i+2,by omega,by omega,q⟩
  have key := hC n c d t r1 (by omega) (by omega) (by omega) two
  have inn := De_mono (n := n) t1 (show t+1 ≤ i+(L+3) by omega) (Nat.le_succ t)
  rw [length_seg]
  change _ ≤ (C+1)*De n i (i+(L+3))
  have big : w.length ≤ De n c d := by unfold De; omega
  exact big.trans (key.trans (Nat.mul_le_mul (Nat.le_succ C) inn))

end Kol.FS
#print axioms Kol.FS.long_stay
