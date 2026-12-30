import RetLevels
import RetData

/-! # The bounds 4, 10, 82 and 54 are attained in the Kolakoski sequence -/

namespace Kol.Ret

lemma kk_eq (n : ℕ) : kk n = kp n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [kk, kp, ih, ex_eq]

attribute [local irreducible] kk kp P

lemma len_kp : 3456 ≤ (kp 19).length := by
  rw [← kk_eq]; exact Nat.le_of_ble_eq_true len_kk

/-- Values of `P` from the table. -/
lemma Pc {x y : ℕ} (h : (x, y) ∈ imgs) : P x = y := by
  have := List.all_eq_true.mp imgs_ok _ h
  rw [Bool.and_eq_true] at this
  rw [P_kp ((Nat.le_of_ble_eq_true this.2).trans len_kp), ← length_E false, ← ex_eq, ← kk_eq]
  exact Nat.eq_of_beq_eq_true this.1

/-- Waits from the table. -/
lemma wc {p m : ℕ} (h : (p, m) ∈ waits) (hm : m ≠ 0) : wait kz p = m := by
  have := List.all_eq_true.mp waits_ok _ h
  rw [Bool.and_eq_true] at this
  refine wait_kp (j := 19) (n := m) ((Nat.le_of_ble_eq_true this.2).trans len_kp) ?_ hm
  rw [← kk_eq]; exact Nat.eq_of_beq_eq_true this.1

lemma w1 : wait kz (1 : ℕ) = (4 : ℕ) := wc (by simp [waits]) (by norm_num)
lemma w3 : wait kz (3 : ℕ) = (6 : ℕ) := wc (by simp [waits]) (by norm_num)
lemma w7 : wait kz (7 : ℕ) = (10 : ℕ) := wc (by simp [waits]) (by norm_num)
lemma w1004 : wait kz (1004 : ℕ) = (42 : ℕ) := wc (by simp [waits]) (by norm_num)
lemma w3374 : wait kz (3374 : ℕ) = (82 : ℕ) := wc (by simp [waits]) (by norm_num)
lemma w243 : wait kz (243 : ℕ) = (66 : ℕ) := wc (by simp [waits]) (by norm_num)
lemma w1237 : wait kz (1237 : ℕ) = (54 : ℕ) := wc (by simp [waits]) (by norm_num)

lemma P1 : P 1 = 1 := Pc (by simp [imgs])
lemma P2 : P 2 = 3 := Pc (by simp [imgs])
lemma P3 : P 3 = 5 := Pc (by simp [imgs])
lemma P4 : P 4 = 6 := Pc (by simp [imgs])
lemma P5 : P 5 = 7 := Pc (by simp [imgs])
lemma P6 : P 6 = 9 := Pc (by simp [imgs])
lemma P9 : P 9 = 14 := Pc (by simp [imgs])
lemma P14 : P 14 = 21 := Pc (by simp [imgs])
lemma P243 : P 243 = 365 := Pc (by simp [imgs])
lemma P244 : P 244 = 366 := Pc (by simp [imgs])
lemma P309 : P 309 = 464 := Pc (by simp [imgs])
lemma P365 : P 365 = 548 := Pc (by simp [imgs])
lemma P366 : P 366 = 550 := Pc (by simp [imgs])
lemma P464 : P 464 = 697 := Pc (by simp [imgs])
lemma P548 : P 548 = 823 := Pc (by simp [imgs])
lemma P550 : P 550 = 827 := Pc (by simp [imgs])
lemma P697 : P 697 = 1046 := Pc (by simp [imgs])
lemma P823 : P 823 = 1233 := Pc (by simp [imgs])
lemma P827 : P 827 = 1239 := Pc (by simp [imgs])
lemma P1004 : P 1004 = 1503 := Pc (by simp [imgs])
lemma P1005 : P 1005 = 1505 := Pc (by simp [imgs])
lemma P1046 : P 1046 = 1566 := Pc (by simp [imgs])
lemma P1503 : P 1503 = 2251 := Pc (by simp [imgs])
lemma P1505 : P 1505 = 2253 := Pc (by simp [imgs])
lemma P1566 : P 1566 = 2345 := Pc (by simp [imgs])
lemma P2251 : P 2251 = 3374 := Pc (by simp [imgs])
lemma P2253 : P 2253 = 3377 := Pc (by simp [imgs])
lemma P2345 : P 2345 = 3516 := Pc (by simp [imgs])

lemma it1 (x : ℕ) : P^[1] x = P x := rfl
lemma it2 (x : ℕ) : P^[2] x = P (P x) := rfl
lemma it3 (x : ℕ) : P^[3] x = P (P (P x)) := rfl
lemma it4 (x : ℕ) : P^[4] x = P (P (P (P x))) := rfl

/-- Assembling an example from table values. -/
lemma example_of {j q p a b c d m : ℕ} (hq : wait kz q = m) (hp : wait kz p = d)
    (h1 : P^[j] q = a) (h2 : P^[j] (q + 1) = b) (h3 : P^[j] (q + m) = c) (h4 : a ≤ p)
    (h5 : p < b) : KR.Anc j q p ∧ wait kz p = d ∧ KR.far j q p = (c - p : ℕ) := by
  refine ⟨KR_anc.mpr ⟨h1 ▸ h4, h2 ▸ h5⟩, hp, ?_⟩
  rw [KR_far hq, h3]

/-- Theorem 1 is sharp: cut 1 of `K`, one level: `d(1) = 4`, `e_1(1) = 6`. -/
theorem sharp_one : KR.Anc 1 (1 : ℕ) (1 : ℕ) ∧ wait kz (1 : ℕ) = (4 : ℕ) ∧
    KR.far 1 (1 : ℕ) (1 : ℕ) = (6 : ℕ) :=
  example_of (a := 1) (b := 3) (c := 7) w1 w1 (by rw [it1, P1])
    (by rw [it1, P2]) (by rw [it1, P5]) (by norm_num) (by norm_num)

/-- Theorem 1 is sharp: cut 7 of `K`, two levels: `d(7) = 10`, `e_2(7) = 14`. -/
theorem sharp_two : KR.Anc 2 (3 : ℕ) (7 : ℕ) ∧ wait kz (7 : ℕ) = (10 : ℕ) ∧
    KR.far 2 (3 : ℕ) (7 : ℕ) = (14 : ℕ) :=
  example_of (a := 7) (b := 9) (c := 21) w3 w7 (by rw [it2, P3, P5])
    (by rw [it2, P4, P6]) (by rw [it2, P9, P14]) (by norm_num) (by norm_num)

/-- Theorem 1 is sharp: cut 3374 of `K`, three levels: `d = 82`, `e_3 = 142`. -/
theorem sharp_three : KR.Anc 3 (1004 : ℕ) (3374 : ℕ) ∧ wait kz (3374 : ℕ) = (82 : ℕ) ∧
    KR.far 3 (1004 : ℕ) (3374 : ℕ) = (142 : ℕ) :=
  example_of (a := 3374) (b := 3377) (c := 3516) w1004 w3374 (by rw [it3, P1004, P1503, P2251])
    (by rw [it3, P1005, P1505, P2253]) (by rw [it3, P1046, P1566, P2345]) (by norm_num) (by norm_num)

/-- The bound 54 for four levels is attained at `p = 1237`, whose fourth ancestor is 243:
`d(p) = 54`, `e_4(p) = 329`. -/
theorem sharp_four : KR.Anc 4 (243 : ℕ) (1237 : ℕ) ∧ wait kz (1237 : ℕ) = (54 : ℕ) ∧
    KR.far 4 (243 : ℕ) (1237 : ℕ) = (329 : ℕ) :=
  example_of (a := 1233) (b := 1239) (c := 1566) w243 w1237 (by rw [it4, P243, P365, P548, P823])
    (by rw [it4, P244, P366, P550, P827]) (by rw [it4, P309, P464, P697, P1046]) (by norm_num) (by norm_num)

/-- The rest of the data: `d(243) = 66`, the image of the letter after cut 243 is `[1233, 1239)`,
and the first letters of its images are 2, 2, 1, 2. -/
theorem sharp_four_tile : wait kz (243 : ℕ) = (66 : ℕ) ∧ P^[4] 243 = 1233 ∧ P^[4] 244 = 1239 ∧
    phs 4 243 = [true, true, false, true] := by
  refine ⟨w243, by rw [it4, P243, P365, P548, P823], by rw [it4, P244, P366, P550, P827], ?_⟩
  rw [phs_succ, phs_succ, phs_succ, phs_succ, P243, P365, P548]
  rfl

end Kol.Ret

#print axioms Kol.Ret.one_level
#print axioms Kol.Ret.two_levels
#print axioms Kol.Ret.three_levels
#print axioms Kol.Ret.spacing
#print axioms Kol.Ret.forced
#print axioms Kol.Ret.sharp_one
#print axioms Kol.Ret.sharp_two
#print axioms Kol.Ret.sharp_three
#print axioms Kol.Ret.sharp_four
#print axioms Kol.Ret.sharp_four_tile
