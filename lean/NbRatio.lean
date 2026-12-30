import NbTab
import NbRunA
import NbRunB
import NbRunC
import NbRunD

/-!
# extreme-neighbours, §7: f_h and R_h for h = 1, …, 30 (compiled code)
-/
namespace Kol.Nb
open Kol.Np Kol.Oh

theorem R_1 : del 1 = 1/1 ∧ Rh 1 = (0/1 : ℝ)/(1/1) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f1 (s := []) (j := 0) (fun h => absurd h (by omega))
  exact_mod_cast this
theorem R_2 : del 2 = 0/1 ∧ Rh 2 = (0/1 : ℝ)/(0/1) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f2 (s := []) (j := 0) (fun h => absurd h (by omega))
  exact_mod_cast this
theorem R_3 : del 3 = 1/3 ∧ Rh 3 = (0/1 : ℝ)/(1/3) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f3 (s := []) (j := 0) (fun h => absurd h (by omega))
  exact_mod_cast this
theorem R_4 : del 4 = 1/2 ∧ Rh 4 = (1/9 : ℝ)/(1/2) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f4 (fun _ => p4)
  exact_mod_cast this
theorem R_5 : del 5 = 1/4 ∧ Rh 5 = (0/1 : ℝ)/(1/4) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f5 (s := []) (j := 0) (fun h => absurd h (by omega))
  exact_mod_cast this
theorem R_6 : del 6 = 3/11 ∧ Rh 6 = (1/19 : ℝ)/(3/11) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f6 (fun _ => p6)
  exact_mod_cast this
theorem R_7 : del 7 = 1/5 ∧ Rh 7 = (1/15 : ℝ)/(1/5) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f7 (fun _ => p7)
  exact_mod_cast this
theorem R_8 : del 8 = 3/19 ∧ Rh 8 = (1/23 : ℝ)/(3/19) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f8 (fun _ => p8)
  exact_mod_cast this
theorem R_9 : del 9 = 3/31 ∧ Rh 9 = (1/19 : ℝ)/(3/31) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f9 (fun _ => p9)
  exact_mod_cast this
theorem R_10 : del 10 = 2/19 ∧ Rh 10 = (1/23 : ℝ)/(2/19) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f10 (fun _ => p10)
  exact_mod_cast this
theorem R_11 : del 11 = 1/11 ∧ Rh 11 = (1/35 : ℝ)/(1/11) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f11 (fun _ => p11)
  exact_mod_cast this
theorem R_12 : del 12 = 5/83 ∧ Rh 12 = (3/125 : ℝ)/(5/83) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f12 (fun _ => p12)
  exact_mod_cast this
theorem R_13 : del 13 = 1/17 ∧ Rh 13 = (1/59 : ℝ)/(1/17) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f13 (fun _ => p13)
  exact_mod_cast this
theorem R_14 : del 14 = 3/80 ∧ Rh 14 = (7/487 : ℝ)/(3/80) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f14 (fun _ => p14)
  exact_mod_cast this
theorem R_15 : del 15 = 1/31 ∧ Rh 15 = (5/424 : ℝ)/(1/31) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f15 (fun _ => p15)
  exact_mod_cast this
theorem R_16 : del 16 = 3/115 ∧ Rh 16 = (1/97 : ℝ)/(3/115) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f16 (fun _ => p16)
  exact_mod_cast this
theorem R_17 : del 17 = 2/97 ∧ Rh 17 = (8/927 : ℝ)/(2/97) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f17 (fun _ => p17)
  exact_mod_cast this
theorem R_18 : del 18 = 2/135 ∧ Rh 18 = (9/1349 : ℝ)/(2/135) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f18 (fun _ => p18)
  exact_mod_cast this
theorem R_19 : del 19 = 3/206 ∧ Rh 19 = (23/4375 : ℝ)/(3/206) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f19 (fun _ => p19)
  exact_mod_cast this
theorem R_20 : del 20 = 9/901 ∧ Rh 20 = (29/6117 : ℝ)/(9/901) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f20 (fun _ => p20)
  exact_mod_cast this
theorem R_21 : del 21 = 27/2765 ∧ Rh 21 = (3/685 : ℝ)/(27/2765) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f21 (fun _ => p21)
  exact_mod_cast this
theorem R_22 : del 22 = 7/964 ∧ Rh 22 = (41/12153 : ℝ)/(7/964) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f22 (fun _ => p22)
  exact_mod_cast this
theorem R_23 : del 23 = 41/6343 ∧ Rh 23 = (27/9629 : ℝ)/(41/6343) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f23 (fun _ => p23)
  exact_mod_cast this
theorem R_24 : del 24 = 41/8511 ∧ Rh 24 = (35/15548 : ℝ)/(41/8511) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f24 (fun _ => p24)
  exact_mod_cast this
theorem R_25 : del 25 = 51/12673 ∧ Rh 25 = (19/9457 : ℝ)/(51/12673) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f25 (fun _ => p25)
  exact_mod_cast this
theorem R_26 : del 26 = 71/20209 ∧ Rh 26 = (107/65179 : ℝ)/(71/20209) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f26 (fun _ => p26)
  exact_mod_cast this
theorem R_27 : del 27 = 47/17299 ∧ Rh 27 = (15/10787 : ℝ)/(47/17299) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f27 (fun _ => p27)
  exact_mod_cast this
theorem R_28 : del 28 = 135/58649 ∧ Rh 28 = (167/140271 : ℝ)/(135/58649) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f28 (fun _ => p28)
  exact_mod_cast this
theorem R_29 : del 29 = 9/4663 ∧ Rh 29 = (231/208735 : ℝ)/(9/4663) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f29 (fun _ => p29)
  exact_mod_cast this
theorem R_30 : del 30 = 87/51731 ∧ Rh 30 = (77/90920 : ℝ)/(87/51731) := by
  have := table (by omega) (by omega) (by omega) (by omega) (by omega) f30 (fun _ => p30)
  exact_mod_cast this

/-- The heights of the note's table, to three places. -/
theorem table_note : |Rh 9-0.544| < 0.0005 ∧ |Rh 13-0.288| < 0.0005 ∧ |Rh 16-0.395| < 0.0005 ∧
    |Rh 18-0.450| < 0.0005 ∧ |Rh 20-0.475| < 0.0005 ∧ |Rh 22-0.465| < 0.0005 ∧ |Rh 24-0.467| < 0.0005 ∧
    |Rh 25-0.499| < 0.0005 ∧ |Rh 26-0.467| < 0.0005 ∧ |Rh 27-0.512| < 0.0005 ∧ |Rh 28-0.517| < 0.0005 ∧
    |Rh 29-0.573| < 0.0005 := by
  rw [R_9.2,R_13.2,R_16.2,R_18.2,R_20.2,R_22.2,R_24.2,R_25.2,R_26.2,R_27.2,R_28.2,R_29.2]
  norm_num [abs_lt]

/-- R₂₉ ≈ 0.57338. -/
theorem R_29_val : |Rh 29-0.57338| < 0.000005 := by rw [R_29.2]; norm_num [abs_lt]

/-- R₂₉ is the largest ratio for 1 ≤ h ≤ 30. -/
theorem R_max {h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ 30) : Rh h ≤ Rh 29 := by
  rw [R_29.2]
  interval_cases h
  · rw [R_1.2]; norm_num
  · rw [R_2.2]; norm_num
  · rw [R_3.2]; norm_num
  · rw [R_4.2]; norm_num
  · rw [R_5.2]; norm_num
  · rw [R_6.2]; norm_num
  · rw [R_7.2]; norm_num
  · rw [R_8.2]; norm_num
  · rw [R_9.2]; norm_num
  · rw [R_10.2]; norm_num
  · rw [R_11.2]; norm_num
  · rw [R_12.2]; norm_num
  · rw [R_13.2]; norm_num
  · rw [R_14.2]; norm_num
  · rw [R_15.2]; norm_num
  · rw [R_16.2]; norm_num
  · rw [R_17.2]; norm_num
  · rw [R_18.2]; norm_num
  · rw [R_19.2]; norm_num
  · rw [R_20.2]; norm_num
  · rw [R_21.2]; norm_num
  · rw [R_22.2]; norm_num
  · rw [R_23.2]; norm_num
  · rw [R_24.2]; norm_num
  · rw [R_25.2]; norm_num
  · rw [R_26.2]; norm_num
  · rw [R_27.2]; norm_num
  · rw [R_28.2]; norm_num
  · rw [R_29.2]
  · rw [R_30.2]; norm_num

lemma del_two : del 2 = 0 := by rw [R_2.1]; norm_num

lemma del_pos {h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ 30) (h3 : h ≠ 2) : 0 < del h := by
  interval_cases h
  · rw [R_1.1]; norm_num
  · exact absurd rfl h3
  · rw [R_3.1]; norm_num
  · rw [R_4.1]; norm_num
  · rw [R_5.1]; norm_num
  · rw [R_6.1]; norm_num
  · rw [R_7.1]; norm_num
  · rw [R_8.1]; norm_num
  · rw [R_9.1]; norm_num
  · rw [R_10.1]; norm_num
  · rw [R_11.1]; norm_num
  · rw [R_12.1]; norm_num
  · rw [R_13.1]; norm_num
  · rw [R_14.1]; norm_num
  · rw [R_15.1]; norm_num
  · rw [R_16.1]; norm_num
  · rw [R_17.1]; norm_num
  · rw [R_18.1]; norm_num
  · rw [R_19.1]; norm_num
  · rw [R_20.1]; norm_num
  · rw [R_21.1]; norm_num
  · rw [R_22.1]; norm_num
  · rw [R_23.1]; norm_num
  · rw [R_24.1]; norm_num
  · rw [R_25.1]; norm_num
  · rw [R_26.1]; norm_num
  · rw [R_27.1]; norm_num
  · rw [R_28.1]; norm_num
  · rw [R_29.1]; norm_num
  · rw [R_30.1]; norm_num

/-- For θ = 0.6 no height from 1 to 30 with f_h > 0 is paired; f₂ = 0. -/
theorem none_six {h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ 30) (h3 : h ≠ 2) : ¬Pair 0.6 h := by
  rw [pair_iff_Rh (del_pos h1 h2 h3) (by norm_num),not_le]
  refine (R_max h1 h2).trans_lt ?_
  rw [R_29.2]; norm_num

/-- For θ = 0.5 the paired heights from 1 to 30 are 9, 27, 28, 29 and 30 (f₂ = 0 is left out). -/
theorem half_list {h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ 30) (h3 : h ≠ 2) :
    Pair 0.5 h ↔ h = 9 ∨ h = 27 ∨ h = 28 ∨ h = 29 ∨ h = 30 := by
  rw [pair_iff_Rh (del_pos h1 h2 h3) (by norm_num)]
  interval_cases h
  · rw [R_1.2]; norm_num
  · exact absurd rfl h3
  · rw [R_3.2]; norm_num
  · rw [R_4.2]; norm_num
  · rw [R_5.2]; norm_num
  · rw [R_6.2]; norm_num
  · rw [R_7.2]; norm_num
  · rw [R_8.2]; norm_num
  · rw [R_9.2]; norm_num
  · rw [R_10.2]; norm_num
  · rw [R_11.2]; norm_num
  · rw [R_12.2]; norm_num
  · rw [R_13.2]; norm_num
  · rw [R_14.2]; norm_num
  · rw [R_15.2]; norm_num
  · rw [R_16.2]; norm_num
  · rw [R_17.2]; norm_num
  · rw [R_18.2]; norm_num
  · rw [R_19.2]; norm_num
  · rw [R_20.2]; norm_num
  · rw [R_21.2]; norm_num
  · rw [R_22.2]; norm_num
  · rw [R_23.2]; norm_num
  · rw [R_24.2]; norm_num
  · rw [R_25.2]; norm_num
  · rw [R_26.2]; norm_num
  · rw [R_27.2]; norm_num
  · rw [R_28.2]; norm_num
  · rw [R_29.2]; norm_num
  · rw [R_30.2]; norm_num

/-- At height 2 every tile of a 2 has bias 0, so the height is unpaired for every θ. -/
theorem two_unpaired (θ : ℝ) : ¬Pair θ 2 := by
  rintro ⟨c,s,-⟩
  have a := psi_del 2 c
  rw [del_two,abs_nonpos_iff] at a
  obtain s | s := s <;> linarith [s.1]

/-- At height 1 the two biases of a pair never have the same sign. -/
theorem one_opposite (c : Lc.Ray) : ¬Same (Lc.Cut.psi 1 c) (Lc.Cut.psi 1 (Lc.g true c)) := by
  intro s
  have b := le_ciSup (rv_fin 1).bddAbove c
  change rv 1 c ≤ Rh 1 at b
  rw [R_1.2] at b
  unfold rv at b
  rw [ite_eq_left s,R_1.1] at b
  have m : 0 < min |Lc.Cut.psi 1 c| |Lc.Cut.psi 1 (Lc.g true c)| := by
    obtain ⟨x,y⟩ | ⟨x,y⟩ := s
    · exact lt_min (abs_pos.2 x.ne') (abs_pos.2 y.ne')
    · exact lt_min (abs_pos.2 x.ne) (abs_pos.2 y.ne)
  norm_num at b m
  obtain b | b := b
  · exact m.1 (by simpa using b)
  · exact m.2 (by simpa using b)

end Kol.Nb
