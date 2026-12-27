import MixWay
import MixForceRun

/-! mixed-alphabets, Theorems 4(a) and 5. -/
namespace Kol.MF
open Kol.MA
variable {b : ℕ}

/-- Theorem 4(a). -/
theorem theorem_four_a (even : b%2 = 0) (b0 : 0 < b) : (∀ z ∈ XX b, ∃ p, Occ (BB b 3) z p) ∧
    (¬ 8 ∣ b → ∀ z ∈ XX b, ∃ p, Occ (BB b 4) z p) := by
  refine ⟨fun z hz => ?_,fun h8 z hz => ?_⟩
  · refine all_occ (l := 9) (by omega) (by omega)
      ((heights_three run_three even b0 9 (by omega)).mpr ?_) hz
    split <;> omega
  · refine all_occ (l := 12) (by omega) (by omega)
      ((heights_four run_four even b0 h8 12 (by omega)).mpr ?_) hz
    split <;> omega

theorem least_three (even : b%2 = 0) (b0 : 0 < b) :
    Least b 3 (if b%4 = 2 ∧ b ≠ 2 then 7 else 9) := heights_three run_three even b0

theorem least_four (even : b%2 = 0) (b0 : 0 < b) (h8 : ¬ 8 ∣ b) :
    Least b 4 (if b%4 = 2 ∧ b ≠ 2 then 9 else 12) := heights_four run_four even b0 h8

theorem lengths_thirteen : (LL 6 13).length = 3382838 ∧ (RR 6 13).length = 11839283 ∧
    (BB 6 13).length = 15222121 := by
  have a : (LL 6 13).length = 3382838 := (len_eq 6 1 12).symm.trans run_len.1
  have c : (RR 6 13).length = 11839283 := (len_eq 6 6 12).symm.trans run_len.2
  refine ⟨a,c,?_⟩
  unfold BB
  rw [List.length_append,List.length_reverse,a,c]

/-- Theorem 5. -/
theorem theorem_five : (∀ z ∈ XX 6, ∃ p, Occ (BB 6 13) z p) ∧
    (∀ z ∈ XX 6, ∃ p : ℤ, ∀ i < 11839284, z (p+(i:ℕ)) = kap 6 i) ∧
    ∃ N : ℕ, ∀ z ∈ XX 6, ∀ a : ℤ, ∃ p, a ≤ p ∧ p+15222121 ≤ a+N ∧ Occ (BB 6 13) z p := by
  have h (z : ℤ → ℕ) (hz : z ∈ XX 6) : ∃ p, Occ (BB 6 13) z p :=
    all_occ (by omega) (by omega) ((force_spec (by norm_num) (by omega)).mp run_six) hz
  refine ⟨h,fun z hz => ?_,?_⟩
  · obtain ⟨p,hp⟩ := h z hz
    exact ⟨_,fun i hi => occ_kap (by omega) (by omega) hp i (by
      rw [lengths_thirteen.2.1]; omega)⟩
  · obtain ⟨N,hN⟩ := uniform (by omega) h
    refine ⟨N,fun z hz a => ?_⟩
    obtain ⟨p,u,v,w⟩ := hN z hz a
    rw [lengths_thirteen.2.2] at v
    exact ⟨p,u,v,w⟩

/-- The last sentence of Theorem 5, for the factors of smooth sequences. -/
theorem five_words : ∃ N : ℕ, ∀ x, Smooth 6 x → ∀ a, ∃ e, a ≤ e ∧ e+15222121 ≤ a+N ∧
    ∀ i (h : i < (BB 6 13).length), (BB 6 13)[i] = x (e+i) := by
  obtain ⟨N,hN⟩ := theorem_five.2.2
  refine ⟨N,fun x hx a => ?_⟩
  obtain ⟨r,rfl,two,der⟩ := hx
  obtain ⟨R,c,H,e,-⟩ := embed (by omega) two der
  obtain ⟨p,u,v,w⟩ := hN (R 0) ⟨R,c,H,rfl⟩ a
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p by omega)
  refine ⟨q,by omega,by omega,fun i hi => ?_⟩
  rw [w i hi,← e 0 (q+i),Nat.cast_add]

#print axioms five_words
#print axioms theorem_four_a
#print axioms least_four
#print axioms theorem_five
end Kol.MF
