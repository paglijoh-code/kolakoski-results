import LastSplit
import Roots

/-! first-differences, the second test and the last starts in every row. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Finset Filter
variable {a b c x y z r q n m N t i j k M D d h J : ℕ}

lemma steps (a k : ℕ) : P (a+k) ≤ P a+2*k := by
  induction k with
  | zero => simp
  | succ k ih => have := P_next (a+k); rw [← Nat.add_assoc]; omega

lemma left_step (hx : 3 ≤ x) (t : ℕ) : left^[t] (x+1) ≤ left^[t] x+2^t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ]
    have p := (P_mono ih).trans (steps (left^[t] x) (2^t))
    have g := left_iter_ge hx t
    have q := le_P (left^[t] x)
    show P (left^[t] (x+1))-1 ≤ P (left^[t] x)-1+2^t*2
    omega

/-- The second test. Every word of length 4·4^D·n starting at a site 1, …, Mn occurs once. -/
theorem second_test (u : Unbounded) (M D : ℕ) : ∃ N, ∀ n ≥ N, F (n+1) ≤ F n+D →
    ∀ a < M*n, Single a (a+4*4^D*n) := by
  classical
  obtain ⟨N,h⟩ := no_match u (M+1) D
  refine ⟨N+left^[D] 3+3,fun n hn hd => ?_⟩
  have key (a) (ha : a < M*n) : ¬ Hit 0 a (a+4*4^D*n) := by
    intro hit
    have ex : ∃ c, 3 ≤ c ∧ a ≤ left^[D] c :=
      ⟨a+3,by omega,by have := left_iter_ge (show 3 ≤ a+3 by omega) D; omega⟩
    obtain ⟨c3,ca⟩ := Nat.find_spec ex
    have least : Nat.find ex ≤ a+3 := Nat.find_min' ex
      ⟨by omega,by have := left_iter_ge (show 3 ≤ a+3 by omega) D; omega⟩
    have near : left^[D] (Nat.find ex) ≤ a+2^D+left^[D] 3 := by
      rcases Nat.eq_or_lt_of_le c3 with e | e
      · rw [← e]; have := Nat.one_le_two_pow (n := D); omega
      · have p := Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega)
        have q : left^[D] (Nat.find ex-1) < a := by
          by_contra! w; exact p ⟨by omega,w⟩
        have s := left_step (show 3 ≤ Nat.find ex-1 by omega) D
        rw [Nat.sub_add_cancel (by omega)] at s
        omega
    set c := Nat.find ex
    have wd := width_le c3 (show c < c+n by omega) D
    have wl := pads_le (show c ≤ c+n by omega) D
    unfold width at wd
    rw [Nat.add_sub_cancel_left] at wd
    have two : 1 ≤ 2^D := Nat.one_le_two_pow
    have four : 2^D ≤ 4^D := Nat.pow_le_pow_left (by omega) D
    have fit : right^[D] (c+n) ≤ a+4*4^D*n := by
      have e1 : (n+2)*2^D ≤ (n+2)*4^D := Nat.mul_le_mul_left _ four
      have e2 : n*1 ≤ n*4^D := Nat.mul_le_mul_left _ (two.trans four)
      have e3 : 3*4^D ≤ n*4^D := Nat.mul_le_mul_right _ (by omega)
      have e4 : (n+2)*4^D = n*4^D+2*4^D := Nat.add_mul _ _ _
      have e5 : 4*4^D*n = 4*(n*4^D) := by ring
      omega
    have f := (full_test c3 (show c ≤ c+n by omega) D 0).mp (hit.sub ca wl fit)
    rw [Nat.zero_add] at f
    refine h n (by omega) D le_rfl hd c ?_ f
    rw [Nat.succ_mul]; omega
  intro a ha c ne v
  have w := v.word
  rw [Nat.add_sub_cancel_left] at w
  rcases Nat.lt_or_gt_of_ne ne with l | l
  · exact key c (by omega) (hit_word.mpr ⟨a,l,w.symm⟩)
  · exact key a ha (hit_word.mpr ⟨c,l,w⟩)

/-- J is the least row index with N_J ≥ n. -/
def Least (n J : ℕ) := n ≤ Kol.u J ∧ ∀ i < J, Kol.u i < n

lemma least_exists (n : ℕ) : ∃ J, Least n J := by
  classical
  have ex : ∃ J, n ≤ Kol.u J := ⟨n,by have := u_ge n; omega⟩
  exact ⟨Nat.find ex,Nat.find_spec ex,fun i hi => not_le.mp (Nat.find_min ex hi)⟩

lemma Least.le (h : Least n J) (hn : 1 ≤ n) : Kol.u J ≤ 2*n := by
  rcases Nat.eq_zero_or_pos J with rfl | p
  · show 2 ≤ 2*n; omega
  · have := h.2 (J-1) (by omega)
    have e := u_succ (J-1)
    rw [Nat.sub_add_cancel p] at e
    have := double (Kol.u (J-1))
    omega

lemma Least.up (h : Least n J) (hn : 1 ≤ n) (k : ℕ) : Kol.u (J+k) ≤ 2^(k+1)*n := by
  rw [← row_iter]
  calc _ ≤ 2^k*Kol.u J := iter_double _ _
    _ ≤ 2^k*(2*n) := Nat.mul_le_mul_left _ (h.le hn)
    _ = _ := by ring

lemma iter_grow (k a : ℕ) : a+k*(a/3) ≤ P^[k] a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul]
    have := P_extra (P^[k] a)
    have := iter_large k a
    omega

lemma Least.far (h : Least n J) (hn : 3 ≤ n) (M : ℕ) : M*n ≤ Kol.u (J+6*M) := by
  rw [← row_iter]
  have a := iter_grow (6*M) (Kol.u J)
  have b := h.1
  have c : n ≤ 6*(Kol.u J/3) := by omega
  have := Nat.mul_le_mul_left M c
  have e : M*(6*(Kol.u J/3)) = 6*M*(Kol.u J/3) := by ring
  omega

/-- Each of the rows I_J, …, I_{J+H} contains a last start of length n. -/
theorem rows_last (u : Unbounded) (H : ℕ) : ∃ N, ∀ n ≥ N, ∀ J, Least n J → ∀ h ≤ H,
    ∃ x, Kol.u (J+h) ≤ x ∧ x < Kol.u (J+h+1) ∧ LastStart n x := by
  obtain ⟨A,hA⟩ := strip_many u (2^(H+2))
  refine ⟨A+1,fun n hn J hJ h hh => ?_⟩
  have g := row_mono (Nat.le_add_right J h)
  have g1 := hJ.1
  obtain ⟨S,s,c⟩ := hA (Kol.u (J+h)) (by omega)
  have up := hJ.up (by omega) (h+1)
  rw [← Nat.add_assoc,u_succ] at up
  have p2 : 2^(h+1+1) ≤ 2^(H+2) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨p,hp,l⟩ := short_member (n := n) s (le_P _) (by nlinarith)
  have := s.lt p hp
  have := s.hi p hp
  exact ⟨p.1,s.lo p hp,by rw [u_succ]; omega,member_start s hp l⟩

#print axioms second_test
#print axioms rows_last
end Kol.Pairs
