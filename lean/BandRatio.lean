import BandPack
import FiniteRepeat

namespace Kol.Strips
open Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z h g u v k t : ℕ}

lemma ratio (ha : 3 ≤ a) (i : ℕ) : R a 0 i+6 ≤ L a (i+6) ∧ L a (i+6) ≤ 64 * L a i := by
  have r := apartSix (LL ha 6) i
  have l : L (L a 6) i = L a (i+6) := (Function.iterate_add_apply left i 6 a).symm
  rw [l] at r
  refine ⟨r,?_⟩
  rw [Nat.add_comm i 6,show L a (6+i) = L (L a i) 6 from Function.iterate_add_apply left 6 i a]
  exact (center _ 0 6).1.trans (boundedImage _ 6)

lemma fast (h : 48 ≤ y) (p : left y < z+6) : 7*y ≤ 6*z := by
  have := expand (Nat.zero_le y)
  unfold left at p
  omega

lemma twoClose (f : ℕ → ℕ) (large : 48 ≤ f 0)
    (low : ∀ k ≤ 384, f 0 ≤ f k) (hi : f 384 ≤ 64*f 0) :
    ∃ k < 384, f (k+1)+6 ≤ left (f k) := by
  by_contra! bad
  have grow (k : ℕ) (hk : k ≤ 384) : (6+k)*f 0 ≤ 6*f k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have t := low k (by omega)
      have := fast (large.trans t) (bad k (by omega))
      have b := ih (by omega)
      rw [← Nat.add_assoc,Nat.add_mul,one_mul]
      omega
  have := grow 384 le_rfl
  omega

theorem ratioRoom (s : a = 3 ∨ a = 5) (ax : a < x) (tie : Tie a x) :
    ∃ B, ∀ b ≥ B, ∃ j ≥ b, ∃ y z, Place a 0 j y ∧ Place a 0 j z ∧
      y+6 ≤ z ∧ z+6 ≤ left y := by
  obtain ⟨m,hm,p⟩ := fork s ax tie
  have ha : 3 ≤ a := by omega
  refine ⟨48,?_⟩
  intro b hb
  let j := 0+(b+1)*m
  have bj : b ≤ j := by
    have := Nat.le_mul_of_pos_right (b+1) hm
    unfold j; omega
  obtain ⟨f,r,t⟩ := iterFork p 0 b
  have bound : 384 < 2^(b+1) := lt_of_lt_of_le (show 384 < (2:ℕ)^9 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have place (k : ℕ) (h : k ≤ 384) : Place a 0 j (a+f k) := by
    obtain ⟨w,l,u⟩ := r k (h.trans_lt bound)
    exact placeTie l u (fun n => (w n).bits)
  have sep (k l : ℕ) (e : k < l) (h : l ≤ 384) : a+f k+6 ≤ a+f l :=
    t k l e (h.trans_lt bound)
  have l := (place 0 (by decide)).lo
  have h := (place 384 le_rfl).hi
  have u := LL ha j
  have g := ratio ha j
  obtain ⟨k,hk,d⟩ := twoClose (fun k => a+f k) (by omega)
    (fun k h => by
      rcases Nat.eq_zero_or_pos k with e|e
      · rw [e]
      · exact (Nat.le_add_right _ 6).trans (sep 0 k e h)) (by omega)
  exact ⟨j,bj,_,_,place k hk.le,place (k+1) hk,sep k _ (by omega) hk,d⟩

#print axioms ratioRoom
end Kol.Strips
