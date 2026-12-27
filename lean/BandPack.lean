import StripPack

namespace Kol.Strips
open Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z h g u v k t : ℕ}

def BandPack (a i j N : ℕ) := ∃ f : ℕ → ℕ,
    (∀ k < N, Box (L a i) (R a 0 i) (L a j) (R a 0 j) (f k)) ∧
    ∀ k l, k < l → l < N → R a 0 i+f k+6 ≤ L a i+f l

theorem iterFork (p : Fork a m) (i b : ℕ) :
    BandPack a i (i+(b+1)*m) (2^(b+1)) := by
  induction b with
  | zero =>
    obtain ⟨u,v,r,s,h⟩ := p i
    simp only [Nat.zero_add,one_mul,pow_one]
    refine ⟨fun k => if k = 0 then u else v,fun k _ => by dsimp; split <;> assumption,?_⟩
    intro k l kl hl
    dsimp
    rw [ite_eq_left (show k = 0 by omega),ite_eq_right (show l ≠ 0 by omega)]
    exact h
  | succ b ih =>
    let n := 2^(b+1)
    let j := i+(b+1)*m
    obtain ⟨u,v,r,s,h⟩ := p j
    obtain ⟨f,t,w⟩ := ih
    rw [Nat.succ_mul (b+1),← Nat.add_assoc,pow_succ _ (b+1)]
    let F (k : ℕ) := if k < n then f k+u else f (k-n)+v
    refine ⟨F,?_,?_⟩
    · intro k l
      change k < n*2 at l
      unfold F
      split
      · exact compose (LR _ _ _) (t k (by assumption)) r
      · exact compose (LR _ _ _) (t (k-n) (show k-n < n by omega)) s
    · intro k l kl hl
      change l < n*2 at hl
      unfold F
      by_cases le : l < n
      · rw [ite_eq_left (kl.trans le),ite_eq_left le]
        have := w k l kl le
        omega
      rw [ite_eq_right le]
      split
      next low =>
        have x : R a 0 i+f k ≤ R a 0 j := (t k low).2.2
        have y : L a j ≤ L a i+f (l-n) := (t (l-n) (show l-n < n by omega)).2.1
        omega
      next high =>
        have := w (k-n) (l-n) (by omega) (show l-n < n by omega)
        omega

#print axioms iterFork
end Kol.Strips
