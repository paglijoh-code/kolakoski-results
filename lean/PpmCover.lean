import PpmSearch

/-! # Joining the runs of the density search

`Cov neg i j`: every start state from `i·2^21` to `j·2^21 − 1` succeeds. -/

namespace Kol.Ppm

def Cov (neg : Bool) (i j : ℕ) : Prop := ∀ S : ℕ, i * 2 ^ 21 ≤ S → S < j * 2 ^ 21 →
  left (tabT 26 25000 neg) (tabJ 25000 neg) 26 4096 6 (UInt64.ofNat S) 0 0 ≠ 0

lemma one {neg : Bool} {lo n per : ℕ} (i : ℕ) (h : search 26 25000 neg 4096 lo n per ≠ 0)
    (h1 : lo = i * 2 ^ 21) (h2 : n * per = 2 ^ 21) : Cov neg i (i + 1) := fun S l u =>
  left_of_search h (by omega) (by rw [h2]; omega)

lemma Cov.join {neg : Bool} {i j k : ℕ} (h : Cov neg i j) (g : Cov neg j k) : Cov neg i k :=
  fun S l u => (Nat.lt_or_ge S (j * 2 ^ 21)).elim (h S l) fun q => g S q u

lemma Cov.past {neg : Bool} (h : Cov neg 0 256) : Past (sg neg) 29 4096 :=
  past_of_search neg fun S hS => h S (by omega) (by omega)

end Kol.Ppm
