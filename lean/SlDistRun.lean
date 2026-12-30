import SlDist
import SmoothFinal

/-! structure/split-lifts, the second exponent of the forbidden distance. The density bound
`Kol.Serial.block_run` trusts the compiler. -/
namespace Kol.Sl
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.Band
open Kol.FS (Ms)
open Kol.OM (Lg)
open Kol.TT (Xs)

/-- Expansions of `n` letters differ from `3n/2` by at most `n/20000+1385`. -/
lemma expansion_run (x n : ℕ) :
    1.49995*n-1385 ≤ (P (x+n):ℝ)-P x ∧ (P (x+n):ℝ)-P x ≤ 1.50005*n+1385 := by
  have m := Nat.le_add_right x n
  have g := abs_le.1 (Serial.block_run m)
  have a := BD.d_eq (seg x (x+n))
  have b := valsum_eq (seg x (x+n))
  rw [length_seg,Nat.add_sub_cancel_left] at a b
  have e : (P (x+n):ℝ) = P x+valsum (seg x (x+n)) := by exact_mod_cast P_eq_add m
  have b : (valsum (seg x (x+n)):ℝ) = n+(seg x (x+n)).count true := by exact_mod_cast b
  rw [a] at g
  push_cast at g
  rw [e,b]
  constructor <;> linarith [g.1,g.2]

/-- The exponent `log(1.49995)/log(1.50005)`. -/
theorem distance_run {a d : ℕ} (ha : 3 ≤ a) (gr : Growing a d) (unb : ∀ N, ∃ t ≥ N, Ht a d t)
    {Y : ℕ → Ms FC.Yh} (dY : ∀ h, D (Y (h+1)) = Y h) {M h₀ : ℕ} (T : Tame Y M h₀)
    (o : FC.Yh ≠ Xs) {n s : ℕ} (hs : h₀ ≤ s) (big : M*2^s < n/3) :
    ∃ c : ℝ, 0 < c ∧ ∃ N, ∀ x ≥ N, ∀ y > x, seg x (x+n) ∈ Lg (Y s).1 → seg y (y+n) ∈ Lg (Y s).1 →
      c*(x:ℝ)^(Real.log 1.49995/Real.log 1.50005) ≤ |(y:ℝ)-P x| :=
  distance_pow ha gr unb dY T o hs big (K := 1385) (by norm_num) (by norm_num)
    (fun x n => (expansion_run x n).1) (fun x => by
      have := (expansion_run 0 x).2
      have z : P 0 = 0 := by decide
      rw [Nat.zero_add,z,Nat.cast_zero,sub_zero] at this
      exact this)

end Kol.Sl
