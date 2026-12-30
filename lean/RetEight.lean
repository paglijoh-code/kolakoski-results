import RetEven
import RetOdd

/-!
# The letters 1 and 8

Over `{1,8}` two levels give the bound `584 = 8³ + 8² + 8`, and it is attained at cut 1261 of the
sequence over `{1,8}` that starts with 1 and equals its own sequence of run lengths.
-/

namespace Kol.Ret

/-- **Proposition 5, bound.** -/
theorem eight_bound (S : Row 1 8) {p q : ℤ} (h : S.Anc 2 q p) :
    min (wait (S.x 0) p) (S.far 2 q p) ≤ 584 :=
  even_bound (b := 8) (by norm_num) (by decide) S h

lemma pb_eight : pb 8 57 = 281 ∧ pb 8 281 = 1261 := by decide +kernel

/-- **Proposition 5, attained** at cut 1261, with second ancestor 57. -/
theorem eight_attained : (KbR (b := 8) (by norm_num)).Anc 2 57 1261 ∧
    min (db 8 1261) ((KbR (b := 8) (by norm_num)).far 2 57 1261) = 584 := by
  have h := even_attained (b := 8) (by norm_num) (by decide)
  rw [show 8 * (8 - 1) + 1 = 57 by norm_num, pb_eight.1, pb_eight.2] at h
  exact h

/-- Over `{1,3}` the height is `P(n) − 2n`. -/
lemma height_eq (n : ℕ) : hb' 3 n = (pb 3 n : ℤ) - 2 * n := by
  induction n with
  | zero => simp [pb_zero, hb']
  | succ n ih =>
    rw [hb_succ, ih, pb_succ]
    cases kb 3 n <;> simp [len, sg] <;> ring

/-- The form of Lemma 3 with sums only: `P³(r) − 2P²(r) − r` is `−2` or `0`. -/
theorem sum_three (r : ℕ) : (pb 3 (pb 3 (pb 3 r)) : ℤ) - 2 * pb 3 (pb 3 r) - r =
    if r.bodd then -2 else 0 := by
  have h := height_three r
  rw [height_eq] at h
  rw [h]; cases r.bodd <;> simp

/-- The chain over `{1,3}` begins 1, 7, 33, 161. -/
theorem chain_three : rr 3 1 = 7 ∧ rr 3 2 = 33 ∧ rr 3 3 = 161 := by decide +kernel

end Kol.Ret

#print axioms Kol.Ret.eight_bound
#print axioms Kol.Ret.eight_attained
#print axioms Kol.Ret.sum_three
#print axioms Kol.Ret.chain_three
