import CcThree

/-!
# Theorem 1 (b) with an explicit linear map

The lead of the letter 2 in the later images is an integer linear function of the data.
-/

namespace Kol.Cc

open List

/-- `next` as a linear map. -/
def nextL : (Bool → List Bool → ℤ) →ₗ[ℤ] (Bool → List Bool → ℤ) where
  toFun := next
  map_add' s t := by funext e y; simp only [next, Pi.add_apply]; ring
  map_smul' a t := by funext e y; simp only [next, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Letters 2 minus letters 1 at the column `y`. -/
def diffL (y : List Bool) : (Bool → List Bool → ℤ) →ₗ[ℤ] ℤ where
  toFun t := t true y - t false y
  map_add' s t := by simp only [Pi.add_apply]; ring
  map_smul' a t := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The lead of the letter 2 at the column `y` of the image `i + 2`, computed from the data. -/
noncomputable def leadL (h i : ℕ) (y : List Bool) : Data ℤ →ₗ[ℤ] ℤ :=
  (diffL y).comp ((nextL ^ (i + 1)).comp ((LinearMap.snd ℤ _ _).comp (three ℤ true (replicate h false))))

/-- With paths for all digits the computed tables are the true tables up to one number. -/
lemma three_shift (e : Bool) (v W c : List Bool) : ∃ d : ℤ, ∀ f z, z.length = v.length →
    (three ℤ e v (dat ℤ W c)).2 f z = tr W c f z + sg f d := by
  have H := fit ℤ v.length W c
  refine ⟨if e then -(typ ℤ W c).1 true e v else (typ ℤ W c).1 true e v, fun f z hz => ?_⟩
  have E := est_eq H e (paths v z) hz
  rw [(paths_spec hz).1] at E
  have S := eS_eq H hz
  have t : z.take v.length = z := by rw [← hz, take_length]
  have two := H.1.two f z hz
  have r : (typ ℤ W c).2 f z = tr W c f z := Int.cast_id
  change (dat ℤ W c).2.1 ((!f) :: g f z) + eU e (paths v (z.take v.length)) z f (dat ℤ W c) = _
  rw [t, ← r]
  cases f
  · change _ + (eS z (dat ℤ W c) - est e (paths v z) z (dat ℤ W c)) = _
    rw [E, S]; unfold sg
    simp only [Bool.false_eq_true, ite_false]
    linear_combination -two
  · change _ + est e (paths v z) z (dat ℤ W c) = _
    rw [E]; unfold sg
    simp only [ite_true]
    linear_combination -two

/-- **Theorem 1 (b)**: one integer linear map gives the lead for all words and start columns of `k` digits. -/
theorem theorem_1b_linear {h i : ℕ} {y : List Bool} (hy : y.length + (i + 1) = h) (W c : List Bool)
    (hc : c.length = h + 1) :
    leadL h i y (dat ℤ W c) = tab (sites (Wf W (c.take (i + 2))) (c.drop (i + 2))) true y -
      tab (sites (Wf W (c.take (i + 2))) (c.drop (i + 2))) false y := by
  obtain ⟨d, hd⟩ := three_shift true (replicate h false) W c
  rw [length_replicate] at hd
  have s := next_shift hd i
  rw [tab_image W c (j := i + 1) (by omega)]
  have e : leadL h i y (dat ℤ W c) =
      ((nextL ^ (i + 1)) (three ℤ true (replicate h false) (dat ℤ W c)).2) true y -
      ((nextL ^ (i + 1)) (three ℤ true (replicate h false) (dat ℤ W c)).2) false y := rfl
  rw [e, pow_apply_eq_iterate]
  change next^[i + 1] _ true y - next^[i + 1] _ false y = _
  rw [s true y hy, s false y hy]; ring

end Kol.Cc

#print axioms Kol.Cc.theorem_1b_linear
