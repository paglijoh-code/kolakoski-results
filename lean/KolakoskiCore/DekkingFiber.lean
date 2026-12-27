/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.DekkingAbstract

/-!
# The entropy cost of a tag, by fiber counts

`I` is a finite set of cuts with the uniform law. All laws are ratios of fiber counts
`cnt I Z i = #{j ∈ I : Z j = Z i}`.

* `law I Z S i s`: the probability of `S = s` given `Z = Z i`.
* `condEnt I J X = Σ_{i∈I} log (cnt X / cnt (X,J))`, which is `|I| · Ent(J | X)`.
* `hell_fiber`: refining the conditional law of `S` given `X` by the tag `J` costs, in squared
  Hellinger distance summed over `I`, at most `condEnt J X − condEnt J (X,S)`
  (this is (4) at one age).
* `condEnt_le`: `condEnt J X ≤ |I| log D` if `J` takes at most `D` values on `I`.
* `tag_cost`: the telescoped form, for a filtration `X_m` with `X_{m+H} ≃ (X_m, S_m)`.
-/

namespace Kol.Dek

open Finset

variable {ι α β τ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq τ]

/-- The size of the fiber of `Z` through `i`. -/
def cnt (I : Finset ι) (Z : ι → α) (i : ι) : ℕ := (I.filter fun j => Z j = Z i).card

/-- The conditional law of `S` given `Z = Z i`. -/
noncomputable def law (I : Finset ι) (Z : ι → α) (S : ι → β) (i : ι) (s : β) : ℝ :=
  ((I.filter fun j => Z j = Z i ∧ S j = s).card : ℝ) / cnt I Z i

/-- `|I| · Ent(J | X)`. -/
noncomputable def condEnt (I : Finset ι) (J : ι → τ) (X : ι → α) : ℝ :=
  ∑ i ∈ I, Real.log ((cnt I X i : ℝ) / cnt I (fun j => (X j, J j)) i)

lemma cnt_pos {I : Finset ι} {Z : ι → α} {i : ι} (hi : i ∈ I) : 0 < cnt I Z i :=
  card_pos.2 ⟨i, by simp [hi]⟩

lemma cnt_congr (I : Finset ι) {Z : ι → α} {W : ι → β} {i : ι}
    (h : ∀ j ∈ I, Z j = Z i ↔ W j = W i) : cnt I Z i = cnt I W i := by
  unfold cnt; congr 1; exact filter_congr h

lemma cnt_pair_le (I : Finset ι) (X : ι → α) (J : ι → τ) (i : ι) :
    cnt I (fun j => (X j, J j)) i ≤ cnt I X i := by
  apply card_le_card; intro j hj
  simp only [mem_filter, Prod.mk.injEq] at *; exact ⟨hj.1, hj.2.1⟩

lemma law_nonneg (I : Finset ι) (Z : ι → α) (S : ι → β) (i : ι) (s : β) : 0 ≤ law I Z S i s := by
  unfold law; positivity

lemma law_sum [Fintype β] {I : Finset ι} (Z : ι → α) (S : ι → β) {i : ι} (hi : i ∈ I) :
    ∑ s, law I Z S i s = 1 := by
  unfold law
  rw [← sum_div, div_eq_one_iff_eq (by exact_mod_cast (cnt_pos hi).ne')]
  norm_cast
  rw [cnt, card_eq_sum_card_fiberwise (f := S) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  simp only [filter_filter]

/-- `law` at the actual value: a ratio of fiber counts. -/
lemma law_self (I : Finset ι) (Z : ι → α) (S : ι → β) (i : ι) :
    law I Z S i (S i) = (cnt I (fun j => (Z j, S j)) i : ℝ) / cnt I Z i := by
  simp [law, cnt, Prod.mk.injEq]

/-- **Averaging over the fiber.** -/
lemma sum_law [Fintype β] (I : Finset ι) (Z : ι → α) (S : ι → β) (F : α → β → ℝ) :
    ∑ i ∈ I, ∑ s, law I Z S i s * F (Z i) s = ∑ i ∈ I, F (Z i) (S i) := by
  have h1 : ∀ i ∈ I, ∑ s, law I Z S i s * F (Z i) s =
      ∑ j ∈ I, if Z j = Z i then F (Z j) (S j) / cnt I Z j else 0 := by
    intro i _
    rw [← sum_filter, ← sum_fiberwise_of_maps_to (g := S) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun s _ => ?_
    rw [filter_filter]
    have : ∀ j ∈ I.filter (fun j => Z j = Z i ∧ S j = s),
        F (Z j) (S j) / (cnt I Z j : ℝ) = F (Z i) s / cnt I Z i := by
      intro j hj
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hj
      rw [h1, h2, cnt, cnt, h1]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, law]; ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hp : (cnt I Z j : ℝ) ≠ 0 := by exact_mod_cast (cnt_pos hj).ne'
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : (I.filter fun i => Z j = Z i).card = cnt I Z j := by
    unfold cnt; congr 1; exact filter_congr fun _ _ => eq_comm
  rw [this]; field_simp

/-- **One age of (4).** -/
theorem hell_fiber [Fintype β] (I : Finset ι) (X : ι → α) (S : ι → β) (J : ι → τ) :
    ∑ i ∈ I, ∑ s, (√(law I (fun j => (X j, J j)) S i s) - √(law I X S i s)) ^ 2 ≤
      condEnt I J X - condEnt I J (fun j => (X j, S j)) := by
  classical
  -- the laws as functions of the conditioning value
  let q : α → β → ℝ := fun x s => ((I.filter fun j => X j = x ∧ S j = s).card : ℝ) /
    (I.filter fun j => X j = x).card
  let p : α × τ → β → ℝ := fun z s =>
    ((I.filter fun j => (X j, J j) = z ∧ S j = s).card : ℝ) / (I.filter fun j => (X j, J j) = z).card
  have hle : ∑ i ∈ I, ∑ s, (√(law I (fun j => (X j, J j)) S i s) - √(law I X S i s)) ^ 2 ≤
      ∑ i ∈ I, ∑ s, law I (fun j => (X j, J j)) S i s *
        Real.log (p (X i, J i) s / q (X i, J i).1 s) := by
    refine sum_le_sum fun i hi => ?_
    refine hell_le_kl _ _ (law_nonneg _ _ _ _) (law_nonneg _ _ _ _) (law_sum _ _ hi)
      (law_sum _ _ hi) fun s hs => ?_
    unfold law at hs ⊢
    have h1 : 0 < (I.filter fun j => (X j, J j) = (X i, J i) ∧ S j = s).card := by
      by_contra h
      rw [Nat.eq_zero_of_not_pos h] at hs; simp at hs
    obtain ⟨j, hj⟩ := card_pos.1 h1
    have h2 : 0 < (I.filter fun j => X j = X i ∧ S j = s).card := by
      refine card_pos.2 ⟨j, ?_⟩
      simp only [mem_filter, Prod.mk.injEq] at hj ⊢; exact ⟨hj.1, hj.2.1.1, hj.2.2⟩
    have h3 := cnt_pos (Z := X) hi
    exact div_pos (by exact_mod_cast h2) (by exact_mod_cast h3)
  refine hle.trans (le_of_eq ?_)
  rw [sum_law I (fun j => (X j, J j)) S fun z s => Real.log (p z s / q z.1 s), condEnt, condEnt,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have e1 : p (X i, J i) (S i) = (cnt I (fun j => ((X j, J j), S j)) i : ℝ) /
      cnt I (fun j => (X j, J j)) i := law_self I (fun j => (X j, J j)) S i
  have e2 : q (X i, J i).1 (S i) = (cnt I (fun j => (X j, S j)) i : ℝ) / cnt I X i :=
    law_self I X S i
  have e3 : cnt I (fun j => ((X j, S j), J j)) i = cnt I (fun j => ((X j, J j), S j)) i :=
    cnt_congr I fun j _ => by simp only [Prod.mk.injEq]; tauto
  have p1 : (0 : ℝ) < cnt I (fun j => ((X j, J j), S j)) i := by exact_mod_cast cnt_pos hi
  have p2 : (0 : ℝ) < cnt I (fun j => (X j, J j)) i := by exact_mod_cast cnt_pos hi
  have p3 : (0 : ℝ) < cnt I (fun j => (X j, S j)) i := by exact_mod_cast cnt_pos hi
  have p4 : (0 : ℝ) < cnt I X i := by exact_mod_cast cnt_pos hi
  rw [e1, e2, e3, ← Real.log_div (by positivity) (by positivity)]
  congr 1; field_simp

lemma condEnt_nonneg (I : Finset ι) (J : ι → τ) (X : ι → α) : 0 ≤ condEnt I J X := by
  refine sum_nonneg fun i hi => Real.log_nonneg ?_
  rw [one_le_div (by exact_mod_cast cnt_pos hi)]
  exact_mod_cast cnt_pair_le I X J i

lemma condEnt_anti [Fintype β] (I : Finset ι) (J : ι → τ) (X : ι → α) (S : ι → β) :
    condEnt I J (fun j => (X j, S j)) ≤ condEnt I J X := by
  have := (sum_nonneg fun i (_ : i ∈ I) => sum_nonneg fun s (_ : s ∈ univ) =>
    sq_nonneg (√(law I (fun j => (X j, J j)) S i s) - √(law I X S i s))).trans (hell_fiber I X S J)
  linarith

lemma condEnt_congr (I : Finset ι) (J : ι → τ) {X : ι → α} {Y : ι → β}
    (h : ∀ i ∈ I, ∀ j ∈ I, X j = X i ↔ Y j = Y i) : condEnt I J X = condEnt I J Y := by
  refine sum_congr rfl fun i hi => ?_
  have h2 : cnt I (fun j => (X j, J j)) i = cnt I (fun j => (Y j, J j)) i :=
    cnt_congr I fun j hj => by simp only [Prod.mk.injEq]; rw [h i hi j hj]
  rw [cnt_congr I (h i hi), h2]

/-- **The entropy of a tag with at most `D` values.** -/
lemma condEnt_le (I : Finset ι) (J : ι → τ) (X : ι → α) (t : Finset τ) (hJ : ∀ i ∈ I, J i ∈ t) :
    condEnt I J X ≤ I.card * Real.log t.card := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · simp [condEnt]
  have hD : (0 : ℝ) < t.card := by exact_mod_cast card_pos.2 ⟨_, hJ i0 hi0⟩
  have key : ∑ i ∈ I, (cnt I X i : ℝ) / cnt I (fun j => (X j, J j)) i ≤ I.card * t.card := by
    -- each value of the tag contributes at most the number of cuts
    have h1 : ∀ v ∈ t, ∑ i ∈ I.filter (fun i => J i = v),
        (cnt I X i : ℝ) / cnt I (fun j => (X j, J j)) i ≤ I.card := by
      intro v _
      have h2 : ∀ i ∈ I.filter (fun i => J i = v),
          (cnt I X i : ℝ) / cnt I (fun j => (X j, J j)) i =
            ∑ l ∈ I, if X l = X i then 1 / (cnt (I.filter fun i => J i = v) X i : ℝ) else 0 := by
        intro i hi
        obtain ⟨-, hv⟩ := mem_filter.1 hi
        have : cnt I (fun j => (X j, J j)) i = cnt (I.filter fun i => J i = v) X i := by
          unfold cnt; rw [filter_filter]; congr 1
          exact filter_congr fun j _ => by simp only [Prod.mk.injEq, hv]; tauto
        rw [this, ← sum_filter, sum_const, nsmul_eq_mul, cnt]; ring
      rw [sum_congr rfl h2, sum_comm]
      calc _ ≤ ∑ l ∈ I, (1 : ℝ) := by
            refine sum_le_sum fun l _ => ?_
            rw [← sum_filter]
            have h3 : ∀ i ∈ (I.filter fun i => J i = v).filter (fun i => X l = X i),
                1 / (cnt (I.filter fun i => J i = v) X i : ℝ) =
                  1 / (((I.filter fun i => J i = v).filter fun i => X l = X i).card : ℝ) := by
              intro i hi
              have hx := (mem_filter.1 hi).2
              unfold cnt; rw [← hx]; congr 3
              exact filter_congr fun _ _ => eq_comm
            rw [sum_congr rfl h3, sum_const, nsmul_eq_mul, mul_one_div]
            exact div_self_le_one _
        _ = _ := by simp
    calc _ = ∑ v ∈ t, ∑ i ∈ I.filter (fun i => J i = v),
          (cnt I X i : ℝ) / cnt I (fun j => (X j, J j)) i :=
          (sum_fiberwise_of_maps_to hJ _).symm
      _ ≤ ∑ v ∈ t, (I.card : ℝ) := sum_le_sum h1
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have h2 : ∀ i ∈ I, Real.log ((cnt I X i : ℝ) / cnt I (fun j => (X j, J j)) i) ≤
      Real.log t.card + ((cnt I X i : ℝ) / cnt I (fun j => (X j, J j)) i / t.card - 1) := by
    intro i hi
    have p2 : (0 : ℝ) < cnt I (fun j => (X j, J j)) i := by exact_mod_cast cnt_pos hi
    have p4 : (0 : ℝ) < cnt I X i := by exact_mod_cast cnt_pos hi
    have := Real.log_le_sub_one_of_pos
      (show 0 < (cnt I X i : ℝ) / cnt I (fun j => (X j, J j)) i / t.card by positivity)
    rw [Real.log_div (by positivity) hD.ne'] at this
    linarith
  calc condEnt I J X ≤ _ := sum_le_sum h2
    _ = I.card * Real.log t.card +
        ((∑ i ∈ I, (cnt I X i : ℝ) / cnt I (fun j => (X j, J j)) i) / t.card - I.card) := by
        rw [sum_add_distrib, sum_sub_distrib, ← sum_div]; simp
    _ ≤ _ := by
        have : (∑ i ∈ I, (cnt I X i : ℝ) / cnt I (fun j => (X j, J j)) i) / t.card ≤ I.card := by
          rw [div_le_iff₀ hD]; exact key
        linarith

/-- **(4), telescoped.** `X_m` is a filtration and `X_{m+H}` is equivalent to `(X_m, S_m)`. -/
theorem tag_cost [Fintype β] (I : Finset ι) (X : ℕ → ι → α) (S : ℕ → ι → β) (J : ι → τ) (H : ℕ)
    (hX : ∀ m i j, X (m + H) j = X (m + H) i ↔ X m j = X m i ∧ S m j = S m i)
    (hanti : ∀ m, condEnt I J (X (m + 1)) ≤ condEnt I J (X m))
    (t : Finset τ) (hJ : ∀ i ∈ I, J i ∈ t) (M : ℕ) :
    ∑ m ∈ range M, ∑ i ∈ I, ∑ s,
      (√(law I (fun j => (X m j, J j)) (S m) i s) - √(law I (X m) (S m) i s)) ^ 2 ≤
        H * (I.card * Real.log t.card) := by
  calc _ ≤ ∑ m ∈ range M, (condEnt I J (X m) - condEnt I J (X (m + H))) := by
        refine sum_le_sum fun m _ => (hell_fiber I (X m) (S m) J).trans (le_of_eq ?_)
        have : condEnt I J (fun j => (X m j, S m j)) = condEnt I J (X (m + H)) :=
          condEnt_congr I J fun i _ j _ => by rw [hX]; simp only [Prod.mk.injEq]
        rw [this]
    _ ≤ H * condEnt I J (X 0) :=
        telescope_le (fun m => condEnt I J (X m)) (antitone_nat_of_succ_le hanti)
          (fun m => condEnt_nonneg _ _ _) H M
    _ ≤ _ := mul_le_mul_of_nonneg_left (condEnt_le I J (X 0) t hJ) (Nat.cast_nonneg _)

end Kol.Dek
