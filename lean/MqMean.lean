/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import MqTower

/-!
# Means, variances and block means

For `results/discrepancy/mean-square`, Section 2 (facts (F5), (F6), (F7)) and the orthogonal
decomposition used in "Sum over bands".
-/

namespace Kol
namespace Mq

open Finset

/-- The mean of `f` over `0, …, Y-1`. -/
noncomputable def mn (Y : ℕ) (f : ℕ → ℝ) : ℝ := (∑ n ∈ range Y, f n)/Y

/-- The variance of `f` over `0, …, Y-1`. -/
noncomputable def Vr (Y : ℕ) (f : ℕ → ℝ) : ℝ := mn Y fun n => (f n - mn Y f)^2

/-- The height `#2 - #1` of the first `n` letters, as a real number. -/
noncomputable def hr (w : ℕ → Bool) (n : ℕ) : ℝ := (RG.ht w n : ℝ)

/-- `V_Y`: the variance of the height over the places `0, …, Y-1`. -/
noncomputable def V (w : ℕ → Bool) (Y : ℕ) : ℝ := Vr Y (hr w)

lemma mul_mn {Y : ℕ} (hY : 0 < Y) (f : ℕ → ℝ) : (Y:ℝ)*mn Y f = ∑ n ∈ range Y, f n := by
  have : (Y:ℝ) ≠ 0 := by positivity
  rw [mn]; field_simp

lemma mul_mn' (Y : ℕ) (f : ℕ → ℝ) : (Y:ℝ)*mn Y f = ∑ n ∈ range Y, f n := by
  rcases Nat.eq_zero_or_pos Y with rfl | h
  · simp
  · exact mul_mn h f

lemma sum_sq_shift (Y : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    ∑ n ∈ range Y, (f n - c)^2 = Y*Vr Y f + Y*(mn Y f - c)^2 := by
  rw [Vr, mul_mn']
  have e : ∀ n, (f n - c)^2 = (f n - mn Y f)^2 + 2*(mn Y f - c)*f n
      + ((mn Y f - c)^2 - 2*(mn Y f - c)*mn Y f) := fun n => by ring
  simp_rw [e]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_mn' Y f, sum_const, card_range,
    nsmul_eq_mul]
  ring

lemma Vr_nonneg (Y : ℕ) (f : ℕ → ℝ) : 0 ≤ Vr Y f :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

lemma V_nonneg (w : ℕ → Bool) (Y : ℕ) : 0 ≤ V w Y := Vr_nonneg _ _

/-- The variance is the least mean square distance to a constant. -/
lemma mul_Vr_le (Y : ℕ) (f : ℕ → ℝ) (c : ℝ) : Y*Vr Y f ≤ ∑ n ∈ range Y, (f n - c)^2 := by
  rw [sum_sq_shift]; have : 0 ≤ (Y:ℝ)*(mn Y f - c)^2 := by positivity
  linarith

lemma mul_Vr (Y : ℕ) (f : ℕ → ℝ) : Y*Vr Y f = ∑ n ∈ range Y, (f n - mn Y f)^2 := by
  rw [Vr, mul_mn']

/-- **(F5)**: `Y·V_Y` does not decrease. -/
lemma mul_Vr_mono (f : ℕ → ℝ) {Y Z : ℕ} (h : Y ≤ Z) : Y*Vr Y f ≤ Z*Vr Z f := by
  refine (mul_Vr_le Y f (mn Z f)).trans ?_
  rw [mul_Vr]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => sq_nonneg _

lemma hr_succ (w : ℕ → Bool) (n : ℕ) : hr w (n+1) = hr w n + 1 ∨ hr w (n+1) = hr w n - 1 := by
  unfold hr
  rw [RG.ht_succ]
  cases w n
  · right; simp [RG.sgn]; ring
  · left; simp [RG.sgn]

/-- **(F6)**: `V_Y ≥ (Y-1)/(4Y)`. -/
lemma V_ge (w : ℕ → Bool) (Y : ℕ) : ((Y:ℝ)-1)/4 ≤ Y*V w Y := by
  have key : ∀ c : ℝ, ∀ m : ℕ, (m:ℝ)/2 ≤ ∑ n ∈ range (2*m), (hr w n - c)^2 := by
    intro c m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2*(m+1) = 2*m+1+1 by ring, sum_range_succ, sum_range_succ]
      push_cast
      have : (1:ℝ)/2 ≤ (hr w (2*m) - c)^2 + (hr w (2*m+1) - c)^2 := by
        rcases hr_succ w (2*m) with e | e <;> rw [e]
        · nlinarith [sq_nonneg (2*(hr w (2*m) - c)+1)]
        · nlinarith [sq_nonneg (2*(hr w (2*m) - c)-1)]
      linarith
  have h1 := mul_Vr_mono (hr w) (show 2*(Y/2) ≤ Y by omega)
  have h2 := key (mn (2*(Y/2)) (hr w)) (Y/2)
  rw [← mul_Vr] at h2
  have h3 : ((Y:ℝ)-1)/4 ≤ ((Y/2:ℕ):ℝ)/2 := by
    have : (Y:ℝ) ≤ 2*((Y/2:ℕ):ℝ)+1 := by exact_mod_cast (show Y ≤ 2*(Y/2)+1 by omega)
    linarith
  exact h3.trans (h2.trans h1)

/-- The height takes every value on the way to `h(Y)`. -/
lemma ht_values (w : ℕ → Bool) (e : ℤ) (he : e = 1 ∨ e = -1) (Y : ℕ) :
    ∀ i : ℕ, (i:ℤ) < e*RG.ht w Y → ∃ n < Y, e*RG.ht w n = i := by
  induction Y with
  | zero => intro i hi; simp [RG.ht] at hi; omega
  | succ Y ih =>
    intro i hi
    by_cases h : (i:ℤ) < e*RG.ht w Y
    · obtain ⟨n, h1, h2⟩ := ih i h; exact ⟨n, by omega, h2⟩
    · refine ⟨Y, by omega, ?_⟩
      rw [RG.ht_succ] at hi
      rcases he with rfl | rfl <;> cases w Y <;> simp [RG.sgn] at hi h ⊢ <;> omega

lemma sum_sq_line (H : ℕ) (c : ℝ) : ((H:ℝ)^3-H)/12 ≤ ∑ i ∈ range H, ((i:ℝ)-c)^2 := by
  have e : ∑ i ∈ range H, ((i:ℝ)-c)^2 = ((H:ℝ)^3-H)/12 + H*(c-((H:ℝ)-1)/2)^2 := by
    induction H with
    | zero => simp
    | succ H ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [e]
  have : 0 ≤ (H:ℝ)*(c-((H:ℝ)-1)/2)^2 := by positivity
  linarith

/-- **(F7)**: with `H = |h(Y)|`, `H³ - H ≤ 12·Y·V_Y`. -/
lemma V_height (w : ℕ → Bool) (Y : ℕ) : |hr w Y|^3 - |hr w Y| ≤ 12*(Y*V w Y) := by
  obtain ⟨e, he, hH⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e*RG.ht w Y = (RG.ht w Y).natAbs := by
    rcases le_total 0 (RG.ht w Y) with h | h
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  set H := (RG.ht w Y).natAbs with hHd
  have ha : |hr w Y| = H := by rw [hr, ← Int.cast_abs, Int.abs_eq_natAbs]; simp [hHd]
  have hv := ht_values w e he Y
  rw [hH] at hv
  choose! n n1 n2 using hv
  have he2 : (e:ℝ)^2 = 1 := by rcases he with rfl | rfl <;> norm_num
  set c := mn Y (hr w)
  have hsum : ∑ i ∈ range H, ((i:ℝ)-e*c)^2 ≤ Y*V w Y := by
    rw [V, mul_Vr]
    calc ∑ i ∈ range H, ((i:ℝ)-e*c)^2 = ∑ i ∈ range H, (hr w (n i) - c)^2 := by
          refine sum_congr rfl fun i hi => ?_
          have := n2 i (by have := mem_range.1 hi; omega)
          have g : (i:ℝ) = e*hr w (n i) := by rw [hr]; exact_mod_cast this.symm
          rw [g, ← mul_sub, mul_pow, he2, one_mul]
      _ = ∑ m ∈ (range H).image n, (hr w m - c)^2 := by
          rw [sum_image]
          intro i hi j hj hij
          have a1 := n2 i (by have := mem_range.1 hi; omega)
          have a2 := n2 j (by have := mem_range.1 hj; omega)
          rw [hij] at a1; omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun m hm => by
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hm
          exact mem_range.2 (n1 i (by have := mem_range.1 hi; omega))) fun _ _ _ => sq_nonneg _
  rw [ha]
  have := sum_sq_line H (e*c)
  linarith

/-! ### Block means -/

/-- The mean of `f` over the block of length `b` that contains `y`, cut at `Y`. -/
noncomputable def bm (b Y : ℕ) (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  (∑ n ∈ (range Y).filter (fun n => n/b = y/b), f n)/((range Y).filter fun n => n/b = y/b).card

lemma bm_congr {b Y : ℕ} {f : ℕ → ℝ} {y z : ℕ} (h : y/b = z/b) : bm b Y f y = bm b Y f z := by
  rw [bm, bm, h]

/-- `f` minus its block mean has sum `0` over every block. -/
lemma sum_block (b Y : ℕ) (f : ℕ → ℝ) (q : ℕ) :
    ∑ n ∈ (range Y).filter (fun n => n/b = q), (f n - bm b Y f n) = 0 := by
  rcases ((range Y).filter fun n => n/b = q).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · rw [h, sum_empty]
  · have hq : y/b = q := (mem_filter.1 hy).2
    subst hq
    have hc : (((range Y).filter fun n => n/b = y/b).card:ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.2 ⟨y, hy⟩).ne'
    rw [sum_sub_distrib, sum_congr rfl fun n hn => bm_congr (f := f) (Y := Y) (mem_filter.1 hn).2,
      sum_const, nsmul_eq_mul, bm]
    field_simp
    ring

/-- `f` minus its block mean is orthogonal to every function constant on the blocks. -/
lemma sum_orth (b Y : ℕ) (f φ : ℕ → ℝ) (hφ : ∀ y z, y/b = z/b → φ y = φ z) :
    ∑ n ∈ range Y, (f n - bm b Y f n)*φ n = 0 := by
  rw [← sum_fiberwise_of_maps_to (t := (range Y).image fun n => n/b) (g := fun n => n/b)
    fun n hn => mem_image_of_mem _ hn]
  refine sum_eq_zero fun q hq => ?_
  obtain ⟨y, -, rfl⟩ := mem_image.1 hq
  rw [sum_congr rfl fun n hn => by rw [hφ n y (mem_filter.1 hn).2], ← sum_mul]
  have := sum_block b Y f (y/b)
  rw [this, zero_mul]

/-- The orthogonal splitting for a function constant on the blocks. -/
lemma split_bm (b Y : ℕ) (f φ : ℕ → ℝ) (hφ : ∀ y z, y/b = z/b → φ y = φ z) :
    ∑ n ∈ range Y, (f n - φ n)^2 =
      ∑ n ∈ range Y, (f n - bm b Y f n)^2 + ∑ n ∈ range Y, (bm b Y f n - φ n)^2 := by
  have h := sum_orth b Y f (fun n => bm b Y f n - φ n) fun y z e => by
    rw [bm_congr e, hφ y z e]
  rw [← sum_add_distrib, ← sub_eq_zero, ← sum_sub_distrib]
  rw [← mul_zero 2, ← h, mul_sum]
  exact sum_congr rfl fun n _ => by ring

/-- `E(h-f)² ≤ V`. -/
lemma bm_le_Vr (b Y : ℕ) (f : ℕ → ℝ) : ∑ n ∈ range Y, (f n - bm b Y f n)^2 ≤ Y*Vr Y f := by
  rw [mul_Vr, split_bm b Y f (fun _ => mn Y f) fun _ _ _ => rfl]
  have : 0 ≤ ∑ n ∈ range Y, (bm b Y f n - mn Y f)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith

lemma div_of_dvd {b c y z : ℕ} (hd : b ∣ c) (h : y/b = z/b) : y/c = z/c := by
  obtain ⟨d, rfl⟩ := hd
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

/-- **Orthogonal decomposition** for nested blocks. -/
lemma sum_bands (B : ℕ → ℕ) (hB : ∀ i, B i ∣ B (i+1)) (Y : ℕ) (f : ℕ → ℝ) (s : ℕ) :
    ∑ i ∈ range s, ∑ n ∈ range Y, (bm (B i) Y f n - bm (B (i+1)) Y f n)^2 ≤ Y*Vr Y f := by
  have key : ∑ i ∈ range s, ∑ n ∈ range Y, (bm (B i) Y f n - bm (B (i+1)) Y f n)^2
      + ∑ n ∈ range Y, (f n - bm (B 0) Y f n)^2 = ∑ n ∈ range Y, (f n - bm (B s) Y f n)^2 := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [sum_range_succ, split_bm (B s) Y f (bm (B (s+1)) Y f)
        fun y z e => bm_congr (div_of_dvd (hB s) e), ← ih]
      ring
  have h1 := bm_le_Vr (B s) Y f
  have : 0 ≤ ∑ n ∈ range Y, (f n - bm (B 0) Y f n)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith

end Mq
end Kol
