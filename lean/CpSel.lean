import CpPot
import CpInt

/-! two-copies, Section A9: Lemma K and the choice of the letters, as a backward induction. The numbers
2.218, 0.216 and 0.1947 are rational stand-ins for ψ, ψ₁ and ψ₂. -/
namespace Kol.Cp
open Kol.Ca (alt_E)
open Kol.DB (Smooth smooth_E)

/-- Φ_i for i ≥ 3, for the words Z, Y, A of the rows i−4, i−3 and i−1. -/
noncomputable def P3 (Z Y A : List Bool) : ℝ := valsum A+0.1947*A.length-1.5*0.216*Y.length+
  2*0.216*Z.length-0.216*|(A.length:ℝ)-1.5*Y.length|-5

/-- The potential of an image, by its stage. -/
inductive Ph : List Bool → ℝ → Prop
  | one (A : List Bool) (h : Smooth A) (l : 40 ≤ A.length) : Ph A (valsum A/9)
  | two (Y : List Bool) (b : Bool) (h : Smooth Y) (l : 40 ≤ Y.length) : Ph (E b Y) (valsum (E b Y)/3)
  | three (Z : List Bool) (a b : Bool) (h : Smooth Z) (l : 40 ≤ Z.length) :
      Ph (E b (E a Z)) (P3 Z (E a Z) (E b (E a Z)))

lemma up_len (b : Bool) (w : List Bool) : w.length ≤ (E b w).length := by
  rw [len_E,valsum_eq]; omega

lemma len_up {w : List Bool} (b : Bool) (l : 40 ≤ w.length) : 40 ≤ (E b w).length := by
  have := up_len b w
  omega

lemma p3_bounds {Z : List Bool} (h : Smooth Z) (l : 40 ≤ Z.length) (a b : Bool) :
    (valsum (E b (E a Z)):ℝ) ≤ P3 Z (E a Z) (E b (E a Z)) ∧
      P3 Z (E a Z) (E b (E a Z)) ≤ 6/5*valsum (E b (E a Z)) := by
  have hY := smooth_E h a
  have hA := smooth_E hY b
  have lY := len_up a l
  have lA := len_up b lY
  obtain ⟨z1,z2⟩ := val_low h l
  obtain ⟨y1,y2⟩ := val_low hY lY
  obtain ⟨a1,a2⟩ := val_low hA lA
  rw [← len_E a] at z1 z2
  rw [← len_E b] at y1 y2
  have lY' : (40:ℝ) ≤ (E a Z).length := by exact_mod_cast lY
  rw [P3]
  rcases abs_cases (((E b (E a Z)).length:ℝ)-1.5*(E a Z).length) with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;>
    constructor <;> linarith

lemma ph_le {A : List Bool} {p : ℝ} (h : Ph A p) : p ≤ 6/5*valsum A := by
  have n : (0:ℝ) ≤ valsum A := Nat.cast_nonneg _
  cases h with
  | one => linarith
  | two => linarith
  | three Z a b h l => exact (p3_bounds h l a b).2

lemma ph_val {A : List Bool} {p : ℝ} (h : Ph A p) : p ≤ 6/5*valsum A := ph_le h

lemma mean_val (A : List Bool) : ((valsum (E false A):ℝ)+valsum (E true A))/2 = 3/2*valsum A := by
  have := Kol.Cc.valsum_E_add A false
  have : (valsum (E false A):ℝ)+valsum (E true A) = 3*valsum A := by exact_mod_cast this
  linarith

/-- **Lemma K(b), one letter.** -/
theorem ph_one {A : List Bool} {p : ℝ} (h : Ph A p) : ∃ q : Bool → ℝ, (∀ c, Ph (E c A) (q c)) ∧
    5/4*p ≤ (q false+q true)/2 := by
  have u := ph_le h
  have m := mean_val A
  have n : (0:ℝ) ≤ valsum A := Nat.cast_nonneg _
  cases h with
  | one _ h l => exact ⟨_,fun c => .two A c h l,by linarith⟩
  | two Y b h l =>
    refine ⟨_,fun c => .three Y b c h l,?_⟩
    have := (p3_bounds h l b false).1
    have := (p3_bounds h l b true).1
    linarith
  | three Z a b h l =>
    refine ⟨_,fun c => .three (E a Z) b c (smooth_E h a) (len_up a l),?_⟩
    have := (p3_bounds (smooth_E h a) (len_up a l) b false).1
    have := (p3_bounds (smooth_E h a) (len_up a l) b true).1
    linarith

lemma val_dev (A : List Bool) (b : Bool) : |(valsum (E b A):ℝ)-1.5*valsum A| = |((Ca.alt A:ℤ):ℝ)|/2 := by
  have e := alt_E A b
  have e : 2*(valsum (E b A):ℝ) = 3*valsum A+(if b then 1 else -1)*((Ca.alt A:ℤ):ℝ) := by
    cases b <;> simp at e ⊢ <;> exact_mod_cast e
  have : (valsum (E b A):ℝ)-1.5*valsum A = (if b then 1 else -1)*((Ca.alt A:ℤ):ℝ)/2 := by linarith
  rw [this,abs_div,abs_mul]
  cases b <;> simp

/-- **Lemma K(b), two letters**, the first one arbitrary. -/
theorem ph_two {A : List Bool} {p : ℝ} (h : Ph A p) (a : Bool) : ∃ q : Bool → ℝ,
    (∀ c, Ph (E c (E a A)) (q c)) ∧ 2.218*p ≤ (q false+q true)/2 := by
  have m := mean_val (E a A)
  have g : ∀ w : List Bool, (w.length:ℝ) ≤ valsum w := fun w => by
    have := up_len true w; rw [len_E] at this; exact_mod_cast this
  have g1 := g (E a A)
  rw [len_E] at g1
  have n : (0:ℝ) ≤ valsum A := Nat.cast_nonneg _
  cases h with
  | one _ h l =>
    refine ⟨_,fun c => .three A a c h l,?_⟩
    have := (p3_bounds h l a false).1
    have := (p3_bounds h l a true).1
    norm_num; linarith
  | two Y b h l =>
    refine ⟨_,fun c => .three (E b Y) a c (smooth_E h b) (len_up b l),?_⟩
    have := (p3_bounds (smooth_E h b) (len_up b l) a false).1
    have := (p3_bounds (smooth_E h b) (len_up b l) a true).1
    norm_num; linarith
  | three Z d b h l =>
    refine ⟨_,fun c => .three (E b (E d Z)) a c (smooth_E (smooth_E h d) b) (len_up b (len_up d l)),?_⟩
    have pt := potential h d b
    have pt : 4*|((Ca.alt (E b (E d Z)):ℤ):ℝ)| ≤ 3*(E d Z).length-4*Z.length+|((Ca.alt Z:ℤ):ℝ)|+10 := by
      exact_mod_cast pt
    have v1 := val_dev (E b (E d Z)) a
    have v2 := val_dev Z d
    rw [← len_E b,← len_E d] at v2
    rw [← len_E a] at v1
    simp only [P3]
    rw [v2,len_E _ (E a _),len_E _ (E a _)]
    rw [len_E a] at v1 ⊢
    rw [v1]
    have R := abs_nonneg ((Ca.alt (E b (E d Z)):ℤ):ℝ)
    have s1 : 1.5*(valsum (E b (E d Z)):ℝ)-|((Ca.alt (E b (E d Z)):ℤ):ℝ)|/2 ≤ valsum (E a (E b (E d Z))) := by
      have := (abs_le.1 v1.le).1; linarith
    linarith
end Kol.Cp
