/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.NoAffineTrendChain
import KolakoskiCore.NoAffineTrendStep7

/-!
# no-affine-trend, Steps 6 and 7 on `K`

Fix `L > 0` with `OnePhase L`, and the two returns `c₁ < c₂` in `[Pʰ a, Pʰ (a+1))` of the window
at `a` from `two_returns`. With `Δ(x, y) = P y − P x − β (y − x)`:

* Step 6 (`tendsto_e`): if `|Δ(x, y)| ≤ 2C` for all `x ≤ y`, then
  `e m = Δ(Pᵐ c₁, Pᵐ c₂) = d (m+1) − β d m → 0`, where `d m = Pᵐ c₂ − Pᵐ c₁`.
* `d m → ∞` (`tendsto_d`): each occurrence of the window doubles every `h` steps.
* Step 7 (`d_eq_matrix`): `d m = y ⬝ᵥ Mᵐ *ᵥ 1` for the integer incidence matrix `M` of the window
  substitution and the count vector `y` of the windows on `[c₁, c₂)`.
-/

namespace Kol.NAT

open Kol Finset Filter Topology

/-- The deviation of the interval `[x, y)` from the line of slope `β`. -/
def Dv (β : ℝ) (x y : ℕ) : ℝ := (P y : ℝ) - P x - β * ((y : ℝ) - x)

lemma Dv_add (β : ℝ) (x y z : ℕ) : Dv β x z = Dv β x y + Dv β y z := by unfold Dv; ring

lemma Dv_self (β : ℝ) (x : ℕ) : Dv β x x = 0 := by unfold Dv; ring

lemma Dv_nat (β : ℝ) {x y : ℕ} (h : x ≤ y) :
    Dv β x y = ((P y - P x : ℕ) : ℝ) - β * ((y - x : ℕ) : ℝ) := by
  unfold Dv; rw [Nat.cast_sub (P_mono h), Nat.cast_sub h]

section Returns

variable {L : ℕ} (hL : 0 < L) (h3 : OnePhase L) {a h c₁ c₂ : ℕ}
  (hc₁ : Pn h a ≤ c₁) (h12 : c₁ < c₂) (hc₂ : c₂ < Pn h (a + 1))
  (hw₁ : win L c₁ = win L a) (hw₂ : win L c₂ = win L a)
include hL h3 hc₁ h12 hc₂ hw₁ hw₂

/-- The offset of the chosen return (`false ↦ c₁`, `true ↦ c₂`). -/
def off (h a c₁ c₂ : ℕ) (b : Bool) : ℕ := (if b then c₂ else c₁) - Pn h a

omit hL h3 hw₁ hw₂ in
lemma off_lt (b : Bool) : off h a c₁ c₂ b < Pn h (a + 1) - Pn h a := by
  cases b <;> simp [off] <;> omega

omit hc₁ h12 hc₂ hw₁ hw₂ in
lemma agw_occ {a' : ℕ} (ha : win L a' = win L a) :
    Pn h (a + 1) - Pn h a = Pn h (a' + 1) - Pn h a' ∧
      Agw L (Pn h a) (Pn h a') (Pn h (a + 1) - Pn h a) :=
  agw_iter hL h3 h (fun j hj => by rw [show j = 0 by omega]; simpa using ha.symm)

/-- Every occurrence of the window has its two returns at the same offsets. -/
lemma occ {a' : ℕ} (ha : win L a' = win L a) (b : Bool) :
    win L (Pn h a' + off h a c₁ c₂ b) = win L a := by
  have := (agw_occ (h := h) hL h3 ha).2 _ (off_lt hc₁ h12 hc₂ b)
  rw [← this]
  cases b <;> simp only [off, Bool.false_eq_true, ↓reduceIte] <;>
    rw [Nat.add_sub_cancel' (by omega)] <;> assumption

omit hw₁ hw₂ in
/-- The deviation of `Pᵐ` of the prefix `[Pʰ a', Pʰ a' + off b)` does not depend on the
occurrence `a'`. -/
lemma Dv_indep {a' : ℕ} (ha : win L a' = win L a) (b : Bool) (m : ℕ) (β : ℝ) :
    Dv β (Pn m (Pn h a')) (Pn m (Pn h a' + off h a c₁ c₂ b)) =
      Dv β (Pn m (Pn h a)) (Pn m (Pn h a + off h a c₁ c₂ b)) := by
  set o := off h a c₁ c₂ b
  have hag : Agw L (Pn h a) (Pn h a') o := fun j hj =>
    (agw_occ (h := h) hL h3 ha).2 j (by have := off_lt hc₁ h12 hc₂ b; omega)
  have g1 := (agw_iter hL h3 m hag).1
  have g2 := (agw_iter hL h3 (m + 1) hag).1
  rw [Pn_succ, Pn_succ, Pn_succ, Pn_succ] at g2
  rw [Dv_nat β (Pn_mono m (Nat.le_add_right _ _)), Dv_nat β (Pn_mono m (Nat.le_add_right _ _)),
    g1, g2]

/-- The positions reached by a sequence of choices of returns. -/
def seqA (h a c₁ c₂ : ℕ) (σ : ℕ → Bool) : ℕ → ℕ
  | 0 => a
  | j + 1 => Pn h (seqA h a c₁ c₂ σ j) + off h a c₁ c₂ (σ j)

lemma seqA_win (σ : ℕ → Bool) (j : ℕ) : win L (seqA h a c₁ c₂ σ j) = win L a := by
  induction j with
  | zero => rfl
  | succ j ih => exact occ hL h3 hc₁ h12 hc₂ hw₁ hw₂ ih (σ j)

omit hL h3 hc₁ h12 hc₂ hw₁ hw₂ in
lemma seqA_ge (σ : ℕ → Bool) (j : ℕ) : Pn (h * j) a ≤ seqA h a c₁ c₂ σ j := by
  induction j with
  | zero => simp [seqA]
  | succ j ih =>
    rw [seqA, show h * (j + 1) = h + h * j by ring, Pn_add]
    exact le_trans (Pn_mono h ih) (Nat.le_add_right _ _)

/-- The value of one choice at depth `m`. -/
noncomputable def G (β : ℝ) (h a c₁ c₂ m : ℕ) (b : Bool) : ℝ :=
  Dv β (Pn m (Pn h a)) (Pn m (Pn h a + off h a c₁ c₂ b))

/-- **Telescoping.** The prefix before the `k`-th chosen return, after `Pˢ`, has deviation
`Σ_{j<k} G (h (k−1−j) + s) (σ j)`. -/
lemma Dv_seqA (β : ℝ) (σ : ℕ → Bool) (k : ℕ) : ∀ s,
    Dv β (Pn (h * k + s) a) (Pn s (seqA h a c₁ c₂ σ k)) =
      ∑ j ∈ range k, G β h a c₁ c₂ (h * (k - 1 - j) + s) (σ j) := by
  induction k with
  | zero => intro s; simp [seqA, Dv_self]
  | succ k ih =>
    intro s
    rw [Dv_add β _ (Pn (s + h) (seqA h a c₁ c₂ σ k)),
      show h * (k + 1) + s = h * k + (s + h) by ring, ih (s + h), sum_range_succ]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      congr 1
      rw [show k + 1 - 1 - j = (k - 1 - j) + 1 by omega, Nat.mul_succ]; ring
    · rw [show k + 1 - 1 - k = 0 by omega, Nat.mul_zero, Nat.zero_add, seqA, Pn_add, G]
      exact Dv_indep hL h3 hc₁ h12 hc₂ (seqA_win hL h3 hc₁ h12 hc₂ hw₁ hw₂ σ k) (σ k) s β

omit hL h3 hc₂ hw₁ hw₂ in
lemma G_true (β : ℝ) (m : ℕ) :
    G β h a c₁ c₂ m true = G β h a c₁ c₂ m false + Dv β (Pn m c₁) (Pn m c₂) := by
  simp only [G, off, ↓reduceIte, Bool.false_eq_true]
  rw [Nat.add_sub_cancel' (by omega), Nat.add_sub_cancel' (by omega)]
  exact Dv_add β _ _ _

/-- **Step 6 on `K`.** If every interval deviates from the line of slope `β` by at most `2C`,
then `Δ(Pᵐ c₁, Pᵐ c₂) → 0`. -/
theorem tendsto_e (hh : 0 < h) {β C : ℝ} (hP : ∀ x y : ℕ, x ≤ y → |Dv β x y| ≤ 2 * C) :
    Tendsto (fun m => Dv β (Pn m c₁) (Pn m c₂)) atTop (𝓝 0) := by
  refine tendsto_zero_of_choices _ hh C fun s _ k => ?_
  have hsc := sign_choice (range k) (fun j => Dv β (Pn (h * (k - 1 - j) + s) c₁)
      (Pn (h * (k - 1 - j) + s) c₂))
    (∑ j ∈ range k, G β h a c₁ c₂ (h * (k - 1 - j) + s) false) C (fun t ht => by
      have e := Dv_seqA hL h3 hc₁ h12 hc₂ hw₁ hw₂ β (fun j => decide (j ∈ t)) k s
      have hle : Pn (h * k + s) a ≤ Pn s (seqA h a c₁ c₂ (fun j => decide (j ∈ t)) k) := by
        rw [Nat.add_comm, Pn_add]; exact Pn_mono s (seqA_ge _ k)
      have hb := hP _ _ hle
      rw [e] at hb
      have hf : (range k).filter (fun j => j ∈ t) = t := by
        ext j; simp only [mem_filter, mem_range]
        exact ⟨fun h => h.2, fun h => ⟨mem_range.1 (ht h), h⟩⟩
      have key : ∑ j ∈ range k, G β h a c₁ c₂ (h * (k - 1 - j) + s) (decide (j ∈ t)) =
          ∑ j ∈ range k, G β h a c₁ c₂ (h * (k - 1 - j) + s) false +
            ∑ j ∈ t, Dv β (Pn (h * (k - 1 - j) + s) c₁) (Pn (h * (k - 1 - j) + s) c₂) := by
        have hs : ∑ j ∈ t, Dv β (Pn (h * (k - 1 - j) + s) c₁) (Pn (h * (k - 1 - j) + s) c₂) =
            ∑ j ∈ range k, if j ∈ t then
              Dv β (Pn (h * (k - 1 - j) + s) c₁) (Pn (h * (k - 1 - j) + s) c₂) else 0 := by
          rw [← sum_filter, hf]
        rw [hs, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ t
        · simp only [hj, ↓reduceIte, decide_true]; exact G_true hc₁ h12 β _
        · simp only [hj, ↓reduceIte, decide_false, add_zero]
      rw [← key]; exact hb)
  rw [← sum_range_reflect] at hsc
  refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_)) hsc
  rw [mem_range] at hj
  rw [show k - 1 - (k - 1 - j) = j by omega, mul_comm]

/-- **Doubling.** Every occurrence `x` of the window has at least `2ʲ` positions in
`[P^{hj} x, P^{hj} (x+1))`. -/
lemma doubling (j : ℕ) : ∀ x, win L x = win L a → 2 ^ j ≤ Pn (h * j) (x + 1) - Pn (h * j) x := by
  induction j with
  | zero => intro x _; simp
  | succ j ih =>
    intro x hx
    have o1 := occ hL h3 hc₁ h12 hc₂ hw₁ hw₂ hx false
    have o2 := occ hL h3 hc₁ h12 hc₂ hw₁ hw₂ hx true
    have hI := (agw_occ (h := h) hL h3 hx).1
    have l1 := off_lt hc₁ h12 hc₂ false
    have l2 := off_lt hc₁ h12 hc₂ true
    have hlt : off h a c₁ c₂ false < off h a c₁ c₂ true := by simp [off]; omega
    set y₁ := Pn h x + off h a c₁ c₂ false
    set y₂ := Pn h x + off h a c₁ c₂ true
    have i1 := ih y₁ o1
    have i2 := ih y₂ o2
    have m0 := Pn_mono (h * j) (show Pn h x ≤ y₁ by omega)
    have m1 := Pn_mono (h * j) (show y₁ + 1 ≤ y₂ by omega)
    have m2 := Pn_mono (h * j) (show y₂ + 1 ≤ Pn h (x + 1) by omega)
    have s1 := Pn_mono (h * j) (show y₁ ≤ y₁ + 1 by omega)
    have s2 := Pn_mono (h * j) (show y₂ ≤ y₂ + 1 by omega)
    rw [show h * (j + 1) = h * j + h by ring, Pn_add, Pn_add, pow_succ]
    omega

/-- **`d m → ∞`.** -/
theorem tendsto_d (hh : 0 < h) :
    Tendsto (fun m => ((Pn m c₂ - Pn m c₁ : ℕ) : ℝ)) atTop atTop := by
  have key : ∀ m, m / h ≤ Pn m c₂ - Pn m c₁ := by
    intro m
    have hd := doubling hL h3 hc₁ h12 hc₂ hw₁ hw₂ (m / h) c₁ hw₁
    have hm : m = (m - h * (m / h)) + h * (m / h) := by
      have := Nat.mul_div_le m h; omega
    have g := gap_le_iter (m - h * (m / h)) (show Pn (h * (m / h)) c₁ ≤ Pn (h * (m / h)) (c₁ + 1)
      from Pn_mono _ (Nat.le_succ _))
    rw [← Pn_add, ← Pn_add, ← hm] at g
    have m1 := Pn_mono m (show c₁ + 1 ≤ c₂ by omega)
    have := (m / h).lt_two_pow_self
    omega
  refine tendsto_atTop_mono
    (fun m => (by exact_mod_cast key m : ((m / h : ℕ) : ℝ) ≤ ((Pn m c₂ - Pn m c₁ : ℕ) : ℝ))) ?_
  exact tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop hh.ne')

end Returns

/-! ### Step 7: the incidence matrix -/

section Matrix

open Matrix

variable {L : ℕ}

/-- The incidence matrix of the window substitution. -/
noncomputable def Mx (L : ℕ) : Matrix (Vx L) (Vx L) ℤ := fun w w' =>
  ∑ i ∈ range (nch L w), if chV L w i = w' then 1 else 0

/-- The count vector of the windows at the cuts in `[x, y)`. -/
noncomputable def cnt (L x y : ℕ) : Vx L → ℤ := fun w =>
  ∑ j ∈ Ico x y, if winV L j = w then 1 else 0

lemma cnt_P (hL : 0 < L) (h3 : OnePhase L) {x y : ℕ} (hxy : x ≤ y) :
    cnt L (P x) (P y) = Matrix.vecMul (cnt L x y) (Mx L) := by
  classical
  induction y, hxy using Nat.le_induction with
  | base => ext w; simp [cnt, Matrix.vecMul, dotProduct]
  | succ y hxy ih =>
    ext w'
    have hP := P_succ y
    have hm := P_mono hxy
    have e1 : cnt L (P x) (P (y + 1)) w' = cnt L (P x) (P y) w' + Mx L (winV L y) w' := by
      simp only [cnt, Mx, nch_win hL]
      rw [← sum_Ico_consecutive _ hm (show P y ≤ P (y + 1) by omega)]
      congr 1
      rw [sum_Ico_eq_sum_range, show P (y + 1) - P y = val (k y) by omega]
      exact sum_congr rfl fun i hi => by rw [chV_win hL h3 y i (mem_range.1 hi)]
    rw [e1, ih]
    simp only [Matrix.vecMul, dotProduct, cnt]
    simp only [sum_Ico_succ_top hxy, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ↓reduceIte]

lemma cnt_Pn (hL : 0 < L) (h3 : OnePhase L) (n : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    cnt L (Pn n x) (Pn n y) = Matrix.vecMul (cnt L x y) (Mx L ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Pn_succ, Pn_succ, cnt_P hL h3 (Pn_mono n hxy), ih, Matrix.vecMul_vecMul, pow_succ]

lemma sum_cnt (x y : ℕ) : ∑ w, cnt L x y w = ((y - x : ℕ) : ℤ) := by
  classical
  simp only [cnt]
  rw [sum_comm]
  simp

/-- **Step 7, the link.** `d m = Pᵐ y − Pᵐ x = cnt[x, y) ⬝ᵥ Mᵐ *ᵥ 1`. -/
theorem d_eq_matrix (hL : 0 < L) (h3 : OnePhase L) (m : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    ((Pn m y - Pn m x : ℕ) : ℤ) = cnt L x y ⬝ᵥ ((Mx L ^ m) *ᵥ (fun _ => 1)) := by
  rw [Matrix.dotProduct_mulVec, ← cnt_Pn hL h3 m hxy, ← sum_cnt (L := L)]
  simp [dotProduct]

end Matrix

end Kol.NAT
