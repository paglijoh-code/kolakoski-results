import KolakoskiCore.BlockDisc

/-!
# Published note `density/block-discrepancy`, Lemma 2 (two orientations)

`w` is the row above the last two. The last two rows are `E q1 w` (row `I₁`) and
`E q0 (E q1 w)` (row `I₀`), where `q1` and `q0` are the phases of the last two levels. `S` and
`Lr` are the signed discrepancy sum and the length sum of the rows `I_j`, `j ≥ 2`. Flipping the
last two phases leaves those rows alone.

`lemma2` assumes (10) for all four choices of the last two phases. From the tower with phases
`p1, p0` it deduces (11):
`|D₀| + |D₁| + |S| ≤ b(L₀ + L₁ + Lr) + b|D₁| + B + 3`.
-/

namespace Kol.BD

lemma d_add_length (w : List Bool) : (valsum w : ℤ) = w.length + w.count true := by
  induction w with
  | nil => simp [valsum]
  | cons x w ih =>
      simp only [valsum, List.map_cons, List.sum_cons] at ih ⊢
      push_cast [ih]; cases x <;> simp [val] <;> ring

lemma d_eq (w : List Bool) : d w = 2 * (w.count true : ℤ) - w.length := by
  induction w with
  | nil => simp [d]
  | cons x w ih =>
      simp only [d, List.count_cons, List.length_cons] at ih ⊢
      cases x <;> simp <;> omega

lemma d_comp_neg (w : List Bool) : d (comp w) = - d w := by
  induction w with
  | nil => simp [comp, d]
  | cons x w ih =>
      simp only [comp, d, List.map_cons, List.count_cons] at ih ⊢
      cases x <;> simp <;> omega

/-- The last row over the complemented row: length `L₀ − D₁`, discrepancy `−D₀` up to `3`. -/
lemma last_comp (p : Bool) (r : List Bool) :
    ((E p (comp r)).length : ℤ) = (E p r).length - d r ∧
      |d (E p r)| - 3 ≤ |d (E p (comp r))| := by
  constructor
  · rw [length_E, length_E, d_eq]
    have h1 := valsum_comp r
    have h2 := d_add_length r
    omega
  · rw [lemma1_d]
    split_ifs
    · simp [abs_neg]
    · have h3 : |3 * eps p| = 3 := by cases p <;> simp [eps]
      have h := abs_sub_abs_le_abs_sub (-d (E p r)) (-d (E p r) + 3 * eps p)
      rw [abs_neg, show -d (E p r) - (-d (E p r) + 3 * eps p) = -(3 * eps p) by ring, abs_neg,
        h3] at h
      linarith

/-- **Lemma 2 (two orientations).** If (10) holds for every choice of the last two phases, then
(11) holds for the tower with phases `p1, p0`. -/
theorem lemma2 (b B S Lr : ℝ) (hb : 0 ≤ b) (w : List Bool) (p1 p0 : Bool)
    (h10 : ∀ q1 q0 : Bool, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      σ * ((d (E q0 (E q1 w)) : ℝ) + d (E q1 w) + S) ≤
        b * ((E q0 (E q1 w)).length + (E q1 w).length + Lr) + B) :
    |(d (E p0 (E p1 w)) : ℝ)| + |(d (E p1 w) : ℝ)| + |S| ≤
      b * ((E p0 (E p1 w)).length + (E p1 w).length + Lr) + b * |(d (E p1 w) : ℝ)| + B + 3 := by
  set r := E p1 w with hr
  set D0 : ℤ := d (E p0 r)
  set D1 : ℤ := d r
  -- the sign of `S`
  obtain ⟨σ, hσ, hσS⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * S = |S| := by
    rcases le_or_gt 0 S with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
  have hσa : ∀ x : ℝ, ∃ c : Bool, (if c then -x else x) * σ = |x| := by
    intro x
    rcases hσ with rfl | rfl
    · rcases le_or_gt 0 x with h | h
      · exact ⟨false, by simp [abs_of_nonneg h]⟩
      · exact ⟨true, by simp [abs_of_neg h]⟩
    · rcases le_or_gt 0 x with h | h
      · exact ⟨true, by simp [abs_of_nonneg h]⟩
      · exact ⟨false, by simp [abs_of_neg h]⟩
  -- the penultimate phase: `q1 = p1` or `!p1`, giving the row `r` or `comp r`
  obtain ⟨c1, hc1⟩ := hσa (D1 : ℝ)
  set q1 := if c1 then !p1 else p1
  have hrow : E q1 w = if c1 then comp r else r := by
    simp only [q1]; split_ifs
    · rw [E_not]
    · rfl
  have hD1' : (d (E q1 w) : ℝ) * σ = |(D1 : ℝ)| := by
    rw [← hc1, hrow]; split_ifs
    · rw [d_comp_neg]; push_cast; ring
    · rfl
  have hL1 : (E q1 w).length = r.length := by rw [hrow]; split_ifs <;> simp [length_comp]
  -- the last row over `E q1 w`, with phase `p0`
  obtain ⟨hlen, habs⟩ : ((E p0 (E q1 w)).length : ℤ) ≤ (E p0 r).length + |D1| ∧
      |D0| - 3 ≤ |d (E p0 (E q1 w))| := by
    rw [hrow]; split_ifs
    · obtain ⟨a, b'⟩ := last_comp p0 r
      exact ⟨by rw [a]; linarith [neg_abs_le D1], b'⟩
    · exact ⟨by linarith [abs_nonneg D1], by linarith⟩
  -- the last phase
  obtain ⟨c0, hc0⟩ := hσa (d (E p0 (E q1 w)) : ℝ)
  set q0 := if c0 then !p0 else p0
  have hD0' : (d (E q0 (E q1 w)) : ℝ) * σ = |(d (E p0 (E q1 w)) : ℝ)| := by
    rw [← hc0]; simp only [q0]; split_ifs
    · rw [(lemma1_flip p0 _).1]; push_cast; ring
    · rfl
  have hL0' : (E q0 (E q1 w)).length = (E p0 (E q1 w)).length := by
    simp only [q0]; split_ifs
    · exact (lemma1_flip p0 _).2
    · rfl
  have key := h10 q1 q0 σ hσ
  have hlenR : ((E p0 (E q1 w)).length : ℝ) ≤ (E p0 r).length + |(D1 : ℝ)| := by exact_mod_cast hlen
  have habsR : |(D0 : ℝ)| - 3 ≤ |(d (E p0 (E q1 w)) : ℝ)| := by exact_mod_cast habs
  rw [hL0', hL1] at key
  have e : σ * ((d (E q0 (E q1 w)) : ℝ) + d (E q1 w) + S) =
      |(d (E p0 (E q1 w)) : ℝ)| + |(D1 : ℝ)| + |S| := by
    rw [← hD0', ← hD1', ← hσS]; ring
  rw [e] at key
  have := mul_le_mul_of_nonneg_left hlenR hb
  nlinarith
end Kol.BD
