import CxWin

/-! complexity-exponent, Section 4.6: the statement (G) on the growth of blocks, and Lemma 4.5. -/
namespace Kol.CX
open List Kol.ReturnGaps
variable {i j r : ℕ} {α β κ t : ℝ}

/-- (G): the r-fold image of (i,j] has length at most C·β^r·(j−i), and at least C⁻¹·α^r·(j−i) if the
block has at least three sites. -/
def Grow (α β : ℝ) : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ i j r : ℕ, i ≤ j →
  ((P^[r] j : ℝ)-P^[r] i ≤ C*β^r*((j : ℝ)-i)) ∧
  (i+3 ≤ j → α^r*((j : ℝ)-i) ≤ C*((P^[r] j : ℝ)-P^[r] i))

/-- The images of a block with at least three sites grow at each step. -/
lemma image_grows (h : i+3 ≤ j) : ∀ r, P^[r] i+3+r ≤ P^[r] j ∧ P^[r] i+(j-i)+r ≤ P^[r] j
  | 0 => ⟨h,by simp; omega⟩
  | r+1 => by
    obtain ⟨h1,h2⟩ := image_grows h r
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have := P_growth (show P^[r] i ≤ P^[r] j by omega)
    have := P_mono (show P^[r] i ≤ P^[r] j by omega)
    omega

/-- Lemma 4.5, for a sequence of lengths. -/
lemma seq_upper {x : ℕ → ℝ} (hβ : 1 < β) (hx : ∀ r, x (r+1) ≤ β*x r+t) (r : ℕ) :
    x r+t/(β-1) ≤ β^r*(x 0+t/(β-1)) := by
  have b : 0 < β-1 := by linarith
  induction r with
  | zero => simp
  | succ r ih =>
    have h := mul_le_mul_of_nonneg_left ih (show 0 ≤ β by linarith)
    have e : t = t/(β-1)*(β-1) := (div_mul_cancel₀ t b.ne').symm
    have := hx r
    rw [pow_succ]; nlinarith

lemma seq_lower {x : ℕ → ℝ} (hα : 1 < α) (hx : ∀ r, α*x r-t ≤ x (r+1)) (r : ℕ) :
    α^r*(x 0-t/(α-1)) ≤ x r-t/(α-1) := by
  have b : 0 < α-1 := by linarith
  induction r with
  | zero => simp
  | succ r ih =>
    have h := mul_le_mul_of_nonneg_left ih (show 0 ≤ α by linarith)
    have e : t = t/(α-1)*(α-1) := (div_mul_cancel₀ t b.ne').symm
    have := hx r
    rw [pow_succ]; nlinarith

/-- Lemma 4.5. The sum of the letters on (i,j] is P j − P i. -/
theorem grow_of_balance (hα : 1 < α) (hβ : 1 < β) (t0 : 0 ≤ t)
    (H : ∀ i j : ℕ, i ≤ j → α*((j : ℝ)-i)-t ≤ (P j : ℝ)-P i ∧ (P j : ℝ)-P i ≤ β*((j : ℝ)-i)+t) :
    Grow α β := by
  have b : 0 < β-1 := by linarith
  have a : 0 < α-1 := by linarith
  set κ := t/(α-1) with hκ
  have κ0 : 0 ≤ κ := div_nonneg t0 a.le
  have τ0 : 0 ≤ t/(β-1) := div_nonneg t0 b.le
  obtain ⟨r0,hr0⟩ := exists_nat_ge (2*κ)
  have A0 : (1 : ℝ) ≤ α^r0 := one_le_pow₀ hα.le
  have mono (i j r : ℕ) (h : i ≤ j) : P^[r] i ≤ P^[r] j := (image_len h r).2
  refine ⟨1+t/(β-1)+2*α^r0,by linarith,fun i j r h => ⟨?_,fun h3 => ?_⟩⟩
  · rcases h.eq_or_lt with rfl | lt
    · simp
    have u := seq_upper (x := fun r => (P^[r] j : ℝ)-P^[r] i) (t := t) hβ (fun r => by
      have := (H _ _ (mono i j r h)).2
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact this) r
    simp only [Function.iterate_zero,id] at u
    have l : (1 : ℝ) ≤ (j : ℝ)-i := by
      have : ((i+1 : ℕ) : ℝ) ≤ j := Nat.cast_le.2 lt
      push_cast at this; linarith
    have p : (0 : ℝ) < β^r := by positivity
    have : β^r*((j : ℝ)-i+t/(β-1)) ≤ (1+t/(β-1)+2*α^r0)*β^r*((j : ℝ)-i) := by
      rw [mul_comm (1+t/(β-1)+2*α^r0),mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ p.le
      nlinarith
    linarith
  · have g (r : ℕ) : ((j : ℝ)-i)+r ≤ (P^[r] j : ℝ)-P^[r] i := by
      have : ((P^[r] i+(j-i)+r : ℕ) : ℝ) ≤ P^[r] j := Nat.cast_le.2 (image_grows h3 r).2
      push_cast [Nat.cast_sub h] at this; linarith
    have l : (0 : ℝ) ≤ (j : ℝ)-i := by
      have : (i : ℝ) ≤ j := Nat.cast_le.2 h
      linarith
    have big : 2*α^r0*((P^[r] j : ℝ)-P^[r] i) ≤
        (1+t/(β-1)+2*α^r0)*((P^[r] j : ℝ)-P^[r] i) := by
      have := g r
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    refine le_trans ?_ big
    rcases le_total r r0 with q | q
    · have h1 := pow_le_pow_right₀ hα.le q
      have := g r
      have r1 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      calc α^r*((j : ℝ)-i) ≤ α^r0*((P^[r] j : ℝ)-P^[r] i) :=
            mul_le_mul h1 (by linarith) l (by positivity)
        _ ≤ _ := by nlinarith
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le q
      have u := seq_lower (x := fun m => (P^[r0+m] j : ℝ)-P^[r0+m] i) (t := t) hα (fun m => by
        have := (H _ _ (mono i j (r0+m) h)).1
        rw [← Nat.add_assoc,Function.iterate_succ_apply',Function.iterate_succ_apply']; exact this) m
      simp only [Nat.add_zero] at u
      rw [← hκ] at u
      have g0 := g r0
      have half : ((j : ℝ)-i)/2 ≤ (P^[r0] j : ℝ)-P^[r0] i-κ := by linarith
      have h1 := mul_le_mul_of_nonneg_left half (show (0 : ℝ) ≤ α^m by positivity)
      have h2 : α^m*(((j : ℝ)-i)/2) ≤ (P^[r0+m] j : ℝ)-P^[r0+m] i := by linarith
      calc α^(r0+m)*((j : ℝ)-i) = 2*α^r0*(α^m*(((j : ℝ)-i)/2)) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The m-th derivative of a window whose (m+r)-th derivative has at most 30 letters has at most
C₁·β^r letters. -/
theorem window_length (hβ : 1 < β) (G : Grow α β) : ∃ C : ℝ, 0 < C ∧ ∀ n s m r : ℕ,
    (∀ j < m+r, 31 ≤ ln n s j) → ln n s (m+r) ≤ 30 → (ln n s m : ℝ) ≤ C*β^r := by
  obtain ⟨C,C1,hG⟩ := G
  have b : 0 < β-1 := by linarith
  set K := 2*C/(β-1) with hK
  have K0 : 0 < K := by positivity
  have eK : 2*C = K*(β-1) := (div_mul_cancel₀ _ b.ne').symm
  refine ⟨30*C+2*K,by positivity,fun n s m r h h' => ?_⟩
  have mono (i j r : ℕ) (h : i ≤ j) : P^[r] i ≤ P^[r] j := (image_len h r).2
  have cuts : ∀ q ≤ r, (P^[q] (dn^[m+q] s) : ℝ) ≤ dn^[m] s+K*(β^q-1) ∧
      (up^[m] (s+n) : ℝ) ≤ P^[q] (up^[m+q] (s+n))+K*(β^q-1) := by
    intro q
    induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro hq
      obtain ⟨i1,i2⟩ := ih (by omega)
      have l := h (m+q) (by omega)
      unfold ln at l
      have e1 : dn^[m+(q+1)] s = dn (dn^[m+q] s) := Function.iterate_succ_apply' _ _ _
      have e2 : up^[m+(q+1)] (s+n) = up (up^[m+q] (s+n)) := Function.iterate_succ_apply' _ _ _
      rw [e1,e2,Function.iterate_succ_apply,Function.iterate_succ_apply]
      have m1 : (P^[q] (P (dn (dn^[m+q] s))) : ℝ) ≤ P^[q] (dn^[m+q] s+2) :=
        Nat.cast_le.2 (mono _ _ _ (P_dn _))
      have m2 : (P^[q] (up^[m+q] (s+n)) : ℝ) ≤ P^[q] (P (up (up^[m+q] (s+n)))+2) :=
        Nat.cast_le.2 (mono _ _ _ (up_ge (by omega)))
      have g1 := (hG (dn^[m+q] s) (dn^[m+q] s+2) q (by omega)).1
      have g2 := (hG (P (up (up^[m+q] (s+n)))) (P (up (up^[m+q] (s+n)))+2) q (by omega)).1
      push_cast at g1 g2
      have e : C*β^q*2 = K*(β^(q+1)-β^q) := by rw [pow_succ]; linear_combination β^q*eK
      constructor <;> nlinarith
  obtain ⟨c1,c2⟩ := cuts r le_rfl
  have o := order (i := m+r) (n := n) (s := s) fun j hj => by have := h j hj; omega
  have o' := order (i := m) (n := n) (s := s) fun j hj => by have := h j (by omega); omega
  have g := (hG _ _ r o).1
  have l : (up^[m+r] (s+n) : ℝ)-dn^[m+r] s ≤ 30 := by
    unfold ln at h'
    have : ((up^[m+r] (s+n) : ℕ) : ℝ) ≤ (dn^[m+r] s+30 : ℕ) := Nat.cast_le.2 (by omega)
    push_cast at this; linarith
  have p : (0 : ℝ) < β^r := by positivity
  have := mul_le_mul_of_nonneg_left l (show 0 ≤ C*β^r by positivity)
  unfold ln
  rw [Nat.cast_sub o']
  nlinarith
end Kol.CX
#print axioms Kol.CX.grow_of_balance
#print axioms Kol.CX.window_length
