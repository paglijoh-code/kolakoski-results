import CxSix
import KolakoskiCore.BlockDiscK

/-! complexity-exponent, Theorem 6(b) and (c), from the density-bound search. -/
namespace Kol.CX
open List Kol.ReturnGaps Filter Topology
variable {i j r : ℕ} {α β t : ℝ} {B₁ B₂ : ℤ}

/-- |I^{(r)}| -/
noncomputable def im (i j r : ℕ) : ℝ := (P^[r] j : ℝ)-P^[r] i

/-- The sum of 15 consecutive rows; the last one is the row q+14. -/
noncomputable def rows (i j q : ℕ) : ℝ := ∑ m ∈ Finset.range 15, im i j (q+14-m)

lemma im_mono (h : i ≤ j) (r : ℕ) : 0 ≤ im i j r ∧ im i j r ≤ im i j (r+1) ∧ im i j (r+1) ≤ 2*im i j r := by
  have h1 := (image_len h r).2
  have h2 := SQ.P_add_ge h1
  have h3 : P (P^[r] j) ≤ P (P^[r] i)+2*(P^[r] j-P^[r] i) := by
    obtain ⟨L,e⟩ := Nat.exists_eq_add_of_le h1
    have := (P_ct (P^[r] i) L)
    rw [e]; omega
  have a1 : (P^[r] i : ℝ) ≤ P^[r] j := Nat.cast_le.2 h1
  have a2 := (Nat.cast_le (α := ℝ)).2 h2
  have a3 := (Nat.cast_le (α := ℝ)).2 h3
  push_cast [Nat.cast_sub h1] at a2 a3
  unfold im
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
  exact ⟨by linarith,by linarith,by linarith⟩

lemma im_le (h : i ≤ j) {r s : ℕ} (rs : r ≤ s) : im i j r ≤ im i j s :=
  monotone_nat_of_le_succ (fun r => (im_mono h r).2.1) rs

lemma im_pow (h : i ≤ j) (r : ℕ) : im i j r ≤ 2^r*im i j 0 := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ]; have := (im_mono h r).2.2; linarith

lemma rows_bounds (h : i ≤ j) (q : ℕ) : im i j (q+14) ≤ rows i j q ∧ rows i j q ≤ 15*im i j (q+14) := by
  constructor
  · have := Finset.single_le_sum (f := fun m => im i j (q+14-m)) (s := Finset.range 15) (a := 0)
      (fun m _ => (im_mono h _).1) (Finset.mem_range.2 (show 0 < 15 by norm_num))
    unfold rows
    exact this
  · calc rows i j q ≤ ∑ _m ∈ Finset.range 15, im i j (q+14) :=
        Finset.sum_le_sum fun m _ => im_le h (Nat.sub_le _ _)
      _ = _ := by simp

/-- (4.8) with its consequence for the sums of 15 rows. The factor b = 1/20000 becomes 1.002·b,
because the bound is taken from Lemma 2 of block-discrepancy. -/
theorem rows_step (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂) : ∃ t : ℝ, 0 ≤ t ∧ ∀ i j : ℕ, i ≤ j →
    ∀ q, (3-501/10^7)/2*rows i j q-t ≤ rows i j (q+1) ∧
      rows i j (q+1) ≤ (3+501/10^7)/2*rows i j q+t := by
  obtain ⟨C,C0,H⟩ := BDK.lemma2_K h₁ h₂
  obtain ⟨C',C0',H'⟩ := BDK.lemma3_K h₁ h₂
  refine ⟨C+C',by positivity,fun i j h q => ?_⟩
  have uv : P^[q+14] i ≤ P^[q+14] j := (image_len h _).2
  have J (m x : ℕ) (hm : m < 15) : BDK.J^[m] (P^[q+14] x) = P^[q+14-m] x := by
    have : q+14 = m+(q+14-m) := by omega
    conv_lhs => rw [this,Function.iterate_add_apply]
    exact BDK.Ji_P _ _
  have eL (m : ℕ) (hm : m < 15) : BDK.L (P^[q+14] i) (P^[q+14] j) m = im i j (q+14-m) := by
    rw [BDK.L,J m i hm,J m j hm]; rfl
  have eD (m : ℕ) (hm : m < 15) : 2*im i j (q+1+14-m) =
      3*im i j (q+14-m)+BDK.D (P^[q+14] i) (P^[q+14] j) m := by
    rw [BDK.D,J m i hm,J m j hm,show q+1+14-m = (q+14-m)+1 by omega]
    unfold im
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have := BDK.P_h (P^[q+14-m] i)
    have := BDK.P_h (P^[q+14-m] j)
    linarith
  have sL : ∑ m ∈ Finset.range 15, BDK.L (P^[q+14] i) (P^[q+14] j) m = rows i j q :=
    Finset.sum_congr rfl fun m hm => eL m (Finset.mem_range.1 hm)
  have sD : 2*rows i j (q+1) = 3*rows i j q+
      ∑ m ∈ Finset.range 15, BDK.D (P^[q+14] i) (P^[q+14] j) m := by
    unfold rows
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m hm => eD m (Finset.mem_range.1 hm)
  have split : ∑ m ∈ Finset.range 15, BDK.D (P^[q+14] i) (P^[q+14] j) m =
      BDK.D (P^[q+14] i) (P^[q+14] j) 0+BDK.D (P^[q+14] i) (P^[q+14] j) 1+
        ∑ m ∈ Finset.range 13, BDK.D (P^[q+14] i) (P^[q+14] j) (2+m) := by
    rw [show 15 = 2+13 from rfl,Finset.sum_range_add,Finset.sum_range_succ,Finset.sum_range_one]
  have a := H _ _ uv
  have b := H' _ _ uv 1
  rw [sL] at a
  rw [eL 1 (by norm_num)] at b
  have c : im i j (q+14-1) ≤ rows i j q :=
    (im_le h (Nat.sub_le _ _)).trans (rows_bounds h q).1
  have r0 : 0 ≤ rows i j q := (im_mono h _).1.trans (rows_bounds h q).1
  have ab : |∑ m ∈ Finset.range 15, BDK.D (P^[q+14] i) (P^[q+14] j) m| ≤ 501/10^7*rows i j q+(C+C') := by
    rw [split]
    refine (abs_add_three _ _ _).trans ?_
    generalize |BDK.D (P^[q+14] i) (P^[q+14] j) 0| = d0 at a ⊢
    generalize |BDK.D (P^[q+14] i) (P^[q+14] j) 1| = d1 at a b ⊢
    generalize |∑ m ∈ Finset.range 13, BDK.D (P^[q+14] i) (P^[q+14] j) (2+m)| = d2 at a ⊢
    generalize im i j (q+14-1) = x at b c
    generalize rows i j q = y at a c r0 ⊢
    linarith
  obtain ⟨l1,l2⟩ := abs_le.1 ab
  constructor <;> linarith

/-- The end of the proof of (G), as in Lemma 4.5. -/
theorem grow_of_rows (hα : 1 < α) (hβ : 1 < β) (t0 : 0 ≤ t) (H : ∀ i j : ℕ, i ≤ j → ∀ q,
    α*rows i j q-t ≤ rows i j (q+1) ∧ rows i j (q+1) ≤ β*rows i j q+t) : Grow α β := by
  have b : 0 < β-1 := by linarith
  have a : 0 < α-1 := by linarith
  set κ := t/(α-1) with hκ
  set τ := t/(β-1) with hτ
  have κ0 : 0 ≤ κ := div_nonneg t0 a.le
  have τ0 : 0 ≤ τ := div_nonneg t0 b.le
  obtain ⟨r0,hr0⟩ := exists_nat_ge κ
  have A0 : (1 : ℝ) ≤ α^(r0+14) := one_le_pow₀ hα.le
  refine ⟨15*2^14+τ+15*α^(r0+14),by linarith,fun i j r h => ?_⟩
  change im i j r ≤ _*((j : ℝ)-i) ∧ (i+3 ≤ j → _*((j : ℝ)-i) ≤ _*im i j r)
  have e0 : (j : ℝ)-i = im i j 0 := rfl
  rw [e0]
  have i0 := (im_mono h 0).1
  constructor
  · rcases h.eq_or_lt with rfl | lt
    · simp [im]
    have l : 1 ≤ im i j 0 := by
      rw [← e0]
      have : ((i+1 : ℕ) : ℝ) ≤ j := Nat.cast_le.2 lt
      push_cast at this; linarith
    have s14 := im_pow h 14
    rcases Nat.lt_or_ge r 14 with z | z
    · have h1 := im_le h z.le
      have p : (1 : ℝ) ≤ β^r := one_le_pow₀ hβ.le
      calc im i j r ≤ 2^14*im i j 0 := h1.trans s14
        _ ≤ (15*2^14+τ+15*α^(r0+14))*1*im i j 0 :=
            mul_le_mul_of_nonneg_right (by linarith) i0
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p (by linarith)) i0
    · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le' z
      have u := seq_upper (x := rows i j) hβ (fun q => (H i j h q).2) q
      rw [← hτ] at u
      have r1 := (rows_bounds h q).1
      have r2 := (rows_bounds h 0).2
      rw [Nat.zero_add] at r2
      have p : (0 : ℝ) < β^q := by positivity
      have p2 : β^q ≤ β^(q+14) := pow_le_pow_right₀ hβ.le (by omega)
      have h1 : rows i j 0+τ ≤ (15*2^14+τ+15*α^(r0+14))*im i j 0 := by nlinarith
      calc im i j (q+14) ≤ β^q*(rows i j 0+τ) := by linarith
        _ ≤ β^q*((15*2^14+τ+15*α^(r0+14))*im i j 0) := mul_le_mul_of_nonneg_left h1 p.le
        _ ≤ β^(q+14)*((15*2^14+τ+15*α^(r0+14))*im i j 0) :=
            mul_le_mul_of_nonneg_right p2 (by positivity)
        _ = _ := by ring
  · intro h3
    have g (r : ℕ) : im i j 0+r ≤ im i j r := by
      have : ((P^[r] i+(j-i)+r : ℕ) : ℝ) ≤ P^[r] j := Nat.cast_le.2 (image_grows h3 r).2
      push_cast [Nat.cast_sub h] at this
      unfold im
      simp only [Function.iterate_zero,id]; linarith
    have ir := (im_mono h r).1
    have big : 15*α^(r0+14)*im i j r ≤ (15*2^14+τ+15*α^(r0+14))*im i j r :=
      mul_le_mul_of_nonneg_right (by linarith) ir
    refine le_trans ?_ big
    rcases le_total r (r0+14) with q | q
    · have h1 := pow_le_pow_right₀ hα.le q
      have := g r
      have r1 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      calc α^r*im i j 0 ≤ α^(r0+14)*im i j r := mul_le_mul h1 (by linarith) i0 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ir
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le q
      have u := seq_lower (x := fun m => rows i j (r0+m)) hα (fun m => (H i j h (r0+m)).1) m
      simp only [Nat.add_zero] at u
      rw [← hκ] at u
      have g0 := g (r0+14)
      push_cast at g0
      have r1 := (rows_bounds h r0).1
      have r2 := (rows_bounds h (r0+m)).2
      rw [show r0+m+14 = r0+14+m by omega] at r2
      have h1 := mul_le_mul_of_nonneg_left (show im i j 0 ≤ rows i j r0-κ by linarith)
        (show (0 : ℝ) ≤ α^m by positivity)
      have h2 : α^m*im i j 0 ≤ 15*im i j (r0+14+m) := by linarith
      calc α^(r0+14+m)*im i j 0 = α^(r0+14)*(α^m*im i j 0) := by rw [pow_add]; ring
        _ ≤ α^(r0+14)*(15*im i j (r0+14+m)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring

/-- The numbers of Theorem 6(b). -/
lemma numbers {a : ℝ} (h : 1/12000 ≤ a) :
    (3+501/10^7 : ℝ)/2 ≤ ((3-501/10^7)/2)^(1+a) := by
  set α : ℝ := (3-501/10^7)/2 with hα
  have α1 : 1 < α := by rw [hα]; norm_num
  have e : Real.exp (401/1000/12000) ≤ α^a := by
    have h1 : Real.exp (401/1000) ≤ α := by
      have x := Real.one_sub_le_exp_neg (401/100000)
      have y : Real.exp (401/100000) ≤ 1/(1-401/100000) := by
        rw [le_div_iff₀ (by norm_num)]
        have := mul_le_mul_of_nonneg_left x (Real.exp_pos (401/100000)).le
        rwa [← Real.exp_add,add_neg_cancel,Real.exp_zero] at this
      calc Real.exp (401/1000) = Real.exp (401/100000)^100 := by
            rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (1/(1-401/100000))^100 := pow_le_pow_left₀ (Real.exp_pos _).le y _
        _ ≤ α := by rw [hα]; norm_num
    calc Real.exp (401/1000/12000) = Real.exp (401/1000)^(1/12000 : ℝ) := by
          rw [← Real.exp_mul]; congr 1; ring
      _ ≤ α^(1/12000 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le h1 (by norm_num)
      _ ≤ α^a := Real.rpow_le_rpow_of_exponent_le α1.le h
  have l := Real.add_one_le_exp (401/1000/12000 : ℝ)
  rw [Real.rpow_add (by linarith),Real.rpow_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (l.trans e) (by linarith))
  rw [hα]; norm_num

/-- Theorem 6(b), from the search. -/
theorem six_b (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂) (h : ¬ (0 < dK ∧ dK < 1/12000)) : Clean := by
  rcases dK_bounds.1.eq_or_lt with q | q
  · exact theorem_six_a (Or.inl q.symm)
  obtain ⟨t,t0,H⟩ := rows_step h₁ h₂
  exact proposition_four_four (by norm_num) (by norm_num)
    (grow_of_rows (by norm_num) (by norm_num) t0 H) (numbers (not_lt.1 fun l => h ⟨q,l⟩))

/-- Theorem 6(c). The statement on morphic K has the input [PL, Appendix A(ii)] as a hypothesis. -/
theorem theorem_six_c (h0 : 0 < dK) (h1 : dK < 1/12000) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (pc n : ℝ) ≤ C*(n : ℝ)^(1+1/12000 : ℝ)) ∧
    (0 < lm RK 0 ∧ lm RK 0 < 5/10^5) ∧ (∃ w, DB.Smooth w ∧ ∀ a, seg a (a+w.length) ≠ w) ∧
    ((PL.Morphic k → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (pc n : ℝ) ≤ C*(n*Real.log n)) → ¬ PL.Morphic k) := by
  refine ⟨upper h1,⟨?_,?_⟩,?_,fun inp => not_morphic inp h0⟩
  · exact (mul_pos h0 (Real.log_pos (by norm_num))).trans_le rate.2.1
  · refine rate.2.2.1.trans_lt ?_
    have l : Real.log (5/3) ≤ 599/1000 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 599/1000 by norm_num)
      norm_num at this ⊢; linarith
    have l0 : 0 < Real.log (5/3) := Real.log_pos (by norm_num)
    nlinarith
  · by_contra! q
    have := six_a_cases.2.2.2 fun w hw => by
      obtain ⟨a,ha⟩ := q w hw
      exact ⟨a,ha⟩
    have := six_a_cases.2.1
    linarith
end Kol.CX
#print axioms Kol.CX.rows_step
#print axioms Kol.CX.six_b
#print axioms Kol.CX.theorem_six_c
