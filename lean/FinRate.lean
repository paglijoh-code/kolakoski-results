import Mathlib

/-! finitely-many-subsystems, section 3.2: the interval keeps a positive share of the prefix. Only
real sequences occur here. -/
namespace Kol.FS
open Filter Topology
variable {x y : ℕ → ℝ} {α β b C θ : ℝ}

lemma grow_low (a1 : 1 < α) (lo : ∀ k, α*x k-C ≤ x (k+1)) (_st : C/(α-1) < x 0) (k : ℕ) :
    C/(α-1)+(x 0-C/(α-1))*α^k ≤ x k := by
  have z : C/(α-1)*α-C = C/(α-1) := by field_simp [(by linarith : α-1 ≠ 0)]; ring
  induction k with
  | zero => simp
  | succ k ih =>
    have := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ α)
    have := lo k
    rw [pow_succ]
    nlinarith

lemma grow_up (b1 : 1 < β) (hi : ∀ k, y (k+1) ≤ β*y k+C) (k : ℕ) :
    y k+C/(β-1) ≤ (y 0+C/(β-1))*β^k := by
  have z : C/(β-1)*β-C = C/(β-1) := by field_simp [(by linarith : β-1 ≠ 0)]; ring
  induction k with
  | zero => simp
  | succ k ih =>
    have := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ β)
    have := hi k
    rw [pow_succ]
    nlinarith

/-- One step of the comparison, with t = q^k. -/
lemma share_step {D S q t : ℝ} (hS : S*(b*(1-q)) = 4*D) (S0 : 0 ≤ S) (D0 : 0 ≤ D) (q1 : q ≤ 1)
    (t0 : 0 ≤ t) (small : D*t ≤ b*(1-q)/4) :
    (1+S*(q*t))*(b+D*t) ≤ (b-D*t)*(1+S*t) := by
  have h : S*(D*t)*(1+q) ≤ 2*D := by
    have h1 := mul_le_mul_of_nonneg_left small S0
    have h2 : S*(b*(1-q)/4) = D := by linarith
    have := mul_nonneg S0 (mul_nonneg D0 t0)
    nlinarith
  have := mul_nonneg t0 (sub_nonneg.2 h)
  have e : (b-D*t)*(1+S*t)-(1+S*(q*t))*(b+D*t) = t*(S*(b*(1-q))-2*D-S*(D*t)*(1+q)) := by ring
  rw [hS] at e
  nlinarith

/-- If both sequences follow the same linear law with errors C·y^θ and β^θ < α, then x stays above a
fixed share of y. -/
theorem share (a1 : 1 < α) (b1 : 1 < β) (t0 : 0 ≤ θ) (rate : β^θ < α) (C0 : 0 ≤ C)
    (lo : ∀ k, α*x k-C ≤ x (k+1)) (hi : ∀ k, y (k+1) ≤ β*y k+C) (st : C/(α-1) < x 0)
    (xy : ∀ k, x k ≤ y k) (mono : ∀ k, x k ≤ x (k+1))
    (ex : ∀ k, |x (k+1)-b*x k| ≤ C*(y k)^θ) (ey : ∀ k, |y (k+1)-b*y k| ≤ C*(y k)^θ) :
    ∃ c > 0, ∃ N, ∀ k ≥ N, c*y k ≤ x k := by
  have za : 0 ≤ C/(α-1) := div_nonneg C0 (by linarith)
  have zb : 0 ≤ C/(β-1) := div_nonneg C0 (by linarith)
  have α0 : 0 < α := by linarith
  have β0 : 0 < β := by linarith
  set c1 := x 0-C/(α-1)
  have c1p : 0 < c1 := sub_pos.2 st
  set Y := y 0+C/(β-1)
  have Yp : 0 < Y := by have := xy 0; change 0 < y 0+C/(β-1); linarith
  have low (k) : c1*α^k ≤ x k := by have := grow_low a1 lo st k; linarith
  have up (k) : y k ≤ Y*β^k := by have := grow_up b1 hi k; linarith
  have xp (k) : 0 < x k := (mul_pos c1p (pow_pos α0 k)).trans_le (low k)
  have yp (k) : 0 < y k := (xp k).trans_le (xy k)
  set q := β^θ/α
  have q0 : 0 ≤ q := div_nonneg (Real.rpow_nonneg β0.le _) α0.le
  have q1 : q < 1 := (div_lt_one α0).2 rate
  set D := C*Y^θ/c1
  have D0 : 0 ≤ D := div_nonneg (mul_nonneg C0 (Real.rpow_nonneg Yp.le _)) c1p.le
  have err (k) : C*(y k)^θ ≤ D*q^k*x k := by
    have e1 : (y k)^θ ≤ Y^θ*(β^θ)^k := by
      refine (Real.rpow_le_rpow (yp k).le (up k) t0).trans (le_of_eq ?_)
      rw [Real.mul_rpow Yp.le (pow_nonneg β0.le k)]
      congr 1
      rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul β0.le,← Real.rpow_mul β0.le,
        mul_comm]
    have e2 : (β^θ)^k = q^k*α^k := by rw [← mul_pow,div_mul_cancel₀ _ α0.ne']
    calc C*(y k)^θ ≤ C*(Y^θ*(β^θ)^k) := mul_le_mul_of_nonneg_left e1 C0
      _ = D*q^k*(c1*α^k) := by
        rw [e2]; change _ = C*Y^θ/c1*q^k*(c1*α^k); field_simp
      _ ≤ D*q^k*x k := mul_le_mul_of_nonneg_left (low k) (mul_nonneg D0 (pow_nonneg q0 k))
  have lim : Tendsto (fun k => D*q^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).const_mul D
  have bp : 0 < b := by
    obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))).exists
    have h1 := (abs_le.1 (ex k)).2
    have h2 := err k
    have h3 := mono k
    have h4 := mul_lt_mul_of_pos_right hk (xp k)
    by_contra! n
    have := mul_nonpos_of_nonpos_of_nonneg n (xp k).le
    linarith [xp k]
  have w : 0 < b*(1-q) := mul_pos bp (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (div_pos w four_pos)))
  set S := 4*D/(b*(1-q))
  have hS : S*(b*(1-q)) = 4*D := div_mul_cancel₀ _ w.ne'
  have S0 : 0 ≤ S := div_nonneg (by linarith) w.le
  have f1 (k) : 1 ≤ 1+S*q^k := by have := mul_nonneg S0 (pow_nonneg q0 k); linarith
  have den : 0 < (1+S*q^N)*y N := mul_pos (by linarith [f1 N]) (yp N)
  refine ⟨x N/((1+S*q^N)*y N),div_pos (xp N) den,N,fun k hk => ?_⟩
  set c := x N/((1+S*q^N)*y N)
  have cp : 0 < c := div_pos (xp N) den
  have main : c*(1+S*q^k)*y k ≤ x k := by
    induction k, hk using Nat.le_induction with
    | base => rw [mul_assoc]; exact (div_mul_cancel₀ _ den.ne').le
    | succ k hk ih =>
      have s := (hN k hk).le
      have T := share_step hS S0 D0 q1.le (pow_nonneg q0 k) s
      have h1 := (abs_le.1 (ex k)).1
      have h2 := (abs_le.1 (ey k)).2
      have h3 := err k
      have h4 := mul_le_mul_of_nonneg_left (xy k) (mul_nonneg D0 (pow_nonneg q0 k))
      have pos : 0 ≤ b-D*q^k := by nlinarith [mul_nonneg bp.le q0]
      have g : 0 ≤ c*(1+S*(q*q^k)) :=
        mul_nonneg cp.le (by have := mul_nonneg S0 (mul_nonneg q0 (pow_nonneg q0 k)); linarith)
      rw [pow_succ,mul_comm (q^k) q]
      calc c*(1+S*(q*q^k))*y (k+1) ≤ c*(1+S*(q*q^k))*((b+D*q^k)*y k) :=
            mul_le_mul_of_nonneg_left (by linarith) g
        _ = c*y k*((1+S*(q*q^k))*(b+D*q^k)) := by ring
        _ ≤ c*y k*((b-D*q^k)*(1+S*q^k)) :=
            mul_le_mul_of_nonneg_left T (mul_pos cp (yp k)).le
        _ = (b-D*q^k)*(c*(1+S*q^k)*y k) := by ring
        _ ≤ (b-D*q^k)*x k := mul_le_mul_of_nonneg_left ih pos
        _ ≤ x (k+1) := by linarith
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (yp k).le) main
  exact le_mul_of_one_le_right cp.le (f1 k)

/-- A linear bound on an unbounded sequence. -/
lemma slope {r K : ℝ} (big : ∀ B, ∃ k, B ≤ x k) (h : ∀ k, r*x k ≤ K) : r ≤ 0 := by
  by_contra! p
  obtain ⟨k,hk⟩ := big (K/r+1)
  have := mul_le_mul_of_nonneg_left hk p.le
  rw [mul_add,mul_div_cancel₀ _ p.ne'] at this
  linarith [h k]

/-- o(M) in explicit form. -/
lemma small_error {F : ℕ → ℝ} {ψ e : ℝ} (h : Tendsto (fun M : ℕ => F M/M) atTop (𝓝 ψ))
    (e0 : 0 < e) : ∃ K, ∀ M : ℕ, |F M-ψ*M| ≤ e*M+K := by
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 h e e0
  refine ⟨∑ i ∈ Finset.range (N+1), |F i-ψ*i|,fun M => ?_⟩
  have K0 : 0 ≤ ∑ i ∈ Finset.range (N+1), |F i-ψ*i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases Nat.lt_or_ge M (N+1) with l | l
  · have := Finset.single_le_sum (f := fun i : ℕ => |F i-ψ*i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 l)
    have : 0 ≤ e*M := by positivity
    linarith
  · have M0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have d := (hN M (by omega)).le
    rw [Real.dist_eq] at d
    have : |F M-ψ*M| = |F M/M-ψ| * M := by
      rw [← abs_of_pos M0,← abs_mul,abs_of_pos M0,sub_mul,div_mul_cancel₀ _ M0.ne']
    rw [this]
    linarith [mul_le_mul_of_nonneg_right d M0.le]

#print axioms share
end Kol.FS
