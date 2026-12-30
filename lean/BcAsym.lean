import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# structure/balanced-columns: from the bound (4) to logarithmic growth

* `asym`: the bound (4) for all k gives (5) and (6), r ≥ c·log k for each c < 1/log(1+α).
* `sum_log`: increments of at least c·log k give at least c′·n·log n for each c′ < c.
-/

namespace Kol.Bc
open Finset Filter Topology Asymptotics

lemma logb_self_le {y : ℝ} (h : 1 ≤ y) : Real.logb 2 y ≤ y := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
  have := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) h
  norm_num at this
  linarith

/-- A power below 1 beats squares of logarithms. -/
lemma small (A C : ℝ) {θ : ℝ} (h : θ < 1) :
    ∀ᶠ x : ℝ in atTop, (A+C*(Real.log x)^2)*x^θ < x := by
  have p : 0 < 1-θ := by linarith
  have l1 : Tendsto (fun x : ℝ => (Real.log x)^2/x^(1-θ)) atTop (𝓝 0) := by
    have := (isLittleO_log_rpow_rpow_atTop 2 p).tendsto_div_nhds_zero
    simpa using this
  have l2 : Tendsto (fun x : ℝ => (x^(1-θ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop p)
  have l := (l2.const_mul A).add (l1.const_mul C)
  rw [mul_zero,mul_zero,add_zero] at l
  filter_upwards [l.eventually_lt_const zero_lt_one,eventually_gt_atTop 0] with x hx x0
  have q : 0 < x^(1-θ) := Real.rpow_pos_of_pos x0 _
  have r : 0 < x^θ := Real.rpow_pos_of_pos x0 _
  have e : x^(1-θ)*x^θ = x := by rw [← Real.rpow_add x0]; simp
  have : A+C*(Real.log x)^2 < x^(1-θ) := by
    have h2 : (A+C*(Real.log x)^2)/x^(1-θ) < 1 := by
      calc _ = A*(x^(1-θ))⁻¹+C*((Real.log x)^2/x^(1-θ)) := by ring
        _ < 1 := hx
    rwa [div_lt_one q] at h2
  calc _ < x^(1-θ)*x^θ := mul_lt_mul_of_pos_right this r
    _ = x := e

/-- **From (4) to (6).** -/
theorem asym {α B c : ℝ} (a0 : 0 < α) (B1 : 1 ≤ B) (hc : c*Real.logb 2 (1+α) < 1) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ r : ℕ, (r = 2^k ∨
      (k : ℝ)+1 ≤ (1+Real.logb 2 (B*(r : ℝ)^2))*((1+α)^r-1)/α) → c*Real.logb 2 k ≤ r := by
  rcases le_or_gt c 0 with c0 | c0
  · refine ⟨1,fun k hk r _ => ?_⟩
    have := Real.logb_nonneg (b := 2) (by norm_num) (show (1 : ℝ) ≤ k by exact_mod_cast hk)
    exact (mul_nonpos_of_nonpos_of_nonneg c0 this).trans (Nat.cast_nonneg r)
  have s1 := (small (1/α) (B*(c/Real.log 2)^2/α) hc).and
    ((small 0 1 (θ := 0) (by norm_num)).and (eventually_ge_atTop (max 1 (Real.exp (c/Real.log 2)))))
  obtain ⟨k₀,h0⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually s1)
  refine ⟨k₀,fun k hk r h => ?_⟩
  obtain ⟨h1,h2,h3⟩ := h0 k hk
  have k1 : (1 : ℝ) ≤ k := (le_max_left _ _).trans h3
  have k0 : (0 : ℝ) < k := by linarith
  have L0 := Real.logb_nonneg (b := 2) (by norm_num) k1
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ll : c*Real.logb 2 k = c/Real.log 2*Real.log k := by rw [Real.logb]; ring
  rcases h with h | h
  · have e : (k : ℝ) ≤ r := by rw [h]; exact_mod_cast (Nat.lt_two_pow_self).le
    refine le_trans ?_ e
    have a : c/Real.log 2 ≤ Real.log k := by
      rw [Real.le_log_iff_exp_le k0]; exact (le_max_right _ _).trans h3
    have b : 0 ≤ Real.log k := Real.log_nonneg k1
    rw [zero_add,one_mul,Real.rpow_zero,mul_one] at h2
    rw [ll]; nlinarith
  by_contra! q
  have r1 : 1 ≤ r := by
    by_contra! z
    obtain rfl : r = 0 := by omega
    norm_num at h; linarith
  have r1' : (1 : ℝ) ≤ r := by exact_mod_cast r1
  set ρ := c*Real.logb 2 k
  have y1 : 1 ≤ B*(r : ℝ)^2 := by nlinarith
  have t1 : Real.logb 2 (B*(r : ℝ)^2) ≤ B*ρ^2 :=
    (logb_self_le y1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) q.le 2)
      (by linarith))
  have t2 : (1+α)^r ≤ (k : ℝ)^(c*Real.logb 2 (1+α)) := by
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) q.le).trans_eq ?_
    have u1 := Real.rpow_logb (b := 2) (by norm_num) (by norm_num) (show 0 < 1+α by linarith)
    have u2 := Real.rpow_logb (b := 2) (by norm_num) (by norm_num) k0
    calc (1+α)^ρ = ((2 : ℝ)^Real.logb 2 (1+α))^ρ := by rw [u1]
      _ = ((2 : ℝ)^Real.logb 2 k)^(c*Real.logb 2 (1+α)) := by
        rw [← Real.rpow_mul (by norm_num),← Real.rpow_mul (by norm_num)]
        congr 1; simp only [ρ]; ring
      _ = _ := by rw [u2]
  have t3 : (1 : ℝ) ≤ (1+α)^r := one_le_pow₀ (by linarith)
  have t4 : 0 ≤ Real.logb 2 (B*(r : ℝ)^2) := Real.logb_nonneg (by norm_num) y1
  have m : (1+Real.logb 2 (B*(r : ℝ)^2))*((1+α)^r-1) ≤
      (1+B*ρ^2)*(k : ℝ)^(c*Real.logb 2 (1+α)) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have f : (1/α+B*(c/Real.log 2)^2/α*Real.log k^2)*(k : ℝ)^(c*Real.logb 2 (1+α)) =
      (1+B*ρ^2)*(k : ℝ)^(c*Real.logb 2 (1+α))/α := by rw [ll]; ring
  rw [f] at h1
  have := div_le_div_of_nonneg_right m a0.le
  linarith

lemma log_fact (n : ℕ) : (n : ℝ)*Real.log n-n ≤ ∑ i ∈ range n, Real.log ((i+1 : ℕ) : ℝ) := by
  have e : ∑ i ∈ range n, Real.log ((i+1 : ℕ) : ℝ) = Real.log (n.factorial : ℝ) := by
    rw [← prod_range_add_one_eq_factorial,Nat.cast_prod,Real.log_prod]
    intro i _; positivity
  rw [e]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have f0 : (0 : ℝ) < n.factorial := by positivity
  have := Real.pow_div_factorial_le_exp _ n0.le n
  have l := Real.log_le_log (by positivity) this
  rw [Real.log_exp,Real.log_div (by positivity) (by positivity),Real.log_pow] at l
  linarith

/-- **From increments to sums.** -/
theorem sum_log {v : ℕ → ℝ} {c c' : ℝ} (hc : c' < c) (c0 : 0 ≤ c)
    (h : ∀ᶠ k : ℕ in atTop, c*Real.logb 2 k ≤ v (k+1)-v k) :
    ∀ᶠ n : ℕ in atTop, c'*(n*Real.logb 2 n) ≤ v n := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C := c/Real.log 2
  have C0 : 0 ≤ C := by positivity
  -- the increments from the place m+1 on
  have key : ∀ n, C*∑ i ∈ range n, Real.log ((i+1 : ℕ) : ℝ) ≤
      v (n+(m+1))-v (m+1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add]
      have g := hm (n+(m+1)) (by omega)
      have e : n+1+(m+1) = n+(m+1)+1 := by omega
      have mono : Real.log ((n+1 : ℕ) : ℝ) ≤ Real.log ((n+(m+1) : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n+1 ≤ n+(m+1)))
      have g' : C*Real.log ((n+(m+1) : ℕ) : ℝ) ≤ v (n+(m+1)+1)-v (n+(m+1)) := by
        refine le_trans (le_of_eq ?_) g
        rw [Real.logb]; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left mono C0
      linarith
  have d : 0 < (c-c')/Real.log 2 := div_pos (by linarith) l2
  -- the loss is linear in n and log n
  set D := C*((m : ℝ)+2)+|v (m+1)|+C*(m+1)
  have ev : ∀ᶠ n : ℕ in atTop, D+1 ≤ (c-c')/Real.log 2*Real.log n := by
    have := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop d
    exact this.eventually_ge_atTop _
  filter_upwards [ev,eventually_ge_atTop (m+2)] with n hn hm'
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' (show m+1 ≤ n by omega)
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have k1 := key p
  have k2 := mul_le_mul_of_nonneg_left (log_fact p) C0
  -- compare p with n = p+m+1
  have cn : ((p+(m+1) : ℕ) : ℝ) = p+(m+1) := by push_cast; ring
  have n1 : (1 : ℝ) ≤ (p+(m+1) : ℕ) := by rw [cn]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  set N : ℝ := ((p+(m+1) : ℕ) : ℝ)
  have cmp : N*Real.log N ≤ p*Real.log p+(m+1)*Real.log N+(m+1) := by
    have q : Real.log N ≤ Real.log p+(m+1)/p := by
      have e : N = p*(1+(m+1)/p) := by rw [cn]; field_simp
      have z : (0 : ℝ) ≤ (m+1)/p := by positivity
      rw [e,Real.log_mul (by positivity) (by positivity)]
      have := Real.log_le_sub_one_of_pos (show 0 < 1+((m : ℝ)+1)/p by positivity)
      linarith
    have q' := mul_le_mul_of_nonneg_left q (by linarith : (0 : ℝ) ≤ p)
    have e2 : (p : ℝ)*(Real.log p+(m+1)/p) = p*Real.log p+(m+1) := by field_simp
    rw [e2] at q'
    calc N*Real.log N = p*Real.log N+(m+1)*Real.log N := by rw [cn]; ring
      _ ≤ _ := by linarith
  have ln : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have k3 := mul_le_mul_of_nonneg_left cmp C0
  have k4 := mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ N)
  have k5 : C*((m+1)*Real.log N) ≤ C*((m+1)*N) := by gcongr
  have pn : (p : ℝ) ≤ N := by rw [cn]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have k6 := mul_le_mul_of_nonneg_left pn C0
  have v0 := neg_abs_le (v (m+1))
  have a0 := abs_nonneg (v (m+1))
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have k7 : |v (m+1)|+C*(m+1) ≤ N*(|v (m+1)|+C*(m+1)) :=
    le_mul_of_one_le_left (by positivity) n1
  have e1 : c'*(N*Real.logb 2 N) = C*(N*Real.log N)-N*((c-c')/Real.log 2*Real.log N) := by
    rw [Real.logb]; simp only [C]; ring
  have e2 : N*(D+1) = C*((m+1)*N)+C*N+N*(|v (m+1)|+C*(m+1))+N := by simp only [D]; ring
  rw [e1]
  have : C*(p*Real.log p+(m+1)*Real.log N+(m+1)) =
    C*(p*Real.log p)+C*((m+1)*Real.log N)+C*(m+1) := by ring
  have : C*(p*Real.log p-p) = C*(p*Real.log p)-C*p := by ring
  linarith

end Kol.Bc
#print axioms Kol.Bc.asym
#print axioms Kol.Bc.sum_log
