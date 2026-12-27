import OaLow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# relatives/odd-alphabet-complexity, Theorem 1: the explicit lower bound

Every statement here is under the hypothesis `CHl a b`, the left half of the inequality of
Cassaigne and Henry: 1 + n + Π(n) ≤ p(n), where Π is the sum over the tree. It is an
assumption, written as a hypothesis, and not an axiom.

* `lower`: p(n) ≥ n^(1+t)/(4(8cm²)^t) for every n ≥ 1, with t = log 2/log θ > log 2/log m.
* `ratio`, `not_O`: p(n)/n^ρ tends to infinity with ρ = 1 + log 2/log m, so p is not O(n^ρ).
* `one_three`: over {1,3}, p(n) ≥ n^2.0025/130 for every n ≥ 1.
-/

namespace Kol.Oa
open List Filter Asymptotics

/-- The left half of the inequality of Cassaigne and Henry. -/
def CHl (a b : ℕ) : Prop := ∀ n, 1+n+PI a b n ≤ pn a b n
/-- κ₀, D and t of the note. -/
noncomputable def k0 (a b : ℕ) : ℝ := ((b : ℝ)-a)^2/(4*mm a b*(b+1)^2)
noncomputable def DD (a b : ℕ) : ℝ := Real.log 2/Real.log (mm a b)
noncomputable def tt (a b : ℕ) (κ : ℝ) : ℝ := Real.log 2/Real.log (th a b κ)

variable {a b : ℕ} {κ : ℝ}

lemma Odds.Y1 (h : Odds a b) : 1 ≤ cc a b*mm a b^2 := by
  have m0 := h.m2
  have c := h.cm
  have := h.a1
  have := h.cpos
  rw [show cc a b*mm a b^2 = mm a b*(mm a b*cc a b) by ring,c]
  nlinarith

lemma Odds.t_pos (h : Odds a b) (k0 : 0 < κ) (k : Kap a b κ) : 0 < tt a b κ :=
  div_pos (Real.log_pos one_lt_two) (Real.log_pos (h.th_one k0 k))

lemma Odds.t_gt (h : Odds a b) (k0 : 0 < κ) (k : Kap a b κ) : DD a b < tt a b κ := by
  have t1 := h.th_one k0 k
  exact div_lt_div_of_pos_left (Real.log_pos one_lt_two) (Real.log_pos t1)
    (Real.log_lt_log (by linarith) (h.th_lt k0))

/-- The lower bound for any admissible κ. -/
theorem lower_of (h : Odds a b) (hk : 0 < κ) (k : Kap a b κ) (ch : CHl a b) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)^(1+tt a b κ)/(4*(8*(cc a b*mm a b^2))^tt a b κ) ≤ pn a b n := by
  have Y1 := h.Y1
  have tp := h.t_pos hk k
  have cp := h.cpos
  set Y := cc a b*mm a b^2 with Y0
  set t := tt a b κ with t0
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e : (n : ℝ)^(1+t)/(4*(8*Y)^t) = n/4*((n : ℝ)/(8*Y))^t := by
    rw [Real.rpow_add (by linarith),Real.rpow_one,Real.div_rpow (by linarith) (by linarith)]
    have : (8*Y)^t ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
    field_simp
  have c : (1 : ℝ)+n+PI a b n ≤ pn a b n := by exact_mod_cast ch n
  rw [e]
  rcases le_or_gt (8*Y) n with hY | hY
  · have p := h.PI_low hk k hY
    change ((n : ℝ)/(8*Y))^t*_ ≤ _ at p
    have r : 0 ≤ ((n : ℝ)/(8*Y))^t := by positivity
    have : (n : ℝ)/4 ≤ n/2+cc a b-1 := by linarith
    have := mul_le_mul_of_nonneg_left this r
    linarith
  · have r : ((n : ℝ)/(8*Y))^t ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ tp.le
      rw [div_le_one (by linarith)]; exact hY.le
    have := mul_le_mul_of_nonneg_left r (show 0 ≤ (n : ℝ)/4 by linarith)
    have : (0 : ℝ) ≤ PI a b n := by positivity
    linarith

/-- **Theorem 1**, the bound. The constant is the C of the note. -/
theorem lower (h : Odds a b) (ch : CHl a b) : DD a b < tt a b (k0 a b) ∧ ∀ n : ℕ, 1 ≤ n →
    1/(4*(8*(cc a b*mm a b^2))^tt a b (k0 a b))*(n : ℝ)^(1+tt a b (k0 a b)) ≤ pn a b n := by
  refine ⟨h.t_gt h.kap_pos h.kap,fun n hn => ?_⟩
  have := lower_of h h.kap_pos h.kap ch hn
  rwa [one_div_mul_eq_div]

/-- **Theorem 1**: p(n)/n^ρ tends to infinity. -/
theorem ratio (h : Odds a b) (ch : CHl a b) :
    Tendsto (fun n : ℕ => (pn a b n : ℝ)/(n : ℝ)^(1+DD a b)) atTop atTop := by
  obtain ⟨lt,low⟩ := lower h ch
  set t := tt a b (k0 a b)
  set C := 1/(4*(8*(cc a b*mm a b^2))^t)
  have Cp : 0 < C := by have := h.Y1; positivity
  have g : Tendsto (fun n : ℕ => C*(n : ℝ)^(t-DD a b)) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).const_mul_atTop Cp
  refine tendsto_atTop_mono' _ ?_ g
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ (Real.rpow_pos_of_pos n0 _),mul_assoc,← Real.rpow_add n0]
  have := low n hn
  rwa [show t-DD a b+(1+DD a b) = 1+t by ring]

/-- **Theorem 1**: p is not O(n^ρ). -/
theorem not_O (h : Odds a b) (ch : CHl a b) :
    ¬(fun n : ℕ => (pn a b n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)^(1+DD a b) := by
  intro o
  obtain ⟨c,hc⟩ := o.bound
  obtain ⟨n,h1,h2,h3⟩ := (hc.and (((ratio h ch).eventually_gt_atTop c).and
    (eventually_ge_atTop 1))).exists
  have n0 : (0 : ℝ) < (n : ℝ)^(1+DD a b) := Real.rpow_pos_of_pos (by exact_mod_cast h3) _
  rw [lt_div_iff₀ n0] at h2
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg n0.le] at h1
  linarith

/-! ### The alphabet {1,3} -/

lemma odds13 : Odds 1 3 := ⟨by decide,by decide,by decide⟩
lemma mm13 : mm 1 3 = 2 := by unfold mm; norm_num
lemma cc13 : cc 1 3 = 2 := by unfold cc; rw [mm13]; norm_num

/-- N_{k+1} = 2N_k ± N_{k−2} over {1,3}, with N = |w| + 2. -/
lemma rec13 (x p q : Bool) (s : List Bool) :
    ((ln 1 3 (x::p::q::s) : ℤ)+2) = 2*(ln 1 3 (p::q::s)+2)-eps p*eps q*(ln 1 3 s+2) := by
  have := recursion (a := 1) (b := 3) (by decide) (by decide) x p q s
  push_cast at this
  linarith

/-- The ratios of consecutive terms lie in [3/2, 22/9]. -/
lemma ratio13 (s : List Bool) : ∀ q p, (3*(ln 1 3 s+2) ≤ 2*(ln 1 3 (q::s)+2) ∧
    9*(ln 1 3 (q::s)+2) ≤ 22*(ln 1 3 s+2)) ∧ 3*(ln 1 3 (q::s)+2) ≤ 2*(ln 1 3 (p::q::s)+2) ∧
    9*(ln 1 3 (p::q::s)+2) ≤ 22*(ln 1 3 (q::s)+2) := by
  induction s with
  | nil =>
    intro q p
    have e0 : ln 1 3 [] = 0 := rfl
    have e1 : ln 1 3 [q] = 2 := by rw [ln_cons]; simp [rn,su]
    have e2 := ln_two (a := 1) (b := 3) p q
    omega
  | cons r s ih =>
    intro q p
    obtain ⟨⟨a1,a2⟩,a3,a4⟩ := ih r q
    refine ⟨⟨a3,a4⟩,?_⟩
    have := rec13 p q r s
    cases q <;> cases r <;> simp only [eps,ite_true,Bool.false_eq_true,ite_false] at this <;> omega

lemma kap13 : Kap 1 3 (81/968) := by
  intro p q s
  obtain ⟨⟨-,a2⟩,-,a4⟩ := ratio13 s q p
  have b2 : 9*((ln 1 3 (q::s) : ℝ)+2) ≤ 22*(ln 1 3 s+2) := by exact_mod_cast a2
  have b4 : 9*((ln 1 3 (p::q::s) : ℝ)+2) ≤ 22*(ln 1 3 (q::s)+2) := by exact_mod_cast a4
  unfold kp NN
  rw [mm13,cc13,div_le_div_iff₀ (by norm_num) (by positivity)]
  push_cast
  linarith

/-- θ < 1.9965. -/
lemma th13 : th 1 3 (81/968) < 1.9965 := by
  have : √(1-(81/968 : ℝ)^2) < 0.9965 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold th; rw [mm13]; linarith

lemma tt13 : 1.0025 < tt 1 3 (81/968) := by
  have t1 := odds13.th_one (by norm_num) kap13
  have l0 := Real.log_pos t1
  have l1 : Real.log (th 1 3 (81/968)) < Real.log 1.9965 := Real.log_lt_log (by linarith) th13
  have l2 : Real.log 1.9965 = Real.log 2+Real.log 0.99825 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have l3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 0.99825 by norm_num)
  have l4 := Real.log_two_lt_d9
  unfold tt
  rw [lt_div_iff₀ l0]
  linarith

lemma pow13 : (64 : ℝ)^(1.0025 : ℝ) < 65 := by
  rw [show (1.0025 : ℝ) = 1+1/400 by norm_num,Real.rpow_add (by norm_num),Real.rpow_one]
  have : (64 : ℝ)^(1/400 : ℝ) < 65/64 := by
    have p : ((64 : ℝ)^(1/400 : ℝ))^(400 : ℕ) = 64 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]; norm_num
    refine lt_of_pow_lt_pow_left₀ 400 (by norm_num) ?_
    rw [p]
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1/64 by norm_num) 50
    calc (64 : ℝ) < (1+(50 : ℕ)*(1/64))^8 := by norm_num
      _ ≤ ((1+1/64)^50)^8 := pow_le_pow_left₀ (by norm_num) h1 8
      _ = _ := by rw [← pow_mul]; norm_num only
  linarith

/-- **Theorem 1, the alphabet {1,3}.** -/
theorem one_three (ch : CHl 1 3) {n : ℕ} (hn : 1 ≤ n) : (n : ℝ)^(2.0025 : ℝ)/130 ≤ pn 1 3 n := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have c : (1 : ℝ)+n+PI 1 3 n ≤ pn 1 3 n := by exact_mod_cast ch n
  have p0 : (0 : ℝ) ≤ PI 1 3 n := by positivity
  have e : (n : ℝ)^(2.0025 : ℝ)/130 ≤ n/2*((n : ℝ)/64)^(1.0025 : ℝ) := by
    rw [show (2.0025 : ℝ) = 1+1.0025 by norm_num,Real.rpow_add (by linarith),Real.rpow_one,
      Real.div_rpow (by linarith) (by norm_num),div_mul_div_comm]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [pow13])
  refine e.trans ?_
  rcases le_or_gt (64 : ℝ) n with h | h
  · have p := odds13.PI_low (by norm_num) kap13 (n := n) (by rw [mm13,cc13]; linarith)
    rw [mm13,cc13] at p
    change ((n : ℝ)/(8*(2*2^2)))^(tt 1 3 (81/968))*_ ≤ _ at p
    rw [show (8*(2*2^2) : ℝ) = 64 by norm_num] at p
    have x1 : 1 ≤ (n : ℝ)/64 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have q := Real.rpow_le_rpow_of_exponent_le x1 tt13.le
    have r : 0 ≤ ((n : ℝ)/64)^(1.0025 : ℝ) := by positivity
    have : (n : ℝ)/2*((n : ℝ)/64)^(1.0025 : ℝ) ≤ ((n : ℝ)/64)^tt 1 3 (81/968)*(n/2+2-1) := by
      rw [mul_comm]
      exact mul_le_mul q (by linarith) (by linarith) (r.trans q)
    linarith
  · have r : ((n : ℝ)/64)^(1.0025 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by positivity) (by linarith) (by norm_num)
    have := mul_le_mul_of_nonneg_left r (show 0 ≤ (n : ℝ)/2 by linarith)
    linarith

end Kol.Oa
#print axioms Kol.Oa.lower
#print axioms Kol.Oa.ratio
#print axioms Kol.Oa.not_O
#print axioms Kol.Oa.one_three
