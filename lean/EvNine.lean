import EvTop
import EvNineA

/-!
# structure/even-spreading, Theorem 9: a top below which odd values die out

The function t with the rules (13) for all strings of length at least 2 and the top t(∅) = 1,
O₁ = {1, 2}, O₂ = {12, 21} is the output of an automaton with 979 states. The kernel checks that the
rules hold in all reachable tuples, that an absorbing state with output 0 can be reached from every
state in 10 steps, and the inequalities for the quotient.
-/

namespace Kol.Ev
open Nine

/-- t′ satisfies (13) for all strings of length at least 2. -/
theorem au_rule : Rul 2 au := fun z hz => by
  have key := au_key (F := At au) rfl (fun z c => by
    by_cases h : z = []
    · subst h; simp [flp,At]
    · rw [At_snoc _ _ h]; simp [flp,h]) hz
  exact ⟨by rw [key]; simp,by rw [key]; simp⟩

/-- The share |O_n|/2ⁿ of the strings z of length n with t(z) = 1. -/
noncomputable def shr (t : List Bool → Bool) (n : ℕ) : ℝ := Sr.pr n fun z => t z = true

/-- **Theorem 9.** Let t satisfy (13) for all strings of length at least 2, with the top t(∅) = 1,
O₁ = {1, 2}, O₂ = {12, 21}. Then |O_n|/2ⁿ ≤ (1 − 2^{−10})^{⌊n/10⌋}, and for n ≥ 100 the share at n is
positive and the quotient of the shares at n + 1 and at n lies between 0.988831159681 and
0.988831159682. -/
theorem theorem_nine {t : List Bool → Bool} (h : Rul 2 t)
    (h0 : ∀ v : List Bool, v.length ≤ 2 → t v = deadTop v) :
    (∀ n, shr t n ≤ (1-(1/2)^10)^(n/10)) ∧
    ∀ n, 100 ≤ n → 0 < shr t n ∧ 0.988831159681 ≤ shr t (n+1)/shr t n ∧
      shr t (n+1)/shr t n ≤ 0.988831159682 := by
  have e : t = au := top_unique h au_rule fun v hv => (h0 v hv).trans (au_top v hv).symm
  subst e
  have s : ∀ n, shr au n = (wn n 0:ℝ)/2^n := fun n => share n 0
  refine ⟨fun n => ?_,fun n hn => ?_⟩
  · rw [s,div_le_iff₀ (by positivity)]
    have d := decay (n/10) (n%10) 0 (by norm_num)
    rw [Nat.mod_add_div] at d
    have d' : (wn n 0:ℝ) ≤ 1023^(n/10)*2^(n%10) := by exact_mod_cast d
    refine d'.trans (le_of_eq ?_)
    conv_rhs => rw [← Nat.mod_add_div n 10]
    rw [show (n%10+10*(n/10))/10 = n/10 by omega,pow_add,pow_mul,mul_comm ((2:ℝ)^(n%10)),← mul_assoc,
      ← mul_pow]
    norm_num
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    have q := quot m 0 (by norm_num)
    have p : (0:ℝ) < wn (100+m) 0 := by exact_mod_cast wn_pos m
    have q1 : (1977662319362:ℝ)*wn (100+m) 0 ≤ 1000000000000*wn (100+m+1) 0 := by exact_mod_cast q.1
    have q2 : (1000000000000:ℝ)*wn (100+m+1) 0 ≤ 1977662319364*wn (100+m) 0 := by exact_mod_cast q.2
    have r : shr au (100+m+1)/shr au (100+m) = wn (100+m+1) 0/(2*wn (100+m) 0) := by
      rw [s,s,pow_succ]; field_simp
    rw [r]
    refine ⟨by rw [s]; positivity,?_,?_⟩
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith

/-- Such a t exists. -/
theorem theorem_nine_exists : ∃ t, Rul 2 t ∧ ∀ v : List Bool, v.length ≤ 2 → t v = deadTop v :=
  ⟨au,au_rule,au_top⟩

/-- **Theorem 9, first part:** the share of odd values tends to 0. -/
theorem theorem_nine_lim {t : List Bool → Bool} (h : Rul 2 t)
    (h0 : ∀ v : List Bool, v.length ≤ 2 → t v = deadTop v) :
    Filter.Tendsto (shr t) Filter.atTop (nhds 0) := by
  have a : Filter.Tendsto (fun n : ℕ => (1-(1/2:ℝ)^10)^(n/10)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Nat.tendsto_div_const_atTop (by norm_num))
  exact squeeze_zero (fun n => Sr.pr_nonneg _ _) (theorem_nine h h0).1 a

end Kol.Ev
#print axioms Kol.Ev.theorem_nine
#print axioms Kol.Ev.theorem_nine_lim
#print axioms Kol.Ev.theorem_nine_exists
