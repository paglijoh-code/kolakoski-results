import OaExist

/-!
# relatives/odd-alphabet-complexity, §6 (Remarks) and §8 (the column "proved")

* `odd_unbounded`, `even_bounded`: the sums M_k(−D) are unbounded over odd letters and bounded
  over even letters.
* `from_one`: over {1,b} the sums that start from a single letter 1 tend to infinity.
* `proved_column`: 1 + d is at least 2.0025, 1.6311, 1.5001, 1.500004 over {1,3}, {1,5}, {1,7}, {3,5}.
-/

namespace Kol.Oa
open List Filter Topology

variable {a b : ℕ}

theorem odd_unbounded (h : Odds a b) : ¬∃ B, ∀ k, Mk a b (-DD a b) k ≤ B := by
  rintro ⟨B,hB⟩
  have ha := h.one; have hb := h.lt
  have D0 := DD_pos ha hb
  have B0 : 0 < B := (M_pos ha hb _ 0).trans_le (hB 0)
  obtain ⟨d,⟨d0,z⟩,-⟩ := Ph_root ha hb
  have z' : Ph a b (DD a b) ≤ 0 :=
    le_of_tendsto_of_tendsto (Sc_lim ha hb zero_lt_two D0.le).2
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log B)) (Eventually.of_forall fun k =>
        div_le_div_of_nonneg_right (Real.log_le_log (M_pos ha hb _ k) (hB k)) (by positivity))
  have := Ph_anti ha hb D0.le d0.le (h.d_gt d0 z)
  linarith

theorem even_bounded (ea : Even a) (eb : Even b) (ha : 1 ≤ a) (hb : a < b) :
    ∃ B, ∀ k, Mk a b (-DD a b) k ≤ B := by
  have c := cc_pos ha hb
  obtain ⟨k1,_,p1,_,h⟩ := S_M ha hb c (DD_pos ha hb).le
  refine ⟨cc a b^(-DD a b)/k1,fun k => ?_⟩
  rw [le_div_iff₀ p1,mul_comm,← even_sum ea eb ha hb k]
  exact (h k).1

lemma M_low (ha : 1 ≤ a) (hb : a < b) (k : ℕ) :
    cc a b^(-DD a b)/2 ≤ Mk a b (-DD a b) k := by
  have c := cc_pos ha hb
  have h1 := S_le ha hb c.le (DD_pos ha hb).le k
  have h2 := WW_mono ha hb (Nat.zero_le k)
  simp only [] at h2
  have h3 : WW (Ac a b) (DD a b) 0 [] = cc a b^(-DD a b)/2 := by
    have : Ac a b [] = mm a b*cc a b := by
      rw [cc_mm ha hb]; unfold Ac; rw [ln_cons]; simp [rn,su]
    simp only [WW,bt,Finset.sum_singleton,append_nil]
    rw [this,Real.mul_rpow (by linarith [mm_gt ha hb]) c.le,mm_D ha hb]; ring
  rw [← Ac_WW] at h1
  linarith

/-- §6, Remark 2: from a single letter 1 the sums are never bounded. -/
theorem from_one (hb : 1 < b) :
    Tendsto (fun k => ∑ v ∈ bt k, ((Ex 1 b [false] v).length : ℝ)^(-DD 1 b)) atTop atTop := by
  have c : 0 < cc 1 b^(-DD 1 b)/2 := by have := cc_pos le_rfl hb; positivity
  have h (k : ℕ) : k*(cc 1 b^(-DD 1 b)/2) ≤ ∑ v ∈ bt k, ((Ex 1 b [false] v).length : ℝ)^(-DD 1 b) := by
    induction k with
    | zero => simp [bt,Ex]
    | succ k ih =>
      have e (q : Bool) : ex 1 b q [false] = [q] := by simp [ex,wr,vl]
      rw [sum_bt,Finset.sum_add_distrib]
      simp only [Ex,e]
      have := M_low le_rfl hb k
      rw [M_two] at this
      push_cast; linarith
  exact tendsto_atTop_mono h (tendsto_natCast_atTop_atTop.atTop_mul_const c)

/-! ### The column "proved" -/

lemma th_log (h : Odds a b) : Real.log (th a b (k0 a b)) ≤ Real.log (mm a b)-(k0 a b)^2/4 := by
  have m := mm_gt h.one h.lt
  have p : 0 < k0 a b := h.kap_pos
  have l : k0 a b < 1 := h.lt_one h.kap
  have s1 : √(1-k0 a b^2) ≤ 1-k0 a b^2/2 := Real.sqrt_le_iff.2 ⟨by nlinarith,by nlinarith [sq_nonneg (k0 a b^2)]⟩
  have s0 := Real.sqrt_nonneg (1-k0 a b^2)
  have e : th a b (k0 a b) = mm a b*((1+√(1-k0 a b^2))/2) := by unfold th; ring
  rw [e,Real.log_mul (by linarith) (by positivity)]
  have := Real.log_le_sub_one_of_pos (show 0 < (1+√(1-k0 a b^2))/2 by positivity)
  linarith

lemma tt_ge (h : Odds a b) {r : ℝ} (r0 : 0 ≤ r)
    (q : r*(Real.log (mm a b)-(k0 a b)^2/4) ≤ Real.log 2) : r ≤ tt a b (k0 a b) := by
  have t : 0 < Real.log (th a b (k0 a b)) := Real.log_pos (h.th_one h.kap_pos h.kap)
  unfold tt
  rw [le_div_iff₀ t]
  exact (mul_le_mul_of_nonneg_left (th_log h) r0).trans q

/-- A lower bound for p with the exponent 1 + r gives r ≤ d. -/
lemma le_d (ha : 1 ≤ a) (hb : a < b) {d r C : ℝ} (d0 : 0 < d) (z : Ph a b d = 0) (C0 : 0 < C)
    (low : ∀ n : ℕ, 1 ≤ n → C*(n : ℝ)^(1+r) ≤ pn a b n) : r ≤ d := by
  by_contra g
  obtain ⟨s,s1,s2⟩ := exists_between (not_le.1 g)
  obtain ⟨K,K0,up⟩ := upper_s ha hb d0 z s1
  obtain ⟨n,h1,h2⟩ := ((((tendsto_rpow_atTop (sub_pos.2 s2)).comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop (K/C)).and (eventually_ge_atTop 1)).exists
  have n0 : (0 : ℝ) < n := by exact_mod_cast h2
  have e : (n : ℝ)^(1+r) = (n : ℝ)^(r-s)*(n : ℝ)^(1+s) := by
    rw [← Real.rpow_add n0]; congr 1; ring
  have q := (low n h2).trans (up n h2)
  rw [e,← mul_assoc] at q
  have q2 := le_of_mul_le_mul_right q (Real.rpow_pos_of_pos n0 _)
  simp only [Function.comp_apply] at h1
  rw [div_lt_iff₀ C0] at h1
  linarith

/-- d is at least the exponent t of Theorem 1. -/
theorem tt_le (h : Odds a b) {d : ℝ} (d0 : 0 < d) (z : Ph a b d = 0) : tt a b (k0 a b) ≤ d := by
  refine le_d h.one h.lt d0 z ?_ (theorem_one h).2
  have := h.cpos; have := mm_gt h.one h.lt
  have : 0 < mm a b := by linarith
  positivity

lemma column {r d : ℝ} (h : Odds a b) (r0 : 0 ≤ r)
    (q : r*(Real.log (mm a b)-(k0 a b)^2/4) ≤ Real.log 2) (d0 : 0 < d) (z : Ph a b d = 0) : r ≤ d :=
  (tt_ge h r0 q).trans (tt_le h d0 z)

theorem proved_column {d : ℝ} (d0 : 0 < d) :
    (Ph 1 3 d = 0 → 1.0025 ≤ d) ∧ (Ph 1 5 d = 0 → 0.6311 ≤ d) ∧ (Ph 1 7 d = 0 → 0.5001 ≤ d) ∧
    (Ph 3 5 d = 0 → 0.500004 ≤ d) := by
  have l1 := Real.log_two_gt_d9; have l2 := Real.log_two_lt_d9
  have l4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  have l3 : 200*Real.log 3 ≤ 317*Real.log 2 := by
    have : (3 : ℝ)^200 ≤ 2^200*2^117 := by norm_num
    have := Real.log_le_log (by positivity) this
    rw [← pow_add,Real.log_pow,Real.log_pow] at this
    push_cast at this; linarith
  refine ⟨fun z => le_d le_rfl (by norm_num) d0 z (C := 1/130) (by norm_num) fun n hn => ?_,
    column ⟨by decide,by decide,by norm_num⟩ (by norm_num) ?_ d0,
    column ⟨by decide,by decide,by norm_num⟩ (by norm_num) ?_ d0,
    column ⟨by decide,by decide,by norm_num⟩ (by norm_num) ?_ d0⟩
  · rw [one_div_mul_eq_div,show (1 : ℝ)+1.0025 = 2.0025 by norm_num]; exact theorem_one_three hn
  all_goals norm_num [mm,k0]
  all_goals linarith

end Kol.Oa
#print axioms Kol.Oa.odd_unbounded
#print axioms Kol.Oa.even_bounded
#print axioms Kol.Oa.from_one
#print axioms Kol.Oa.proved_column
