import CxFull
import CxCentre
import CxOmit

/-! complexity-exponent, Theorem 6(a): the lower bound without the logarithm. -/
namespace Kol.CX
open List Kol.ReturnGaps Filter Topology MeasureTheory
open DZ (Law)
variable {a i j n L : ℕ} {α β t ε : ℝ}

lemma ct_one (w : List Bool) (a : ℕ) [Decidable (Occ w a)] : ct w a 1 = if Occ w a then 1 else 0 := by
  classical
  rw [ct,Finset.card_filter,Finset.sum_range_one]
  congr

lemma occ_single (c : Bool) (a : ℕ) : Occ [c] a ↔ k a = c := by
  unfold Occ
  rw [length_singleton,seg_single]; simp

/-- P counts the sites and the letters 2. -/
lemma P_ct (a L : ℕ) : P (a+L) = P a+L+ct [true] a L ∧ ct [true] a L+ct [false] a L = L := by
  classical
  induction L with
  | zero => simp [ct]
  | succ L ih =>
    rw [ct_add,ct_add,ct_one,ct_one,← Nat.add_assoc,P_succ]
    have h1 := occ_single true (a+L)
    have h2 := occ_single false (a+L)
    cases q : k (a+L)
    · rw [ite_eq_right (by rw [h1,q]; simp),ite_eq_left (h2.2 q),show val false = 1 from rfl]; omega
    · rw [ite_eq_left (h1.2 q),ite_eq_right (by rw [h2,q]; simp),show val true = 2 from rfl]; omega

/-- Among three consecutive letters there is a 1. -/
lemma few_twos (a : ℕ) : ∀ L, 3*ct [true] a L ≤ 2*L+2
  | 0 => by simp [ct]
  | 1 => by have := ct_le [true] a 1; omega
  | 2 => by have := ct_le [true] a 2; omega
  | L+3 => by
    have ih := few_twos a L
    have h3 : ct [true] (a+L) 3 ≤ 2 := by
      have e := (P_ct (a+L) 3).2
      have : 1 ≤ ct [false] (a+L) 3 := by
        classical
        rw [ct,Nat.one_le_iff_ne_zero,Finset.card_ne_zero]
        rcases FC.no_222 (a+L) with h | h | h
        · exact ⟨0,Finset.mem_filter.2 ⟨by simp,(occ_single _ _).2 h⟩⟩
        · exact ⟨1,Finset.mem_filter.2 ⟨by simp,(occ_single _ _).2 h⟩⟩
        · exact ⟨2,Finset.mem_filter.2 ⟨by simp,(occ_single _ _).2 h⟩⟩
      omega
    rw [ct_add]; omega

/-- Among three consecutive letters there is a 2. -/
lemma few_ones (a L : ℕ) : 3*ct [false] a L ≤ 2*L+2 := by
  have h := P_growth (show a ≤ a+L by omega)
  have := P_ct a L
  omega

/-- The largest and the least mass of the letter 2. -/
noncomputable def thp : ℝ := BD [true]
noncomputable def thm : ℝ := 1-BD [false]

/-- θ₊ and θ₋ are attained by invariant probabilities on X_K. -/
theorem theta : IsGreatest ((fun μ => μ.real (cyl [true])) '' Law FC.Yh) thp ∧
    IsLeast ((fun μ => μ.real (cyl [true])) '' Law FC.Yh) thm := by
  have co {μ : Measure (ℤ → Bool)} (hμ : μ ∈ Law FC.Yh) :
      μ.real (cyl [true]) = 1-μ.real (cyl [false]) := by
    have := hμ.1
    rw [← probReal_compl_eq_one_sub (meas_cyl _)]
    congr 1
    ext x
    change TT.wd x 0 1 = [true] ↔ ¬ TT.wd x 0 1 = [false]
    rw [TT.wd_one]; cases x 0 <;> simp
  refine ⟨proposition_two [true],?_,?_⟩
  · obtain ⟨μ,hμ,e⟩ := (proposition_two [false]).1
    exact ⟨μ,hμ,by change μ.real _ = _; rw [co hμ,thm,← e]⟩
  · rintro _ ⟨μ,hμ,rfl⟩
    have := (proposition_two [false]).2 ⟨μ,hμ,rfl⟩
    change _ ≤ μ.real _
    change μ.real _ ≤ _ at this
    rw [co hμ,thm]; linarith

lemma BD_two_thirds {w : List Bool} (h : ∀ a L, 3*ct w a L ≤ 2*L+2) : BD w ≤ 2/3 := by
  refine le_of_forall_pos_le_add fun e e0 => ?_
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt e0
  obtain ⟨a,ha⟩ := nu_attained w (n+1)
  have h1 := BD_le w (Nat.succ_ne_zero n)
  have p : (0 : ℝ) < (n : ℝ)+1 := by positivity
  have h2 : (3 : ℝ)*nu w (n+1) ≤ 2*((n : ℝ)+1)+2 := by rw [← ha]; exact_mod_cast h a (n+1)
  refine h1.trans ?_
  push_cast
  rw [div_lt_iff₀ p] at hn
  rw [div_le_iff₀ p]; nlinarith

/-- 1/3 ≤ θ₋ ≤ θ₊ ≤ 2/3. -/
theorem theta_bounds : 1/3 ≤ thm ∧ thm ≤ thp ∧ thp ≤ 2/3 := by
  have h1 := BD_two_thirds few_ones
  refine ⟨by unfold thm; linarith,?_,BD_two_thirds few_twos⟩
  obtain ⟨μ,hμ,e⟩ := theta.2.1
  exact theta.1.2 ⟨μ,hμ,e⟩

/-- Long factors of K have nearly at most the density BD(w) of starts of w. -/
lemma dense (w : List Bool) (e0 : 0 < ε) : ∃ t : ℝ, 0 ≤ t ∧ ∀ a L : ℕ,
    (ct w a L : ℝ) ≤ (BD w+ε)*L+t := by
  obtain ⟨L0,h⟩ := eventually_atTop.1 ((BD_tendsto w).eventually_lt_const
    (show BD w < BD w+ε by linarith))
  refine ⟨L0,Nat.cast_nonneg _,fun a L => ?_⟩
  have n0 := BD_nonneg w
  have l0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have c0 : (0 : ℝ) ≤ L0 := Nat.cast_nonneg L0
  rcases le_total L0 L with q | q
  · rcases Nat.eq_zero_or_pos L with rfl | p
    · have : ct w a 0 = 0 := Nat.le_zero.1 (ct_le _ _ _)
      rw [this]; simp
    have h1 := h L q
    rw [div_lt_iff₀ (Nat.cast_pos.2 p)] at h1
    have h2 : (ct w a L : ℝ) ≤ nu w L := Nat.cast_le.2 (ct_le_nu w a L)
    linarith
  · have h1 : (ct w a L : ℝ) ≤ L0 := Nat.cast_le.2 ((ct_le w a L).trans q)
    nlinarith

/-- (G) holds for all α < 1+θ₋ and β > 1+θ₊. -/
theorem grow_theta (e0 : 0 < ε) (e1 : ε < 1/3) : Grow (1+thm-ε) (1+thp+ε) := by
  obtain ⟨t1,p1,h1⟩ := dense [true] e0
  obtain ⟨t2,p2,h2⟩ := dense [false] e0
  obtain ⟨b1,b2,-⟩ := theta_bounds
  refine grow_of_balance (t := t1+t2) (by linarith) (by linarith) (by linarith) fun i j h => ?_
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨e,s⟩ := P_ct i L
  have e' : (P (i+L) : ℝ) = P i+L+ct [true] i L := by exact_mod_cast e
  have s' : (ct [true] i L : ℝ)+ct [false] i L = L := by exact_mod_cast s
  have a1 := h1 i L
  have a2 := h2 i L
  rw [e']; push_cast
  unfold thp thm
  constructor
  · have : (1+(1-BD [false])-ε)*((i : ℝ)+L-i)-(t1+t2) = 2*L-((BD [false]+ε)*L+t2)-t1 := by ring
    rw [this]; linarith
  · have : (1+BD [true]+ε)*((i : ℝ)+L-i)+(t1+t2) = L+((BD [true]+ε)*L+t1)+t2 := by ring
    rw [this]; linarith

/-- The bound without the logarithm. -/
def Clean : Prop := ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c*(n : ℝ)^(1+dK) ≤ pp n

/-- Theorem 6(a). -/
theorem theorem_six_a (h : dK = 0 ∨ 1+thp < (1+thm)^(1+dK)) : Clean := by
  rcases h with h | h
  · refine ⟨1,one_pos,fun n _ => ?_⟩
    rw [h,add_zero,Real.rpow_one,one_mul]
    exact Nat.cast_le.2 ((Nat.le_succ n).trans (pp_ge n))
  obtain ⟨b1,b2,-⟩ := theta_bounds
  have d0 := dK_bounds.1
  have cont : ContinuousAt (fun e : ℝ => (1+thm-e)^(1+dK)-(1+thp+e)) 0 := by
    generalize thm = x at *
    generalize thp = y at *
    exact ContinuousAt.sub (ContinuousAt.rpow_const
      (continuous_const.sub continuous_id).continuousAt (Or.inr (by linarith)))
      (continuous_const.add continuous_id).continuousAt
  have ev := cont.eventually_const_lt (show (0 : ℝ) < (1+thm-0)^(1+dK)-(1+thp+0) by
    rw [sub_zero,add_zero]; linarith)
  obtain ⟨r,r0,hr⟩ := Metric.eventually_nhds_iff.1 ev
  have m0 : 0 < min (r/2) (1/6) := by positivity
  have := hr (y := min (r/2) (1/6)) (by
    rw [Real.dist_eq,sub_zero,abs_of_pos m0]
    exact (min_le_left _ _).trans_lt (by linarith))
  have m1 := min_le_right (r/2) (1/6 : ℝ)
  exact proposition_four_four (by linarith) (by linarith) (grow_theta m0 (by linarith))
    (by linarith)

/-- If the bound fails, then d_K > 0 and the invariant probabilities differ on the letter 2. -/
theorem six_a_says (h : ¬ Clean) : 0 < dK ∧ thm < thp := by
  have d0 : 0 < dK := dK_bounds.1.lt_of_ne fun q => h (theorem_six_a (Or.inl q.symm))
  obtain ⟨b1,b2,-⟩ := theta_bounds
  refine ⟨d0,b2.lt_of_ne fun q => h (theorem_six_a (Or.inr ?_))⟩
  rw [← q]
  have := Real.rpow_lt_rpow_of_exponent_lt (show 1 < 1+thm by linarith) (show 1 < 1+dK by linarith)
  rwa [Real.rpow_one] at this

/-- The bound holds if d_K > log(5/3)/log(4/3)−1. -/
theorem six_a_large (h : Real.log (5/3)/Real.log (4/3)-1 < dK) : Clean := by
  refine theorem_six_a (Or.inr ?_)
  obtain ⟨b1,-,b3⟩ := theta_bounds
  have l : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have h1 : Real.log (5/3) < (1+dK)*Real.log (4/3) := by
    rw [← div_lt_iff₀ l]; linarith
  have h2 : (5/3 : ℝ) < (4/3)^(1+dK) := by
    rw [← Real.log_lt_log_iff (by norm_num) (by positivity),Real.log_rpow (by norm_num)]; exact h1
  have h3 := Real.rpow_le_rpow (by norm_num) (show (4/3 : ℝ) ≤ 1+thm by linarith)
    (show 0 ≤ 1+dK by have := dK_bounds.1; linarith)
  linarith

/-- This covers d_K ≥ D, so case (ii) of Theorem 3 and the case that K contains every smooth word. -/
theorem six_a_cases : Real.log (5/3)/Real.log (4/3)-1 < 1 ∧ 1 < DD ∧ (DD ≤ dK → Clean) ∧
    (LS ⊆ LK → DD ≤ dK) := by
  have l : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have h1 : Real.log (5/3)/Real.log (4/3)-1 < 1 := by
    have : Real.log (5/3) < 2*Real.log (4/3) := by
      rw [show (2 : ℝ)*Real.log (4/3) = Real.log ((4/3)^2) by rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have := (div_lt_iff₀ l).2 this
    linarith
  have h2 : 1 < DD := by
    rw [DD,one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  exact ⟨h1,h2,fun h => six_a_large (h1.trans (h2.trans_le h)),fun h => DD_le.trans_eq (all_words h).symm⟩

/-- An upper bound for p_K gives an upper bound for d_K. -/
lemma exponent_le {C s : ℝ} (C0 : 0 < C) (h : ∀ᶠ n : ℕ in atTop, (pc n : ℝ) ≤ C*(n : ℝ)^s) :
    1+dK ≤ s := by
  have T := theorem_one LP_sub (Set.Subset.refl LK)
  have Lg : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have R : Tendsto (fun n : ℕ => Real.log C/Real.log n+s) atTop (𝓝 (0+s)) :=
    (Lg.const_div_atTop _).add_const _
  rw [zero_add] at R
  refine le_of_tendsto_of_tendsto T R ?_
  filter_upwards [h,Lg.eventually_gt_atTop 0,eventually_ge_atTop 1] with n h1 h2 h3
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 h3
  have p0 : (0 : ℝ) < pc n := Nat.cast_pos.2 ((pp_pos n).trans (wn_mono LP_sub n))
  have := Real.log_le_log p0 h1
  rw [Real.log_mul C0.ne' (by positivity),Real.log_rpow n0] at this
  change Real.log (pc n)/_ ≤ _
  rw [div_add' _ _ _ h2.ne']
  exact div_le_div_of_nonneg_right this h2.le

/-- A lower bound for p_K gives a lower bound for d_K. This is the last step of Corollary 7. -/
lemma exponent_ge {c s : ℝ} (c0 : 0 < c) (h : ∀ᶠ n : ℕ in atTop, c*(n : ℝ)^s ≤ pc n) :
    s ≤ 1+dK := by
  have T := theorem_one LP_sub (Set.Subset.refl LK)
  have Lg : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have R : Tendsto (fun n : ℕ => Real.log c/Real.log n+s) atTop (𝓝 (0+s)) :=
    (Lg.const_div_atTop _).add_const _
  rw [zero_add] at R
  refine le_of_tendsto_of_tendsto R T ?_
  filter_upwards [h,Lg.eventually_gt_atTop 0,eventually_ge_atTop 1] with n h1 h2 h3
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 h3
  have := Real.log_le_log (by positivity) h1
  rw [Real.log_mul c0.ne' (by positivity),Real.log_rpow n0] at this
  change _ ≤ Real.log (pc n)/_
  rw [div_add' _ _ _ h2.ne']
  exact div_le_div_of_nonneg_right this h2.le

/-- Remark 2 of §4.5: with the bound p_K(n) = O(n log n) of [PL, Appendix A(ii)] for a morphic K,
d_K > 0 implies that K is not morphic. -/
theorem not_morphic (inp : PL.Morphic k → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (pc n : ℝ) ≤ C*(n*Real.log n))
    (h : 0 < dK) : ¬ PL.Morphic k := fun m => by
  obtain ⟨C,hC⟩ := inp m
  have : 1+dK ≤ 1+dK/2 := by
    refine exponent_le (C := (|C|+1)*(2/dK)) (by positivity) ?_
    filter_upwards [hC,eventually_ge_atTop 1] with n h1 h2
    have n0 : (0 : ℝ) < n := Nat.cast_pos.2 h2
    have l := Real.log_natCast_nonneg n
    have l2 := Real.log_le_rpow_div n0.le (show 0 < dK/2 by linarith)
    have : C*(n*Real.log n) ≤ (|C|+1)*(n*((n : ℝ)^(dK/2)/(dK/2))) :=
      mul_le_mul (by linarith [le_abs_self C]) (mul_le_mul_of_nonneg_left l2 n0.le)
        (by positivity) (by positivity)
    refine h1.trans (this.trans (le_of_eq ?_))
    rw [Real.rpow_add n0,Real.rpow_one]; field_simp
  linarith

/-- The number of records of depth k in 𝓡 has the exponential rate f(0), and d_K = 0 exactly if
this rate is 0. -/
theorem rate : Tendsto (fun j : ℕ => Real.log ((layer RK j).card)/j) atTop (𝓝 (lm RK 0)) ∧
    dK*Real.log (4/3) ≤ lm RK 0 ∧ lm RK 0 ≤ dK*Real.log (5/3) ∧ (dK = 0 ↔ lm RK 0 = 0) := by
  have z : lm RK dK = 0 := (ex_spec dict_RK).2
  have s := lm_slope dict_RK le_rfl dK_bounds.1
  rw [z,sub_zero,sub_zero] at s
  refine ⟨(lm_limit dict_RK le_rfl).congr fun j => ?_,s.1,s.2,fun h => ?_,fun h => ?_⟩
  · unfold Wt; simp
  · rw [h,zero_mul,zero_mul] at s; exact le_antisymm s.2 s.1
  · have l : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
    have := dK_bounds.1
    nlinarith
end Kol.CX
#print axioms Kol.CX.theta
#print axioms Kol.CX.theta_bounds
#print axioms Kol.CX.theorem_six_a
#print axioms Kol.CX.six_a_says
#print axioms Kol.CX.six_a_cases
#print axioms Kol.CX.not_morphic
#print axioms Kol.CX.rate
