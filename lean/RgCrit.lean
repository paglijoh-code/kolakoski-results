import RgIsing

/-!
# structure/decoding-group-random-elements, §3: Theorem B, the critical value

The equation a = 2 log cosh a has exactly one positive solution, 1.2187 < a < 1.2188, and τ_k tends to 0 for
|τ| < a and to infinity for |τ| > a.
-/

namespace Kol.Rg
open Finset Filter Set
open scoped Topology
open Kol.Fx

/-- 2 log cosh x − x. -/
noncomputable def hc (x : ℝ) : ℝ := 2*Real.log (Real.cosh x)-x

lemma hc_deriv (x : ℝ) : HasDerivAt hc (2*(Real.sinh x/Real.cosh x)-1) x :=
  (((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne').const_mul 2).sub (hasDerivAt_id' x)
lemma hc_cont : Continuous hc := continuous_iff_continuousAt.2 fun x => (hc_deriv x).continuousAt
lemma hc_zero : hc 0 = 0 := by rw [hc,Real.cosh_zero,Real.log_one]; norm_num
lemma hc_convex : StrictConvexOn ℝ univ hc := by
  refine StrictMono.strictConvexOn_univ_of_deriv hc_cont fun x y h => ?_
  rw [(hc_deriv x).deriv,(hc_deriv y).deriv]
  have : Real.sinh x/Real.cosh x < Real.sinh y/Real.cosh y := by
    rw [div_lt_div_iff₀ (Real.cosh_pos x) (Real.cosh_pos y)]
    have a := Real.sinh_pos_iff.2 (sub_pos.2 h)
    rw [Real.sinh_sub] at a
    linarith
  linarith

/-- The sign of 2 log cosh x − x in terms of y = e^x. -/
lemma hc_sign (x : ℝ) : (hc x < 0 ↔ (Real.exp x^2+1)^2 < 4*Real.exp x^3) ∧
    (0 < hc x ↔ 4*Real.exp x^3 < (Real.exp x^2+1)^2) := by
  have p := Real.exp_pos x
  have c := Real.cosh_pos x
  have e : hc x = Real.log (Real.cosh x^2)-Real.log (Real.exp x) := by
    rw [hc,Real.log_pow,Real.log_exp]; norm_num
  have q : Real.cosh x^2*(4*Real.exp x^2) = (Real.exp x^2+1)^2 := by
    rw [Real.cosh_eq,Real.exp_neg]; field_simp; norm_num
  have r : Real.exp x*(4*Real.exp x^2) = 4*Real.exp x^3 := by ring
  have s : 0 < 4*Real.exp x^2 := by positivity
  rw [e,sub_neg,sub_pos,Real.log_lt_log_iff (by positivity) p,Real.log_lt_log_iff p (by positivity),
    ← q,← r]
  exact ⟨(mul_lt_mul_iff_left₀ s).symm,(mul_lt_mul_iff_left₀ s).symm⟩

lemma exp_lo : Real.exp 1.2187 < 3.3829 := by
  have h := Real.exp_bound' (x := 0.3046750) (by norm_num) (by norm_num) (n := 7) (by norm_num)
  have e : Real.exp 1.2187 = Real.exp 0.3046750^4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le h 4).trans_lt ?_
  norm_num [Finset.sum_range_succ,Nat.factorial]
lemma exp_hi : 3.38305 < Real.exp 1.2188 := by
  have h := Real.sum_le_exp_of_nonneg (x := 0.3047) (by norm_num) 8
  have e : Real.exp 1.2188 = Real.exp 0.3047^4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => by positivity) h 4)
  norm_num [Finset.sum_range_succ,Nat.factorial]

lemma hc_lo : hc 1.2187 < 0 := by
  have a := exp_lo
  have b : 1+1.2187 ≤ Real.exp 1.2187 := by have := Real.add_one_le_exp (1.2187:ℝ); linarith
  refine (hc_sign _).1.2 ?_
  generalize Real.exp 1.2187 = y at a b
  have c : y^3-3*y^2-y-1 < 0 := by nlinarith [mul_pos (show 0 < y by linarith) (show 0 < y by linarith)]
  nlinarith [mul_pos (show 0 < y-1 by linarith) (neg_pos.2 c)]
lemma hc_hi : 0 < hc 1.2188 := by
  have a := exp_hi
  refine (hc_sign _).2.2 ?_
  generalize Real.exp 1.2188 = y at a
  have c : 0 < y^3-3*y^2-y-1 := by nlinarith [mul_pos (show 0 < y by linarith) (show 0 < y by linarith)]
  nlinarith [mul_pos (show 0 < y-1 by linarith) c]

/-- 0 < x < y and hc y ≤ 0 give hc x < 0. -/
lemma hc_below {x y : ℝ} (h : 0 < x) (k : x < y) (q : hc y ≤ 0) : hc x < 0 := by
  have y0 := h.trans k
  have t : 0 < 1-x/y := sub_pos.2 ((div_lt_one y0).2 k)
  have := hc_convex.2 (mem_univ 0) (mem_univ y) y0.ne t (div_pos h y0) (by ring)
  rw [smul_zero,zero_add,smul_eq_mul,div_mul_cancel₀ _ y0.ne',hc_zero,smul_zero,zero_add,
    smul_eq_mul] at this
  exact this.trans_le (mul_nonpos_of_nonneg_of_nonpos (div_pos h y0).le q)

/-- **The critical value**: exactly one positive solution of a = 2 log cosh a, and 1.2187 < a < 1.2188. -/
theorem crit : ∃ a : ℝ, 1.2187 < a ∧ a < 1.2188 ∧ a = 2*Real.log (Real.cosh a) ∧
    ∀ x, 0 < x → x = 2*Real.log (Real.cosh x) → x = a := by
  obtain ⟨a,⟨h1,h2⟩,h⟩ := intermediate_value_Ioo (by norm_num : (1.2187:ℝ) ≤ 1.2188) hc_cont.continuousOn
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨hc_lo,hc_hi⟩)
  have a0 : 0 < a := by linarith
  refine ⟨a,h1,h2,by unfold hc at h; linarith,fun x hx e => ?_⟩
  have e' : hc x = 0 := by unfold hc; linarith
  rcases lt_trichotomy x a with l | l | l
  · exact absurd (hc_below hx l h.le) (by rw [e']; exact lt_irrefl 0)
  · exact l
  · exact absurd (hc_below a0 l e'.le) (by rw [h]; exact lt_irrefl 0)

lemma tk_even (τ : ℝ) (k : ℕ) : tk |τ| (k+1) = tk τ (k+1) := by
  induction k with
  | zero => show 2*Real.log (Real.cosh |τ|) = 2*Real.log (Real.cosh τ); rw [Real.cosh_abs]
  | succ k ih => show 2*Real.log (Real.cosh _) = 2*Real.log (Real.cosh _); rw [ih]

lemma step_mono {x y : ℝ} (h : 0 ≤ x) (k : x ≤ y) :
    2*Real.log (Real.cosh x) ≤ 2*Real.log (Real.cosh y) := by
  have : Real.cosh x ≤ Real.cosh y := Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg h,abs_of_nonneg (h.trans k)])
  linarith [Real.log_le_log (Real.cosh_pos x) this]

lemma tk_nn {t : ℝ} (h : 0 ≤ t) : ∀ k, 0 ≤ tk t k
  | 0 => h
  | k+1 => tk_nonneg t k

/-- A limit of the sequence τ_k is a fixed point. -/
lemma lim_fix {t l : ℝ} (h : Tendsto (tk t) atTop (𝓝 l)) : hc l = 0 := by
  have a := (hc_cont.tendsto l).comp h
  have b : Tendsto (hc ∘ tk t) atTop (𝓝 (l-l)) := ((tendsto_add_atTop_iff_nat 1).2 h).sub h
  rw [tendsto_nhds_unique a b,sub_self]

/-- **Below a** the numbers τ_k tend to 0. -/
theorem tk_low {a τ : ℝ} (ha : a = 2*Real.log (Real.cosh a)) (h : |τ| < a) :
    Tendsto (tk τ) atTop (𝓝 0) := by
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  simp only [← tk_even τ]
  refine (tendsto_add_atTop_iff_nat 1).2 ?_
  have t0 := abs_nonneg τ
  generalize |τ| = t at h t0
  have hca : hc a = 0 := by unfold hc; linarith
  have b : ∀ k, tk t k < a := fun k => by
    induction k with
    | zero => exact h
    | succ k ih =>
      have n := tk_nn t0 k
      rcases n.eq_or_lt with e | e
      · show 2*Real.log (Real.cosh (tk t k)) < a
        rw [← e,Real.cosh_zero,Real.log_one,mul_zero]; exact t0.trans_lt h
      · have := hc_below e ih hca.le
        unfold hc at this
        show 2*Real.log (Real.cosh (tk t k)) < a
        linarith
  have m : Antitone (tk t) := antitone_nat_of_succ_le fun k => by
    rcases (tk_nn t0 k).eq_or_lt with e | e
    · show 2*Real.log (Real.cosh (tk t k)) ≤ _
      rw [← e,Real.cosh_zero,Real.log_one,mul_zero]
    · have := hc_below e (b k) hca.le
      unfold hc at this
      show 2*Real.log (Real.cosh (tk t k)) ≤ _
      linarith
  have bd : BddBelow (range (tk t)) := ⟨0,by rintro _ ⟨k,rfl⟩; exact tk_nn t0 k⟩
  have l := tendsto_atTop_ciInf m bd
  have f := lim_fix l
  have l0 : 0 ≤ ⨅ i, tk t i := le_ciInf (tk_nn t0)
  have l1 : (⨅ i, tk t i) < a := (ciInf_le bd 0).trans_lt (b 0)
  rcases l0.eq_or_lt with e | e
  · rwa [← e] at l
  · exact absurd (hc_below e l1 hca.le) (by rw [f]; exact lt_irrefl 0)

/-- **Above a** the numbers τ_k tend to infinity. -/
theorem tk_high {a τ : ℝ} (a0 : 0 < a) (ha : a = 2*Real.log (Real.cosh a)) (h : a < |τ|) :
    Tendsto (tk τ) atTop atTop := by
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  simp only [← tk_even τ]
  refine (tendsto_add_atTop_iff_nat 1).2 ?_
  generalize |τ| = t at h
  have hca : hc a = 0 := by unfold hc; linarith
  have up : ∀ x, a < x → 0 < hc x := fun x hx => by
    by_contra q
    exact absurd (hc_below a0 hx (not_lt.1 q)) (by rw [hca]; exact lt_irrefl 0)
  have b : ∀ k, a < tk t k := fun k => by
    induction k with
    | zero => exact h
    | succ k ih =>
      have := up _ ih
      unfold hc at this
      show a < 2*Real.log (Real.cosh (tk t k))
      linarith
  have m : Monotone (tk t) := monotone_nat_of_le_succ fun k => by
    have := up _ (b k)
    unfold hc at this
    show _ ≤ 2*Real.log (Real.cosh (tk t k))
    linarith
  by_cases bd : BddAbove (range (tk t))
  · have hl := tendsto_atTop_ciSup m bd
    generalize (⨆ i, tk t i) = l at hl
    have f := lim_fix hl
    have : a < l := (b 0).trans_le (m.ge_of_tendsto hl 0)
    exact absurd (up l this) (by rw [f]; exact lt_irrefl 0)
  · exact tendsto_atTop_atTop_of_monotone' m bd

/-- The probability of different ends under the tilted law. -/
noncomputable def Pne (m : ℕ) (τ : ℝ) : ℝ :=
  (∑ σ : Vx m → Bool, (if σ (.inl false) ≠ σ (.inl true) then 1 else 0)*Real.exp (τ*cuts m σ))/
    ∑ σ : Vx m → Bool, Real.exp (τ*cuts m σ)

/-- **Theorem B, the threshold at a.** -/
theorem theorem_B_crit {a : ℝ} (a0 : 0 < a) (ha : a = 2*Real.log (Real.cosh a)) (τ : ℝ) :
    (|τ| < a → Tendsto (fun m => Pne m τ) atTop (𝓝 (1/2))) ∧
    (a < |τ| → Tendsto (fun m => Pne m τ) atTop (𝓝 0)) := by
  have e : (fun m => 1/(1+Real.exp (tk τ m))) =ᶠ[atTop] fun m => Pne m τ :=
    (eventually_ge_atTop 1).mono fun m hm => (theorem_B_ends m hm τ).symm
  constructor
  · intro h
    refine Tendsto.congr' e ?_
    have := (tendsto_const_nhds (x := (1:ℝ))).div
      ((tendsto_const_nhds (x := (1:ℝ))).add ((Real.continuous_exp.tendsto 0).comp (tk_low ha h)))
      (by rw [Real.exp_zero]; norm_num)
    rw [Real.exp_zero,one_add_one_eq_two] at this
    exact this
  · intro h
    refine Tendsto.congr' e ?_
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left _ 1 (Real.tendsto_exp_atTop.comp (tk_high a0 ha h)))

#print axioms crit
#print axioms theorem_B_crit
end Kol.Rg
