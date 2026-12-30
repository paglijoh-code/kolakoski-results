import HdAvg

/-!
# measures/history-density, Theorem 4 (b): the means of φ

* `theorem_four_b_mean`: if d > 0 almost surely, then for almost every x the mean of φ(x, j_k) over k ≤ K has a limit
  as K → ∞ for each n ≥ 1, and these limits tend to 1 as n → ∞.
* `theorem_four_b_zero`: if d = 0 almost surely, then all these limits are 0.
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology Kol.Uq
open FL hiding Gd
open Dk hiding pt
open FG hiding Q
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open Kol.Fx (gw Le)
open scoped ENNReal
variable {x y : ℤ → Bool}

/-- The law `ua a` of the column is the length law μ_a: μ_a(s₁…s_n) = ℓ_{n+1}(a; s₁…s_n)/(a·3^n). -/
lemma ua_Cy (a : Bool) (n : ℕ) (v : R) : (ua a).real (Cy n v) = (Le [a] v (n+1):ℝ)/(val a*3^n) := by
  have b : du.real (bl a) = (val a:ℝ)/3 := by
    have := du_col 0 a v
    rw [show Cy 0 v = univ from eq_univ_of_forall fun w k h => absurd h (Nat.not_lt_zero k),preimage_univ,univ_inter] at this
    rw [this]; simp [Fx.Le_succ,Fx.Wr_zero,valsum]
  have v0 : (val a:ℝ) ≠ 0 := by cases a <;> simp [val]
  rw [ua,map_measureReal_apply measurable_co (DZ.Ray.measurableSet_Cy n v),measureReal_def,cond_apply (meas_bl a),
    ENNReal.toReal_mul,ENNReal.toReal_inv,← measureReal_def,← measureReal_def,inter_comm,du_col,b,pow_succ]
  field_simp

lemma measurable_mn (n K : ℕ) : Measurable fun z : Z => mn n K z.1 (Sw ⊤ z) := by
  unfold mn
  exact (Finset.measurable_fun_sum _ fun k _ => Measurable.ite (meas_tmSw n (k+1)) measurable_const
    measurable_const).div_const _

lemma mn_norm (n K : ℕ) (x : ℤ → Bool) (S : Set ℤ) : ‖mn n K x S‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (mn_nonneg _ _ _ _)]; exact mn_le _ _ _ _

/-- The integral of the mean over the copies. -/
lemma int_mn {μ : Measure Z} [IsProbabilityMeasure μ] (n K : ℕ) : ∫ z, mn n K z.1 (Sw ⊤ z) ∂μ =
    (∑ k ∈ Finset.range K, μ.real {z : Z | (Cp.tm (Cp.pw n) (k+1) z.1:ℤ) ∈ Sw ⊤ z})/K := by
  classical
  unfold mn
  have e (k : ℕ) : (fun z : Z => if (Cp.tm (Cp.pw n) (k+1) z.1:ℤ) ∈ Sw ⊤ z then (1:ℝ) else 0) =
      {z : Z | (Cp.tm (Cp.pw n) (k+1) z.1:ℤ) ∈ Sw ⊤ z}.indicator fun _ => 1 := by
    ext z; rfl
  have i (k : ℕ) : Integrable (fun z : Z => if (Cp.tm (Cp.pw n) (k+1) z.1:ℤ) ∈ Sw ⊤ z then (1:ℝ) else 0) μ := by
    rw [e]; exact (integrable_const _).indicator (meas_tmSw n (k+1))
  rw [integral_div,integral_finsetSum _ fun k _ => i k]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e,integral_indicator_const _ (meas_tmSw n (k+1)),smul_eq_mul,mul_one]

/-- **The limits for one history tend to 1.** -/
theorem mean_one (hd : ∀ᵐ w ∂Q, 0 < d 1 (pt w)) : ∀ᵐ z ∂(Q.map pt), ∃ κ : ℕ → ℝ,
    (∀ n, Tendsto (fun K : ℕ => mn n K z.1 (Sw ⊤ z)) atTop (𝓝 (κ n))) ∧ Tendsto κ atTop (𝓝 1) := by
  let κ (n : ℕ) (z : Z) : ℝ := limUnder atTop fun K : ℕ => mn n K z.1 (Sw ⊤ z)
  let l (z : Z) : ℝ := limUnder atTop fun n => κ n z
  have h : ∀ᵐ z ∂(Q.map pt), (∀ n, Tendsto (fun K : ℕ => mn n K z.1 (Sw ⊤ z)) atTop (𝓝 (κ n z))) ∧
      Tendsto (fun n => κ n z) atTop (𝓝 (l z)) := by
    filter_upwards [mean_history hd] with z ⟨k,m,a,b⟩
    have e (n) : κ n z = k n := (a n).limUnder_eq
    have e' : (fun n => κ n z) = k := funext e
    have e2 : l z = m := by show limUnder atTop (fun n => κ n z) = m; rw [e']; exact b.limUnder_eq
    rw [e2,e']
    exact ⟨fun n => by rw [e]; exact a n,b⟩
  have k1 : ∀ᵐ z ∂(Q.map pt), ∀ n, 0 ≤ κ n z ∧ κ n z ≤ 1 := h.mono fun z a n =>
    ⟨ge_of_tendsto' (a.1 n) fun K => mn_nonneg _ _ _ _,le_of_tendsto' (a.1 n) fun K => mn_le _ _ _ _⟩
  have mκ (n) : AEStronglyMeasurable (κ n) (Q.map pt) := aestronglyMeasurable_of_tendsto_ae atTop
    (fun K => (measurable_mn n K).aestronglyMeasurable) (h.mono fun z a => a.1 n)
  have ml : AEStronglyMeasurable l (Q.map pt) := aestronglyMeasurable_of_tendsto_ae atTop mκ (h.mono fun z a => a.2)
  have t1 (n) : Tendsto (fun K : ℕ => ∫ z, mn n K z.1 (Sw ⊤ z) ∂(Q.map pt)) atTop (𝓝 (∫ z, κ n z ∂(Q.map pt))) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1) (fun K => (measurable_mn n K).aestronglyMeasurable)
      (integrable_const _) (fun K => .of_forall fun z => mn_norm _ _ _ _) (h.mono fun z a => a.1 n)
  have t2 : Tendsto (fun n => ∫ z, κ n z ∂(Q.map pt)) atTop (𝓝 (∫ z, l z ∂(Q.map pt))) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1) mκ (integrable_const _)
      (fun n => k1.mono fun z a => by rw [Real.norm_eq_abs,abs_of_nonneg (a n).1]; exact (a n).2) (h.mono fun z a => a.2)
  have low : 1 ≤ ∫ z, l z ∂(Q.map pt) := by
    refine le_of_forall_pos_le_add fun ε h0 => ?_
    obtain ⟨N,hN⟩ := return_fix hd h0
    suffices q : 1-ε ≤ ∫ z, l z ∂(Q.map pt) by linarith
    refine ge_of_tendsto t2 ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    refine ge_of_tendsto (t1 n) ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have K0 : (0:ℝ) < K := by exact_mod_cast hK
    rw [int_mn,le_div_iff₀ K0]
    have := Finset.card_nsmul_le_sum (Finset.range K)
      (fun k => (Q.map pt).real {z : Z | (Cp.tm (Cp.pw n) (k+1) z.1:ℤ) ∈ Sw ⊤ z}) (1-ε) fun k _ => by
        rw [map_measureReal_apply Uq.measurable_pt (meas_tmSw n (k+1))]
        have a := hN n hn (k+1)
        have b := probReal_compl_eq_one_sub (μ := Q) (Uq.measurable_pt (meas_tmSw n (k+1)))
        have c : Q.real (pt ⁻¹' {z : Z | (Cp.tm (Cp.pw n) (k+1) z.1:ℤ) ∈ Sw ⊤ z})ᶜ ≤ ε := a
        linarith
    rw [Finset.card_range,nsmul_eq_mul] at this
    linarith
  have l1 : ∀ᵐ z ∂(Q.map pt), 0 ≤ l z ∧ l z ≤ 1 := by
    filter_upwards [h,k1] with z a b
    exact ⟨ge_of_tendsto' a.2 fun n => (b n).1,le_of_tendsto' a.2 fun n => (b n).2⟩
  have il : Integrable l (Q.map pt) := .of_bound ml 1 (l1.mono fun z a => by
    rw [Real.norm_eq_abs,abs_of_nonneg a.1]; exact a.2)
  have z0 : ∫ z, (1-l z) ∂(Q.map pt) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae (l1.mono fun z a => sub_nonneg.2 a.2))
    rw [integral_sub (integrable_const _) il,integral_const,probReal_univ,one_smul]; linarith
  have e := (integral_eq_zero_iff_of_nonneg_ae (l1.mono fun z a => sub_nonneg.2 a.2) ((integrable_const _).sub il)).1 z0
  filter_upwards [h,e] with z a b
  have b : 1-l z = 0 := b
  refine ⟨fun n => κ n z,a.1,?_⟩
  rw [show (1:ℝ) = l z by linarith]; exact a.2

/-- For one row, the mean of φ is the integral over the column. -/
lemma mean_ph {n : ℕ} (hn : 1 ≤ n) (rc : Cp.Rc (Cp.pw n) x) (K : ℕ) :
    ∫ s, mn n K x (Sw ⊤ (x,s)) ∂ua (x 0) =
      (∑ k ∈ Finset.range K, ph (x 0) (wd x 0 (Cp.tm (Cp.pw n) (k+1) x)))/K := by
  classical
  unfold mn
  have e (k : ℕ) : (fun s : R => if (Cp.tm (Cp.pw n) (k+1) x:ℤ) ∈ Sw ⊤ (x,s) then (1:ℝ) else 0) =
      {s : R | gw (wd x 0 (Cp.tm (Cp.pw n) (k+1) x)) s = s}.indicator fun _ => 1 := by
    ext s
    by_cases c : gw (wd x 0 (Cp.tm (Cp.pw n) (k+1) x)) s = s
    · rw [indicator_of_mem (by exact c),ite_eq_left ((mem_top s _).2 ⟨tm_letter hn rc _,c⟩)]
    · rw [indicator_of_notMem (by exact c),ite_eq_right fun h => c ((mem_top s _).1 h).2]
  have i (k : ℕ) : Integrable (fun s : R => if (Cp.tm (Cp.pw n) (k+1) x:ℤ) ∈ Sw ⊤ (x,s) then (1:ℝ) else 0)
      (ua (x 0)) := by
    rw [e]; exact (integrable_const _).indicator (meas_fix _)
  rw [integral_div,integral_finsetSum _ fun k _ => i k]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e,integral_indicator_const _ (meas_fix _),smul_eq_mul,mul_one]; rfl

/-- The means of φ converge when the means for the columns do. -/
lemma ph_lim {n : ℕ} (hn : 1 ≤ n) (rc : Cp.Rc (Cp.pw n) x) {κ : R → ℝ}
    (h : ∀ᵐ s ∂ua (x 0), Tendsto (fun K : ℕ => mn n K x (Sw ⊤ (x,s))) atTop (𝓝 (κ s))) :
    Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, ph (x 0) (wd x 0 (Cp.tm (Cp.pw n) (k+1) x)))/K) atTop
      (𝓝 (∫ s, κ s ∂ua (x 0))) := by
  have t : Tendsto (fun K : ℕ => ∫ s, mn n K x (Sw ⊤ (x,s)) ∂ua (x 0)) atTop (𝓝 (∫ s, κ s ∂ua (x 0))) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun K => ((measurable_mn n K).comp measurable_prodMk_left).aestronglyMeasurable)
      (integrable_const _) (fun K => .of_forall fun s => mn_norm _ _ _ _) h
  exact t.congr fun K => mean_ph hn rc K

/-- A property of almost every history, row by row. -/
lemma by_rows {p : Z → Prop} (h : ∀ᵐ z ∂(Q.map pt), p z) : ∀ᵐ x ∂nu, ∀ᵐ s ∂ua (x 0), p (x,s) := by
  rw [Q_col] at h
  exact ae_np.1 (Measure.ae_ae_of_ae_compProd h)

/-- **Theorem 4 (b), second part.** If d > 0 almost surely, then for almost every x the mean of φ(x, j_k) over
k ≤ K has a limit as K → ∞ for each n ≥ 1, and these limits tend to 1 as n → ∞. -/
theorem theorem_four_b_mean (hd : ∀ᵐ w ∂Q, 0 < d 1 (pt w)) : ∀ᵐ x ∂nu, ∃ m : ℕ → ℝ,
    (∀ n, 1 ≤ n → Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, ph (x 0) (wd x 0 (Cp.tm (Cp.pw n) (k+1) x)))/K)
      atTop (𝓝 (m n))) ∧ Tendsto m atTop (𝓝 1) := by
  filter_upwards [by_rows (mean_one hd),ae_all_iff.2 fun n => Cp.ae_rc (Cp.cl_pw n) nu_mem] with x h rc
  let κ (n : ℕ) (s : R) : ℝ := limUnder atTop fun K : ℕ => mn n K x (Sw ⊤ (x,s))
  have h : ∀ᵐ s ∂ua (x 0), (∀ n, Tendsto (fun K : ℕ => mn n K x (Sw ⊤ (x,s))) atTop (𝓝 (κ n s))) ∧
      Tendsto (fun n => κ n s) atTop (𝓝 1) := by
    filter_upwards [h] with s ⟨k,a,b⟩
    have e (n) : κ n s = k n := (a n).limUnder_eq
    rw [show (fun n => κ n s) = k from funext e]
    exact ⟨fun n => by rw [e]; exact a n,b⟩
  refine ⟨fun n => ∫ s, κ n s ∂ua (x 0),fun n hn => ph_lim hn (rc n) (h.mono fun s a => a.1 n),?_⟩
  have := tendsto_integral_of_dominated_convergence (μ := ua (x 0)) (F := κ) (f := fun _ => 1) (fun _ => 1)
    (fun n => aestronglyMeasurable_of_tendsto_ae atTop
      (fun K => ((measurable_mn n K).comp measurable_prodMk_left).aestronglyMeasurable) (h.mono fun s a => a.1 n))
    (integrable_const _) (fun n => h.mono fun s a => by
      rw [Real.norm_eq_abs,abs_of_nonneg (ge_of_tendsto' (a.1 n) fun K => mn_nonneg _ _ _ _)]
      exact le_of_tendsto' (a.1 n) fun K => mn_le _ _ _ _) (h.mono fun s a => a.2)
  rwa [integral_const,probReal_univ,one_smul] at this

/-- **The case d = 0.** All the limits are 0. -/
theorem theorem_four_b_zero (hd : ∀ᵐ w ∂Q, d 1 (pt w) = 0) : ∀ᵐ x ∂nu, ∀ n, 1 ≤ n →
    Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, ph (x 0) (wd x 0 (Cp.tm (Cp.pw n) (k+1) x)))/K) atTop (𝓝 0) := by
  classical
  have hd' : ∀ᵐ z ∂(Q.map pt), d 1 z = 0 :=
    (ae_map_iff Uq.measurable_pt.aemeasurable (measurableSet_eq_fun (measurable_d 1) measurable_const)).2 hd
  have rcs := ae_all_iff.2 fun n => Cp.ae_rc (Cp.cl_pw n) nu_mem
  have h : ∀ᵐ z ∂(Q.map pt), ∀ n, Tendsto (fun K : ℕ => mn n K z.1 (Sw ⊤ z)) atTop (𝓝 0) := by
    filter_upwards [hd',dens lw_Q 1,row_np row_freq,row_np rcs] with z h0 D F rc n
    have D := rt_real (d_ne _ _) D
    rw [h0,ENNReal.toReal_zero] at D
    have c : Tendsto (fun N : ℕ => (cb n z.1 (Sw ⊤ z) N:ℝ)/N) atTop (𝓝 0) := by
      refine squeeze_zero (fun N => by positivity) (fun N => ?_) D
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine Nat.cast_le.2 ?_
      unfold cb cn
      refine Finset.card_le_card fun j hj => ?_
      obtain ⟨a,b⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨a,by rw [one_mul]; exact b.2⟩
    have := mean_conv (rc n) (F n).1 (F n).2 c
    rwa [zero_div] at this
  filter_upwards [by_rows h,rcs] with x h rc n hn
  have := ph_lim hn (rc n) (κ := fun _ => 0) (h.mono fun s a => a n)
  rwa [integral_zero] at this
end Kol.Hd
