import HdLet
import FxTree
import AerCross
import UqExch

/-!
# measures/history-density, Appendix E: growth under fair letters

`Fx.Le V s h` is the length of the word h levels up from V with the first letters s. For fair letters s and
V ≠ [] it is almost surely at least A^h for all large h, if A² < 9/4 − e² with e > 0.0234 (`fair_growth`).
-/

namespace Kol.Hd
open MeasureTheory Set Filter Topology Kol.Uq
open DZ.Ray (R Agr Cy fm)
open Kol.Fx (St ex rs rs_ex rs_agr Au Le Wr Wr_succ Le_succ Wr_ne sum_eq_len)
open scoped Kol.Ca

/-! ### Exchange of a letter -/

lemma fl_fl (m : ℕ) (s : R) : fl m (fl m s) = s := by
  funext k; show ((s k ^^ _) ^^ _) = s k; rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

/-- The exchange of the letter number m as a permutation. -/
def flp (m : ℕ) : Equiv.Perm R := ⟨fl m,fl m,fl_fl m,fl_fl m⟩

lemma flp_mp (m : ℕ) : MeasurePreserving (fl m) fm fm := by
  refine Fx.Au_mp (e := flp m) fun n x y => ⟨fun h k hk => ?_,fun h k hk => ?_⟩
  · have : (x k ^^ decide (k = m)) = (y k ^^ decide (k = m)) := h k hk
    revert this; cases x k <;> cases y k <;> cases decide (k = m) <;> simp
  · show (x k ^^ decide (k = m)) = (y k ^^ decide (k = m))
    rw [h k hk]

lemma Le_agr (V : List Bool) {i n : ℕ} (h : i ≤ n+1) {s t : R} (g : Agr n s t) : Le V s i = Le V t i := by
  cases i with
  | zero => rfl
  | succ i => rw [Le_succ,Le_succ,Wr,Wr,Ca.pre_agr.2 (g.mono (by omega))]

lemma measurable_Le (V : List Bool) (n : ℕ) : Measurable fun s => Le V s n :=
  measurable_to_countable' fun k => Aer.meas_of_agr n fun g => by
    show Le V _ n = k ↔ Le V _ n = k
    rw [Le_agr V (Nat.le_succ n) g]

lemma Le_mono (V : List Bool) (s : R) : Monotone (Le V s) :=
  monotone_nat_of_le_succ fun n => by rw [Le_succ]; exact length_le_valsum _

lemma Le_pos {V : List Bool} (h : V ≠ []) (s : R) (n : ℕ) : 0 < Le V s n := List.length_pos_iff.2 (Wr_ne h s n)

/-! ### One step -/

lemma pair_step {x y L e t : ℝ} (L0 : 0 < L) (s : x+y = 3*L) (a : |x-3/2*L| ≤ e*L) (x1 : L ≤ x) (x2 : x ≤ 2*L)
    (e1 : e < 3/2) (e0 : 0 < e) (t0 : 0 < t) :
    x^(-t)+y^(-t) ≤ 2*Real.exp (-t*(Real.log (9/4-e^2)/2-t/8))*L^(-t) := by
  have x0 : 0 < x := by linarith
  have y0 : 0 < y := by linarith
  have k0 : 0 < 9/4-e^2 := by nlinarith
  have p : Real.log (9/4-e^2)+2*Real.log L ≤ Real.log x+Real.log y := by
    rw [← Real.log_mul x0.ne' y0.ne',show 2*Real.log L = Real.log (L^2) by rw [Real.log_pow]; norm_num,
      ← Real.log_mul k0.ne' (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : (x-3/2*L)^2 ≤ (e*L)^2 := sq_le_sq' (abs_le.1 a).1 (abs_le.1 a).2
    have : y = 3*L-x := by linarith
    subst this
    nlinarith
  have two : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have q1 : Real.log x ≤ Real.log 2+Real.log y := by
    rw [← Real.log_mul two_ne_zero y0.ne']; exact Real.log_le_log x0 (by linarith)
  have q2 : Real.log y ≤ Real.log 2+Real.log x := by
    rw [← Real.log_mul two_ne_zero x0.ne']; exact Real.log_le_log y0 (by linarith)
  rw [Real.rpow_def_of_pos x0,Real.rpow_def_of_pos y0,Real.rpow_def_of_pos L0,mul_assoc,← Real.exp_add]
  set c := (Real.log x+Real.log y)/2*(-t)
  set r := (Real.log x-Real.log y)/2*(-t)
  have h : Real.exp (Real.log x*(-t))+Real.exp (Real.log y*(-t)) = 2*(Real.exp c*Real.cosh r) := by
    rw [Real.cosh_eq,show Real.log x*(-t) = c+r by ring,show Real.log y*(-t) = c+(-r) by ring,Real.exp_add,Real.exp_add]
    ring
  rw [h]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  refine (mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq r) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have r2 : r^2 ≤ t^2/4 := by
    have : ((Real.log x-Real.log y)/2)^2 ≤ 1/4 := by nlinarith
    calc r^2 = ((Real.log x-Real.log y)/2)^2*t^2 := by ring
      _ ≤ 1/4*t^2 := mul_le_mul_of_nonneg_right this (sq_nonneg t)
      _ = t^2/4 := by ring
  have := mul_le_mul_of_nonneg_left p t0.le
  have : c = -(t*(Real.log x+Real.log y))/2 := by ring
  nlinarith

/-! ### Means of negative powers -/

open Classical in
/-- L_{j+1+k}^{−t} on the event L_{j+1} ≥ m. -/
noncomputable def Fk (V : List Bool) (t : ℝ) (m j k : ℕ) (s : R) : ℝ :=
  if m ≤ Le V s (j+1) then (Le V s (j+1+k):ℝ)^(-t) else 0

section
variable {V : List Bool} {t : ℝ} {m j : ℕ}

lemma Fk_nonneg (k : ℕ) (s : R) : 0 ≤ Fk V t m j k s := by
  unfold Fk; split_ifs
  · positivity
  · exact le_rfl

lemma Fk_le (hV : V ≠ []) (t0 : 0 < t) (k : ℕ) (s : R) : Fk V t m j k s ≤ 1 := by
  unfold Fk; split_ifs
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Le_pos hV s _) (by linarith)
  · exact zero_le_one

lemma measurable_Fk (k : ℕ) : Measurable (Fk V t m j k) := by
  classical
  exact Measurable.ite (measurableSet_le measurable_const (measurable_Le V _))
    ((measurable_from_top (f := fun n : ℕ => (n:ℝ)^(-t))).comp (measurable_Le V _)) measurable_const

lemma int_Fk (hV : V ≠ []) (t0 : 0 < t) (k : ℕ) : Integrable (Fk V t m j k) fm :=
  Integrable.of_bound (measurable_Fk k).aestronglyMeasurable 1 (.of_forall fun s => by
    rw [Real.norm_of_nonneg (Fk_nonneg k s)]; exact Fk_le hV t0 k s)

lemma Fk_step {e : ℝ} (hV : V ≠ []) (sm : DB.Smooth V) (e0 : 0 < e) (e1 : e < 3/2) (t0 : 0 < t)
    (hm : ∀ u : List Bool, DB.Smooth u → m ≤ u.length → |(valsum u:ℝ)-3/2*u.length| ≤ e*u.length) (k : ℕ) (s : R) :
    Fk V t m j (k+1) s+Fk V t m j (k+1) (fl (j+k) s) ≤
      2*Real.exp (-t*(Real.log (9/4-e^2)/2-t/8))*Fk V t m j k s := by
  have a : Le V (fl (j+k) s) (j+1) = Le V s (j+1) := (Le_agr V (by omega) (fl_agr (j+k) s)).symm
  unfold Fk
  rw [a]
  split_ifs with c
  · have f := Le_flip V (j+k) s
    have b : m ≤ (Wr V s (j+k+1)).length := c.trans (Le_mono V s (by omega))
    have q := hm _ (DZ.smooth_Wf _ sm) b
    have l1 := length_le_valsum (Wr V s (j+k+1))
    have l2 := valsum_le (Wr V s (j+k+1))
    rw [show j+1+(k+1) = j+k+2 by ring,show j+1+k = j+k+1 by ring]
    have g : Le V s (j+k+2) = valsum (Wr V s (j+k+1)) := Le_succ _ _ _
    refine pair_step (e := e) (by exact_mod_cast Le_pos hV s _) (by exact_mod_cast f) ?_ ?_ ?_ e1 e0 t0
    · rw [g]; exact q
    · rw [g]; exact_mod_cast l1
    · rw [g]; exact_mod_cast l2
  · simp

lemma Fk_mean {e : ℝ} (hV : V ≠ []) (sm : DB.Smooth V) (e0 : 0 < e) (e1 : e < 3/2) (t0 : 0 < t)
    (hm : ∀ u : List Bool, DB.Smooth u → m ≤ u.length → |(valsum u:ℝ)-3/2*u.length| ≤ e*u.length) (k : ℕ) :
    ∫ s, Fk V t m j k s ∂fm ≤ Real.exp (-t*(Real.log (9/4-e^2)/2-t/8))^k := by
  induction k with
  | zero =>
    refine (integral_mono (int_Fk hV t0 0) (integrable_const 1) fun s => Fk_le hV t0 0 s).trans_eq ?_
    simp
  | succ k ih =>
    have mp := flp_mp (j+k)
    have i := int_Fk (m := m) (j := j) hV t0 (k+1)
    have i' : Integrable (fun s => Fk V t m j (k+1) (fl (j+k) s)) fm := mp.integrable_comp_of_integrable i
    have x : ∫ s, Fk V t m j (k+1) (fl (j+k) s) ∂fm = ∫ s, Fk V t m j (k+1) s ∂fm := by
      conv_rhs => rw [← mp.map_eq]
      exact (integral_map mp.measurable.aemeasurable (measurable_Fk _).aestronglyMeasurable).symm
    have b := integral_mono (i.add i') ((int_Fk (m := m) (j := j) hV t0 k).const_mul _)
      fun s => Fk_step hV sm e0 e1 t0 hm k s
    rw [integral_const_mul] at b
    have b' : ∫ s, Fk V t m j (k+1) s ∂fm+∫ s, Fk V t m j (k+1) (fl (j+k) s) ∂fm ≤ _ :=
      (integral_add i i').symm.trans_le b
    rw [x] at b'
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left ih (Real.exp_nonneg (-t*(Real.log (9/4-e^2)/2-t/8)))
    linarith

end

/-! ### Sums of means -/

lemma ae_summable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ} (m : ∀ n, Measurable (f n))
    (i : ∀ n, Integrable (f n) μ) (f0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x) (s : Summable fun n => ∫ x, f n x ∂μ) :
    ∀ᵐ x ∂μ, Summable fun n => f n x := by
  have g : ∫⁻ x, ∑' n, ENNReal.ofReal (f n x) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun n => (m n).ennreal_ofReal.aemeasurable]
    have e (n : ℕ) : ∫⁻ x, ENNReal.ofReal (f n x) ∂μ = ENNReal.ofReal (∫ x, f n x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (i n) (f0 n)).symm
    simp only [e]
    exact s.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (.tsum fun n => (m n).ennreal_ofReal) g,ae_all_iff.2 f0] with x a b
  have a := ENNReal.summable_toReal a.ne
  exact a.congr fun n => ENNReal.toReal_ofReal (b n)

/-! ### Growth without bound -/

lemma fm_single (v : R) : fm {v} = 0 := by
  have t : Tendsto (fun n : ℕ => ENNReal.ofReal ((1/2)^n)) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num))
    rwa [ENNReal.ofReal_zero] at this
  refine le_antisymm (ge_of_tendsto' t fun n => ?_) bot_le
  rw [← DZ.Ray.fm_Cy n v]
  exact measure_mono (singleton_subset_iff.2 (DZ.Ray.mem_Cy.2 DZ.Ray.Agr.rfl'))

/-- Almost every sequence of fair letters contains 2 infinitely often. -/
lemma often_two : ∀ᵐ s ∂fm, ∀ M : ℕ, ∃ m ≥ M, s m = true := by
  refine ae_all_iff.2 fun M => ?_
  have c : (range fun v : St M => ex v).Countable := countable_range _
  have z : fm (range fun v : St M => ex v) = 0 := by
    rw [← biUnion_of_singleton (range fun v : St M => ex v)]
    exact (measure_biUnion_null_iff c).2 fun v _ => fm_single v
  refine measure_mono_null (fun s hs => ?_) z
  have hs : ¬ ∃ m ≥ M, s m = true := hs
  push Not at hs
  refine ⟨rs M s,funext fun k => ?_⟩
  by_cases h : k < M
  · exact (rs_agr.1 (rs_ex (rs M s))) k h
  · have : s k = false := by simpa using hs k (by omega)
    rw [this]; exact dite_eq_right h

lemma E_true {V : List Bool} (h : V ≠ []) : true ∈ E true V := by
  cases V with
  | nil => exact absurd rfl h
  | cons a w => cases a <;> simp [E,val]

/-- **Under fair letters the length tends to infinity.** -/
theorem fair_unbounded {V : List Bool} (hV : V ≠ []) : ∀ᵐ s ∂fm, ∀ n, ∃ j, n ≤ Le V s j := by
  filter_upwards [often_two] with s hs n
  induction n with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨m,mj,hm⟩ := hs j
    refine ⟨m+2,?_⟩
    by_contra c
    have a := Le_mono V s mj
    have b : Le V s m ≤ Le V s (m+1) := Le_mono V s (Nat.le_succ m)
    have d : Le V s (m+1) ≤ Le V s (m+2) := Le_mono V s (Nat.le_succ (m+1))
    have e : valsum (Wr V s (m+1)) = (Wr V s (m+1)).length := by
      rw [← Le_succ]; change Le V s (m+2) = Le V s (m+1)
      omega
    have w := sum_eq_len e
    have q : true ∈ Wr V s (m+1) := by rw [Wr_succ,hm]; exact E_true (Wr_ne hV s m)
    rw [w] at q
    exact absurd (List.eq_of_mem_replicate q) (by simp)

/-! ### The growth rate -/

/-- **Growth**: if A² < 9/4 − 0.0234², then under fair letters the length is almost surely larger than A^h for all
large h. -/
theorem fair_growth {V : List Bool} (hV : V ≠ []) (sm : DB.Smooth V) {A : ℝ} (A1 : 1 < A)
    (hA : A^2 < 9/4-(234/10000)^2) : ∀ᵐ s ∂fm, ∀ᶠ h : ℕ in atTop, A^h < Le V s h := by
  obtain ⟨e,e2,he⟩ : ∃ e : ℝ, 234/10000 < e ∧ e^2 < 9/4-A^2 := by
    have c : Tendsto (fun e : ℝ => e^2) (𝓝[>] (234/10000)) (𝓝 ((234/10000)^2)) :=
      ((continuous_pow 2).tendsto _).mono_left nhdsWithin_le_nhds
    obtain ⟨e,a,b⟩ := ((c.eventually_lt_const (show (234/10000:ℝ)^2 < 9/4-A^2 by linarith)).and self_mem_nhdsWithin).exists
    exact ⟨e,b,a⟩
  have e0 : 0 < e := by linarith
  have e1 : e < 3/2 := by nlinarith
  obtain ⟨m,hm⟩ := letters e2
  have A0 : 0 < A := by linarith
  set l := Real.log (9/4-e^2)
  have lA : 2*Real.log A < l := by
    rw [show 2*Real.log A = Real.log (A^2) by rw [Real.log_pow]; norm_num]
    exact Real.log_lt_log (by positivity) (by linarith)
  set t := l/2-Real.log A
  have t0 : 0 < t := by simp only [t]; linarith
  set c := Real.exp (-t*(l/2-t/8))
  have c1 : A^t*c < 1 := by
    rw [Real.rpow_def_of_pos A0,← Real.exp_add,Real.exp_lt_one_iff]
    have : Real.log A = l/2-t := by simp only [t]; ring
    rw [this]; nlinarith
  have c0 : 0 ≤ A^t*c := by positivity
  have sums (j : ℕ) : ∀ᵐ s ∂fm, Summable fun k : ℕ => (A^t)^k*Fk V t m j k s := by
    refine ae_summable (fun k => (measurable_Fk k).const_mul _) (fun k => (int_Fk hV t0 k).const_mul _)
      (fun k => .of_forall fun s => mul_nonneg (by positivity) (Fk_nonneg k s)) ?_
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun s => mul_nonneg (by positivity) (Fk_nonneg k s))
      (fun k => ?_) (summable_geometric_of_lt_one c0 c1)
    rw [integral_const_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left (Fk_mean hV sm e0 e1 t0 hm k) (by positivity)
  filter_upwards [ae_all_iff.2 sums,fair_unbounded hV] with s hs hu
  obtain ⟨j,hj⟩ := hu m
  have hj := hj.trans (Le_mono V s (Nat.le_succ j))
  have z := ((hs j).tendsto_atTop_zero.const_mul ((A^t)^(j+1)))
  rw [mul_zero] at z
  obtain ⟨K,hK⟩ := eventually_atTop.1 (z.eventually_lt_const zero_lt_one)
  refine eventually_atTop.2 ⟨j+1+K,fun h hh => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ h by omega)
  have q := hK k (by omega)
  have L0 : (0:ℝ) < Le V s (j+1+k) := by exact_mod_cast Le_pos hV s _
  rw [Fk,ite_eq_left hj,← mul_assoc,← pow_add,Real.rpow_neg L0.le,← div_eq_mul_inv,div_lt_one (by positivity),
    ← Real.rpow_natCast,← Real.rpow_mul A0.le,mul_comm t,Real.rpow_mul A0.le,Real.rpow_natCast] at q
  exact (Real.rpow_lt_rpow_iff (by positivity) L0.le t0).1 q

end Kol.Hd
