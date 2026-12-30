import CpShare

/-! two-copies, Theorem 1: ergodicity of ν read off from the parity of the place of a later copy. -/
namespace Kol.Cp
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
variable {c : (ℤ → Bool) → List Bool} {x y : ℤ → Bool} {η : Law} {p : Bool → Bool}

/-- The k-th later copy has label 1. For `pI` this says that its place is odd. -/
def Od (p : Bool → Bool) (c : (ℤ → Bool) → List Bool) (k : ℕ) : Set (ℤ → Bool) :=
  {x | lb p (tm c k x) x = true}

lemma od_index (c : (ℤ → Bool) → List Bool) (k : ℕ) : Od pI c k = {x | Odd (tm c k x)} := by
  ext x
  change lb pI _ x = true ↔ Odd _
  rw [lb_index,← Nat.not_even_iff_odd,Nat.even_iff,Nat.mod_two_of_bodd]
  cases (tm c k x).bodd <;> simp

lemma meas_at_tm {f : ℕ → (ℤ → Bool) → Bool} (hf : ∀ n, Measurable (f n)) {t : (ℤ → Bool) → ℕ}
    (ht : Measurable t) : Measurable fun x => f (t x) x := by
  intro B hB
  have : (fun x => f (t x) x) ⁻¹' B = ⋃ m : ℕ, t ⁻¹' {m} ∩ f m ⁻¹' B := by ext x; simp
  rw [this]
  exact .iUnion fun m => (ht (measurableSet_singleton m)).inter (hf m hB)

lemma meas_od (p : Bool → Bool) (hc : Cl c) (k : ℕ) : MeasurableSet (Od p c k) :=
  meas_at_tm (meas_lb p) (measurable_tm hc k) (measurableSet_singleton true)

/-! ### Averages over the components of ν -/
lemma nice_real {E : Set (ℤ → Bool)} (hE : MeasurableSet E) : Nice fun η => η.real E :=
  ⟨(Measure.measurable_coe hE).ennreal_toReal,1,fun η h => by
    have := MX.prob h.1
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one⟩

lemma nu_ex {E : Set (ℤ → Bool)} (hE : MeasurableSet E) : nu.real E = Ex fun η => η.real E := by
  have e : nu E = ∫⁻ ω, Kp ω E ∂nu := by
    conv_lhs => rw [← bind_cK (μ := nu)]
    exact Measure.bind_apply hE (cK nu).aemeasurable
  rw [Measure.real,e,Ex]
  refine (integral_toReal ?_ ?_).symm
  · exact ((Measure.measurable_coe hE).comp measurable_Kp).aemeasurable
  · filter_upwards [kp_good] with ω g
    have := MX.prob g.1
    exact measure_lt_top _ _

lemma nice_sum {ι : Type*} (s : Finset ι) {f : ι → Law → ℝ} (h : ∀ i, Nice (f i)) :
    Nice (fun η => ∑ i ∈ s, f i η) ∧ Ex (fun η => ∑ i ∈ s, f i η) = ∑ i ∈ s, Ex (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨Nice.con 0,ex_con 0⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ⟨(h a).add ih.1,by rw [ex_add (h a) ih.1,ih.2]⟩

/-- Dominated convergence over the components. -/
lemma ex_lim {f : ℕ → Law → ℝ} {g : Law → ℝ} (hf : ∀ n, Measurable (f n)) {C : ℝ}
    (b : ∀ n η, Gd η → |f n η| ≤ C)
    (l : ∀ᵐ ω ∂nu, Tendsto (fun n => f n (Kp ω)) atTop (𝓝 (g (Kp ω)))) :
    Tendsto (fun n => Ex (f n)) atTop (𝓝 (Ex g)) :=
  tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => ((hf n).comp measurable_Kp).aestronglyMeasurable) (integrable_const _)
    (fun n => kp_good.mono fun _ g => b n _ g) l

/-! ### The mean over the first K copies -/
/-- The mean of the probabilities that the k-th copy has label 1, k < K. -/
noncomputable def Am (p : Bool → Bool) (c : (ℤ → Bool) → List Bool) (K : ℕ) (η : Law) : ℝ :=
  (∑ k ∈ Finset.range K, η.real (Od p c k))/(K:ℝ)

lemma am_bounds (g : Gd η) (K : ℕ) : 0 ≤ Am p c K η ∧ Am p c K η ≤ 1 := by
  have := MX.prob g.1
  have h : ∑ k ∈ Finset.range K, η.real (Od p c k) ≤ K :=
    (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => measureReal_le_one).trans (by simp)
  exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ => measureReal_nonneg) (Nat.cast_nonneg _),
    div_le_one_of_le₀ h (Nat.cast_nonneg _)⟩

lemma am_nice (hc : Cl c) (K : ℕ) : Nice (Am p c K) := by
  obtain ⟨a,-⟩ := nice_sum (Finset.range K) fun k => nice_real (meas_od p hc k)
  exact ⟨a.1.div_const _,1,fun η g => by
    rw [abs_of_nonneg (am_bounds g K).1]; exact (am_bounds g K).2⟩

lemma am_nu (hc : Cl c) (K : ℕ) : Am p c K nu = Ex (Am p c K) := by
  have b := (nice_sum (Finset.range K) fun k => nice_real (meas_od p hc k)).2
  have : Ex (Am p c K) = Ex (fun η => ((K:ℝ))⁻¹*∑ k ∈ Finset.range K, η.real (Od p c k)) := by
    congr 1; funext η; rw [Am,div_eq_inv_mul]
  rw [this,ex_mulc,b,Am,div_eq_inv_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => nu_ex (meas_od p hc k)

lemma measurable_ms (hc : Cl c) (K : ℕ) : Measurable (ms p c K) :=
  (Finset.measurable_fun_sum _ fun k _ =>
    measurable_sg.comp (meas_at_tm (meas_lb p) (measurable_tm hc k))).div_const _

lemma ms_abs (K : ℕ) (x : ℤ → Bool) : |ms p c K x| ≤ 1 := by
  rw [ms,abs_div,Nat.abs_cast]
  refine div_le_one_of_le₀ ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  simp [sg_abs]

lemma ms_int_mx (hc : Cl c) (h : η ∈ MX) {K : ℕ} (hK : 0 < K) :
    ∫ x, ms p c K x ∂η = 1-2*Am p c K η := by
  have := MX.prob h
  have e k : ∫ x, FL.sg (lb p (tm c k x) x) ∂η = 1-2*η.real (Od p c k) := by
    have : (fun x => FL.sg (lb p (tm c k x) x)) =
        fun x => 1-2*(Od p c k).indicator (fun _ => (1:ℝ)) x := by
      funext x
      by_cases h : lb p (tm c k x) x = true
      · rw [Set.indicator_of_mem (by exact h),h]; norm_num [FL.sg]
      · have h' : lb p (tm c k x) x = false := by simpa using h
        rw [Set.indicator_of_notMem (by exact h),h']; norm_num [FL.sg]
    have j : Integrable (fun x => 2*(Od p c k).indicator (fun _ => (1:ℝ)) x) η :=
      ((integrable_const (1:ℝ)).indicator (meas_od p hc k)).const_mul 2
    rw [this,integral_sub (integrable_const (1:ℝ)) j,integral_const_mul,
      integral_indicator_const (1:ℝ) (meas_od p hc k)]
    simp
  have K0 : (K:ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have i k : Integrable (fun x => FL.sg (lb p (tm c k x) x)) η :=
    .of_bound (measurable_sg.comp (meas_at_tm (meas_lb p) (measurable_tm hc k))).aestronglyMeasurable
      1 (.of_forall fun x => (sg_abs _).le)
  simp only [ms]
  rw [integral_div,integral_finsetSum _ fun k _ => i k,Finset.sum_congr rfl fun k _ => e k,
    Finset.sum_sub_distrib,← Finset.mul_sum,Am]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  field_simp

lemma ms_int (hc : Cl c) (g : Gd η) {K : ℕ} (hK : 0 < K) :
    ∫ x, ms p c K x ∂η = 1-2*Am p c K η := ms_int_mx hc g.1 hK

/-- The limit of the means. -/
noncomputable def Qs (p : Bool → Bool) (c : (ℤ → Bool) → List Bool) (η : Law) : ℝ :=
  limsup (fun K => Am p c K η) atTop

theorem am_lim (hc : Cl c) (g : Gd η) :
    Tendsto (fun K => Am p c K η) atTop (𝓝 (Qs p c η)) ∧ (¬ Rl p η → Qs p c η = 1/2) := by
  have := MX.prob g.1
  obtain ⟨D,h,z⟩ := ms_lim p hc g
  have a := tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun K => (measurable_ms (p := p) hc K).aestronglyMeasurable (μ := η)) (integrable_const _)
    (fun K => .of_forall (ms_abs K)) h
  have b : Tendsto (fun K => Am p c K η) atTop (𝓝 ((1-∫ x, D x ∂η)/2)) := by
    refine ((a.const_sub 1).div_const 2).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    rw [ms_int hc g hK]; ring
  have e : Qs p c η = (1-∫ x, D x ∂η)/2 := b.limsup_eq
  refine ⟨e ▸ b,fun n => ?_⟩
  rw [e]
  simp [z n]

lemma qs_bounds (hc : Cl c) (g : Gd η) : 0 ≤ Qs p c η ∧ Qs p c η ≤ 1 :=
  ⟨ge_of_tendsto' (am_lim hc g).1 fun K => (am_bounds g K).1,
    le_of_tendsto' (am_lim hc g).1 fun K => (am_bounds g K).2⟩

lemma qs_nice (hc : Cl c) : Nice (Qs p c) :=
  ⟨.limsup fun K => (am_nice hc K).1,1,fun η g => by
    rw [abs_of_nonneg (qs_bounds hc g).1]; exact (qs_bounds hc g).2⟩

/-- **o**: the limit of the mean over the later copies of the probability of label 1. -/
noncomputable def oo (p : Bool → Bool) (c : (ℤ → Bool) → List Bool) : ℝ := Ex (Qs p c)

lemma am_oo (hc : Cl c) : Tendsto (fun K => Am p c K nu) atTop (𝓝 (oo p c)) := by
  simp only [am_nu hc]
  exact ex_lim (fun K => (am_nice hc K).1) (C := 1) (fun K η g => by
    rw [abs_of_nonneg (am_bounds g K).1]; exact (am_bounds g K).2)
    (kp_good.mono fun ω g => (am_lim hc g).1)

lemma mean_shift {s : ℕ → ℝ} (h0 : s 0 = 0) {L : ℝ}
    (h : Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, s k)/(K:ℝ)) atTop (𝓝 L)) :
    Tendsto (fun K : ℕ => (∑ k ∈ Finset.Icc 1 K, s k)/(K:ℝ)) atTop (𝓝 L) := by
  have a := ((tendsto_add_atTop_iff_nat 1).2 h).mul
    ((tendsto_const_nhds (x := (1:ℝ))).add tendsto_one_div_atTop_nhds_zero_nat)
  rw [add_zero,mul_one] at a
  refine a.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have K0 : (K:ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have : ∑ k ∈ Finset.range (K+1), s k = ∑ k ∈ Finset.Icc 1 K, s k := by
    rw [Finset.sum_range_succ',h0,add_zero,Finset.range_eq_Ico,Finset.sum_Ico_add' s 0 K 1]
    rfl
  rw [this,Nat.cast_succ]
  field_simp

lemma od_zero (p : Bool → Bool) (c : (ℤ → Bool) → List Bool) : Od p c 0 = ∅ := by
  ext x; simp [Od,tm_zero,lb]

/-- **Theorem 1, the mean exists.** -/
theorem mean_exists (hc : Cl c) : Tendsto (fun K : ℕ =>
    (∑ k ∈ Finset.Icc 1 K, nu.real (Od p c k))/(K:ℝ)) atTop (𝓝 (oo p c)) :=
  mean_shift (by rw [od_zero,measureReal_empty]) (am_oo hc)

/-- **Theorem 1 (a).** If ν is ergodic, the limit is 1/2 for every word map. -/
theorem one_a (he : Ergodic (zsh 1) nu) (hc : Cl c) (hp : ¬ Rl p nu) : oo p c = 1/2 := by
  have g : Gd nu := ⟨nu_mem,he⟩
  rw [← (am_lim hc g).2 hp]
  exact tendsto_nhds_unique (am_oo hc) (am_lim hc g).1

/-! ### Long words -/
/-- The words of the maps `c n` get long. -/
def Lo (c : ℕ → (ℤ → Bool) → List Bool) : Prop := ∀ N, ∀ᶠ n in atTop, Long (c n) univ N

lemma lo_pw : Lo pw := fun N => (eventually_ge_atTop N).mono fun _ h => long_pw h

/-- With a rule, the labels of any later copies tend to 0. The number of the copy may depend on
the word. -/
theorem rule_zero {c : ℕ → (ℤ → Bool) → List Bool} (hc : ∀ n, Cl (c n)) (hl : Lo c)
    (g : Gd η) (r : Rl p η) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ k : List Bool → ℕ,
      η.real {x | lb p (tm (c n) (k (c n x)) x) x = true} ≤ ε := by
  obtain ⟨N,h⟩ := lemma_a g.1 r (half_pos hε)
  filter_upwards [hl N] with n a k
  have b := h (c n) (hc n) univ a {k}
  simp only [Set.mem_univ,true_and,Finset.mem_singleton,exists_eq_left,Finset.card_singleton] at b
  refine b.trans_eq ?_
  push_cast; ring

/-- 1 at the components without a rule for p. -/
noncomputable def fr (p : Bool → Bool) : Law → ℝ :=
  (Cs fun y => p (y 0))ᶜ.indicator fun _ => 1

lemma meas_p (p : Bool → Bool) : Measurable fun y : ℤ → Bool => p (y 0) :=
  (measurable_of_countable p).comp (meas_at 0)
lemma nice_fr (p : Bool → Bool) : Nice (fr p) := nice_ind (meas_Cs (meas_p p)).compl
lemma fr_free (g : Gd η) (h : ¬ Rl p η) : fr p η = 1 :=
  Set.indicator_of_mem (fun a => h ((mem_Cs (meas_p p) g).1 a)) _
lemma fr_rule (g : Gd η) (h : Rl p η) : fr p η = 0 :=
  Set.indicator_of_notMem (fun a : _ ∈ (Cs _)ᶜ => a ((mem_Cs (meas_p p) g).2 h)) _

/-- Mass of the components without a rule for p. -/
noncomputable def fm (p : Bool → Bool) : ℝ := Ex (fr p)

theorem fm_bal (hn : ¬ Ergodic (zsh 1) nu) : fm pI = bal := by
  rw [bal_free hn,fm]
  refine ex_congr' ?_
  filter_upwards [kp_good,no_type0 hn] with ω g t
  rw [free_val g t]
  split_ifs with h
  · exact fr_rule g h
  · exact fr_free g h

/-- **Theorem 1 (b).** The limits for long words tend to half the mass without a rule. -/
theorem oo_lim {c : ℕ → (ℤ → Bool) → List Bool} (hc : ∀ n, Cl (c n)) (hl : Lo c) :
    Tendsto (fun n => oo p (c n)) atTop (𝓝 (fm p/2)) := by
  have e : fm p/2 = Ex fun η => (1/2)*fr p η := by rw [ex_mulc,fm]; ring
  rw [e]
  refine ex_lim (fun n => (qs_nice (hc n)).1) (C := 1) (fun n η g => by
    rw [abs_of_nonneg (qs_bounds (hc n) g).1]; exact (qs_bounds (hc n) g).2) ?_
  filter_upwards [kp_good] with ω g
  by_cases r : Rl p (Kp ω)
  · rw [fr_rule g r,mul_zero]
    refine Metric.tendsto_atTop'.2 fun ε hε => ?_
    obtain ⟨N,h⟩ := eventually_atTop.1 (rule_zero hc hl g r (half_pos hε))
    refine ⟨N,fun n hn => ?_⟩
    have b := qs_bounds (p := p) (hc n) g
    rw [Real.dist_eq,sub_zero,abs_of_nonneg b.1]
    refine (le_of_tendsto' (am_lim (hc n) g).1 fun K => ?_).trans_lt (half_lt_self hε)
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (half_pos hε).le ?_
    refine (Finset.sum_le_card_nsmul _ _ (ε/2) fun k _ => h n hn.le fun _ => k).trans_eq ?_
    rw [Finset.card_range,nsmul_eq_mul,mul_comm]
  · rw [fr_free g r,mul_one]
    exact tendsto_const_nhds.congr fun n => ((am_lim (hc n) g).2 r).symm

lemma oo_ge (hc : Cl c) : fm p/2 ≤ oo p c := by
  have e : fm p/2 = Ex fun η => (1/2)*fr p η := by rw [ex_mulc,fm]; ring
  rw [e]
  refine ex_mono ((Nice.con (1/2)).mul (nice_fr p)) (qs_nice hc) ?_
  filter_upwards [kp_good] with ω g
  by_cases r : Rl p (Kp ω)
  · rw [fr_rule g r,mul_zero]; exact (qs_bounds hc g).1
  · rw [fr_free g r,mul_one,(am_lim hc g).2 r]

/-- An event that tends to 0 on the components with a rule has at most the mass without a rule. -/
theorem event_le {E : ℕ → Set (ℤ → Bool)} (hE : ∀ n, MeasurableSet (E n))
    (h : ∀ η, Gd η → Rl p η → Tendsto (fun n => η.real (E n)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, nu.real (E n) ≤ fm p+ε := by
  have a : Tendsto (fun n => Ex fun η => (1-fr p η)*η.real (E n)) atTop (𝓝 (Ex fun _ => 0)) := by
    obtain ⟨m,-⟩ := (Nice.con 1).sub (nice_fr p)
    refine ex_lim (fun n => m.mul (nice_real (hE n)).1) (C := 1) (fun n η g => ?_) ?_
    · have := MX.prob g.1
      have b : η.real (E n) ≤ 1 := measureReal_le_one
      have b0 : 0 ≤ η.real (E n) := measureReal_nonneg
      by_cases r : Rl p η
      · rw [fr_rule g r,sub_zero,one_mul,abs_of_nonneg b0]; exact b
      · rw [fr_free g r]; simp
    · filter_upwards [kp_good] with ω g
      by_cases r : Rl p (Kp ω)
      · simpa only [fr_rule g r,sub_zero,one_mul] using h _ g r
      · simp only [fr_free g r,sub_self,zero_mul]; exact tendsto_const_nhds
  rw [ex_con] at a
  filter_upwards [a.eventually (gt_mem_nhds hε)] with n b
  rw [nu_ex (hE n)]
  have : Ex (fun η => η.real (E n)) ≤ Ex fun η => fr p η+(1-fr p η)*η.real (E n) := by
    have m := ((Nice.con 1).sub (nice_fr p)).mul (nice_real (hE n))
    refine ex_mono (nice_real (hE n)) ((nice_fr p).add m) ?_
    filter_upwards [kp_good] with ω g
    have := MX.prob g.1
    by_cases r : Rl p (Kp ω)
    · rw [fr_rule g r]; simp
    · rw [fr_free g r]; simp
  rw [ex_add (nice_fr p) (((Nice.con 1).sub (nice_fr p)).mul (nice_real (hE n)))] at this
  exact this.trans (by rw [fm]; linarith)

lemma meas_odk (p : Bool → Bool) (hc : Cl c) (k : List Bool → ℕ) :
    MeasurableSet {x | lb p (tm c (k (c x)) x) x = true} :=
  meas_at_tm (meas_lb p) (measurable_var hc k) (measurableSet_singleton true)

/-- **Theorem 1 (c).** For long words, every later copy has label 1 with probability at most the
mass without a rule, plus ε. The number of the copy may depend on the word. -/
theorem one_c {c : ℕ → (ℤ → Bool) → List Bool} (hc : ∀ n, Cl (c n)) (hl : Lo c) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ k : List Bool → ℕ,
      nu.real {x | lb p (tm (c n) (k (c n x)) x) x = true} ≤ fm p+ε := by
  classical
  let k (n : ℕ) : List Bool → ℕ := if h : ∃ k : List Bool → ℕ,
    fm p+ε < nu.real {x | lb p (tm (c n) (k (c n x)) x) x = true} then h.choose else fun _ => 0
  have a := event_le (p := p) (fun n => meas_odk p (hc n) (k n)) (fun η g r =>
    Metric.tendsto_atTop'.2 fun ε hε => by
      obtain ⟨N,h⟩ := eventually_atTop.1 (rule_zero hc hl g r (half_pos hε))
      refine ⟨N,fun n hn => ?_⟩
      rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
      exact (h n hn.le (k n)).trans_lt (half_lt_self hε)) hε
  filter_upwards [a] with n b
  by_contra! no
  have e : k n = no.choose := dite_eq_left no
  rw [e] at b
  exact not_lt.2 b no.choose_spec
end Kol.Cp
