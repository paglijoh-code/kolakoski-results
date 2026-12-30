import CpRule

/-! two-copies: the share of the later copies with a given label, along almost every sequence. -/
namespace Kol.Cp
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
variable {c : (ℤ → Bool) → List Bool} {x y : ℤ → Bool} {η : Law} {p : Bool → Bool}

/-! ### From sites to copies -/
lemma sum_nth {q : ℕ → Prop} [DecidablePred q] (hq : (Set.ofPred q).Infinite) (f : ℕ → ℝ) (K : ℕ) :
    ∑ j ∈ Finset.range (Nat.nth q K), (if q j then f j else 0) =
      ∑ k ∈ Finset.range K, f (Nat.nth q k) := by
  rw [← Finset.sum_filter]
  induction K with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_filter,Finset.mem_range,Nat.nth_zero] at hj
    exact absurd (Nat.sInf_le (s := Set.ofPred q) hj.2) (not_le.2 hj.1)
  | succ K ih =>
    rw [Nat.filter_range_nth_eq_insert_of_infinite hq,Finset.sum_insert (by simp),ih,
      Finset.sum_range_succ,add_comm]

/-- Averages over sites give averages over copies. -/
theorem copies_avg (h : Rc c x) {f : ℕ → ℝ} {d e : ℝ} (he : e ≠ 0)
    (hd : Tendsto (fun J : ℕ => (∑ j ∈ Finset.range J, if c (zsh j x) = c x then f j else 0)/(J:ℝ))
      atTop (𝓝 d))
    (hN : Tendsto (fun J : ℕ => (∑ j ∈ Finset.range J, if c (zsh j x) = c x then (1:ℝ) else 0)/(J:ℝ))
      atTop (𝓝 e)) :
    Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, f (tm c k x))/(K:ℝ)) atTop (𝓝 (d/e)) := by
  have t : Tendsto (fun k => tm c k x) atTop atTop := (tm_mono h).tendsto_atTop
  refine ((hd.comp t).div (hN.comp t) he).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have p : 0 < tm c K x := by
    have := tm_mono h hK
    change tm c 0 x < tm c K x at this
    rwa [tm_zero] at this
  have a := sum_nth (q := fun j : ℕ => c (zsh j x) = c x) h f K
  have b := sum_nth (q := fun j : ℕ => c (zsh j x) = c x) h (fun _ => 1) K
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at b
  have a' : ∑ j ∈ Finset.range (tm c K x), (if c (zsh j x) = c x then f j else 0) =
    ∑ k ∈ Finset.range K, f (tm c k x) := a
  have b' : ∑ j ∈ Finset.range (tm c K x), (if c (zsh j x) = c x then (1:ℝ) else 0) = K := b
  simp only [Function.comp_apply,Pi.div_apply]
  rw [a',b']
  have : (tm c K x:ℝ) ≠ 0 := Nat.cast_ne_zero.2 p.ne'
  field_simp

/-! ### The averages over sites -/
lemma sg_xor (a b : Bool) : FL.sg (a ^^ b) = FL.sg a*FL.sg b := by
  cases a <;> cases b <;> simp [FL.sg]
lemma sg_sq (a : Bool) : FL.sg a*FL.sg a = 1 := by cases a <;> simp [FL.sg]
lemma sg_abs (a : Bool) : |FL.sg a| = 1 := by cases a <;> simp [FL.sg]

lemma iter_avg (f : (ℤ → Bool) → ℝ) (J : ℕ) (x : ℤ → Bool) :
    birkhoffAverage ℝ (zsh 1) f J x = (∑ j ∈ Finset.range J, f (zsh j x))/(J:ℝ) := by
  rw [birkhoffAverage,birkhoffSum,smul_eq_mul,inv_mul_eq_div]
  simp only [zsh_one_iterate]

lemma tw_iter (n : ℕ) (x : ℤ → Bool) :
    (Tw fun y => p (y 0))^[n] (x,false) = (zsh n x,lb p n x) := by
  induction n with
  | zero => simp [lb]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Tw]
    refine Prod.ext ?_ ?_
    · change zsh 1 (zsh n x) = _
      rw [zsh_zsh,Nat.cast_succ,add_comm]
    · change (p (zsh n x 0) ^^ lb p n x) = _
      rw [lb,zsh_apply,zero_add]

lemma ae_pos (c : (ℤ → Bool) → List Bool) (h : η ∈ MX) : ∀ᵐ x ∂η, η.real {y | c y = c x} ≠ 0 := by
  have := MX.prob h
  have : ∀ᵐ x ∂η, ∀ w, η.real {y | c y = w} = 0 → c x ≠ w := ae_all_iff.2 fun w => by
    by_cases z : η.real {y | c y = w} = 0
    · have z' := (measureReal_eq_zero_iff).1 z
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 z'] with x a _ using a
    · exact .of_forall fun x a => absurd a z
  filter_upwards [this] with x a z using a _ z rfl

lemma freq_word (hc : Cl c) (g : Gd η) : ∀ᵐ x ∂η, Tendsto (fun J : ℕ =>
    (∑ j ∈ Finset.range J, if c (zsh j x) = c x then (1:ℝ) else 0)/(J:ℝ)) atTop
      (𝓝 (η.real {y | c y = c x})) := by
  have := MX.prob g.1
  have a : ∀ᵐ x ∂η, ∀ w, Tendsto (fun J : ℕ =>
      birkhoffAverage ℝ (zsh 1) ({y | c y = w}.indicator fun _ => (1:ℝ)) J x) atTop
      (𝓝 (η.real {y | c y = w})) := ae_all_iff.2 fun w => by
    have := g.2.ae_tendsto_birkhoffAverage ((integrable_const (1:ℝ)).indicator (hc w))
    rwa [integral_indicator_const _ (hc w),smul_eq_mul,mul_one] at this
  filter_upwards [a] with x a
  refine (a (c x)).congr fun J => ?_
  rw [iter_avg]
  simp only [Set.indicator_apply,Set.mem_ofPred_eq]

/-- Without a rule the signs cancel. -/
lemma signs_free (hc : Cl c) (g : Gd η) (n : ¬ Rl p η) : ∀ᵐ x ∂η, Tendsto (fun J : ℕ =>
    (∑ j ∈ Finset.range J, if c (zsh j x) = c x then FL.sg (lb p j x) else 0)/(J:ℝ)) atTop (𝓝 0) := by
  have := MX.prob g.1
  have mp : Measurable fun y : ℤ → Bool => p (y 0) := (measurable_of_countable p).comp (meas_at 0)
  have er := tw_ergodic mp g.2 n
  have mT : Measurable (Tw fun y : ℤ → Bool => p (y 0)) := er.toMeasurePreserving.measurable
  have a : ∀ w, ∀ᵐ x ∂η, Tendsto (fun J : ℕ =>
      birkhoffAverage ℝ (Tw fun y : ℤ → Bool => p (y 0)) (tst {y | c y = w}) J (x,false)) atTop
      (𝓝 0) := fun w => by
    have hi : Integrable (tst {y | c y = w}) (η.prod coin) :=
      .of_bound (measurable_tst (hc w)).aestronglyMeasurable 1 (.of_forall (tst_le _))
    have b := er.ae_tendsto_birkhoffAverage hi
    have z : ∫ q, tst {y | c y = w} q ∂η.prod coin = 0 := by
      rw [integral_prod _ hi]
      have : ∀ y, ∫ s, tst {y | c y = w} (y,s) ∂coin = 0 := fun y => by
        rw [coin_int]; simp [tst,FL.sg]
      simp [this]
    rw [z] at b
    have u (J : ℕ) : Measurable (birkhoffAverage ℝ (Tw fun y : ℤ → Bool => p (y 0))
        (tst {y | c y = w}) J) := MeasureTheory.measurable_birkhoffAverage mT (measurable_tst (hc w)) J
    have m := measurableSet_tendsto (l := atTop) (𝓝 (0:ℝ)) u
    have d := (null_iff m.compl).1 b
    exact d.mono fun y a => not_not.1 (a false)
  filter_upwards [ae_all_iff.2 a] with x a
  refine (a (c x)).congr fun J => ?_
  rw [birkhoffAverage,birkhoffSum,smul_eq_mul,inv_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tw_iter,tst]
  by_cases h : c (zsh j x) = c x
  · rw [ite_eq_left h,Set.indicator_of_mem (by exact h)]; simp
  · rw [ite_eq_right h,Set.indicator_of_notMem (by exact h),mul_zero]

/-- The signed mass of the rule on the word w. -/
noncomputable def sm (c : (ℤ → Bool) → List Bool) (η : Law) (g : (ℤ → Bool) → Bool)
    (w : List Bool) : ℝ := ∫ y in {y | c y = w}, FL.sg (g y) ∂η

/-- With a rule the signs are those of the rule. -/
lemma signs_rule (hc : Cl c) (g : Gd η) {r : (ℤ → Bool) → Bool} (hr : Measurable r)
    (e : ∀ᵐ y ∂η, r (zsh 1 y) = (p (y 0) ^^ r y)) : ∀ᵐ x ∂η, Tendsto (fun J : ℕ =>
    (∑ j ∈ Finset.range J, if c (zsh j x) = c x then FL.sg (lb p j x) else 0)/(J:ℝ)) atTop
      (𝓝 (FL.sg (r x)*sm c η r (c x))) := by
  have := MX.prob g.1
  have a : ∀ᵐ x ∂η, ∀ w, Tendsto (fun J : ℕ =>
      birkhoffAverage ℝ (zsh 1) ({y | c y = w}.indicator fun y => FL.sg (r y)) J x) atTop
      (𝓝 (sm c η r w)) := ae_all_iff.2 fun w => by
    have i : Integrable (fun y => FL.sg (r y)) η :=
      .of_bound (measurable_sg.comp hr).aestronglyMeasurable 1
        (.of_forall fun y => (sg_abs _).le)
    have := g.2.ae_tendsto_birkhoffAverage (i.indicator (hc w))
    rwa [integral_indicator (hc w)] at this
  filter_upwards [a,rule_all g.1 e] with x a al
  refine ((a (c x)).const_mul (FL.sg (r x))).congr fun J => ?_
  rw [iter_avg,mul_div_assoc',Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : c (zsh j x) = c x
  · rw [ite_eq_left h,Set.indicator_of_mem (by exact h),al,sg_xor]
    linear_combination FL.sg (lb p j x)*sg_sq (r x)
  · rw [ite_eq_right h,Set.indicator_of_notMem (by exact h),mul_zero]

/-! ### The averages over copies -/
/-- The mean sign of the labels of the first K copies. -/
noncomputable def ms (p : Bool → Bool) (c : (ℤ → Bool) → List Bool) (K : ℕ) (x : ℤ → Bool) : ℝ :=
  (∑ k ∈ Finset.range K, FL.sg (lb p (tm c k x) x))/(K:ℝ)

theorem ms_free (hc : Cl c) (g : Gd η) (n : ¬ Rl p η) :
    ∀ᵐ x ∂η, Tendsto (fun K => ms p c K x) atTop (𝓝 0) := by
  filter_upwards [ae_rc hc g.1,ae_pos c g.1,freq_word hc g,signs_free hc g n] with x a b d e
  have := copies_avg a b e d
  rwa [zero_div] at this

theorem ms_rule (hc : Cl c) (g : Gd η) {r : (ℤ → Bool) → Bool} (hr : Measurable r)
    (e : ∀ᵐ y ∂η, r (zsh 1 y) = (p (y 0) ^^ r y)) :
    ∀ᵐ x ∂η, Tendsto (fun K => ms p c K x) atTop
      (𝓝 (FL.sg (r x)*sm c η r (c x)/η.real {y | c y = c x})) := by
  have s := signs_rule hc g hr e
  filter_upwards [ae_rc hc g.1,ae_pos c g.1,freq_word hc g,s] with x a b d s
  exact copies_avg (f := fun j => FL.sg (lb p j x)) a b s d

/-- The share of the copies with a given label has a limit along almost every sequence. -/
theorem ms_lim (p : Bool → Bool) (hc : Cl c) (g : Gd η) : ∃ D : (ℤ → Bool) → ℝ,
    (∀ᵐ x ∂η, Tendsto (fun K => ms p c K x) atTop (𝓝 (D x))) ∧ (¬ Rl p η → ∀ x, D x = 0) := by
  by_cases n : Rl p η
  · obtain ⟨r,hr,e⟩ := n
    exact ⟨_,ms_rule hc g hr e,fun n => absurd ⟨r,hr,e⟩ n⟩
  · exact ⟨fun _ => 0,ms_free hc g n,fun _ _ => rfl⟩
end Kol.Cp
