import CpOne

/-! two-copies, Theorem 4: three copies and the labels in (ℤ/2)². -/
namespace Kol.Cp
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
variable {c : (ℤ → Bool) → List Bool} {x y : ℤ → Bool} {η : Law}

/-- The label of the place j: the parities of j and of the sum of the letters x₀, …, x_{j-1}. -/
def zl (j : ℕ) (x : ℤ → Bool) : Bool × Bool := (j.bodd,(ls j x).bodd)

lemma zl_lb (j : ℕ) (x : ℤ → Bool) : zl j x = (lb pI j x,lb pS j x) := by
  rw [zl,lb_index,lb_sum]
lemma zl_zero (x : ℤ → Bool) : zl 0 x = (false,false) := by simp [zl,ls]

/-- Three labels, the first one 0, are pairwise different. -/
def Df (a b : Bool × Bool) : Prop := (false,false) ≠ a ∧ (false,false) ≠ b ∧ a ≠ b
instance (a b : Bool × Bool) : Decidable (Df a b) := by unfold Df; infer_instance

/-- The labels at 0 and at the later copies with the numbers k and l are pairwise different; the
numbers may depend on the word. -/
def Bk (c : (ℤ → Bool) → List Bool) (k l : List Bool → ℕ) : Set (ℤ → Bool) :=
  {x | zl 0 x ≠ zl (tm c (k (c x)) x) x ∧ zl 0 x ≠ zl (tm c (l (c x)) x) x ∧
    zl (tm c (k (c x)) x) x ≠ zl (tm c (l (c x)) x) x}

lemma mem_Bk (k l : List Bool → ℕ) : x ∈ Bk c k l ↔
    Df (zl (tm c (k (c x)) x) x) (zl (tm c (l (c x)) x) x) := by
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [zl_zero]

lemma meas_Bk (hc : Cl c) (k l : List Bool → ℕ) : MeasurableSet (Bk c k l) := by
  have m (k : List Bool → ℕ) : Measurable fun x => zl (tm c (k (c x)) x) x := by
    simp only [zl_lb]
    exact (meas_at_tm (meas_lb pI) (measurable_var hc k)).prodMk
      (meas_at_tm (meas_lb pS) (measurable_var hc k))
  have e : Bk c k l = (fun x => (zl (tm c (k (c x)) x) x,zl (tm c (l (c x)) x) x)) ⁻¹'
      {q | Df q.1 q.2} := by ext x; exact mem_Bk k l
  rw [e]
  exact ((m k).prodMk (m l)) (Set.toFinite _).measurableSet

/-! ### With a rule -/
lemma df_sub {a b : Bool × Bool} (h : Df a b) : (a.1 = true ∨ b.1 = true) ∧
    (a.2 = true ∨ b.2 = true) ∧ ((a.1 ^^ a.2) = true ∨ (b.1 ^^ b.2) = true) := by
  revert a b; decide

lemma bk_zero {c : ℕ → (ℤ → Bool) → List Bool} (hc : ∀ n, Cl (c n)) (hl : Lo c)
    (g : Gd η) (t : ¬ Type0 η) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k l, η.real (Bk (c n) k l) ≤ ε := by
  have := MX.prob g.1
  have main {p : Bool → Bool} (r : Rl p η) (h : ∀ x i j, Df (zl i x) (zl j x) →
      lb p i x = true ∨ lb p j x = true) : ∀ᶠ n in atTop, ∀ k l, η.real (Bk (c n) k l) ≤ ε := by
    filter_upwards [rule_zero hc hl g r (half_pos hε)] with n a k l
    have : Bk (c n) k l ⊆ {x | lb p (tm (c n) (k (c n x)) x) x = true} ∪
        {x | lb p (tm (c n) (l (c n x)) x) x = true} := fun x hx => h x _ _ ((mem_Bk k l).1 hx)
    refine (measureReal_mono this).trans ((measureReal_union_le _ _).trans ?_)
    linarith [a k,a l]
  have : Rl pI η ∨ Rl pS η ∨ Rl pT η := by
    by_contra! no
    exact t no
  rcases this with r | r | r
  · exact main r fun x i j h => by
      have := (df_sub h).1; simpa only [zl_lb] using this
  · exact main r fun x i j h => by
      have := (df_sub h).2.1; simpa only [zl_lb] using this
  · exact main r fun x i j h => by
      have := (df_sub h).2.2; simpa only [zl_lb,lb_third] using this

/-- An event that tends to 0 on almost every component tends to 0. -/
lemma event_zero {E : ℕ → Set (ℤ → Bool)} (hE : ∀ n, MeasurableSet (E n))
    (h : ∀ᵐ ω ∂nu, Tendsto (fun n => (Kp ω).real (E n)) atTop (𝓝 0)) :
    Tendsto (fun n => nu.real (E n)) atTop (𝓝 0) := by
  have a := ex_lim (g := fun _ => 0) (fun n => (nice_real (hE n)).1) (C := 1) (fun n η g => by
    have := MX.prob g.1
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one) h
  rw [ex_con] at a
  exact a.congr fun n => (nu_ex (hE n)).symm

/-- **Theorem 4 (b), first part**, also with numbers k, l that depend on the word. -/
theorem four_sup (hn : ¬ Ergodic (zsh 1) nu) {c : ℕ → (ℤ → Bool) → List Bool}
    (hc : ∀ n, Cl (c n)) (hl : Lo c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k l, nu.real (Bk (c n) k l) ≤ ε := by
  classical
  let q (n : ℕ) : (List Bool → ℕ) × (List Bool → ℕ) :=
    if h : ∃ q : (List Bool → ℕ) × (List Bool → ℕ), ε < nu.real (Bk (c n) q.1 q.2) then h.choose
    else (fun _ => 0,fun _ => 0)
  have a := event_zero (fun n => meas_Bk (hc n) (q n).1 (q n).2) (by
    filter_upwards [kp_good,no_type0 hn] with ω g t
    refine Metric.tendsto_atTop'.2 fun ε hε => ?_
    obtain ⟨N,h⟩ := eventually_atTop.1 (bk_zero hc hl g t (half_pos hε))
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
    exact (h n hn.le _ _).trans_lt (half_lt_self hε))
  filter_upwards [a.eventually (gt_mem_nhds hε)] with n b k l
  by_contra! no
  have no : ∃ q : (List Bool → ℕ) × (List Bool → ℕ), ε < nu.real (Bk (c n) q.1 q.2) := ⟨(k,l),no⟩
  have e : q n = no.choose := dite_eq_left no
  rw [e] at b
  exact not_lt.2 b.le no.choose_spec

/-! ### The mean over the pairs -/
/-- B(k,l) for fixed numbers. -/
def Bf (c : (ℤ → Bool) → List Bool) (k l : ℕ) : Set (ℤ → Bool) := Bk c (fun _ => k) fun _ => l

lemma mem_Bf (k l : ℕ) : x ∈ Bf c k l ↔ Df (zl (tm c k x) x) (zl (tm c l x) x) := mem_Bk _ _

/-- The three signs of a label. -/
noncomputable def W (a b c : ℝ) : ℝ := (3-2*(a+b+c)+2*(a*b+b*c+c*a)-(a^2+b^2+c^2))/8

lemma df_sign (a b : Bool × Bool) : (if Df a b then (1:ℝ) else 0) =
    (6-2*(FL.sg a.1+FL.sg a.2+FL.sg a.1*FL.sg a.2)-2*(FL.sg b.1+FL.sg b.2+FL.sg b.1*FL.sg b.2)
      +2*(FL.sg a.1*FL.sg b.2+FL.sg a.2*FL.sg b.1+FL.sg a.2*(FL.sg b.1*FL.sg b.2)
        +(FL.sg a.1*FL.sg a.2)*FL.sg b.2+(FL.sg a.1*FL.sg a.2)*FL.sg b.1
        +FL.sg a.1*(FL.sg b.1*FL.sg b.2))
      -2*(FL.sg a.1*FL.sg b.1+FL.sg a.2*FL.sg b.2+(FL.sg a.1*FL.sg a.2)*(FL.sg b.1*FL.sg b.2)))/16 := by
  obtain ⟨a,a'⟩ := a
  obtain ⟨b,b'⟩ := b
  cases a <;> cases a' <;> cases b <;> cases b' <;> norm_num [Df,FL.sg]

lemma sum_pairs (K : ℕ) (u v : ℕ → ℝ) :
    ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, u k*v l =
      (∑ k ∈ Finset.range K, u k)*∑ l ∈ Finset.range K, v l := by
  rw [Finset.sum_mul_sum]

/-- The share of the pairs with three different labels comes from three averages. -/
lemma share_pairs {K : ℕ} (hK : 0 < K) (x : ℤ → Bool) :
    (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (Bf c k l).indicator (fun _ => (1:ℝ)) x)/(K:ℝ)^2 =
      W (ms pI c K x) (ms pS c K x) (ms pT c K x) := by
  classical
  have K0 : (K:ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  let u (k : ℕ) : ℝ := FL.sg (lb pI (tm c k x) x)
  let v (k : ℕ) : ℝ := FL.sg (lb pS (tm c k x) x)
  let w (k : ℕ) : ℝ := FL.sg (lb pT (tm c k x) x)
  have ew k : FL.sg (lb pI (tm c k x) x)*FL.sg (lb pS (tm c k x) x) = w k := by
    rw [← sg_xor,← lb_third]
  have e k l : (Bf c k l).indicator (fun _ => (1:ℝ)) x =
      (6*1*1-2*(u k*1+v k*1+w k*1)-2*(1*u l+1*v l+1*w l)+2*(u k*v l+v k*u l+v k*w l+w k*v l+w k*u l
        +u k*w l)-2*(u k*u l+v k*v l+w k*w l))/16 := by
    rw [Set.indicator_apply,show (if x ∈ Bf c k l then (1:ℝ) else 0) =
      if Df (zl (tm c k x) x) (zl (tm c l x) x) then 1 else 0 from by simp only [mem_Bf],df_sign]
    simp only [zl_lb,ew]
    ring
  simp only [e]
  rw [show ms pI c K x = (∑ k ∈ Finset.range K, u k)/K from rfl,
    show ms pS c K x = (∑ k ∈ Finset.range K, v k)/K from rfl,
    show ms pT c K x = (∑ k ∈ Finset.range K, w k)/K from rfl]
  have s : ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
      (6*1*1-2*(u k*1+v k*1+w k*1)-2*(1*u l+1*v l+1*w l)+2*(u k*v l+v k*u l+v k*w l+w k*v l+w k*u l
        +u k*w l)-2*(u k*u l+v k*v l+w k*w l))/16 =
      (6*(K*K)-4*K*((∑ k ∈ Finset.range K, u k)+(∑ k ∈ Finset.range K, v k)+∑ k ∈ Finset.range K, w k)
        +4*((∑ k ∈ Finset.range K, u k)*(∑ k ∈ Finset.range K, v k)
          +(∑ k ∈ Finset.range K, v k)*(∑ k ∈ Finset.range K, w k)
          +(∑ k ∈ Finset.range K, w k)*(∑ k ∈ Finset.range K, u k))
        -2*((∑ k ∈ Finset.range K, u k)^2+(∑ k ∈ Finset.range K, v k)^2
          +(∑ k ∈ Finset.range K, w k)^2))/16 := by
    simp only [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      ← Finset.sum_mul,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring
  rw [s,W]
  field_simp
  ring

lemma w_bound {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) : ‖W a b c‖ ≤ 9 := by
  have m {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u*v| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul hu hv (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h1 := abs_le.1 (m ha hb)
  have h2 := abs_le.1 (m hb hc)
  have h3 := abs_le.1 (m hc ha)
  have h4 := abs_le.1 (m ha ha)
  have h5 := abs_le.1 (m hb hb)
  have h6 := abs_le.1 (m hc hc)
  have h7 := abs_le.1 ha
  have h8 := abs_le.1 hb
  have h9 := abs_le.1 hc
  rw [Real.norm_eq_abs,W,abs_le]
  constructor <;> linarith

lemma w_lim {f g h : ℕ → ℝ} {a b c : ℝ} (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (hh : Tendsto h atTop (𝓝 c)) : Tendsto (fun K => W (f K) (g K) (h K)) atTop (𝓝 (W a b c)) := by
  unfold W
  exact (((((hf.add hg).add hh).const_mul 2).const_sub 3).add
    ((((hf.mul hg).add (hg.mul hh)).add (hh.mul hf)).const_mul 2)).sub
      (((hf.pow 2).add (hg.pow 2)).add (hh.pow 2)) |>.div_const 8

lemma w_meas {f g h : (ℤ → Bool) → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun x => W (f x) (g x) (h x) := by
  unfold W
  exact (((((hf.add hg).add hh).const_mul 2).const_sub 3).add
    ((((hf.mul hg).add (hg.mul hh)).add (hh.mul hf)).const_mul 2)).sub
      (((hf.pow_const 2).add (hg.pow_const 2)).add (hh.pow_const 2)) |>.div_const 8

/-- The mean of η(B(k,l)) over 0 ≤ k, l < K. -/
noncomputable def Bm (c : (ℤ → Bool) → List Bool) (K : ℕ) (η : Law) : ℝ :=
  (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, η.real (Bf c k l))/(K:ℝ)^2

lemma bm_int (hc : Cl c) (g : Gd η) {K : ℕ} (hK : 0 < K) :
    Bm c K η = ∫ x, W (ms pI c K x) (ms pS c K x) (ms pT c K x) ∂η := by
  have := MX.prob g.1
  simp only [← share_pairs hK]
  have i k l : Integrable ((Bf c k l).indicator fun _ => (1:ℝ)) η :=
    (integrable_const (1:ℝ)).indicator (meas_Bk hc _ _)
  rw [integral_div,integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i k l,Bm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => i k l]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_indicator_const (1:ℝ) (show MeasurableSet (Bf c k l) from meas_Bk hc _ _)]
  simp

lemma bm_bounds (g : Gd η) (K : ℕ) : 0 ≤ Bm c K η ∧ Bm c K η ≤ 1 := by
  have := MX.prob g.1
  have h : ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, η.real (Bf c k l) ≤ (K:ℝ)^2 := by
    refine (Finset.sum_le_card_nsmul _ _ (K:ℝ) fun k _ =>
      (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => measureReal_le_one).trans (by simp)).trans_eq ?_
    rw [Finset.card_range,nsmul_eq_mul,sq]
  exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg)
    (sq_nonneg _),div_le_one_of_le₀ h (sq_nonneg _)⟩

lemma bm_int_lim (hc : Cl c) (g : Gd η) {D1 D2 D3 : (ℤ → Bool) → ℝ}
    (h1 : ∀ᵐ x ∂η, Tendsto (fun K => ms pI c K x) atTop (𝓝 (D1 x)))
    (h2 : ∀ᵐ x ∂η, Tendsto (fun K => ms pS c K x) atTop (𝓝 (D2 x)))
    (h3 : ∀ᵐ x ∂η, Tendsto (fun K => ms pT c K x) atTop (𝓝 (D3 x))) :
    Tendsto (fun K => Bm c K η) atTop (𝓝 (∫ x, W (D1 x) (D2 x) (D3 x) ∂η)) := by
  have := MX.prob g.1
  have m K : Measurable fun x => W (ms pI c K x) (ms pS c K x) (ms pT c K x) :=
    w_meas (measurable_ms hc K) (measurable_ms hc K) (measurable_ms hc K)
  have b K : ∀ x, ‖W (ms pI c K x) (ms pS c K x) (ms pT c K x)‖ ≤ 9 := fun x =>
    w_bound (ms_abs K x) (ms_abs K x) (ms_abs K x)
  have q : ∀ᵐ x ∂η, Tendsto (fun K => W (ms pI c K x) (ms pS c K x) (ms pT c K x)) atTop
      (𝓝 (W (D1 x) (D2 x) (D3 x))) := by
    filter_upwards [h1,h2,h3] with x a1 a2 a3 using w_lim a1 a2 a3
  have t := tendsto_integral_of_dominated_convergence (fun _ => (9:ℝ))
    (fun K => (m K).aestronglyMeasurable (μ := η)) (integrable_const _) (fun K => .of_forall (b K)) q
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  exact (bm_int hc g hK).symm

/-- For one ergodic law the means converge; without a rule for the three forms to 3/8. -/
theorem bm_lim (hc : Cl c) (g : Gd η) : ∃ L, Tendsto (fun K => Bm c K η) atTop (𝓝 L) ∧
    (Type0 η → L = 3/8) := by
  have := MX.prob g.1
  obtain ⟨D1,h1,z1⟩ := ms_lim pI hc g
  obtain ⟨D2,h2,z2⟩ := ms_lim pS hc g
  obtain ⟨D3,h3,z3⟩ := ms_lim pT hc g
  refine ⟨_,bm_int_lim hc g h1 h2 h3,fun t0 => ?_⟩
  have e1 := z1 (mt rl_index.1 t0.1)
  have e2 := z2 (mt rl_sum.1 t0.2.1)
  have e3 := z3 (mt rl_third.1 t0.2.2)
  have w : W 0 0 0 = 3/8 := by rw [W]; norm_num
  simp only [e1,e2,e3,w]
  simp

/-- The limit of the means. -/
noncomputable def Bq (c : (ℤ → Bool) → List Bool) (η : Law) : ℝ := limsup (fun K => Bm c K η) atTop

/-- **β**: the limit of the mean over the pairs k < l of B(k,l). -/
noncomputable def bet (c : (ℤ → Bool) → List Bool) : ℝ := Ex (Bq c)

lemma bm_nice (hc : Cl c) (K : ℕ) : Nice (Bm c K) ∧ Bm c K nu = Ex (Bm c K) := by
  have a k := nice_sum (Finset.range K) fun l => nice_real (meas_Bk hc (fun _ => k) fun _ => l)
  obtain ⟨m,e⟩ := nice_sum (Finset.range K) fun k => (a k).1
  refine ⟨⟨m.1.div_const _,1,fun η g => ?_⟩,?_⟩
  · rw [abs_of_nonneg (bm_bounds g K).1]; exact (bm_bounds g K).2
  · have : Ex (Bm c K) = Ex (fun η => ((K:ℝ)^2)⁻¹*∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
        η.real (Bf c k l)) := by
      congr 1; funext η; rw [Bm,div_eq_inv_mul]
    rw [this,ex_mulc,Bm,div_eq_inv_mul]
    congr 1
    refine Eq.trans ?_ e.symm
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Eq.trans ?_ (a k).2.symm
    exact Finset.sum_congr rfl fun l _ => nu_ex (meas_Bk hc _ _)

lemma bm_nu (hc : Cl c) : Tendsto (fun K => Bm c K nu) atTop (𝓝 (bet c)) := by
  simp only [(bm_nice hc _).2]
  refine ex_lim (fun K => (bm_nice hc K).1.1) (C := 1) (fun K η g => by
    rw [abs_of_nonneg (bm_bounds g K).1]; exact (bm_bounds g K).2) ?_
  filter_upwards [kp_good] with ω g
  obtain ⟨L,h,-⟩ := bm_lim hc g
  rwa [Bq,h.limsup_eq]

lemma half_pairs (s : ℕ → ℕ → ℝ) (hs : ∀ k l, s k l = s l k) (h0 : ∀ k, s k k = 0)
    (A : Finset ℕ) : ∑ k ∈ A, ∑ l ∈ A, s k l = 2*∑ k ∈ A, ∑ l ∈ A with k < l, s k l := by
  have e : ∑ k ∈ A, ∑ l ∈ A, s k l =
      ∑ k ∈ A, ∑ l ∈ A, (if k < l then s k l else 0)+∑ k ∈ A, ∑ l ∈ A, (if l < k then s k l else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases lt_trichotomy k l with h | h | h
    · rw [ite_eq_left h,ite_eq_right h.not_gt,add_zero]
    · rw [h,h0]; simp
    · rw [ite_eq_right h.not_gt,ite_eq_left h,zero_add]
  have e2 : ∑ k ∈ A, ∑ l ∈ A, (if l < k then s k l else 0) =
      ∑ k ∈ A, ∑ l ∈ A, (if k < l then s k l else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hs l k]
  rw [e,e2,← two_mul]
  simp only [Finset.sum_filter]

lemma df_comm (a b : Bool × Bool) : Df a b ↔ Df b a := by revert a b; decide

/-- The mean of B(k,l) over all pairs 1 ≤ k < l ≤ K. -/
noncomputable def pm (c : (ℤ → Bool) → List Bool) (K : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K with k < l, nu.real (Bf c k l))/(K.choose 2:ℝ)

/-- From means over all (k,l) with 0 ≤ k, l < K to means over the pairs 1 ≤ k < l ≤ K. -/
lemma pairs_lim (s : ℕ → ℕ → ℝ) (sy : ∀ k l, s k l = s l k) (dg : ∀ k, s k k = 0)
    (z : ∀ l, s 0 l = 0) {L : ℝ} (hL : Tendsto (fun K : ℕ =>
      (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, s k l)/(K:ℝ)^2) atTop (𝓝 L)) :
    Tendsto (fun K : ℕ => (∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K with k < l, s k l)/
      (K.choose 2:ℝ)) atTop (𝓝 L) := by
  have sh (f : ℕ → ℝ) (h : f 0 = 0) (K : ℕ) :
      ∑ k ∈ Finset.range (K+1), f k = ∑ k ∈ Finset.Icc 1 K, f k := by
    rw [Finset.sum_range_succ',h,add_zero,Finset.range_eq_Ico,Finset.sum_Ico_add' f 0 K 1]
    rfl
  have b : Tendsto (fun K : ℕ => ((K:ℝ)+1)^2/(K*((K:ℝ)-1))) atTop (𝓝 1) := by
    have i := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have := (((tendsto_const_nhds (x := (1:ℝ))).add i).pow 2).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub i) (by norm_num)
    norm_num only at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with K hK
    have h1 : (1:ℝ) < K := by exact_mod_cast hK
    have : (K:ℝ)-1 ≠ 0 := by linarith
    have : (K:ℝ) ≠ 0 := by linarith
    simp only [Pi.div_apply]
    field_simp
  have d := ((tendsto_add_atTop_iff_nat 1).2 hL).mul b
  rw [mul_one] at d
  refine d.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with K hK
  have h1 : (1:ℝ) < K := by exact_mod_cast hK
  have n1 : (K:ℝ)-1 ≠ 0 := by linarith
  have n2 : (K:ℝ) ≠ 0 := by linarith
  have n3 : (K:ℝ)+1 ≠ 0 := by linarith
  have e : ∑ k ∈ Finset.range (K+1), ∑ l ∈ Finset.range (K+1), s k l =
      2*∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K with k < l, s k l := by
    rw [← half_pairs _ sy dg,sh _ (by simp [z])]
    exact Finset.sum_congr rfl fun k _ => sh _ (by rw [sy,z]) K
  rw [e,Nat.cast_choose_two,Nat.cast_succ]
  field_simp

lemma bf_comm (k l : ℕ) : Bf c k l = Bf c l k := by ext x; rw [mem_Bf,mem_Bf,df_comm]
lemma bf_self (k : ℕ) : Bf c k k = ∅ := by ext x; rw [mem_Bf]; simp [Df]
lemma bf_zero (l : ℕ) : Bf c 0 l = ∅ := by ext x; rw [mem_Bf,tm_zero,zl_zero]; simp [Df]

/-- **Theorem 4, the mean exists.** -/
theorem four_exists (hc : Cl c) : Tendsto (pm c) atTop (𝓝 (bet c)) :=
  pairs_lim (fun k l => nu.real (Bf c k l)) (fun k l => by rw [bf_comm])
    (fun k => by rw [bf_self,measureReal_empty]) (fun l => by rw [bf_zero,measureReal_empty])
    (bm_nu hc)

/-- **Theorem 4 (a).** -/
theorem four_ergodic (he : Ergodic (zsh 1) nu) (hc : Cl c) : bet c = 3/8 := by
  obtain ⟨L,h,e⟩ := bm_lim hc (show Gd nu from ⟨nu_mem,he⟩)
  rw [← e (Kol.Ru.nu_zero he)]
  exact tendsto_nhds_unique (bm_nu hc) h

lemma pm_le {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ k l, nu.real (Bf c k l) ≤ ε) (K : ℕ) : Bm c K nu ≤ ε := by
  refine div_le_of_le_mul₀ (sq_nonneg _) hε ?_
  refine (Finset.sum_le_card_nsmul _ _ (K*ε) fun k _ =>
    (Finset.sum_le_card_nsmul _ _ ε fun l _ => h k l).trans (by simp)).trans_eq ?_
  rw [Finset.card_range,nsmul_eq_mul]; ring

lemma bet_nonneg (hc : Cl c) : 0 ≤ bet c :=
  ge_of_tendsto' (bm_nu hc) fun _ => div_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg) (sq_nonneg _)

/-- **Theorem 4 (b), second part.** -/
theorem four_mixture (hn : ¬ Ergodic (zsh 1) nu) {c : ℕ → (ℤ → Bool) → List Bool}
    (hc : ∀ n, Cl (c n)) (hl : Lo c) : Tendsto (fun n => bet (c n)) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  obtain ⟨N,h⟩ := eventually_atTop.1 (four_sup hn hc hl (half_pos hε))
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (bet_nonneg (hc n))]
  exact (le_of_tendsto' (bm_nu (hc n)) (pm_le (half_pos hε).le fun k l => h n hn.le _ _)).trans_lt
    (half_lt_self hε)

/-- **Theorem 4, the test.** ν is ergodic exactly if for some c > 0 and infinitely many n there
are k < l with B(n; k,l) ≥ c. -/
theorem four_test : Ergodic (zsh 1) nu ↔ ∃ e > 0, ∃ᶠ n in atTop, ∃ k l, 1 ≤ k ∧ k < l ∧
    e ≤ nu.real (Bf (pw n) k l) := by
  constructor
  · intro he
    refine ⟨1/4,by norm_num,Frequently.of_forall fun n => ?_⟩
    by_contra! no
    have a := four_exists (cl_pw n)
    rw [four_ergodic he (cl_pw n)] at a
    have : (3:ℝ)/8 ≤ 1/4 := le_of_tendsto' a fun K => by
      rw [pm]
      refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) ?_
      have c : ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K with k < l, (1:ℝ) = K.choose 2 := by
        have h := half_pairs (fun k l => if k = l then 0 else 1) (fun k l => by simp only [eq_comm])
          (by simp) (Finset.Icc 1 K)
        have h2 : ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K, (if k = l then (0:ℝ) else 1) =
            K*((K:ℝ)-1) := by
          have (k) (hk : k ∈ Finset.Icc 1 K) :
              ∑ l ∈ Finset.Icc 1 K, (if k = l then (0:ℝ) else 1) = (K:ℝ)-1 := by
            have : ∀ l, (if k = l then (0:ℝ) else 1) = 1-if k = l then 1 else 0 := fun l => by
              split_ifs <;> norm_num
            simp only [this,Finset.sum_sub_distrib]
            rw [Finset.sum_ite_eq,ite_eq_left hk]
            simp
          rw [Finset.sum_congr rfl this,Finset.sum_const]; simp [mul_sub]
        rw [h2] at h
        have h3 : ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K with k < l, (if k = l then (0:ℝ) else 1) =
            ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K with k < l, (1:ℝ) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l hl =>
            ite_eq_right (Finset.mem_filter.1 hl).2.ne
        rw [h3] at h
        rw [Nat.cast_choose_two]; linarith
      rw [← c,Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl => ?_
      rw [mul_one]
      exact (no k l (Finset.mem_Icc.1 hk).1 (Finset.mem_filter.1 hl).2).le
    norm_num at this
  · rintro ⟨e,he,h⟩
    by_contra hn
    obtain ⟨n,⟨k,l,-,-,h1⟩,h2⟩ := (h.and_eventually
      (four_sup hn cl_pw lo_pw (half_pos he))).exists
    have := h2 (fun _ => k) fun _ => l
    change nu.real (Bf (pw n) k l) ≤ _ at this
    linarith
end Kol.Cp
