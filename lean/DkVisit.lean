import DkSite

/-! dekking-law, Theorem 7.2: windows measured by the ergodic component, almost surely. -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology ProbabilityTheory Finset
variable {x y : ℤ → Bool} {η ξ μ : Law}

/-- The letters at a, …, a+k. -/
def cf (a : ℤ) (k : ℕ) (x : ℤ → Bool) : Fin (k+1) → Bool := fun i => x (a+((i:ℕ):ℤ))
lemma measurable_cf (a : ℤ) (k : ℕ) : Measurable (cf a k) := measurable_pi_iff.2 fun _ => measurable_pi_apply _
lemma Win_cf (x : ℤ → Bool) (a : ℤ) (k : ℕ) : Win x a (a+k) = {y | cf a k y = cf a k x} := by
  ext y
  constructor
  · intro h; funext i; exact (h _ (by omega) (by have := i.2; omega)).symm
  · intro h z z1 z2
    have := congrFun h ⟨(z-a).toNat,by omega⟩
    have e : a+((z-a).toNat:ℤ) = z := by omega
    change y (a+((z-a).toNat:ℤ)) = x (a+((z-a).toNat:ℤ)) at this
    rw [e] at this; exact this.symm
lemma meas_Win (x : ℤ → Bool) (a : ℤ) (k : ℕ) : MeasurableSet (Win x a (a+k)) := by
  rw [Win_cf]; exact measurable_cf a k (measurableSet_singleton _)
lemma measurable_mass (η : Law) (a : ℤ) (k : ℕ) : Measurable fun x => η.real (Win x a (a+k)) := by
  simp only [Win_cf]
  exact (measurable_of_countable fun v : Fin (k+1) → Bool => η.real {y | cf a k y = v}).comp (measurable_cf a k)
lemma measurable_kwin (a : ℤ) (k : ℕ) : Measurable fun x => (Kp x).real (Win x a (a+k)) := by
  simp only [Win_cf]
  have := (measurable_from_prod_countable_left
    (f := fun p : (ℤ → Bool) × (Fin (k+1) → Bool) => (Kp p.1).real {y | cf a k y = p.2})
    fun v => meas_kp _ (measurable_cf a k (measurableSet_singleton v))).comp
    (measurable_id.prodMk (measurable_cf a k))
  exact this

/-- A set of mass more than one half is visited between the times N and 2N. -/
theorem visits [IsProbabilityMeasure η] {T : (ℤ → Bool) → ℤ → Bool} (hT : Ergodic T η) {G : Set (ℤ → Bool)}
    (hG : MeasurableSet G) (h : 1/2 < η.real G) :
    ∀ᵐ x ∂η, ∀ᶠ N : ℕ in atTop, ∃ s, N ≤ s ∧ s < 2*N ∧ T^[s] x ∈ G := by
  have i : Integrable (G.indicator fun _ => (1:ℝ)) η := (integrable_const _).indicator hG
  filter_upwards [hT.ae_tendsto_birkhoffAverage i] with x a
  rw [integral_indicator_const _ hG,smul_eq_mul,mul_one] at a
  have d : Tendsto (fun N : ℕ => 2*N) atTop atTop := tendsto_id.const_mul_atTop' (by norm_num)
  filter_upwards [(a.comp d).eventually_const_lt h,eventually_ge_atTop 1] with N b n1
  by_contra! c
  have np : (0:ℝ) < N := by exact_mod_cast n1
  have e : birkhoffSum T (G.indicator fun _ => (1:ℝ)) (2*N) x ≤ N := by
    unfold birkhoffSum
    rw [two_mul,Finset.sum_range_add]
    have z : ∑ k ∈ range N, G.indicator (fun _ => (1:ℝ)) (T^[N+k] x) = 0 :=
      Finset.sum_eq_zero fun k hk => indicator_of_notMem (c _ (by omega) (by have := Finset.mem_range.1 hk; omega)) _
    have w : ∑ k ∈ range N, G.indicator (fun _ => (1:ℝ)) (T^[k] x) ≤ ∑ _k ∈ range N, (1:ℝ) :=
      Finset.sum_le_sum fun k _ => indicator_le_self' (fun _ _ => zero_le_one) _
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at w
    rw [z]; linarith
  have b : 1/2 < birkhoffAverage ℝ T (G.indicator fun _ => (1:ℝ)) (2*N) x := b
  rw [birkhoffAverage,smul_eq_mul,← div_eq_inv_mul] at b
  have := b.trans_le (div_le_div_of_nonneg_right e (by positivity))
  push_cast at this
  rw [show (N:ℝ)/(2*N) = 1/2 by field_simp] at this
  exact lt_irrefl _ this

/-- The numerator log 3 − h_back = γ + 𝔟 log 2. -/
noncomputable def aa : ℝ := Real.log 3-hb
lemma aa_pos : 0 < aa := by
  have a := dimension_identity
  have b := mul_nonneg bal_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have := gam_pos
  unfold aa; linarith

/-- What is used about a pair (component, site). -/
structure Ok (η : Law) (x : ℤ → Bool) : Prop where
  mem : x ∈ Xs
  pos : ∀ n, 0 < qq η n x
  lim : Tendsto (fun h : ℕ => -Real.log (qq η h x)/h) atTop (𝓝 aa)
  big : ∀ c : ℚ, 1 < c*gam → ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, c*Real.log n ≤ h → tl h x ≤ -(n:ℤ) ∧ (n:ℤ) < th h x
  small : ∀ c : ℚ, (0:ℝ) < c → c*gam < 1 → ∀ᶠ n : ℕ in atTop, ∀ y ∈ Xs,
    y ∈ Win x (-(n:ℤ)) n → x 0 = y 0 ∧ addr ⌊c*Real.log n⌋₊ x = addr ⌊c*Real.log n⌋₊ y

theorem ok_ae : ∀ᵐ ω ∂nu, ∀ᵐ x ∂Kp ω, Ok (Kp ω) x := by
  have A : ∀ᵐ x ∂nu, ∀ c : ℚ, 1 < c*gam → ∀ᶠ n : ℕ in atTop, ∀ h : ℕ,
      c*Real.log n ≤ h → tl h x ≤ -(n:ℤ) ∧ (n:ℤ) < th h x :=
    ae_all_iff.2 fun c => eventually_imp_distrib_left.2 fun h => big_cover h
  have B : ∀ᵐ x ∂nu, ∀ c : ℚ, (0:ℝ) < c → c*gam < 1 → ∀ᶠ n : ℕ in atTop, ∀ y ∈ Xs,
      y ∈ Win x (-(n:ℤ)) n → x 0 = y 0 ∧ addr ⌊c*Real.log n⌋₊ x = addr ⌊c*Real.log n⌋₊ y :=
    ae_all_iff.2 fun c => eventually_imp_distrib_left.2 fun h => eventually_imp_distrib_left.2 fun h' =>
      (small_windows h h').mono fun x a => a.mono fun n b => b.1
  filter_upwards [to_comp A,to_comp B,to_comp theorem_71,kp_self,kp_good] with ω a b c s g
  have := MX.prob g.1
  filter_upwards [a,b,c,s,pos_cells (η := Kp ω),ae_Xs g.1] with x a b c s p hx
  refine ⟨hx,p,?_,a,b⟩
  have c : Tendsto (fun h : ℕ => -Real.log (qq (Kp x) h x)/h) atTop (𝓝 aa) := c
  rwa [s] at c

lemma Ok.floor (o : Ok η x) {c : ℝ} (c0 : 0 < c) :
    Tendsto (fun n : ℕ => -Real.log (qq η ⌊c*Real.log n⌋₊ x)/(c*Real.log n)) atTop (𝓝 aa) := by
  have T : Tendsto (fun n : ℕ => c*Real.log n) atTop atTop := tendsto_logn.const_mul_atTop c0
  have a := (o.lim.comp (tendsto_nat_floor_atTop.comp T)).mul ((tendsto_nat_floor_div_atTop (R := ℝ)).comp T)
  rw [mul_one] at a
  refine a.congr' ?_
  filter_upwards [(tendsto_nat_floor_atTop.comp T).eventually_gt_atTop 0] with n hn
  have : (0:ℝ) < (⌊c*Real.log n⌋₊:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply]
  field_simp
lemma Ok.ceil (o : Ok η x) {c : ℝ} (c0 : 0 < c) :
    Tendsto (fun n : ℕ => -Real.log (qq η ⌈c*Real.log n⌉₊ x)/(c*Real.log n)) atTop (𝓝 aa) := by
  have T : Tendsto (fun n : ℕ => c*Real.log n) atTop atTop := tendsto_logn.const_mul_atTop c0
  have a := (o.lim.comp (tendsto_nat_ceil_atTop.comp T)).mul ((tendsto_nat_ceil_div_atTop (R := ℝ)).comp T)
  rw [mul_one] at a
  refine a.congr' ?_
  filter_upwards [(tendsto_nat_ceil_atTop.comp T).eventually_gt_atTop 0] with n hn
  have : (0:ℝ) < (⌈c*Real.log n⌉₊:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply]
  field_simp

/-- The windows are not too light. -/
theorem Ok.upper [IsFiniteMeasure η] (hη : η ∈ MX) (o : Ok η x) {F : ℕ → Set (ℤ → Bool)}
    (h1 : ∀ n : ℕ, Win x (-(n:ℤ)) n ⊆ F n) (c : ℚ) (hc : 1 < c*gam) :
    ∀ᶠ n : ℕ in atTop, qq η ⌈c*Real.log n⌉₊ x ≤ η.real (F n) := (o.big c hc).mono fun n p => by
  have e : qq η ⌈c*Real.log n⌉₊ x = η.real (Ad ⌈c*Real.log n⌉₊ x) := measureReal_congr (by
    filter_upwards [ae_Xs hη] with y hy
    exact ⟨fun a => ⟨hy,a⟩,fun a => a.2⟩)
  rw [e]
  exact measureReal_mono ((Ad_Win o.mem (p _ (Nat.le_ceil _))).trans (h1 n)) (measure_ne_top _ _)
theorem Ok.positive [IsFiniteMeasure η] (hη : η ∈ MX) (o : Ok η x) {F : ℕ → Set (ℤ → Bool)}
    (h1 : ∀ n : ℕ, Win x (-(n:ℤ)) n ⊆ F n) : ∀ᶠ n : ℕ in atTop, 0 < η.real (F n) := by
  obtain ⟨c,c1,-⟩ := exists_rat_btwn (lt_add_one (1/gam))
  exact (o.upper hη h1 c ((div_lt_iff₀ gam_pos).1 c1)).mono fun n p => (o.pos _).trans_le p
theorem Ok.high [IsFiniteMeasure η] (hη : η ∈ MX) (o : Ok η x) {F : ℕ → Set (ℤ → Bool)}
    (h1 : ∀ n : ℕ, Win x (-(n:ℤ)) n ⊆ F n) (c : ℚ) (hc : 1 < c*gam) (e : ℝ) (e0 : 0 < e) :
    ∀ᶠ n : ℕ in atTop, -Real.log (η.real (F n)) ≤ (aa+e)*(c*Real.log n) := by
  have c0 : (0:ℝ) < c := pos_of_mul_pos_left (one_pos.trans hc) gam_pos.le
  filter_upwards [o.upper hη h1 c hc,(o.ceil c0).eventually_lt_const (lt_add_of_pos_right aa e0),
    tendsto_logn.eventually_gt_atTop 0] with n p q l
  rw [div_lt_iff₀ (by positivity)] at q
  exact (neg_le_neg (Real.log_le_log (o.pos _) p)).trans q.le

/-- **Theorem 7.2**, centred windows. -/
theorem Ok.centre [IsFiniteMeasure η] (hη : η ∈ MX) (o : Ok η x) :
    Tendsto (fun n : ℕ => -Real.log (η.real (Win x (-(n:ℤ)) n))/Real.log n) atTop (𝓝 kap) := by
  refine squeeze (a := aa) (K := 0) aa_pos (fun c c0 hc e e0 => ?_) fun c hc e e0 => ?_
  · filter_upwards [o.small c c0 hc,o.positive hη fun _ => Subset.rfl,
      (o.floor c0).eventually_const_lt (sub_lt_self aa e0),tendsto_logn.eventually_gt_atTop 0] with n p q r l
    rw [lt_div_iff₀ (by positivity)] at r
    have : η.real (Win x (-(n:ℤ)) n) ≤ qq η ⌊c*Real.log n⌋₊ x := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [ae_Xs hη] with y hy w
      have k := p y hy w
      exact ⟨k.1.symm,k.2.symm⟩
    rw [sub_zero]
    exact r.le.trans (neg_le_neg (Real.log_le_log q this))
  · simp only [add_zero]
    exact o.high hη (fun _ => Subset.rfl) c hc e e0

/-- **Theorem 7.2**: a one-sided window contains a shifted centred window of a typical site. -/
theorem one_sided (g : Gd η) (o : ∀ᵐ x ∂η, Ok η x) {T : (ℤ → Bool) → ℤ → Bool} (hT : Ergodic T η)
    {F : (ℤ → Bool) → ℕ → Set (ℤ → Bool)} (h1 : ∀ x, ∀ n : ℕ, Win x (-(n:ℤ)) n ⊆ F x n)
    (h2 : ∀ x, ∀ n N s : ℕ, 3*N ≤ n → N ≤ s → s < 2*N →
      η.real (F x n) ≤ η.real (Win (T^[s] x) (-(N:ℤ)) N)) :
    ∀ᵐ x ∂η, Tendsto (fun n : ℕ => -Real.log (η.real (F x n))/Real.log n) atTop (𝓝 kap) := by
  have := MX.prob g.1
  have g0 := gam_pos
  have a0 := aa_pos
  have mW (n : ℕ) : Measurable fun y => -Real.log (η.real (Win y (-(n:ℤ)) n)) := by
    have := (measurable_mass η (-(n:ℤ)) (2*n)).log.neg
    have e : -(n:ℤ)+((2*n:ℕ):ℤ) = n := by push_cast; ring
    rwa [e] at this
  have low : ∀ c : ℚ, (0:ℝ) < c → c*gam < 1 → ∀ᵐ x ∂η, ∀ᶠ n : ℕ in atTop,
      c*aa*Real.log ((n/3:ℕ):ℝ) ≤ -Real.log (η.real (F x n)) := by
    intro c c0 hc
    let G : ℕ → Set (ℤ → Bool) := fun M => {y | ∀ m, M ≤ m → c*aa*Real.log m ≤ -Real.log (η.real (Win y (-(m:ℤ)) m))}
    have mG (M : ℕ) : MeasurableSet (G M) := by
      have : G M = ⋂ m, ⋂ (_ : M ≤ m), {y | c*aa*Real.log m ≤ -Real.log (η.real (Win y (-(m:ℤ)) m))} := by
        ext y; simp [G]
      rw [this]
      exact .iInter fun m => .iInter fun _ => measurableSet_le measurable_const (mW m)
    have mono : Monotone G := fun M N h y hy m hm => hy m (h.trans hm)
    have full : η (⋃ M, G M) = 1 := by
      rw [prob_compl_eq_zero_iff (MeasurableSet.iUnion mG) |>.symm]
      refine (ae_iff (p := fun y => y ∈ ⋃ M, G M)).1 ?_
      filter_upwards [o] with y hy
      have k : c*aa < kap := by
        change c*aa < aa/gam
        rw [lt_div_iff₀ g0]; nlinarith
      obtain ⟨M,hM⟩ := eventually_atTop.1 (((hy.centre g.1).eventually_const_lt k).and
        (tendsto_logn.eventually_gt_atTop 0))
      refine Set.mem_iUnion.2 ⟨M,fun m hm => ?_⟩
      have := hM m hm
      exact ((lt_div_iff₀ this.2).1 this.1).le
    have big : ∃ M, 1/2 < η.real (G M) := by
      have t := tendsto_measure_iUnion_atTop (μ := η) mono
      rw [full] at t
      have t := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp t
      exact (t.eventually_const_lt (show (1/2:ℝ) < (1:ENNReal).toReal by norm_num)).exists
    obtain ⟨M,hM⟩ := big
    have D : Tendsto (fun n : ℕ => n/3) atTop atTop := Nat.tendsto_div_const_atTop (by norm_num)
    filter_upwards [visits hT (mG M) hM,o] with x v ok
    filter_upwards [D.eventually v,D.eventually_ge_atTop M,ok.positive g.1 (h1 x)] with n ⟨s,s1,s2,s3⟩ m p
    refine (s3 _ m).trans (neg_le_neg (Real.log_le_log p (h2 x n _ s (by omega) s1 s2)))
  have low' : ∀ᵐ x ∂η, ∀ c : ℚ, (0:ℝ) < c → c*gam < 1 → ∀ᶠ n : ℕ in atTop,
      c*aa*Real.log ((n/3:ℕ):ℝ) ≤ -Real.log (η.real (F x n)) :=
    ae_all_iff.2 fun c => eventually_imp_distrib_left.2 fun h => eventually_imp_distrib_left.2 fun h' => low c h h'
  filter_upwards [low',o] with x l ok
  have l6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  refine squeeze (a := aa) (K := aa/gam*Real.log 6) a0 (fun c c0 hc e e0 => ?_) fun c hc e e0 => ?_
  · filter_upwards [l c c0 hc,eventually_ge_atTop 3] with n p n3
    have n0 : (3:ℝ) ≤ n := by exact_mod_cast n3
    have ln : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    have a : Real.log n-Real.log 6 ≤ Real.log ((n/3:ℕ):ℝ) := by
      rw [← Real.log_div (by linarith) (by norm_num)]
      refine Real.log_le_log (by positivity) ?_
      have : n ≤ 6*(n/3) := by omega
      have : (n:ℝ) ≤ 6*((n/3:ℕ):ℝ) := by exact_mod_cast this
      linarith
    have b := mul_le_mul_of_nonneg_left a (mul_pos c0 a0).le
    have k : c*aa*Real.log 6 ≤ aa/gam*Real.log 6 := by
      refine mul_le_mul_of_nonneg_right ?_ l6
      rw [le_div_iff₀ g0]; nlinarith
    have : 0 ≤ e*(c*Real.log n) := by positivity
    linarith
  · filter_upwards [ok.high g.1 (h1 x) c hc e e0] with n p
    have : 0 ≤ aa/gam*Real.log 6 := by positivity
    linarith

lemma win_shift (hη : η ∈ MX) (x : ℤ → Bool) (s : ℤ) (N : ℕ) :
    η.real (Win (zsh s x) (-(N:ℤ)) N) =
      η.real {y | ∀ z, -(N:ℤ) ≤ z → z ≤ N → zsh s x z = zsh s y z} := by
  have := meas_Win (zsh s x) (-(N:ℤ)) (2*N)
  rw [show -(N:ℤ)+((2*N:ℕ):ℤ) = N by push_cast; ring] at this
  exact ((mp_zsh hη s).measureReal_preimage this.nullMeasurableSet).symm

/-- **Theorem 7.2** (component law), almost surely, for the three windows. -/
theorem theorem_72 : ∀ᵐ ω ∂nu, ∀ᵐ x ∂Kp ω,
    Tendsto (fun n : ℕ => -Real.log ((Kp ω).real (Win x (-(n:ℤ)) n))/Real.log n) atTop (𝓝 kap) ∧
    Tendsto (fun n : ℕ => -Real.log ((Kp ω).real (Win x 0 n))/Real.log n) atTop (𝓝 kap) ∧
    Tendsto (fun n : ℕ => -Real.log ((Kp ω).real (Win x (-(n:ℤ)) 0))/Real.log n) atTop (𝓝 kap) := by
  filter_upwards [ok_ae,kp_good] with ω o g
  have := MX.prob g.1
  have it (e : ℤ) (s : ℕ) (x : ℤ → Bool) : (zsh e)^[s] x = zsh (s*e) x := by
    induction s generalizing x with
    | zero => simp [zsh_zero]
    | succ s ih =>
      rw [Function.iterate_succ_apply,ih]
      funext z
      simp only [zsh_apply]; congr 1; push_cast; ring
  have R := one_sided g o g.2 (F := fun x n => Win x 0 n) (fun x n => Win_anti (by omega) le_rfl)
    fun x n N s a b c => by
      rw [it,win_shift g.1]
      exact measureReal_mono (fun y w z z1 z2 => w (z+s*1) (by omega) (by omega)) (measure_ne_top _ _)
  have L := one_sided g o (ergodic_neg g) (F := fun x n => Win x (-(n:ℤ)) 0) (fun x n => Win_anti le_rfl (by omega))
    fun x n N s a b c => by
      rw [it,win_shift g.1]
      exact measureReal_mono (fun y w z z1 z2 => w (z+s*(-1)) (by omega) (by omega)) (measure_ne_top _ _)
  filter_upwards [o,R,L] with x a b c
  exact ⟨a.centre g.1,b,c⟩

end Kol.Dk
#print axioms Kol.Dk.theorem_72
