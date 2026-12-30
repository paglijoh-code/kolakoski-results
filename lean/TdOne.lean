import TdTwo

/-!
# `structure/two-decays`, Theorem 1

`Gd` is the integral of the decreasing function y ↦ D_⌊y⌋, `heights` is (4.2) before the limit, `three`
is Fact 3, and `one`, `one_log` are the two parts of Theorem 1.
-/
namespace Kol.Td
open Kol Filter Topology Finset

/-! ### From heights to windows -/

/-- The integral of D_⌊·⌋ from 0 to y. -/
noncomputable def Gd (y : ℝ) : ℝ := ∑ k ∈ range ⌊y⌋₊, Dw k+(y-⌊y⌋₊)*Dw ⌊y⌋₊

lemma Gd_step {y z : ℝ} (hy : 0 ≤ y) (h1 : y ≤ z) (h2 : z ≤ y+1) : (z-y)*Dw ⌊z⌋₊ ≤ Gd z-Gd y := by
  have a1 := Nat.floor_le hy
  have a2 := Nat.lt_floor_add_one y
  have a3 := Nat.floor_le (hy.trans h1)
  have a4 := Nat.floor_mono h1
  have a5 : ⌊z⌋₊ ≤ ⌊y⌋₊+1 := by
    rw [← Nat.floor_add_one hy]; exact Nat.floor_mono h2
  unfold Gd
  rcases (show ⌊z⌋₊ = ⌊y⌋₊ ∨ ⌊z⌋₊ = ⌊y⌋₊+1 by omega) with e | e
  · rw [e]; linarith
  · rw [e,sum_range_succ]
    have := Dw_succ ⌊y⌋₊
    push_cast
    nlinarith

lemma Gd_nat (s : ℕ) : Gd s = ∑ k ∈ range s, Dw k := by simp [Gd]

lemma Gd_le {y : ℝ} (hy : 0 ≤ y) {n : ℕ} (h : y < n) : Gd y ≤ ∑ k ∈ range n, Dw k := by
  have a1 := Nat.floor_le hy
  have a2 := Nat.lt_floor_add_one y
  have a3 : ⌊y⌋₊+1 ≤ n := (Nat.floor_lt hy).2 h
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 a3) fun k _ _ => Dw_nonneg k)
  rw [sum_range_succ,Gd]
  have := Dw_nonneg ⌊y⌋₊
  nlinarith

lemma Gd_sum {θ : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1) (a n : ℕ) :
    θ*∑ i ∈ Ico a (a+n+1), Dw ⌊θ*i⌋₊ ≤ θ*Dw ⌊θ*a⌋₊+Gd (θ*(a+n:ℕ))-Gd (θ*a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ico_succ_top (by omega),mul_add]
    have h : θ*(a+(n+1):ℕ) = θ*(a+n:ℕ)+θ := by push_cast; ring
    have := Gd_step (y := θ*(a+n:ℕ)) (z := θ*(a+(n+1):ℕ)) (by positivity) (by linarith) (by linarith)
    rw [show θ*(a+(n+1):ℕ)-θ*(a+n:ℕ) = θ by linarith] at this
    rw [show a+n+1 = a+(n+1) by ring] at ih
    linarith

/-- (4.1): δ_i ≤ D_⌊θi⌋ + q^i with q = (9/13)2^θ. -/
theorem four_one {θ : ℝ} (θ0 : 0 < θ) (i : ℕ) : de i ≤ Dw ⌊θ*i⌋₊+(9/13*2^θ)^i := by
  refine (de_le i ⌊θ*i⌋₊).trans (add_le_add_right ?_ _)
  rw [mul_pow,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.rpow_natCast (2^θ),← Real.rpow_mul (by norm_num),← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))

/-- (4.2), before the limit. -/
theorem heights {θ A : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1) (hq : 9/13*(2:ℝ)^θ < 1) {s : ℕ}
    (hA : ⌈(s:ℝ)/θ⌉₊ < ⌈A*s/θ⌉₊) :
    ∑ i ∈ Ico ⌈(s:ℝ)/θ⌉₊ ⌈A*s/θ⌉₊, de i ≤
      1/θ*∑ k ∈ Ico s ⌈A*s⌉₊, Dw k+(Dw s+(9/13*(2:ℝ)^θ)^s/(1-9/13*(2:ℝ)^θ)) := by
  set q := 9/13*(2:ℝ)^θ with eq
  have q0 : 0 < q := by positivity
  set a := ⌈(s:ℝ)/θ⌉₊
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_lt hA
  have a1 : (s:ℝ) ≤ θ*a := by have := Nat.le_ceil ((s:ℝ)/θ); rw [div_le_iff₀ θ0] at this; linarith
  have a2 : θ*a ≤ s+1 := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ (s:ℝ)/θ by positivity)).le
    have h := mul_le_mul_of_nonneg_left this θ0.le
    rw [mul_add,mul_div_cancel₀ _ θ0.ne'] at h
    linarith
  have a3 : θ*(a+n:ℕ) < A*s := by
    have : a+n < ⌈A*s/θ⌉₊ := by omega
    have := Nat.lt_ceil.1 this
    rw [lt_div_iff₀ θ0] at this; linarith
  have a4 : (s:ℝ) < ⌈A*s⌉₊ := by
    have := Nat.le_ceil (A*s)
    have : θ*a ≤ θ*(a+n:ℕ) := by push_cast; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    linarith
  have h1 := Gd_sum θ0 θ1 a n
  have h2 : Gd (θ*(a+n:ℕ)) ≤ ∑ k ∈ range ⌈A*s⌉₊, Dw k :=
    Gd_le (by positivity) (a3.trans_le (Nat.le_ceil _))
  have h3 : Gd s ≤ Gd (θ*a) := by
    have := Gd_step (Nat.cast_nonneg s) a1 a2
    have := mul_nonneg (sub_nonneg.2 a1) (Dw_nonneg ⌊θ*a⌋₊)
    linarith
  rw [Gd_nat] at h3
  have h4 : Dw ⌊θ*a⌋₊ ≤ Dw s := Dw_anti (Nat.le_floor a1)
  have h5 := sum_range_add_sum_Ico Dw (show s ≤ ⌈A*s⌉₊ from by exact_mod_cast a4.le)
  have h6 : ∑ i ∈ Ico a (a+n+1), Dw ⌊θ*i⌋₊ ≤ 1/θ*∑ k ∈ Ico s ⌈A*s⌉₊, Dw k+Dw s := by
    refine le_of_mul_le_mul_left ?_ θ0
    rw [mul_add,← mul_assoc,mul_one_div_cancel θ0.ne',one_mul]
    have := mul_le_mul_of_nonneg_left h4 θ0.le
    linarith
  have h7 : ∑ i ∈ Ico a (a+n+1), q^i ≤ q^s/(1-q) := by
    refine (geom_sum_Ico_le_of_lt_one q0.le hq).trans ?_
    refine div_le_div_of_nonneg_right (pow_le_pow_of_le_one q0.le hq.le ?_) (by linarith)
    have : (s:ℝ) ≤ a := a1.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) θ1)
    exact_mod_cast this
  rw [hn]
  refine (sum_le_sum fun i _ => four_one θ0 i).trans ?_
  rw [sum_add_distrib]
  linarith

/-! ### Fact 3 -/

/-- There are at most 2^{t+1} types, so p_t ≥ 2^{-t-1}. -/
lemma pt_low (t : ℕ) : 1/2^(t+1) ≤ pt t := by
  refine le_ls (ps_one t) (Eventually.frequently ?_)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h1 := cs (t := t) (N := N) (subset_refl (range N))
  rw [card_range,div_self (Nat.cast_pos.2 hN).ne',one_pow] at h1
  have h2 : (((range N).image (ty t)).card:ℝ) ≤ 2^(t+1) := by exact_mod_cast types_card t (range N)
  have h5 : 0 ≤ ps t N := sum_nonneg fun _ _ => sq_nonneg _
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right h2 h5]

lemma rate_le {r C : ℝ} (hp : ∃ᶠ t : ℕ in atTop, pt t ≤ C*Real.exp (-r*t)) : r ≤ Real.log 2 := by
  by_contra h
  push Not at h
  have h1 : Tendsto (fun t : ℕ => C*2*Real.exp (-(r-Real.log 2)*t)) atTop (𝓝 (C*2*0)) := by
    refine (Real.tendsto_exp_atBot.comp ?_).const_mul _
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (by linarith)
  rw [mul_zero] at h1
  obtain ⟨t,a,b⟩ := (hp.and_eventually (h1.eventually_lt_const one_pos)).exists
  have c := (pt_low t).trans a
  rw [div_le_iff₀ (by positivity)] at c
  have e : Real.exp (-(r-Real.log 2)*t) = Real.exp (-r*t)*2^t := by
    rw [show -(r-Real.log 2)*t = -r*t+t*Real.log 2 by ring,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [e] at b
  rw [pow_succ] at c
  linarith

lemma A_big {r A : ℝ} (hr : 0 < r) (hl : r ≤ Real.log 2) (hA : 0.842/r < A) : 1.2 < A := by
  have := Real.log_two_lt_d9
  rw [div_lt_iff₀ hr] at hA
  nlinarith

/-- Fact 3: D_k → 0. -/
theorem three {A c : ℝ} (hA : 1.2 < A) (h : ∃ᶠ s : ℕ in atTop, ∑ k ∈ Ico s ⌈A*s⌉₊, Dw k < c) :
    Tendsto Dw atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (c/(0.2*ε))
  obtain ⟨s,a,b,s1⟩ := (h.and_eventually (h1.and (eventually_gt_atTop 0))).exists
  have s0 : (0:ℝ) < s := Nat.cast_pos.2 s1
  have h2 := Nat.le_ceil (A*s)
  have h3 : (s:ℝ) < ⌈A*s⌉₊ := by nlinarith
  have h4 : s < ⌈A*s⌉₊ := by exact_mod_cast h3
  filter_upwards [eventually_ge_atTop ⌈A*s⌉₊] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Dw_nonneg n)]
  have h5 := card_nsmul_le_sum (Ico s ⌈A*s⌉₊) Dw (Dw n) fun k hk => Dw_anti ((mem_Ico.1 hk).2.le.trans hn)
  rw [Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub h4.le] at h5
  rw [div_lt_iff₀ (by positivity)] at b
  by_contra h6
  push Not at h6
  have h7 : 0.2*(s:ℝ) ≤ ⌈A*s⌉₊-s := by nlinarith
  have : 0.2*(s:ℝ)*ε ≤ (⌈A*s⌉₊-s)*Dw n := mul_le_mul h7 h6 hε.le (by nlinarith)
  linarith

/-! ### Theorem 1 -/

lemma log_bb : Real.log bb < 0.842 := by
  have h1 := Real.log_two_lt_d9
  have h2 : Real.log (14/13) ≤ 0.0743 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    exact le_trans (by norm_num) (Real.quadratic_le_exp_of_nonneg (by norm_num))
  rw [bb,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  push_cast; linarith

lemma bb_pos : 0 < bb := by unfold bb; positivity
lemma bb_one : 1 ≤ bb := by unfold bb; norm_num

lemma pow_exp (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℕ => ((t:ℝ)+1)^n*Real.exp (-c*t)) atTop (𝓝 0) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop (k := n) hc).tendsto_div_nhds_zero
  have h1 : Tendsto (fun t : ℕ => (t:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := (h.comp h1).mul_const (Real.exp c)
  rw [zero_mul] at h2
  refine h2.congr fun t => ?_
  simp only [Function.comp]
  rw [div_mul_eq_mul_div,div_eq_iff (Real.exp_pos _).ne',mul_assoc,← Real.exp_add]
  congr 2; ring

lemma root {m n : ℕ} (hn : n ≠ 0) (h : (2:ℝ)^m < (13/9)^n) : (2:ℝ)^((m:ℝ)/n) < 13/9 := by
  refine lt_of_pow_lt_pow_left₀ n (by norm_num) ?_
  rwa [← Real.rpow_natCast ((2:ℝ)^((m:ℝ)/n)),← Real.rpow_mul (by norm_num),div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn),
    Real.rpow_natCast]

lemma two_rpow : 9/13*(2:ℝ)^(0.53:ℝ) < 1 := by
  have h := root (m := 53) (n := 100) (by norm_num) (by norm_num)
  rw [show ((53:ℕ):ℝ)/(100:ℕ) = 0.53 by norm_num] at h
  linarith

/-- **Theorem 1**: if p_t ≤ C'e^{-rt} for large t and, for some A > 0.842/r, the sum of D_k over s ≤ k < As is
below 3.06 for infinitely many s, then #2-#1 is o(N). -/
theorem one {r C A : ℝ} (hr : 0 < r) (hp : ∀ᶠ t : ℕ in atTop, pt t ≤ C*Real.exp (-r*t)) (hA : 0.842/r < A)
    (hs : ∃ᶠ s : ℕ in atTop, ∑ k ∈ Ico s ⌈A*s⌉₊, Dw k < 3.06) : Tr.Mean 0 := by
  have A1 := A_big hr (rate_le hp.frequently) hA
  have hD := three A1 hs
  refine ms_zero (le_antisymm ?_ ms_nonneg)
  by_contra h0
  push Not at h0
  have m1 := ms_ninth
  obtain ⟨c₀,c0,C₀,-,key⟩ := two hD h0 (κ := 1/10000) (by norm_num) (by norm_num)
  set q := 9/13*(2:ℝ)^(0.53:ℝ) with eq
  have q1 : q < 1 := two_rpow
  have q0 : 0 < q := by positivity
  have A0 : 0 < A := by linarith
  have hc : 0 < r-Real.log bb/A := by
    have := log_bb
    rw [div_lt_iff₀ hr] at hA
    rw [sub_pos,div_lt_iff₀ A0]; linarith
  have t1 : Tendsto (fun s : ℕ => Dw s+q^s/(1-q)) atTop (𝓝 (0+0/(1-q))) :=
    hD.add ((tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1).div_const _)
  rw [zero_div,add_zero] at t1
  have t2 := (pow_exp C₀ hc).const_mul C
  rw [mul_zero] at t2
  have t3 : Tendsto (fun s : ℕ => ⌈A*s/0.53⌉₊) atTop atTop := by
    refine tendsto_nat_ceil_atTop.comp ?_
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop A0).atTop_div_const (by norm_num)
  have b0 := bb_pos
  obtain ⟨s,h1,h2,h3,h4,s5⟩ := (hs.and_eventually ((t1.eventually_lt_const (show (0:ℝ) < 0.003 by norm_num)).and
    ((t3.eventually hp).and ((t3.eventually (t2.eventually_lt_const (show 0 < c₀/bb by positivity))).and
      (eventually_ge_atTop 5))))).exists
  have s5 : (5:ℝ) ≤ s := by exact_mod_cast s5
  set i₁ := ⌈A*s/0.53⌉₊
  set i₀ := ⌈(s:ℝ)/0.53⌉₊
  have e1 : A*s/0.53 ≤ i₁ := Nat.le_ceil _
  have e0 : (i₀:ℝ) < s/0.53+1 := Nat.ceil_lt_add_one (by positivity)
  have e2 : (s:ℝ)/0.53 ≤ i₀ := Nat.le_ceil _
  have lt : i₀ < i₁ := by
    have : (i₀:ℝ) < i₁ := by
      refine e0.trans_le (le_trans ?_ e1)
      rw [div_add_one (by norm_num)]
      gcongr
      nlinarith
    exact_mod_cast this
  have i1 : 1 ≤ i₀ := Nat.ceil_pos.2 (by positivity)
  have h5 := heights (θ := 0.53) (A := A) (s := s) (by norm_num) (by norm_num) two_rpow lt
  have h6 : ∑ i ∈ Ico i₀ i₁, de i ≤ 2*(3-ms)*(1-1/10000) := by
    rw [← eq] at h5
    refine h5.trans ?_
    have : 1/0.53*∑ k ∈ Ico s ⌈A*s⌉₊, Dw k ≤ 1/0.53*3.06 := mul_le_mul_of_nonneg_left h1.le (by norm_num)
    have e : (1/0.53*3.06:ℝ) ≤ 5.7736 := by norm_num
    linarith
  have h7 := (key i₀ i₁ i1 lt h6).trans h3
  have h8 : bb^i₀ ≤ bb*Real.exp (Real.log bb/A*i₁) := by
    have : bb^i₀ = Real.exp (Real.log bb*i₀) := by rw [mul_comm,Real.exp_nat_mul,Real.exp_log b0]
    rw [this]
    nth_rw 2 [← Real.exp_log b0]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have l0 := Real.log_nonneg bb_one
    have : (i₀:ℝ) ≤ i₁/A+1 := by
      have : (s:ℝ)/0.53 ≤ i₁/A := by rw [le_div_iff₀ A0]; refine le_trans (le_of_eq ?_) e1; ring
      linarith
    have := mul_le_mul_of_nonneg_left this l0
    refine this.trans (le_of_eq ?_); ring
  have t0 : (0:ℝ) < (i₁:ℝ)+1 := by positivity
  have h9 : c₀ ≤ C*Real.exp (-r*i₁)*((i₁:ℝ)+1)^C₀*bb^i₀ := by
    rw [mul_one_div,mul_one_div,div_div,div_le_iff₀ (by positivity)] at h7
    linarith
  have hC : 0 < C*Real.exp (-r*i₁) := by
    by_contra hn
    push Not at hn
    have : C*Real.exp (-r*i₁)*((i₁:ℝ)+1)^C₀*bb^i₀ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn (by positivity)) (by positivity)
    linarith
  have h10 := h9.trans (mul_le_mul_of_nonneg_left h8 (by positivity))
  rw [lt_div_iff₀ b0] at h4
  have e3 : Real.exp (-(r-Real.log bb/A)*i₁) = Real.exp (-r*i₁)*Real.exp (Real.log bb/A*i₁) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e3] at h4
  linarith

/-- Theorem 1 as printed: the lower limit is taken in the extended reals, and the letter 2 has density 1/2. -/
theorem one' {r C A : ℝ} (hr : 0 < r) (hp : ∀ᶠ t : ℕ in atTop, pt t ≤ C*Real.exp (-r*t)) (hA : 0.842/r < A)
    (hs : liminf (fun s : ℕ => ((∑ k ∈ Ico s ⌈A*s⌉₊, Dw k:ℝ):EReal)) atTop < ((3.06:ℝ):EReal)) :
    Tendsto (fun x : ℕ => ((seg 0 x).count true:ℝ)/x) atTop (𝓝 (1/2)) := by
  have := (Tr.mean_iff 0).1 (one hr hp hA ((frequently_lt_of_liminf_lt (by isBoundedDefault) hs).mono
    fun s h => EReal.coe_lt_coe_iff.1 h))
  rwa [add_zero] at this

lemma harm (s n : ℕ) (h : 0 < s) : ∑ k ∈ Ico s (s+n+1), 1/(k:ℝ) ≤ 1/s+Real.log ((s+n:ℕ)/s) := by
  have hs : (0:ℝ) < s := Nat.cast_pos.2 h
  induction n with
  | zero => simp [hs.ne']
  | succ n ih =>
    rw [show s+(n+1)+1 = s+n+1+1 by ring,sum_Ico_succ_top (by omega)]
    have p1 : (0:ℝ) < (s+n:ℕ) := Nat.cast_pos.2 (by omega)
    have p2 : (0:ℝ) < (s+n+1:ℕ) := Nat.cast_pos.2 (by omega)
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos p2 p1)
    have h2 : Real.log ((s+(n+1):ℕ)/s) = Real.log ((s+n:ℕ)/s)+Real.log ((s+n+1:ℕ)/(s+n:ℕ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1
      rw [show s+(n+1) = s+n+1 by ring]; field_simp
    have h3 : 1-((s+n+1:ℕ)/(s+n:ℕ):ℝ)⁻¹ = 1/(s+n+1:ℕ) := by
      rw [inv_div]; field_simp; push_cast; ring
    rw [h3] at h1
    linarith

/-- The second condition of Theorem 1 holds if D_k ≤ c/k for all large k and c·log(0.842/r) < 3.06. -/
theorem one_log {r C c : ℝ} (hr : 0 < r) (hp : ∀ᶠ t : ℕ in atTop, pt t ≤ C*Real.exp (-r*t))
    (hc : ∀ᶠ k : ℕ in atTop, Dw k ≤ c/k) (hl : c*Real.log (0.842/r) < 3.06) : Tr.Mean 0 := by
  have hr2 := rate_le hp.frequently
  have h0 : (0:ℝ) < 0.842/r := by positivity
  set c' := max c 0
  have c0 : 0 ≤ c' := le_max_right _ _
  have hl' : c'*Real.log (0.842/r) < 3.06 := by
    rcases max_cases c 0 with ⟨e,-⟩ | ⟨e,-⟩ <;> simp only [c',e]
    · exact hl
    · norm_num
  have cont : Tendsto (fun x => c'*Real.log x) (𝓝[>] (0.842/r)) (𝓝 (c'*Real.log (0.842/r))) :=
    ((Real.continuousAt_log h0.ne').const_mul c').tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨A,h1,hA⟩ := ((cont.eventually_lt_const hl').and self_mem_nhdsWithin).exists
  have hA : 0.842/r < A := hA
  have A1 := A_big hr hr2 hA
  refine one hr hp hA (Eventually.frequently ?_)
  have h2 := (tendsto_const_div_atTop_nhds_zero_nat c').eventually_lt_const (sub_pos.2 h1)
  obtain ⟨K,hK⟩ := eventually_atTop.1 hc
  filter_upwards [h2,eventually_ge_atTop K,eventually_gt_atTop 0] with s a b s0
  have hs : (0:ℝ) < s := Nat.cast_pos.2 s0
  have h3 : s < ⌈A*s⌉₊ := Nat.lt_ceil.2 (by nlinarith)
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_lt h3
  have h4 : ((s+n:ℕ):ℝ) < A*s := Nat.lt_ceil.1 (by omega)
  have h5 : Real.log ((s+n:ℕ)/s) ≤ Real.log A :=
    Real.log_le_log (div_pos (Nat.cast_pos.2 (by omega)) hs) (by rw [div_le_iff₀ hs]; exact h4.le)
  calc ∑ k ∈ Ico s ⌈A*s⌉₊, Dw k ≤ ∑ k ∈ Ico s ⌈A*s⌉₊, c'*(1/(k:ℝ)) := sum_le_sum fun k hk => by
        rw [mul_one_div]
        exact (hK k (b.trans (mem_Ico.1 hk).1)).trans
          (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    _ = c'*∑ k ∈ Ico s (s+n+1), 1/(k:ℝ) := by rw [← mul_sum,hn]
    _ ≤ c'*(1/s+Real.log A) := mul_le_mul_of_nonneg_left ((harm s n s0).trans (add_le_add_right h5 _)) c0
    _ = c'/s+c'*Real.log A := by ring
    _ < _ := by linarith

end Kol.Td
