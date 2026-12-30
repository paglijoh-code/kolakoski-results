import MsKron
import MsLevel
import KolakoskiCore.ChvatalCert

/-! structure/mean-square-gaps §10, Proposition 5: the gaps cannot decay too fast. -/
namespace Kol.Tr
open Finset Filter Topology Function
variable {h n : ℕ} {m θ C : ℝ}

/-- g_a = |M_a - m_a|: the gap of the root (`gp_root`: g_a ≤ ν_a). -/
noncomputable def gr (a : ℕ) : ℝ := gp root a
lemma gr_nonneg (a : ℕ) : 0 ≤ gr a := gp_nonneg _ _
/-- m_a is the bias of the other child of K₂, so g_a = |M_a - m_a|. -/
lemma gr_eq (a : ℕ) : gr a = |M a-F a (2,3)| := by
  have s : Sp root := by decide
  have l : lc root = root := by decide
  have r : rc root = (2,3) := by decide
  rw [gr,gp,ite_eq_left s,l,r]; rfl
lemma gr_nu (a : ℕ) : gr a ≤ nu a := gp_root a
lemma root_gr (a : ℕ) : |M (a+1)-M a| ≤ gr a := by
  rw [abs_sub_comm]; exact kid_step root_pc root_kid a

lemma A_step (h : ℕ) : A (h+1) = A h*(3+M h)/2 := L_growth root_pc h

/-- With [Ch]: a limit of the row biases is small. -/
lemma lam_band (hm : Tendsto M atTop (𝓝 m)) : 1.49916 ≤ (3+m)/2 ∧ (3+m)/2 ≤ 1.50084 := by
  have Nt : Tendsto N atTop atTop := tendsto_atTop_mono (fun j => (Nat.le_add_right j 2).trans (N_big j)) tendsto_id
  have PN : ∀ h, (P (N h):ℝ) = A h*((3+M h)/2)+1 := fun h => by
    have e : P (N h) = N (h+1) := (iterate_succ_apply' P h 2).symm
    have := A_step h
    rw [A_eq (h+1)] at this
    rw [e]; linarith
  have inv : Tendsto (fun h => 2/A h) atTop (𝓝 0) := tendsto_const_nhds.div_atTop A_top
  have l1 : Tendsto (fun h => (3+M h)/2) atTop (𝓝 ((3+m)/2)) := (hm.const_add 3).div_const 2
  have up : ∀ ε > (0:ℝ), (3+m)/2 ≤ 1.50084+ε := fun ε he => by
    have r : Tendsto (fun h => (1.50084+ε)*(1+2/A h)) atTop (𝓝 ((1.50084+ε)*(1+0))) := (inv.const_add 1).const_mul _
    rw [add_zero,mul_one] at r
    refine le_of_tendsto_of_tendsto l1 r ?_
    filter_upwards [Nt.eventually (NAT.chvatalBound ε he)] with h hh
    have a1 := A_pos h
    have a2 := A_eq h
    have h1 := hh.1
    rw [PN] at h1
    have e : (1.50084+ε)*(1+2/A h)*A h = (1.50084+ε)*(A h+2) := by field_simp
    refine le_of_mul_le_mul_right ?_ (show 0 < A h by linarith)
    rw [e]
    have : (N h:ℝ) = A h+1 := by linarith
    rw [this] at h1
    nlinarith
  have lo : ∀ ε > (0:ℝ), 1.49916-ε ≤ (3+m)/2 := fun ε he => by
    have r := l1.add (inv.mul_const (1+ε))
    rw [zero_mul,add_zero] at r
    refine ge_of_tendsto r ?_
    filter_upwards [Nt.eventually (NAT.chvatalBound ε he)] with h hh
    have a1 := A_pos h
    have a2 := A_eq h
    have h1 := hh.2
    rw [PN] at h1
    have e : ((3+M h)/2+2/A h*(1+ε))*A h = A h*((3+M h)/2)+2*(1+ε) := by field_simp
    refine le_of_mul_le_mul_right ?_ (show 0 < A h by linarith)
    rw [e]
    have : (N h:ℝ) = A h+1 := by linarith
    rw [this] at h1
    nlinarith
  constructor
  · refine le_of_forall_pos_le_add fun ε he => ?_
    linarith [lo ε he]
  · exact le_of_forall_pos_le_add fun ε he => up ε he

lemma lim_of_sum (h1 : -1 ≤ m) (hs : Summable fun h : ℕ => ((3+m)/2)^(2*h)*(M h-m)^2) :
    Tendsto M atTop (𝓝 m) := by
  have l1 : 1 ≤ (3+m)/2 := by linarith
  have s2 : Summable fun h => (M h-m)^2 := hs.of_nonneg_of_le (fun _ => sq_nonneg _) fun h =>
    le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ l1)
  have := (Real.continuous_sqrt.tendsto _).comp s2.tendsto_atTop_zero
  rw [Real.sqrt_zero] at this
  refine tendsto_iff_norm_sub_tendsto_zero.2 (this.congr fun h => ?_)
  rw [comp_apply,Real.sqrt_sq_eq_abs,Real.norm_eq_abs]

/-- **Proposition 5(i)** (computer-assisted through [Ch]). -/
theorem five_ms_i : ¬ ∃ m : ℝ, -1 ≤ m ∧ m ≤ 1 ∧ Summable fun h : ℕ => ((3+m)/2)^(2*h)*(M h-m)^2 := by
  rintro ⟨m,h1,-,hs⟩
  have hm := lim_of_sum h1 hs
  obtain ⟨b1,b2⟩ := lam_band hm
  set l := (3+m)/2 with hl
  have l0 : 0 < l := by linarith
  have ab : Summable fun h => |M h-m| := by
    have g : Summable fun h : ℕ => ((l^2)⁻¹)^h := summable_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by nlinarith))
    refine (hs.add g).of_nonneg_of_le (fun _ => abs_nonneg _) fun h => ?_
    have e : ((l^2)⁻¹)^h = (l^h)⁻¹^2 := by rw [← inv_pow,← inv_pow,← pow_mul,← pow_mul,Nat.mul_comm]
    have p : l^h*(l^h)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    rw [e,pow_mul',← sq_abs (M h-m)]
    have := sq_nonneg (l^h*|M h-m|-(l^h)⁻¹)
    have q : l^h*|M h-m| * (l^h)⁻¹ = |M h-m| := by rw [mul_right_comm,p,one_mul]
    nlinarith [abs_nonneg (M h-m)]
  have gA : ∀ h, A h ≤ Real.exp (∑ i ∈ range h, |M i-m|)*l^h := fun h => by
    induction h with
    | zero => rw [A_zero,sum_range_zero,Real.exp_zero]; simp
    | succ h ih =>
      rw [A_step,sum_range_succ,Real.exp_add,pow_succ]
      have e1 := Real.add_one_le_exp |M h-m|
      have e2 : (3+M h)/2 ≤ l*Real.exp |M h-m| := by
        have := le_abs_self (M h-m)
        have := abs_nonneg (M h-m)
        have : l*(|M h-m|+1) ≤ l*Real.exp |M h-m| := mul_le_mul_of_nonneg_left e1 l0.le
        nlinarith
      have := mul_le_mul ih e2 (by linarith [(abs_le.1 (M_abs h)).1]) (by positivity)
      calc A h*(3+M h)/2 = A h*((3+M h)/2) := by ring
        _ ≤ _ := this
        _ = _ := by ring
  set C := Real.exp (∑' i, |M i-m|)
  have gC : ∀ h, A h ≤ C*l^h := fun h => (gA h).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (ab.sum_le_tsum _ fun _ _ => abs_nonneg _)) (by positivity))
  let a : ℕ → ℤ := fun h => (N h:ℤ)-1
  have aA : ∀ h, (a h:ℝ) = A h := fun h => by rw [A_eq]; simp only [a]; push_cast; ring
  have at' : Tendsto (fun h => (a h:ℝ)) atTop atTop := by simp only [aA]; exact A_top
  have sq : Summable fun h => ((a (h+1):ℝ)-l*a h)^2 := by
    refine (hs.mul_left (C^2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun h => ?_
    rw [aA,aA,A_step]
    have e : A h*(3+M h)/2-l*A h = A h*((M h-m)/2) := by rw [hl]; ring
    rw [e,mul_pow]
    have a1 := A_pos h
    have h2 : A h^2 ≤ (C*l^h)^2 := pow_le_pow_left₀ (by linarith) (gC h) 2
    calc A h^2*((M h-m)/2)^2 ≤ (C*l^h)^2*(M h-m)^2 :=
          mul_le_mul h2 (by nlinarith [sq_nonneg (M h-m)]) (sq_nonneg _) (sq_nonneg _)
      _ = _ := by rw [mul_pow,pow_mul']; ring
  have int := Kron.integral (a := a) (β := l) (C := C) (by linarith)
    (fun h => by rw [aA,abs_of_nonneg (by linarith [A_pos h])]; exact gC h) sq at'
  have he : Tendsto (fun h => (a (h+1):ℝ)-l*a h) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp sq.tendsto_atTop_zero
    rw [Real.sqrt_zero] at this
    refine (tendsto_zero_iff_abs_tendsto_zero _).2 (this.congr fun k => ?_)
    simp only [comp_apply,Real.sqrt_sq_eq_abs]
  refine HM.no_pisot_in_band (by linarith) (by linarith) int fun θ h0 h1 =>
    Pisot.norm_lt_one_of_tendsto_sub_mul int he (fun K => ⟨K,le_rfl,fun z => ?_⟩) h0 h1
  have := A_pos K
  rw [← aA,z,Int.cast_zero] at this
  linarith

/-! ### (ii) -/

lemma tail_geo (t0 : 0 ≤ θ) (t1 : θ < 1) (hg : ∀ᶠ a in atTop, gr a ≤ C*θ^a) :
    ∃ m, Tendsto M atTop (𝓝 m) ∧ -1 ≤ m ∧ m ≤ 1 ∧ ∀ᶠ h in atTop, |M h-m| ≤ C/(1-θ)*θ^h := by
  obtain ⟨H,hH⟩ := eventually_atTop.1 hg
  have g := (summable_geometric_of_lt_one t0 t1).mul_left C
  have sH : Summable fun a => gr (a+H) := by
    refine ((summable_nat_add_iff H).2 g).of_nonneg_of_le (fun _ => gr_nonneg _) fun a => hH _ (Nat.le_add_left _ _)
  have cs : CauchySeq M := cauchySeq_of_dist_le_of_summable gr
    (fun h => by rw [dist_comm,Real.dist_eq]; exact root_gr h) ((summable_nat_add_iff H).1 sH)
  obtain ⟨m,hm⟩ := cauchySeq_tendsto_of_complete cs
  have mb := le_of_tendsto' hm.abs M_abs
  refine ⟨m,hm,(abs_le.1 mb).1,(abs_le.1 mb).2,eventually_atTop.2 ⟨H,fun h hh => ?_⟩⟩
  have := dist_le_tsum_of_dist_le_of_tendsto gr
    (fun h => by rw [dist_comm,Real.dist_eq]; exact root_gr h) ((summable_nat_add_iff H).1 sH) hm h
  rw [Real.dist_eq] at this
  refine this.trans ((Summable.tsum_le_tsum (fun a => hH (h+a) (by omega))
    (by simpa only [Nat.add_comm h] using (summable_nat_add_iff h).2 ((summable_nat_add_iff H).1 sH))
    (by simpa only [Nat.add_comm h] using (summable_nat_add_iff h).2 g)).trans (le_of_eq ?_))
  simp_rw [pow_add,← mul_assoc]
  rw [tsum_mul_left,tsum_geometric_of_lt_one t0 t1]; ring

/-- The gaps are not O(θ^a) if λθ < 1. -/
lemma not_fast (t0 : 0 ≤ θ) (t1 : θ < 1) (hg : ∀ᶠ a in atTop, gr a ≤ C*θ^a)
    (hl : ∀ m, Tendsto M atTop (𝓝 m) → (3+m)/2*θ < 1) : False := by
  obtain ⟨m,hm,m1,m2,hb⟩ := tail_geo t0 t1 hg
  obtain ⟨H,hH⟩ := eventually_atTop.1 hb
  have q := hl m hm
  have q0 : 0 ≤ (3+m)/2*θ := mul_nonneg (by linarith) t0
  refine five_ms_i ⟨m,m1,m2,(summable_nat_add_iff H).1 ?_⟩
  have g := ((summable_nat_add_iff H).2 (summable_geometric_of_lt_one (sq_nonneg ((3+m)/2*θ))
    (by nlinarith))).mul_left ((C/(1-θ))^2)
  refine g.of_nonneg_of_le (fun a => mul_nonneg (pow_nonneg (by linarith) _) (sq_nonneg _)) fun a => ?_
  have := pow_le_pow_left₀ (abs_nonneg _) (hH (a+H) (Nat.le_add_left _ _)) 2
  rw [sq_abs] at this
  refine (mul_le_mul_of_nonneg_left this (pow_nonneg (by linarith) _)).trans (le_of_eq ?_)
  rw [mul_pow,← pow_mul θ,mul_pow,mul_pow,← pow_mul,← pow_mul]; ring

/-- g_a cannot be O(θ^a) for any θ < 1/1.50084. -/
theorem no_fast (t0 : 0 ≤ θ) (t1 : θ < 1/1.50084) (C : ℝ) : ¬ ∀ᶠ a in atTop, gr a ≤ C*θ^a := fun hg => by
  refine not_fast t0 (t1.trans (by norm_num)) hg fun m hm => ?_
  have := (lam_band hm).2
  rw [lt_div_iff₀ (by norm_num)] at t1
  nlinarith

lemma limsup_low {c : ℝ} (hc : 0 < c) (h : ∀ θ, 0 ≤ θ → θ < c → ¬ ∀ᶠ a in atTop, gr a ≤ 1*θ^a) :
    c ≤ limsup (fun a : ℕ => gr a^(1/(a:ℝ))) atTop := by
  by_contra lt
  obtain ⟨θ,h1,h2⟩ := exists_between (max_lt hc (not_le.1 lt))
  have t0 : 0 < θ := (le_max_left _ _).trans_lt h1
  have bd : IsBoundedUnder (· ≤ ·) atTop fun a : ℕ => gr a^(1/(a:ℝ)) := by
    refine isBoundedUnder_of ⟨2,fun a => ?_⟩
    rcases Nat.eq_zero_or_pos a with rfl | p
    · simp
    have g2 : gr a ≤ 2 := gp_le root_pc a
    have ha : (1:ℝ) ≤ a := by exact_mod_cast p
    calc gr a^(1/(a:ℝ)) ≤ 2^(1/(a:ℝ)) := Real.rpow_le_rpow (gr_nonneg a) g2 (by positivity)
      _ ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one (by linarith)]; exact ha)
      _ = 2 := Real.rpow_one 2
  refine h θ t0.le h2 ?_
  filter_upwards [eventually_lt_of_limsup_lt ((le_max_right _ _).trans_lt h1) bd,eventually_gt_atTop 0] with a h3 h4
  have := pow_le_pow_left₀ (Real.rpow_nonneg (gr_nonneg a) _) h3.le a
  rwa [one_div,Real.rpow_inv_natCast_pow (gr_nonneg a) h4.ne',← one_mul (θ^a)] at this

/-- **Proposition 5(ii)** (computer-assisted through [Ch]). -/
theorem five_ms_ii : 1/1.50084 ≤ limsup (fun a : ℕ => gr a^(1/(a:ℝ))) atTop :=
  limsup_low (by norm_num) fun _ t0 t1 => no_fast t0 t1 1
example : (0.666:ℝ) < 1/1.50084 := by norm_num

/-- Proposition 5(ii), second part: if 2 has a density δ. -/
theorem five_ms_ii' {δ : ℝ} (hd : Tendsto (fun x : ℕ => ((seg 0 x).count true:ℝ)/x) atTop (𝓝 δ)) :
    1/(1+δ) ≤ limsup (fun a : ℕ => gr a^(1/(a:ℝ))) atTop := by
  have d0 : 0 ≤ δ := ge_of_tendsto' hd fun x => by positivity
  have hM : Mean (2*δ-1) := by rw [mean_iff]; convert hd using 2; ring
  -- the rows converge to the same mean
  have Nt : Tendsto N atTop atTop := tendsto_atTop_mono (fun j => (Nat.le_add_right j 2).trans (N_big j)) tendsto_id
  have hm : Tendsto M atTop (𝓝 (2*δ-1)) := by
    have i1 : Tendsto (fun h => 1/A h) atTop (𝓝 0) := tendsto_const_nhds.div_atTop A_top
    have t := ((Tendsto.comp hM Nt).mul (i1.const_add 1)).sub (i1.const_mul (dd 1))
    rw [add_zero,mul_one,mul_zero,sub_zero] at t
    refine t.congr fun h => ?_
    have a1 := A_pos h
    have a2 := A_eq h
    have n0 : (N h:ℝ) = A h+1 := by linarith
    have e : M h = (dd (N h)-dd 1)/A h := by
      change D h root/L h root = _
      have : P^[h] root.1 = 1 := it_one h
      unfold D; rw [this]; rfl
    rw [e,comp_apply,n0]
    have : A h+1 ≠ 0 := by linarith
    field_simp
  have dl : 0 < δ := by
    have := (lam_band hm).1
    linarith
  refine limsup_low (by positivity) fun θ t0 t1 hg => not_fast t0 (t1.trans ?_) hg fun m h' => ?_
  · rw [div_lt_one (by linarith)]; linarith
  · rw [tendsto_nhds_unique h' hm]
    rw [lt_div_iff₀ (by linarith)] at t1
    linarith

/-- §9, Remark 5: ν_a² = O(θ^a) needs θ ≥ 1.50084^{-2}. -/
theorem remark_five {C₀ : ℝ} (t0 : 0 ≤ θ) (hν : ∀ a, nu a^2 ≤ C₀*θ^a) : (1/1.50084)^2 ≤ θ := by
  by_contra lt
  have C0 : 0 ≤ C₀ := by have := (sq_nonneg _).trans (hν 0); simpa using this
  refine no_fast (Real.sqrt_nonneg θ) ((Real.sqrt_lt' (by norm_num)).2 (not_le.1 lt)) √C₀
    (Eventually.of_forall fun a => (gr_nu a).trans ?_)
  have := Real.sqrt_le_sqrt (hν a)
  rwa [Real.sqrt_sq (nu_nonneg a),Real.sqrt_mul C0,show √(θ^a) = √θ^a by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity),← mul_pow,Real.mul_self_sqrt t0]] at this

/-- §9, Remark 5: so Theorem 8(b) can never be used with B > 3.01. -/
theorem remark_five_B {C₀ : ℝ} (t0 : 0 < θ) (hν : ∀ a, nu a^2 ≤ C₀*θ^a) :
    1+Real.log (1/θ)/Real.log 1.500075 < 3.01 := by
  have h := remark_five t0.le hν
  have l0 : 0 < Real.log 1.500075 := Real.log_pos (by norm_num)
  have h1 : Real.log (1/θ) ≤ 2*Real.log 1.50084 := by
    have : 1/θ ≤ 1.50084^2 := by
      rw [div_le_iff₀ t0]
      have := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 1.50084^2 by norm_num)
      norm_num at this ⊢; linarith
    have := Real.log_le_log (by positivity) this
    rwa [Real.log_pow,Nat.cast_ofNat] at this
  have h2 : Real.log 1.50084 ≤ Real.log 1.500075+0.00052 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1.50084/1.500075 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at this
    norm_num at this ⊢; linarith
  have h3 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 1.500075 by norm_num)
  norm_num at h3
  have : Real.log (1/θ)/Real.log 1.500075 < 2.01 := by rw [div_lt_iff₀ l0]; norm_num at h1 h2 ⊢; linarith
  linarith

/-! ### (iii) -/

/-- S_h = A_h M_h is an integer. -/
lemma S_int (h : ℕ) : ∃ s : ℤ, A h*M h = s := by
  refine ⟨d (seg (P^[h] root.1) (P^[h] root.2)),?_⟩
  rw [← dd_seg ((it_le h).2 (by decide)),mul_comm]
  exact FL root_pc h

/-- M_h ≠ 0 for infinitely many h. -/
lemma M_ne : ∃ᶠ h in atTop, M h ≠ 0 := fun ev => by
  obtain ⟨H,hH⟩ := eventually_atTop.1 ev
  have p : ∀ n, 2^n*(N (H+n)-1) = 3^n*(N H-1) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      have z : M (H+n) = 0 := not_not.1 (hH (H+n) (Nat.le_add_right _ _))
      have a := A_step (H+n)
      rw [z,add_zero,A_eq,A_eq] at a
      have n1 := N_big (H+n)
      have n2 := N_big (H+n+1)
      have : 2*(N (H+n+1)-1) = 3*(N (H+n)-1) := by
        have : (2*(N (H+n+1)-1:ℕ):ℝ) = 3*(N (H+n)-1:ℕ) := by
          rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]; push_cast; linarith
        exact_mod_cast this
      change 2^(n+1)*(N (H+n+1)-1) = _
      rw [pow_succ,mul_assoc,this,pow_succ,mul_right_comm,← ih]; ring
  have q := N_big H
  have := (Nat.Coprime.pow (N H) (N H) (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left ⟨_,(p (N H)).symm⟩
  have := Nat.le_of_dvd (by omega) this
  have : N H < 2^N H := Nat.lt_two_pow_self
  omega

/-- **Proposition 5(iii)**, standard axioms only: the sum is taken in [0, ∞]. -/
theorem five_ms_iii (hM : Tendsto M atTop (𝓝 0)) :
    ∃ᶠ h in atTop, ENNReal.ofReal (1/A h) ≤ ∑' a, ENNReal.ofReal (gr (h+a)) := by
  refine M_ne.mono fun h hh => ?_
  by_cases hs : Summable fun a => gr (h+a)
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => gr_nonneg _) hs]
    refine ENNReal.ofReal_le_ofReal ?_
    have s := (summable_nat_add_iff h).1 (by simpa only [Nat.add_comm h] using hs)
    have := dist_le_tsum_of_dist_le_of_tendsto gr
      (fun h => by rw [dist_comm,Real.dist_eq]; exact root_gr h) s hM h
    rw [Real.dist_eq,sub_zero] at this
    refine le_trans ?_ this
    obtain ⟨z,hz⟩ := S_int h
    have a1 := A_pos h
    have z0 : z ≠ 0 := fun q => by
      rw [q,Int.cast_zero] at hz
      exact hh ((mul_eq_zero.1 hz).resolve_left (by linarith))
    have : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs z0
    rw [← hz,abs_mul,abs_of_nonneg (by linarith)] at this
    rw [div_le_iff₀ (by linarith)]; linarith
  · have : ∑' a, ENNReal.ofReal (gr (h+a)) = ⊤ := by
      by_contra q
      refine hs ((ENNReal.summable_toReal q).congr fun a => ?_)
      exact ENNReal.toReal_ofReal (gr_nonneg _)
    rw [this]; exact le_top

end Kol.Tr
