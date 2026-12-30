import MtCut

/-!
# structure/matched-counts, §5: the laws on the histories, and the two bounds of Theorem B
-/

namespace Kol.Mt
open List hiding cons
open Set MeasureTheory Filter Topology
open scoped ENNReal
open Kol.Dk (Sw Sw_ofFn Sw_congr Sw_mono Sw_add Sw_mul Sw_nonneg Sw_one)
variable {s t ε : ℝ} {k m : ℕ}

/-- The law of (13): k fair bits, then a law on {0,1}^m carried back by the bijections `ap (r p)`. -/
noncomputable def Tr (k : ℕ) (r : List Bool → List Bool → Bool) (be : List Bool → ℝ) (v : List Bool) : ℝ :=
  if v.length < k then (1/2)^v.length else (1/2)^k*be (ap (r (v.take k)) (v.drop k))

lemma Tr_add {r : List Bool → List Bool → Bool} {be : List Bool → ℝ} (h : Add m be) (h1 : be [] = 1) :
    Add (k+m) (Tr k r be) := fun v hv => by
  have len (i : Bool) : (v++[i]).length = v.length+1 := by simp
  rcases lt_trichotomy (v.length+1) k with g | g | g
  · rw [Tr,Tr,Tr,ite_eq_left (by rw [len]; exact g),ite_eq_left (by rw [len]; exact g),
      ite_eq_left (by omega),len,len,pow_succ]; ring
  · have dp (i : Bool) : (v++[i]).drop k = [] := List.drop_of_length_le (by rw [len]; omega)
    rw [Tr,Tr,Tr,ite_eq_right (by rw [len]; omega),ite_eq_right (by rw [len]; omega),
      ite_eq_left (by omega),dp,dp,ap_nil,ap_nil,h1,← g,pow_succ]; ring
  · have tk (i : Bool) : (v++[i]).take k = v.take k := List.take_append_of_le_length (by omega)
    have dp (i : Bool) : (v++[i]).drop k = v.drop k++[i] := List.drop_append_of_le_length (by omega)
    rw [Tr,Tr,Tr,ite_eq_right (by rw [len]; omega),ite_eq_right (by rw [len]; omega),
      ite_eq_right (by omega),tk,tk,dp,dp,ap_snoc,ap_snoc,← mul_add]
    have a := h (ap (r (v.take k)) (v.drop k)) (by rw [length_ap,List.length_drop]; omega)
    rw [← a]
    cases r (v.take k) (v.drop k)
    · rfl
    · exact congrArg _ (add_comm _ _)

/-- (13) and (14). -/
lemma transport (ht : 0 ≤ t) (a : Option Bool) (hk : 1 ≤ k) {be : List Bool → ℝ} {κ σ F : ℝ}
    (h : Add m be) (h1 : be [] = 1) (h0 : ∀ c, 0 ≤ be c)
    (b1 : ∀ c : List Bool, c.length = m → be c ≤ ((W true c).length:ℝ)^t*Real.exp (-(m*F)+σ))
    (b2 : ∀ c : List Bool, c.length ≤ m → be c ≤ Real.exp (σ-c.length*κ)) :
    ∃ la : List Bool → ℝ, Add (k+m) la ∧ la [] = 1 ∧ (∀ v, 0 ≤ la v) ∧
      (∀ v : List Bool, v.length = k+m →
        la v ≤ (1/2)^k*(((ut a v).length:ℝ)^t*Real.exp (-(m*F)+σ))) ∧
      (∀ v : List Bool, v.length ≤ k → la v = (1/2)^v.length) ∧
      ∀ v : List Bool, k ≤ v.length → v.length ≤ k+m →
        la v ≤ (1/2)^k*Real.exp (σ-((v.length:ℝ)-k)*κ) := by
  have e (p : List Bool) : ∃ s : List Bool → Bool, p ≠ [] →
      ∀ w, ((W true (ap s w)).length:ℝ) ≤ (ut a (p++w)).length := by
    by_cases hp : p = []
    · exact ⟨fun _ => false,fun h => (h hp).elim⟩
    · obtain ⟨s,hs⟩ := two_c a hp; exact ⟨s,fun _ => hs⟩
  choose r hr using e
  refine ⟨Tr k r be,Tr_add h h1,?_,fun v => ?_,fun v hv => ?_,fun v hv => ?_,fun v hv hv' => ?_⟩
  · rw [Tr,ite_eq_left (by simp; omega)]; simp
  · rw [Tr]; split_ifs
    · positivity
    · exact mul_nonneg (by positivity) (h0 _)
  · rw [Tr,ite_eq_right (by omega)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (b1 _ (by rw [length_ap,List.length_drop]; omega)).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ ht) (Real.exp_pos _).le)
    have := hr (v.take k) (List.ne_nil_of_length_pos (by rw [List.length_take]; omega)) (v.drop k)
    rwa [List.take_append_drop] at this
  · rw [Tr]; split_ifs with g
    · rfl
    · have g : v.length = k := by omega
      rw [List.drop_of_length_le (by omega),ap_nil,h1,mul_one,g]
  · rw [Tr,ite_eq_right (by omega)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := b2 (ap (r (v.take k)) (v.drop k)) (by rw [length_ap,List.length_drop]; omega)
    rwa [length_ap,List.length_drop,Nat.cast_sub hv] at this

/-! ### Borel–Cantelli -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma bor_can {Y : ℕ → Ω → ℝ} {a : ℕ → ℝ} (h0 : ∀ n ω, 0 ≤ Y n ω) (hi : ∀ n, Integrable (Y n) μ)
    (ha : Summable a) (h : ∀ᶠ n in atTop, ∫ ω, Y n ω ∂μ ≤ a n) [IsFiniteMeasure μ] :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Y n ω < 1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have ha' := (summable_nat_add_iff N).2 ha
  have b (n : ℕ) : μ {ω | 1 ≤ Y (n+N) ω} ≤ ENNReal.ofReal (a (n+N)) := by
    have q := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (h0 (n+N))) (hi (n+N)) 1
    rw [one_mul] at q
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (q.trans (hN _ (by omega)))
  have fin : ∑' n, μ {ω | 1 ≤ Y (n+N) ω} ≠ ∞ :=
    ne_top_of_le_ne_top ha'.tsum_ofReal_ne_top (tsum_le_tsum b)
  filter_upwards [ae_eventually_notMem fin] with ω hω
  obtain ⟨M,hM⟩ := eventually_atTop.1 hω
  refine eventually_atTop.2 ⟨M+N,fun n hn => ?_⟩
  have := hM (n-N) (by omega)
  rw [not_le,Nat.sub_add_cancel (by omega)] at this
  exact this

variable [IsProbabilityMeasure μ] {b : ℕ} {S : Ω → List Bool → Bool}

/-- The mean of a matched sum is the product of the two sums divided by 2^n. -/
lemma mean_sum (H : Sgn b μ S) (n : ℕ) (f G : List Bool → ℝ) :
    Integrable (fun ω => Sw n fun v => f v*G (ap (S ω) v)) μ ∧
    ∫ ω, Sw n (fun v => f v*G (ap (S ω) v)) ∂μ = Sw n f*Sw n G/2^n := by
  have D (v : List Bool) (hv : v.length = n) : Dp S n fun ω => f v*G (ap (S ω) v) :=
    Dp_ap' hv.le fun w => f v*G w
  simp only [Sw_ofFn]
  constructor
  · exact integrable_finsetSum _ fun i _ => (D _ (by simp)).int H
  · rw [integral_finsetSum _ fun i _ => (D _ (by simp)).int H]
    have e (i : Fin n → Bool) : ∫ ω, f (List.ofFn i)*G (ap (S ω) (List.ofFn i)) ∂μ =
        f (List.ofFn i)*(Sw n G/2^n) := by
      rw [integral_const_mul,uniform H (List.ofFn i) G,List.length_ofFn]
    simp only [e]
    rw [← Finset.sum_mul,Sw_ofFn]; ring

/-- **The upper bound in Theorem B**, for all exponents s, t ≥ 0. -/
theorem up_B (H : Sgn b μ S) (hs : 0 ≤ s) (ht : 0 ≤ t) (a a' : Option Bool) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, Sw n (fun v => (hh (ut a v))^s*(hh (ut a' (ap (S ω) v)))^t) ≤
      Real.exp (n*(Pr s+Pr t-Real.log 2+η)) := by
  have p (n : ℕ) (ω : Ω) : 0 ≤ Sw n (fun v => (hh (ut a v))^s*(hh (ut a' (ap (S ω) v)))^t) :=
    Sw_nonneg (fun v => mul_nonneg (Real.rpow_nonneg (hh_pos _).le _) (Real.rpow_nonneg (hh_pos _).le _)) n
  have ev (t : ℝ) (ht : 0 ≤ t) (a : Option Bool) : ∀ᶠ n : ℕ in atTop,
      Sw n (fun v => (hh (ut a v))^t) ≤ Real.exp (n*(Pr t+η/4)) := by
    filter_upwards [(two_d ht a).2.eventually (gt_mem_nhds (show Pr t < Pr t+η/4 by linarith)),
      eventually_gt_atTop 0] with n h hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_lt_iff₀ hn'] at h
    rw [← Real.log_le_iff_le_exp (Sw_pos (fun v => Real.rpow_pos_of_pos (hh_pos _) t) n)]
    linarith
  have sm : Summable fun n : ℕ => Real.exp (-(η/2))^n := by
    refine summable_geometric_of_lt_one (Real.exp_pos _).le ?_
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have := bor_can (μ := μ) (Y := fun n ω => Real.exp (-(n*(Pr s+Pr t-Real.log 2+η)))*
      Sw n (fun v => (hh (ut a v))^s*(hh (ut a' (ap (S ω) v)))^t))
    (fun n ω => mul_nonneg (Real.exp_pos _).le (p n ω))
    (fun n => (mean_sum H n (fun v => (hh (ut a v))^s) (fun v => (hh (ut a' v))^t)).1.const_mul _) sm (by
      filter_upwards [ev s hs a,ev t ht a'] with n h1 h2
      rw [integral_const_mul,(mean_sum H n (fun v => (hh (ut a v))^s) (fun v => (hh (ut a' v))^t)).2]
      have q := mul_le_mul h1 h2 (Sw_nonneg (fun v => Real.rpow_nonneg (hh_pos _).le _) n) (Real.exp_pos _).le
      have e : (2:ℝ)^n = Real.exp (n*Real.log 2) := by
        rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
      rw [e]
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right q (Real.exp_pos _).le)
        (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← Real.exp_add,← Real.exp_sub,← Real.exp_add,← Real.exp_nat_mul]
      congr 1; ring)
  filter_upwards [this] with ω h
  filter_upwards [h] with n h
  have q := mul_lt_mul_of_pos_left h (Real.exp_pos (n*(Pr s+Pr t-Real.log 2+η)))
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul,mul_one] at q
  exact q.le

lemma log_sub : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/n) atTop (𝓝 0) := by
  refine of_sublin (fun n => Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) fun η hη =>
    ⟨η-1-Real.log η,fun n => ?_⟩
  have p : (0:ℝ) < (n:ℝ)+1 := by positivity
  have := Real.log_le_sub_one_of_pos (mul_pos hη p)
  rw [Real.log_mul hη.ne' p.ne'] at this
  linarith

/-- **The lower bound in Theorem B**, for exponents that have the laws of Lemma 6. -/
theorem low_B (H : Sgn 2 μ S) (hs : 0 ≤ s) (ht : 0 ≤ t) (a a' : Option Bool) (hε : 0 < ε)
    (Fs : Fam s ε) (Ft : Fam t ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, Real.exp (n*(Pr s+Pr t-Real.log 2-3*ε)) ≤
      Sw n (fun v => ((ut a v).length:ℝ)^s*((ut a' (ap (S ω) v)).length:ℝ)^t) := by
  obtain ⟨κ1,hκ1,σ1,m1,p1,l1,B1⟩ := Fs
  obtain ⟨κ2,hκ2,σ2,m2,p2,l2,B2⟩ := Ft
  have L2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ρ := κ1+κ2-Real.log 2 with hρ
  have ρ0 : 0 < ρ := by linarith
  set r := Real.exp (-ρ) with hr
  have r0 : 0 < r := Real.exp_pos _
  have r1 : r < 1 := by rw [hr,← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  let w : ℕ → ℝ := fun n => σ1 n+σ2 n
  have w0 (n : ℕ) : 0 ≤ w n := add_nonneg (p1 n) (p2 n)
  let k : ℕ → ℕ := fun n => ⌈(w n+2*Real.log ((n:ℝ)+1))/Real.log 2⌉₊+1
  have k1 (n : ℕ) : 1 ≤ k n := by simp [k]
  have ln (n : ℕ) : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have lw : Tendsto (fun n : ℕ => w n/n) atTop (𝓝 0) := by
    have := l1.add l2
    rw [add_zero] at this
    exact this.congr fun n => (add_div _ _ _).symm
  have lk : Tendsto (fun n : ℕ => (k n:ℝ)/n) atTop (𝓝 0) := by
    have z : Tendsto (fun n : ℕ => (2:ℝ)/n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have up := z.add ((lw.add (log_sub.const_mul 2)).mul_const (Real.log 2)⁻¹)
    simp only [mul_zero,zero_mul,add_zero] at up
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
      (fun n => by positivity) fun n => ?_
    have q : (k n:ℝ) ≤ (w n+2*Real.log ((n:ℝ)+1))/Real.log 2+2 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ (w n+2*Real.log ((n:ℝ)+1))/Real.log 2 by
        have := w0 n; have := ln n; positivity)).le
      simp only [k]; push_cast; linarith
    refine (div_le_div_of_nonneg_right q (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    ring
  have two (n : ℕ) : (1/2:ℝ)^n = Real.exp (-(n*Real.log 2)) := by
    rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),one_div,inv_pow]
  have small (n : ℕ) : (1/2:ℝ)^(k n)*Real.exp (w n) ≤ 1/((n:ℝ)+1)^2 := by
    have a : w n+2*Real.log ((n:ℝ)+1) ≤ k n*Real.log 2 := by
      rw [← div_le_iff₀ L2]
      refine (Nat.le_ceil _).trans ?_
      simp only [k]; push_cast; linarith
    have e : 1/((n:ℝ)+1)^2 = Real.exp (-(2*Real.log ((n:ℝ)+1))) := by
      rw [Real.exp_neg,show (2:ℝ) = (2:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log (by positivity),one_div]
    rw [e,two,← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  -- the laws
  have laws (n : ℕ) : ∃ la et : List Bool → ℝ, k n ≤ n →
      (∫ ω, (Qm la et (S ω) [] n-1)^2 ∂μ ≤ 4/(1-r)*(1/((n:ℝ)+1)^2)) ∧
      ∀ ω, Qm la et (S ω) [] n ≤ Real.exp (n*Real.log 2-((n:ℝ)-k n)*(Pr s+Pr t-2*ε)+w n)*
        Sw n (fun v => ((ut a v).length:ℝ)^s*((ut a' (ap (S ω) v)).length:ℝ)^t) := by
    by_cases hn : k n ≤ n
    swap
    · exact ⟨0,0,fun h => (hn h).elim⟩
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
    have hmn : m ≤ n := by omega
    obtain ⟨b1,A1,o1,q1,u1,v1⟩ := B1 m
    obtain ⟨b2,A2,o2,q2,u2,v2⟩ := B2 m
    obtain ⟨la,La,lo,l0,lu,lk,lv⟩ := transport hs a (k1 n) A1 o1 q1 u1 v1
    obtain ⟨et,Ea,eo,e0,eu,ek,ev⟩ := transport ht a' (k1 n) A2 o2 q2 u2 v2
    rw [← hm] at La Ea lu eu lv ev
    have hm' : (m:ℝ) = (n:ℝ)-k n := by rw [eq_sub_iff_add_eq]; exact_mod_cast (by omega : m+k n = n)
    refine ⟨la,et,fun _ => ⟨?_,fun ω => ?_⟩⟩
    · have M (la : List Bool → ℝ) (κ : ℝ) (σ : ℕ → ℝ) (k0 : 0 ≤ κ) (sm : Monotone σ) (s0 : ∀ n, 0 ≤ σ n)
          (lk : ∀ v : List Bool, v.length ≤ k n → la v = (1/2)^v.length)
          (lv : ∀ v : List Bool, k n ≤ v.length → v.length ≤ n →
            la v ≤ (1/2)^(k n)*Real.exp (σ m-((v.length:ℝ)-k n)*κ)) (v : List Bool) (hv : v.length < n) :
          la v ≤ (fun j : ℕ => (1/2:ℝ)^(min j (k n))*Real.exp (σ n-((j:ℝ)-k n)*κ)) v.length := by
        show _ ≤ (1/2:ℝ)^(min v.length (k n))*_
        rcases le_total v.length (k n) with g | g
        · rw [lk v g,min_eq_left g]
          refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
          have g : (v.length:ℝ) ≤ k n := by exact_mod_cast g
          have := mul_nonneg (sub_nonneg.2 g) k0
          linarith [s0 n]
        · rw [min_eq_right g]
          exact (lv v g hv.le).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (by linarith [sm hmn])) (by positivity))
      have k1' : 0 ≤ κ1 := by linarith
      have k2' : 0 ≤ κ2 := by linarith
      have f := lemma_four H La Ea l0 e0 lo eo
        (M := fun j : ℕ => (1/2:ℝ)^(min j (k n))*Real.exp (σ1 n-((j:ℝ)-k n)*κ1))
        (M' := fun j : ℕ => (1/2:ℝ)^(min j (k n))*Real.exp (σ2 n-((j:ℝ)-k n)*κ2)) (M la κ1 σ1 k1' m1 p1 lk lv)
        (M et κ2 σ2 k2' m2 p2 ek ev) (k n) n hn le_rfl
      have one (ω : Ω) : Qm la et (S ω) [] (k n) = 1 := by
        rw [Qm]
        have : Sw (k n) (fun x => la ([]++x)*et (ap (S ω) ([]++x))) = Sw (k n) fun _ => (1/4:ℝ)^(k n)*1 :=
          Sw_congr _ fun x hx => by
            rw [List.nil_append,lk x hx.le,ek _ (by rw [length_ap]; exact hx.le),length_ap,hx,← mul_pow]
            norm_num
        rw [this,Sw_mul,Sw_one,← mul_pow,← mul_pow]; norm_num
      simp only [one] at f
      refine f.trans ?_
      have g : ∑ j ∈ Finset.Ico (k n) n, 2^j*(((1/2:ℝ)^(min j (k n))*Real.exp (σ1 n-((j:ℝ)-k n)*κ1))*
          ((1/2)^(min j (k n))*Real.exp (σ2 n-((j:ℝ)-k n)*κ2))) =
          (1/2)^(k n)*Real.exp (w n)/r^(k n)*∑ j ∈ Finset.Ico (k n) n, r^j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [min_eq_right (Finset.mem_Ico.1 hj).1,hr,← Real.exp_nat_mul,← Real.exp_nat_mul,two,
          show (2:ℝ)^j = Real.exp (j*Real.log 2) by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]]
        simp only [← Real.exp_add,← Real.exp_sub]
        congr 1; simp only [w]; rw [hρ]; ring
      have g2 := geom_sum_Ico_le_of_lt_one (m := k n) (n := n) r0.le r1
      have r2 : 0 < 1-r := by linarith
      calc _ = 2^2*((1/2)^(k n)*Real.exp (w n)/r^(k n)*∑ j ∈ Finset.Ico (k n) n, r^j) := by rw [← g]
        _ ≤ 2^2*((1/2)^(k n)*Real.exp (w n)/r^(k n)*(r^(k n)/(1-r))) := by gcongr
        _ = 4/(1-r)*((1/2)^(k n)*Real.exp (w n)) := by
            have := (pow_pos r0 (k n)).ne'; field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (small n) (by positivity)
    · rw [Qm]
      have b (v : List Bool) (hv : v.length = n) : la v*et (ap (S ω) v) ≤
          Real.exp (-(((n:ℝ)-k n)*(Pr s+Pr t-2*ε))+w n)*
            (((ut a v).length:ℝ)^s*((ut a' (ap (S ω) v)).length:ℝ)^t) := by
        have h1 := lu v hv
        have h2 := eu (ap (S ω) v) (by rw [length_ap,hv])
        have half : (1/2:ℝ)^(k n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h1 := h1.trans (mul_le_of_le_one_left (by positivity) half)
        have h2 := h2.trans (mul_le_of_le_one_left (by positivity) half)
        refine (mul_le_mul h1 h2 (e0 _) (by positivity)).trans ?_
        rw [mul_mul_mul_comm,← Real.exp_add,mul_comm]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
        rw [← hm']
        have := m1 hmn; have := m2 hmn
        simp only [w]; linarith
      have q := Sw_mono n b
      rw [Sw_mul] at q
      simp only [List.nil_append]
      refine (mul_le_mul_of_nonneg_left q (by positivity)).trans (le_of_eq ?_)
      rw [show (2:ℝ)^n = Real.exp (n*Real.log 2) by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],
        ← mul_assoc,← Real.exp_add]
      congr 2; ring
  choose la et h using laws
  have kn : ∀ᶠ n : ℕ in atTop, k n ≤ n := by
    filter_upwards [lk.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),eventually_gt_atTop 0] with n h hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_lt_one hn'] at h; exact_mod_cast h.le
  have sm : Summable fun n : ℕ => 4*(4/(1-r)*(1/((n:ℝ)+1)^2)) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    refine ((this.mul_left (4/(1-r))).mul_left 4).congr fun n => ?_
    push_cast; rfl
  have D (n : ℕ) : Dp S n fun ω => 4*(Qm (la n) (et n) (S ω) [] n-1)^2 := by
    have := Dp_Qm (s := S) (la n) (et n) [] n
    rw [List.length_nil,zero_add] at this
    exact this.comp fun x => 4*(x-1)^2
  have bc := bor_can (μ := μ) (Y := fun n ω => 4*(Qm (la n) (et n) (S ω) [] n-1)^2)
    (fun n ω => by positivity) (fun n => (D n).int H) sm (by
      filter_upwards [kn] with n hn
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h n hn).1 (by norm_num))
  have fin : ∀ᶠ n : ℕ in atTop, Real.log 2+k n*|Pr s+Pr t-2*ε|+w n ≤ n*ε := by
    have z : Tendsto (fun n : ℕ => (Real.log 2)/n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have := (z.add (lk.mul_const |Pr s+Pr t-2*ε|)).add lw
    simp only [zero_mul,add_zero] at this
    filter_upwards [this.eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with n h hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_mul_eq_mul_div,← add_div,← add_div,div_lt_iff₀ hn'] at h
    linarith
  filter_upwards [bc] with ω hω
  filter_upwards [hω,kn,fin] with n h1 h2 h3
  have q : 1/2 < Qm (la n) (et n) (S ω) [] n := by nlinarith
  have b := q.le.trans ((h n h2).2 ω)
  set X := Sw n (fun v => ((ut a v).length:ℝ)^s*((ut a' (ap (S ω) v)).length:ℝ)^t)
  set Y := n*Real.log 2-((n:ℝ)-k n)*(Pr s+Pr t-2*ε)+w n with hY
  have c := mul_le_mul_of_nonneg_left b (Real.exp_pos (-Y)).le
  rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at c
  refine le_trans ?_ c
  rw [show (1/2:ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num,
    ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left (le_abs_self (Pr s+Pr t-2*ε)) (Nat.cast_nonneg (α := ℝ) (k n))
  rw [hY]; linarith

end
#print axioms up_B
#print axioms low_B
end Kol.Mt
