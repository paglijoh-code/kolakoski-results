import CrMean

/-! critical-order, Theorem 6 and Proposition 7.1. -/
namespace Kol.Cr
open Kol.Dk hiding Y
open Kol.CX Filter Topology Finset MeasureTheory
open Kol.DZ.Ray hiding EX

/-- M₀ = 2 log 2·s^D. -/
noncomputable def M0 : ℝ := 2*Real.log 2*ss^DD
lemma ss_pos : 0 < ss := div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
lemma M0_pos : 0 < M0 := mul_pos (mul_pos two_pos (Real.log_pos (by norm_num))) (Real.rpow_pos_of_pos ss_pos _)
lemma C0_M0 (m : ℝ) : C0*m/M0 = 4^(-DD)*m/(rh*Real.log 2) := by
  have a := Real.rpow_pos_of_pos ss_pos DD
  have l2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have r := rh_pos
  unfold C0 M0; field_simp

lemma cluster_mem {u : ℕ → ℝ} {y : ℝ} (h : MapClusterPt y atTop u) :
    liminf (fun n => (u n:EReal)) atTop ≤ y := by
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨d,h1,h2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  refine lt_of_le_of_lt (liminf_le_of_frequently_le ?_) h2
  exact (h.frequently (Iio_mem_nhds (EReal.coe_lt_coe_iff.1 h1))).mono fun n hn =>
    EReal.coe_le_coe_iff.2 (le_of_lt hn)

/-- **Theorem 6**: if m < M₀, then p(n)/n^ρ has no limit, and every number in [C₀·m/M₀, C₀] is a
limit point. -/
theorem theorem_six (h : MFin) (hm : ⨆ k, EX k < M0) :
    liminf (fun n : ℕ => ((ps n/(n:ℝ)^rh:ℝ):EReal)) atTop ≤ ((C0*(⨆ k, EX k)/M0:ℝ):EReal) ∧
    C0*(⨆ k, EX k)/M0 < C0 ∧
    (C0:EReal) ≤ limsup (fun n : ℕ => ((ps n/(n:ℝ)^rh:ℝ):EReal)) atTop ∧
    (¬∃ L : ℝ, Tendsto (fun n : ℕ => ps n/(n:ℝ)^rh) atTop (𝓝 L)) ∧
    ∀ y ∈ Set.Icc (C0*(⨆ k, EX k)/M0) C0, MapClusterPt y atTop fun n : ℕ => ps n/(n:ℝ)^rh := by
  have c := Ph4_cont h
  have lt : C0*(⨆ k, EX k)/M0 < C0 := by
    rw [div_lt_iff₀ M0_pos]; exact mul_lt_mul_of_pos_left hm C0_pos
  have low : ∃ s, Ph4 s ≤ C0*(⨆ k, EX k)/M0 := by
    obtain ⟨s,-,hs⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 (zero_le_one (α := ℝ))) c.continuousOn
    refine ⟨s,?_⟩
    rw [C0_M0,← four_mean h]
    have := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one (α := ℝ))
      (intervalIntegrable_const (c := Ph4 s)) (c.intervalIntegrable _ _) fun x hx => hs hx
    simpa using this
  have top : ∃ s, C0 ≤ Ph4 s := by
    obtain ⟨s,-,hs⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (zero_le_one (α := ℝ))) c.continuousOn
    refine ⟨s,not_lt.1 fun hlt => ?_⟩
    have all (t : ℝ) : Ph4 t ≤ Ph4 s := by
      obtain ⟨x,hx,e⟩ := range_eq ▸ Set.mem_range_self (f := Ph4) t
      rw [← e]; exact hs hx
    obtain ⟨d,h1,h2⟩ := exists_between hlt
    have U := (four_u h).eventually (gt_mem_nhds (show 0 < d-Ph4 s by linarith))
    obtain ⟨n,a,b⟩ := ((five_b h2).and_eventually U).exists
    linarith [all (tt n)]
  have pts : ∀ y ∈ Set.Icc (C0*(⨆ k, EX k)/M0) C0, MapClusterPt y atTop fun n : ℕ => ps n/(n:ℝ)^rh := by
    intro y hy
    obtain ⟨s,hs⟩ := low
    obtain ⟨t,ht⟩ := top
    exact (four_points h y).2 (mem_range_of_exists_le_of_exists_ge c ⟨s,hs.trans hy.1⟩ ⟨t,hy.2.trans ht⟩)
  refine ⟨cluster_mem (pts _ ⟨le_rfl,lt.le⟩),lt,five_limsup,?_,pts⟩
  rintro ⟨L,hL⟩
  have q (y : ℝ) (hy : MapClusterPt y atTop fun n : ℕ => ps n/(n:ℝ)^rh) : y = L :=
    eq_of_nhds_neBot (Filter.NeBot.mono hy (inf_le_inf_left _ hL))
  have a := q _ (pts _ ⟨le_rfl,lt.le⟩)
  have b := q _ (pts _ ⟨lt.le,le_rfl⟩)
  linarith

/-- What m < ∞ gives: the exact order of p(n), λ ~ β, and H(n) = ρ log n + O(1). -/
theorem conseq (h : MFin) :
    (∃ c B : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ ps n/(n:ℝ)^rh ∧ ps n/(n:ℝ)^rh ≤ B) ∧
    (nm ≪ fm ∧ fm ≪ nm) ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |ent n-rh*Real.log n| ≤ C := by
  obtain ⟨c,c0,hc⟩ := order_low
  obtain ⟨B,hB⟩ := order_iff.2 h
  exact ⟨⟨c,B,c0,hc.and hB⟩,two_a ⟨B,hB⟩⟩

lemma yy_mean (n : ℕ) : ∫ v, yy (ch Pd [] v n) ∂fm = 4*(3/2)^n := by
  rw [int_ch]
  have := mean_yy n
  have e : (3:ℝ)^n = 2^n*(3/2)^n := by rw [← mul_pow]; norm_num
  rw [e] at this
  exact mul_left_cancel₀ (show (2:ℝ)^n ≠ 0 by positivity) (by rw [this]; ring)

/-- **Proposition 7.1(a)**: under Weakley's order of the lengths, m ≤ 2. -/
theorem seven_a (h : ∀ (k : ℕ) (v w : R), (ch Pd [] v k).length ≤ (ch Pd [] w (k+1)).length) (k : ℕ) :
    EX k ≤ 2 := by
  have main (k : ℕ) : EX (k+1) ≤ 2 := by
    obtain ⟨v,hv⟩ := exists_integral_le (μ := fm) (dep_F (S := Pd) (t := []) yy k).integrable
    rw [yy_mean] at hv
    rw [EX_Xe]
    have b (w : R) : (2/3:ℝ) ≤ Xe k w := by
      have : yy (ch Pd [] v k) ≤ yy (ch Pd [] w (k+1)) := by
        unfold yy; have := h k v w; gcongr
      rw [Xe_eq,le_div_iff₀ (by positivity)]; linarith
    have t : (2/3:ℝ)^(-DD) = 2 := by
      rw [Real.rpow_neg (by norm_num),← Real.inv_rpow (by norm_num)]; norm_num [q_DD]
    calc ∫ v, Xe k v^(-DD) ∂fm ≤ ∫ _, (2:ℝ) ∂fm := integral_mono (F_int (fun x => x^(-DD)) k)
          (integrable_const _) fun w => t ▸ Real.rpow_le_rpow_of_nonpos (by norm_num) (b w) (by linarith [DD_pos])
      _ = 2 := by simp
  cases k with
  | zero => rw [EX_01]; exact main 0
  | succ k => exact main k

/-! ### Correia's condition -/

lemma DD_two : DD ≤ 2 := by
  by_contra c
  have := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 3/2 by norm_num) (not_le.1 c)
  rw [q_DD] at this; norm_num at this

/-- sup E X_k^(−2) < ∞ implies m < ∞. -/
theorem square_enough (h : ∃ B : ℝ, ∀ k, ∫ v, Xe k v^(-2:ℝ) ∂fm ≤ B) : MFin := by
  obtain ⟨B,hB⟩ := h
  have main (k : ℕ) : EX (k+1) ≤ 1+B := by
    rw [EX_Xe]
    calc ∫ v, Xe k v^(-DD) ∂fm ≤ ∫ v, (1+Xe k v^(-2:ℝ)) ∂fm := by
          refine integral_mono (F_int (fun x => x^(-DD)) k) ((integrable_const 1).add (F_int (fun x => x^(-2:ℝ)) k)) fun v => ?_
          have x0 := Xe_pos k v
          rcases le_total 1 (Xe k v) with c | c
          · have := Real.rpow_le_one_of_one_le_of_nonpos c (neg_nonpos.2 DD_pos.le)
            have : 0 ≤ Xe k v^(-2:ℝ) := by positivity
            linarith
          · have := Real.rpow_le_rpow_of_exponent_ge x0 c (neg_le_neg DD_two)
            linarith
      _ = 1+∫ v, Xe k v^(-2:ℝ) ∂fm := by
          have := integral_add (integrable_const (1:ℝ)) (F_int (fun x => x^(-2:ℝ)) k)
          rw [this]; simp
      _ ≤ _ := by linarith [hB k]
  refine ⟨1+B,?_⟩
  rintro _ ⟨k,rfl⟩
  cases k with
  | zero => simp only [EX_01]; exact main 0
  | succ k => exact main k

lemma pow_two_bound {x : ℝ} (hx : 0 < x) : x^(-DD) ≤ 1+DD/2*((x^2)⁻¹-1) := by
  have : x^(-DD) = (1+((x^2)⁻¹-1))^(DD/2) := by
    rw [add_sub_cancel,← Real.rpow_natCast,← Real.rpow_neg hx.le,← Real.rpow_mul hx.le]
    congr 1; push_cast; ring
  rw [this]
  exact rpow_one_add_le_one_add_mul_self (by linarith [show 0 < (x^2)⁻¹ by positivity])
    (by linarith [DD_pos]) (by linarith [DD_two])

lemma pair_one {d : ℝ} (h : |d| ≤ 1/3) : ((1+d)^(-DD)+(1-d)^(-DD))/2 ≤ 1+5*d^2 := by
  obtain ⟨a,b⟩ := abs_le.1 h
  have p1 : 0 < 1+d := by linarith
  have p2 : 0 < 1-d := by linarith
  have t : d^2 ≤ 1/9 := by nlinarith
  have k : (((1+d)^2)⁻¹+((1-d)^2)⁻¹)/2 ≤ 1+5*d^2 := by
    have e : (((1+d)^2)⁻¹+((1-d)^2)⁻¹)/2 = (1+d^2)/(1-d^2)^2 := by
      have : 1-d^2 ≠ 0 := by linarith
      have r : (1-d^2)^2 = (1+d)^2*(1-d)^2 := by ring
      rw [r]; field_simp; ring
    rw [e,div_le_iff₀ (pow_pos (by linarith) 2)]
    nlinarith [mul_nonneg (sq_nonneg d) (show 0 ≤ 2-9*d^2 by linarith),pow_nonneg (sq_nonneg d) 3]
  have := DD_two
  have := DD_pos
  nlinarith [pow_two_bound p1,pow_two_bound p2,mul_nonneg (show 0 ≤ DD/2 by linarith)
    (show 0 ≤ 1+5*d^2-(((1+d)^2)⁻¹+((1-d)^2)⁻¹)/2 by linarith),
    mul_nonneg (show 0 ≤ 1-DD/2 by linarith) (sq_nonneg d)]

lemma pair_scale {Z d : ℝ} (hZ : 0 < Z) (h : |d| ≤ Z/3) :
    ((Z+d)^(-DD)+(Z-d)^(-DD))/2 ≤ Z^(-DD)*(1+5*(d/Z)^2) := by
  have a : |d/Z| ≤ 1/3 := by rw [abs_div,abs_of_pos hZ,div_le_iff₀ hZ]; linarith
  obtain ⟨b,c⟩ := abs_le.1 a
  have e1 : Z+d = Z*(1+d/Z) := by field_simp
  have e2 : Z-d = Z*(1-d/Z) := by field_simp
  rw [e1,e2,Real.mul_rpow hZ.le (by linarith),Real.mul_rpow hZ.le (by linarith)]
  have := mul_le_mul_of_nonneg_left (pair_one a) (show 0 ≤ Z^(-DD) by positivity)
  linarith

lemma ch_pad (v : R) : ∀ n, Pad (ch Pd [] v n)
  | 0 => pad_rt none
  | n+1 => (ch_pad v n).step _
lemma ch_big (v : R) : ∀ n, 4*(4/3:ℝ)^n ≤ yy (ch Pd [] v n)
  | 0 => by simp [ch,yy]
  | n+1 => by
    have := (yy_step (ch_pad v n) (v n)).1
    have := ch_big v n
    rw [ch,pow_succ]; linarith

/-- **Proposition 7.1(b)**: Correia's condition on the frequencies gives m < ∞. -/
theorem seven_b {C η : ℝ} (hη : 0 < η) (h : ∀ w : List Bool, DB.Smooth w → 2 ≤ w.length →
    |(w.count true:ℝ)/w.length-1/2| ≤ C*(Real.log w.length)^(-1/2-η)) : MFin := by
  set a := Real.log (4/3) with ha
  have a0 : 0 < a := Real.log_pos (by norm_num)
  set g : ℕ → ℝ := fun n => C^2*(((n:ℝ)+1)*a)^(-1-2*η) with hg
  have g0 (n : ℕ) : 0 ≤ g n := by positivity
  have gs : Summable g := by
    have : Summable fun n : ℕ => (((n+1:ℕ):ℝ))^(-1-2*η) :=
      (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
    refine (this.mul_left (C^2*a^(-1-2*η))).congr fun n => ?_
    rw [hg]; simp only []
    rw [Real.mul_rpow (by positivity) a0.le]; push_cast; ring
  have pt (n : ℕ) (v : R) :
      (Xx [] (n+1) (Pd true (ch Pd [] v n))^(-DD)+Xx [] (n+1) (Pd false (ch Pd [] v n))^(-DD))/2 ≤
        Xx [] n (ch Pd [] v n)^(-DD)*(1+5*g n) := by
    set u := ch Pd [] v n
    set L : ℝ := zz u-4 with hL
    have ln (e : Bool) : ((Pd e u).length:ℝ) = L := by
      have := yy_Pd e u; unfold yy at this; linarith
    have cf : ((Pd true u).count true:ℝ)+(Pd false u).count true = L := by
      have c := count_flip u
      rw [← length_Pd true u] at c
      rw [← ln true]; exact_mod_cast c
    set d : ℝ := (Pd true u).count true-L/2 with hd
    have z1 : zz (Pd true u) = 3/2*zz u+d := by unfold zz at *; rw [ln true]; linarith
    have z2 : zz (Pd false u) = 3/2*zz u-d := by unfold zz at *; rw [ln false]; linarith
    have Zp := zz_pos u
    have c1 : (0:ℝ) ≤ (Pd true u).count true := Nat.cast_nonneg _
    have c2 : (0:ℝ) ≤ (Pd false u).count true := Nat.cast_nonneg _
    have dL : |d| ≤ L/2 := abs_le.2 ⟨by linarith,by linarith⟩
    have big : (4/3:ℝ)^(n+1) ≤ L := by
      have := ch_big v (n+1)
      rw [ch,yy_Pd] at this
      have : (4/3:ℝ) ≤ (4/3)^(n+1) := by
        rw [pow_succ]; nlinarith [one_le_pow₀ (show (1:ℝ) ≤ 4/3 by norm_num) (n := n)]
      linarith
    have Lp : 0 < L := lt_of_lt_of_le (by positivity) big
    have L2 : 2 ≤ (Pd true u).length := by rw [length_Pd]; omega
    have sm := h _ ((ch_pad v n).step true).smooth L2
    rw [ln true] at sm
    have lg : ((n:ℝ)+1)*a ≤ Real.log L := by
      have := Real.log_le_log (by positivity) big
      rwa [Real.log_pow,Nat.cast_add,Nat.cast_one] at this
    have na : 0 < ((n:ℝ)+1)*a := by positivity
    have q : (d/(3/2*zz u))^2 ≤ g n := by
      have e : |d/(3/2*zz u)| ≤ |((Pd true u).count true:ℝ)/L-1/2| := by
        have : ((Pd true u).count true:ℝ)/L-1/2 = d/L := by rw [hd]; field_simp
        rw [this,abs_div,abs_div,abs_of_pos Lp,abs_of_pos (by positivity : 0 < 3/2*zz u)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) Lp (by linarith)
      have f := pow_le_pow_left₀ (abs_nonneg _) (e.trans sm) 2
      rw [sq_abs,mul_pow,← Real.rpow_natCast (Real.log L ^ _),← Real.rpow_mul (na.le.trans lg)] at f
      refine f.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C))
      rw [show (-1/2-η)*((2:ℕ):ℝ) = -1-2*η by push_cast; ring]
      exact Real.rpow_le_rpow_of_nonpos na lg (by linarith)
    have pr := pair_scale (Z := 3/2*zz u) (d := d) (by positivity) (by linarith)
    have w0 : 0 < zz [] := zz_pos _
    have x (y : ℝ) (hy : 0 ≤ y) : (y/(zz []*(3/2)^(n+1)))^(-DD) = y^(-DD)*(zz []*(3/2)^(n+1))^DD := by
      rw [Real.div_rpow hy (by positivity),Real.rpow_neg (x := zz []*_) (by positivity)]; field_simp
    have x' : (zz u/(zz []*(3/2)^n))^(-DD) = (3/2*zz u)^(-DD)*(zz []*(3/2)^(n+1))^DD := by
      rw [← x _ (by positivity)]; congr 1; rw [pow_succ]; field_simp
    have d3 := abs_le.1 dL
    unfold Xx
    rw [z1,z2,x _ (by linarith),x _ (by linarith),x']
    have k0 : 0 ≤ (zz []*(3/2)^(n+1))^DD := by positivity
    have := mul_le_mul_of_nonneg_right (pr.trans (mul_le_mul_of_nonneg_left
      (show 1+5*(d/(3/2*zz u))^2 ≤ 1+5*g n by linarith) (by positivity))) k0
    linarith
  have st (n : ℕ) : EX (n+2) ≤ EX (n+1)*(1+5*g n) := by
    have e : EX (n+2) = ∫ v, (Xx [] (n+1) (Pd true (ch Pd [] v n))^(-DD)+
        Xx [] (n+1) (Pd false (ch Pd [] v n))^(-DD))/2 ∂fm := by
      rw [EX_Xe,Xe_int (n+1) fun x => x^(-DD),Ew_snoc,← int_ch]
    rw [e,EX_Xe,← integral_mul_const]
    exact integral_mono (dep_F (fun u => (Xx [] (n+1) (Pd true u)^(-DD)+Xx [] (n+1) (Pd false u)^(-DD))/2) n).integrable
      ((F_int (fun x => x^(-DD)) n).mul_const _) (pt n)
  have all (n : ℕ) : EX (n+1) ≤ Real.exp (5*∑ i ∈ range n, g i) := by
    induction n with
    | zero => rw [EX_Xe]; simp [Xe_zero]
    | succ n ih =>
      rw [sum_range_succ,mul_add,Real.exp_add]
      exact (st n).trans (mul_le_mul ih (by linarith [Real.add_one_le_exp (5*g n)])
        (by linarith [g0 n]) (Real.exp_pos _).le)
  have fin (n : ℕ) : EX (n+1) ≤ Real.exp (5*∑' i, g i) := (all n).trans (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (gs.sum_le_tsum _ fun i _ => g0 i) (by norm_num)))
  refine ⟨Real.exp (5*∑' i, g i),?_⟩
  rintro _ ⟨k,rfl⟩
  cases k with
  | zero => simp only [EX_01]; exact fin 0
  | succ k => exact fin k

end Kol.Cr
