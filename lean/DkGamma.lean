import DkWinLp
import FLSearch
import KolakoskiCore.ChvatalCert

/-! dekking-law, Theorem A(i) and Corollary 7.5: the growth constant as a mean over components,
the information h_back, and the numerical bounds. -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool} {η : Law} {w : List Bool} {G : Law → ℝ}

/-! ### The law of the component of the derived point -/
lemma int_comp {f : (ℤ → Bool) → ℝ} (hf : Integrable f nu) :
    ∫ x, f x ∂nu = ∫ ω, ∫ x, f x ∂Kp ω ∂nu := by
  have hm : MeasurableSpace.invariants (zsh 1) ≤ MeasurableSpace.pi := MeasurableSpace.invariants_le _
  rw [← integral_condExp hm]
  exact integral_congr_ae (condExp_ae_eq_integral_condExpKernel hm hf)

lemma np_eq : np = (2/3 : NNReal) • nu+(2/3 : NNReal) • nu.restrict (at0 true) := by
  refine Measure.ext fun E hE => (measureReal_eq_measureReal_iff).1 ?_
  rw [np_apply hE,measureReal_add_apply,measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply,
    measureReal_restrict_apply hE]
  norm_num

/-- The components of the derived point have density m̄/(3/2). -/
theorem np_comp (hG : Nice G) : ∫ x, G (Kp x) ∂np = 2/3*Ex (fun η => G η*mb η) := by
  have i := hG.int
  have m0 : MeasurableSet (at0 true) := measurableSet_letter true
  have e : ∫ x in at0 true, G (Kp x) ∂nu = ∫ ω, G (Kp ω)*freq (Kp ω) ∂nu := by
    rw [← integral_indicator m0,int_comp (i.indicator m0)]
    refine integral_congr_ae ?_
    filter_upwards [kp_self,kp_good] with ω a g
    have := MX.prob g.1
    have : (fun x => (at0 true).indicator (fun x => G (Kp x)) x) =ᵐ[Kp ω]
        (at0 true).indicator fun _ => G (Kp ω) := by
      filter_upwards [a] with x h
      by_cases k : x ∈ at0 true
      · rw [indicator_of_mem k,indicator_of_mem k,h]
      · rw [indicator_of_notMem k,indicator_of_notMem k]
    rw [integral_congr_ae this,integral_indicator m0,setIntegral_const,smul_eq_mul,mul_comm]
    rfl
  have f0 : Nice freq := ⟨by
    unfold freq; exact (Measure.measurable_coe (measurableSet_letter true)).ennreal_toReal,1,
    fun η h => by
      have := MX.prob h.1
      change |η.real {x | x 0 = true}| ≤ 1
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one⟩
  rw [np_eq,integral_add_measure (i.smul_measure_nnreal) (i.restrict.smul_measure_nnreal),
    integral_smul_nnreal_measure,integral_smul_nnreal_measure,e]
  have : Ex (fun η => G η*mb η) = Ex G+Ex fun η => G η*freq η := by
    rw [Ex,Ex,Ex,← integral_add i (hG.mul f0).int]
    exact integral_congr_ae (.of_forall fun ω => by simp only [mb]; ring)
  rw [this]
  change ((2/3 : NNReal):ℝ)*Ex G+((2/3 : NNReal):ℝ)*Ex (fun η => G η*freq η) = _
  push_cast; ring

lemma nice_mb : Nice mb := ⟨measurable_mb,2,fun η h => by
  have := mb_bounds h.1
  rw [abs_of_nonneg (by linarith)]; linarith⟩
lemma nice_log : Nice fun η => Real.log (mb η) := ⟨measurable_mb.log,Real.log 2,fun η h => by
  have := mb_bounds h.1
  rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
  exact Real.log_le_log (by linarith) (by linarith)⟩
lemma ex_mb : Ex mb = 3/2 := by
  have a := ex_cpl measurable_mb
  have b : Ex (fun η => mb (η.map cpl)) = Ex fun η => 3-mb η := ex_congr fun η h => mb_cpl h.1
  have c : Ex (fun η => 3-mb η) = 3-Ex mb := by
    rw [Ex,integral_sub (integrable_const _) nice_mb.int]; simp [Ex]
  rw [b,c] at a; linarith

/-- **Step 1 of Corollary 7.5**: γ is the mean of log m̄ under the law σ = m̄/(3/2)·π. -/
theorem gam_eq : gam = 2/3*Ex fun η => Real.log (mb η)*mb η := np_comp nice_log

/-- The relative excess of the mean letter, u = (2ξ[2]−1)/3. -/
noncomputable def uu (η : Law) : ℝ := mb η/(3/2)-1

/-- **(7.4)**: γ − log(3/2) is the mean of (1+u) log(1+u). -/
theorem gam_excess : gam-Real.log (3/2) = Ex fun η => (1+uu η)*Real.log (1+uu η) := by
  have e : Ex (fun η => (1+uu η)*Real.log (1+uu η)) =
      Ex fun η => 2/3*(Real.log (mb η)*mb η)-2/3*Real.log (3/2)*mb η := ex_congr fun η h => by
    have := mb_bounds h.1
    have k : 1+uu η = mb η/(3/2) := by unfold uu; ring
    rw [k,Real.log_div (by linarith) (by norm_num)]; ring
  rw [e,gam_eq,Ex,Ex,integral_sub ((nice_log.mul nice_mb).int.const_mul _) (nice_mb.int.const_mul _),
    integral_const_mul,integral_const_mul]
  change _ = _-2/3*Real.log (3/2)*Ex mb
  rw [ex_mb]; ring

/-! ### Letter frequencies -/
lemma piece_len {i : ℕ} {w : List Bool} (h : DB.Finite.Piece i w) : w.length ≤ 2^(i+1) := by
  rcases h with rfl | ⟨a,ts,ht,rfl⟩
  · simp
  · subst ht
    have : ∀ ts u, (Wf u ts).length ≤ u.length*2^ts.length := fun ts => by
      induction ts with
      | nil => intro u; simp [Wf]
      | cons t ts ih =>
        intro u
        refine (ih _).trans ?_
        have a := valsum_le u
        rw [length_E,List.length_cons,pow_succ]
        nlinarith [Nat.two_pow_pos ts.length]
    refine (this ts [a]).trans ?_
    rw [pow_succ]; simp
lemma end_len {l : Bool} : ∀ {n i : ℕ} {w : List Bool}, DB.Finite.EndWords l i n w → w.length ≤ n*2^(i+n)
  | 0,_,w,h => by change w = [] at h; subst h; simp
  | n+1,i,w,⟨u,v,a,b,c⟩ => by
    have a := piece_len a
    have b := end_len b
    have : w.length = u.length+v.length := by subst c; cases l <;> simp; omega
    have q : 2^(i+1) ≤ 2^(i+(n+1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [show i+1+n = i+(n+1) by omega] at b
    rw [this,add_mul]; omega

/-- Every smooth word has at most a share 0.50084 of ones, up to a constant. -/
theorem ones_le (hw : DB.Smooth w) :
    25000*(w.count false : ℤ) ≤ 12521*w.length+(800000+2*25000*(21*2^21)) := by
  obtain ⟨l,r,ts,h1,h2,h3,e⟩ := DB.Finite.lemma3 hw 21
  have a := end_len h2
  have b := end_len h3
  have c := Ch.bound_of_check Ch.cert ts h1 (DB.Dw^[21] w)
  unfold Ch.gainW Ch.gw at c
  generalize Wf (DB.Dw^[21] w) ts = v at c e
  subst e
  rw [Nat.zero_add] at a b
  have a' : (l.count false : ℤ) ≤ 21*2^21 := by exact_mod_cast List.count_le_length.trans a
  have b' : (r.count false : ℤ) ≤ 21*2^21 := by exact_mod_cast List.count_le_length.trans b
  have p : (0:ℤ) ≤ l.length := Int.natCast_nonneg _
  have q : (0:ℤ) ≤ r.length := Int.natCast_nonneg _
  simp only [List.count_append,List.length_append]
  push_cast
  linarith

lemma freq_ge (g : Gd η) : 12479/25000 ≤ freq η := by
  have := MX.prob g.1
  obtain ⟨x,x1,x2⟩ := (typ_ae g).exists
  have a : Tendsto (fun n : ℕ => ((wd x 0 n).count true : ℝ)/n) atTop (𝓝 (freq η)) := x2
  have b : Tendsto (fun n : ℕ => (12479:ℝ)/25000-(800000+2*25000*(21*2^21))/25000/n) atTop
      (𝓝 (12479/25000-0)) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).const_sub _
  rw [sub_zero] at b
  refine le_of_tendsto_of_tendsto b a ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have k := ones_le (DZ.mem_Lg_Xs.1 (Kol.OM.wd_mem_Lg x1 0 n))
  have l : (wd x 0 n).length = n := by simp [wd]
  have t := List.count_true_add_count_false (wd x 0 n)
  rw [l] at k t
  have t : ((wd x 0 n).count true : ℝ)+(wd x 0 n).count false = n := by exact_mod_cast t
  have k : 25000*((wd x 0 n).count false : ℝ) ≤ 12521*n+(800000+2*25000*(21*2^21)) := by
    exact_mod_cast k
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ n0,sub_mul,div_mul_cancel₀ _ n0.ne']
  linarith

lemma uu_small (g : Gd η) : |uu η| ≤ 56/100000 := by
  have a := freq_ge g
  have b := freq_ge g.cpl
  have c := mb_cpl g.1
  unfold mb at c
  unfold uu mb
  rw [abs_le]; constructor <;> linarith

lemma nice_uu : Nice uu := by
  have := (nice_mb.mul (.con (3/2)⁻¹)).sub (.con 1)
  exact this
lemma ex_uu : Ex uu = 0 := by
  have e : uu = fun η => (3/2)⁻¹*mb η-1 := by funext η; unfold uu; ring
  rw [e,Ex,integral_sub (nice_mb.int.const_mul _) (integrable_const _),integral_const_mul]
  change (3/2)⁻¹*Ex mb-_ = _
  rw [ex_mb]; simp

/-- γ is within 3.2·10⁻⁷ of log(3/2). -/
theorem gam_le : gam ≤ Real.log (3/2)+32/10^8 := by
  have h : Ex (fun η => (1+uu η)*Real.log (1+uu η)) ≤ Ex fun η => uu η+32/10^8 := by
    refine integral_mono_ae ?_ (nice_uu.add (.con _)).int (kp_good.mono fun ω g => ?_)
    · have n : Nice fun η => (1+uu η)*Real.log (1+uu η) := by
        refine ⟨(measurable_const.add nice_uu.1).mul (measurable_const.add nice_uu.1).log,2,fun η g => ?_⟩
        have a := abs_le.1 (uu_small g)
        rw [abs_mul]
        have b := Real.add_one_le_exp (Real.log (1+uu η))
        have c := Real.log_le_sub_one_of_pos (show 0 < 1+uu η by linarith)
        have d := Real.one_sub_inv_le_log_of_pos (show 0 < 1+uu η by linarith)
        have e : (1+uu η)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by linarith) (by linarith)
        have f : |Real.log (1+uu η)| ≤ 1 := abs_le.2 ⟨by linarith,by linarith⟩
        have g : |1+uu η| ≤ 2 := abs_le.2 ⟨by linarith,by linarith⟩
        nlinarith [abs_nonneg (Real.log (1+uu η)),abs_nonneg (1+uu η)]
      exact n.int
    · have a := abs_le.1 (uu_small g)
      have c := Real.log_le_sub_one_of_pos (show 0 < 1+uu (Kp ω) by linarith)
      change (1+uu (Kp ω))*Real.log (1+uu (Kp ω)) ≤ uu (Kp ω)+32/10^8
      have d := mul_le_mul_of_nonneg_left c (show 0 ≤ 1+uu (Kp ω) by linarith)
      nlinarith [mul_nonneg (show 0 ≤ 56/100000-uu (Kp ω) by linarith)
        (show 0 ≤ 56/100000+uu (Kp ω) by linarith)]
  have e : Ex (fun η => uu η+32/10^8) = 32/10^8 := by
    have := ex_add nice_uu (.con (32/10^8))
    rw [this,ex_uu,ex_con]; ring
  have := gam_excess
  linarith

lemma log_ratio : Real.log (3/2) = Real.log 3-Real.log 2 := Real.log_div (by norm_num) (by norm_num)
/-- The numbers of Theorem A(i). -/
theorem exponent_bounds : 2.7095 < Real.log 3/gam ∧ Real.log 3/gam ≤ Real.log 3/Real.log (3/2) ∧
    2.70951 < Real.log 3/Real.log (3/2) ∧ Real.log 3/Real.log (3/2) < 2.70952 := by
  have a := gam_le
  have b := gam_ge
  have c := Real.log_two_gt_d9
  have d := Real.log_two_lt_d9
  have e := Real.log_three_gt_d9
  have f := Real.log_three_lt_d9
  have p : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have q := log_ratio
  refine ⟨?_,div_le_div_of_nonneg_left (by linarith) p b,?_,?_⟩
  · rw [lt_div_iff₀ gam_pos]; linarith
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith

/-! ### The degree of a window -/
/-- The largest D with w^{(D)} ≠ ε. -/
noncomputable def Dg (w : List Bool) : ℕ := sSup {D | DB.Dw^[D] w ≠ []}

lemma Dw_one : ∀ {w : List Bool}, w.length ≤ 1 → DB.Dw w = []
  | [],_ => by decide
  | [a],_ => by cases a <;> decide
lemma Dw_nil : ∀ n, DB.Dw^[n] [] = ([] : List Bool)
  | 0 => rfl
  | n+1 => by rw [Function.iterate_succ_apply,Dw_one (by simp),Dw_nil n]

/-- (1.1) in logarithmic form. -/
theorem log_mass (hw : DB.Smooth w) (h : w ≠ []) : DB.Dw^[Dg w] w ≠ [] ∧
    (-Real.log (m w) = Dg w*Real.log 3+Real.log 2 ∨ -Real.log (m w) = Dg w*Real.log 3+Real.log 3) := by
  obtain ⟨n,a,b⟩ := exists_depth _ w le_rfl hw
  have M := mass hw a b
  have up : ∀ k, DB.Dw^[n+1+k] w = [] := fun k => by
    rw [show n+1+k = k+(n+1) by omega,Function.iterate_add_apply,Function.iterate_succ_apply',
      Dw_one b,Dw_nil]
  have key {d : ℕ} (h1 : DB.Dw^[d] w ≠ []) (h2 : ∀ j, d < j → DB.Dw^[j] w = []) : Dg w = d := by
    refine IsGreatest.csSup_eq ⟨h1,fun j hj => ?_⟩
    by_contra! q
    exact hj (h2 j q)
  by_cases e : DB.Dw^[n] w = []
  · obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := Nat.exists_eq_succ_of_ne_zero fun z => by subst z; exact h e
    have ne : DB.Dw^[k] w ≠ [] := fun z => by have := a k (by omega); rw [z] at this; simp at this
    have D := key ne fun j hj => by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_lt hj
      rw [show k+i+1 = i+(k+1) by omega,Function.iterate_add_apply,e,Dw_nil]
    rw [D]; refine ⟨ne,.inr ?_⟩
    rw [M,e]
    simp only [List.length_nil,Nat.cast_zero,add_zero,one_mul,one_div,Real.log_inv,neg_neg,Real.log_pow]
    push_cast; ring
  · have D := key e fun j hj => by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_lt hj
      rw [show n+i+1 = n+1+i by omega,up]
    rw [D]; refine ⟨e,.inl ?_⟩
    have l : (DB.Dw^[n] w).length = 1 := by have := List.length_pos_iff.2 e; omega
    rw [M,l]
    simp only [Nat.cast_one,one_div,Real.log_inv,neg_neg]
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]; norm_num; ring

/-- **Theorem A(i)**: the degree and the mass of a typical centred window. -/
theorem theorem_Ai : ∀ᵐ x ∂nu,
    Tendsto (fun n : ℕ => (Dg (wd x (-(n:ℤ)) (2*n+1)) : ℝ)/Real.log n) atTop (𝓝 (1/gam)) ∧
    Tendsto (fun n : ℕ => -Real.log (m (wd x (-(n:ℤ)) (2*n+1)))/Real.log n) atTop
      (𝓝 (Real.log 3/gam)) := by
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have l23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [theorem_61c,ae_Xs nu_mem] with x h hx
  have k : Tendsto (fun n : ℕ => -Real.log (m (wd x (-(n:ℤ)) (2*n+1)))/Real.log n) atTop
      (𝓝 (Real.log 3/gam)) := by
    refine h.1.congr fun n => ?_
    have := Win_mass x (-(n:ℤ)) (2*n)
    rw [show -(n:ℤ)+((2*n:ℕ):ℤ) = n by push_cast; ring] at this
    rw [this]
  refine ⟨?_,k⟩
  have z (c : ℝ) : Tendsto (fun n : ℕ => c/Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_logn
  have lo := (k.sub (z (Real.log 3))).div_const (Real.log 3)
  have hi := k.div_const (Real.log 3)
  have e : Real.log 3/gam/Real.log 3 = 1/gam := by field_simp
  rw [sub_zero,e] at lo; rw [e] at hi
  have B : ∀ᶠ n : ℕ in atTop, 0 < Real.log n := tendsto_logn.eventually_gt_atTop 0
  have bd (n : ℕ) : -Real.log (m (wd x (-(n:ℤ)) (2*n+1)))-Real.log 3 ≤ Dg (wd x (-(n:ℤ)) (2*n+1))*Real.log 3
      ∧ Dg (wd x (-(n:ℤ)) (2*n+1))*Real.log 3 ≤ -Real.log (m (wd x (-(n:ℤ)) (2*n+1))) := by
    have := (log_mass (DZ.mem_Lg_Xs.1 (Kol.OM.wd_mem_Lg hx (-(n:ℤ)) (2*n+1))) (by simp [wd])).2
    rcases this with t | t <;> rw [t] <;> constructor <;> linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [B] with n p
    rw [← sub_div,div_right_comm]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ l3).2 (bd n).1) p.le
  · filter_upwards [B] with n p
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ l3).2 (bd n).2) p.le

end Kol.Dk
#print axioms Kol.Dk.gam_excess
#print axioms Kol.Dk.theorem_Ai
#print axioms Kol.Dk.exponent_bounds
