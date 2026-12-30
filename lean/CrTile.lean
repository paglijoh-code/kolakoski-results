import CrOrder
import CrThree

/-! critical-order, Lemma 2.5 (padded words inside a tile) and Proposition 5.1. -/
namespace Kol.Cr
open Kol.Dk hiding Y
open Kol.CX Filter Topology Finset MeasureTheory
open Kol.DZ (Wt)
open Kol.DZ.Ray hiding EX
variable {t w u : List Bool} {k n f g j : ℕ} {c M : ℝ}

/-- X_(n+1) for the root ε, as a function of the first n phases. -/
noncomputable def Xe (n : ℕ) (v : R) : ℝ := Xx [] n (ch Pd [] v n)

lemma Xe_eq (n : ℕ) (v : R) : Xe n v = yy (ch Pd [] v (n+1))/(6*(3/2)^n) := by
  rw [Xe,Xx,ch,yy_Pd]; norm_num [zz]
lemma Xe_pos (n : ℕ) (v : R) : 0 < Xe n v := Xx_pos _ _ _
lemma Xe_dep (n : ℕ) : DepN n (Xe n) := dep_F (Xx [] n) n
lemma Xe_flp (n : ℕ) (v : R) : Xe (n+1) v+Xe (n+1) (flp n v) = 2*Xe n v := by
  exact (pair_ch (Xx [] (n+1)) v n).trans (Xx_mean _ _ _)
lemma Xe_zero (v : R) : Xe 0 v = 1 := Xx_root []

/-- X_∞ exists almost surely. -/
theorem Xe_conv : ∀ᵐ v ∂fm, ∃ c, Tendsto (fun n => Xe n v) atTop (𝓝 c) :=
  superm_conv Xe_dep (fun n v => (Xe_pos n v).le) fun n v => (Xe_flp n v).le

lemma Xe_int (n : ℕ) (F : ℝ → ℝ) : ∫ v, F (Xe n v) ∂fm = Ew Pd n (fun u => F (Xx [] n u)) [] :=
  int_ch n fun u => F (Xx [] n u)
lemma Xe_mean : ∀ n, ∫ v, Xe n v ∂fm = 1
  | 0 => by simp [Xe_zero]
  | n+1 => by
    have h := setIntegral_flp (n := n) (S := Set.univ) MeasurableSet.univ (Xe_dep (n+1)).integrable
    simp only [Xe_flp,setIntegral_univ,integral_const_mul,Xe_mean n] at h
    linarith

lemma Sw_W (t : List Bool) : ∀ (n : ℕ) (F : List Bool → ℝ),
    Sw n (fun p => F (Wf t p)) = 2^n*Ew E n F t
  | 0,F => by simp [Sw,Wf,Ew]
  | n+1,F => by
    rw [Sw_bool,Ew]
    simp only [Wf]
    rw [Sw_W (E true t) n F,Sw_W (E false t) n F,pow_succ]; ring

/-- 1 if u has at least n letters. -/
noncomputable def ge1 (c : ℝ) (n : ℕ) : ℝ := if c ≤ n then 1 else 0
lemma ge1_mono (c : ℝ) : Monotone (ge1 c) := fun a b h => by
  have h : (a:ℝ) ≤ b := by exact_mod_cast h
  unfold ge1; split_ifs <;> linarith
lemma ge1_nonneg (c : ℝ) (n : ℕ) : 0 ≤ ge1 c n := by unfold ge1; split_ifs <;> norm_num

/-- The comparison in Lemma 2.5: the padded words of any root sit inside the row four steps later. -/
theorem tree_le {φ : ℕ → ℝ} (hφ : Monotone φ) (h0 : ∀ n, 0 ≤ φ n) (a : Option Bool) (n : ℕ) :
    Ew Pd n (fun u => φ (u.length+4)) (rt a) ≤ 16*Ew E (n+4) (fun u => φ u.length) [true] := by
  obtain ⟨s,A,B,l,hA,hB,e⟩ := seeds a
  have u := tree_up hφ n A (rt a) B (e ▸ Kol.DZ.smooth_W true s) hA hB
  rw [← e] at u
  have v := part_le s (f := fun p => φ (W true p).length) (fun _ => h0 _) n
  rw [l] at v
  have h := u.trans (le_trans (le_of_eq (Sw_congr n fun p _ => by simp only [W,Wf_app])) v)
  have a' := Sw_Ew (rt a) n fun u => φ (u.length+4)
  have b := Sw_W [true] (n+4) fun u => φ u.length
  have h' : 2^n*Ew Pd n (fun u => φ (u.length+4)) (rt a) ≤
      2^(n+4)*Ew E (n+4) (fun u => φ u.length) [true] := by
    rw [← b]; exact a'.symm.trans_le h
  rw [pow_add,mul_assoc] at h'
  have := le_of_mul_le_mul_left h' (by positivity)
  linarith
theorem tail_le (c : ℝ) (n : ℕ) : Ew Pd n (fun u => ge1 c (u.length+4)) [] ≤
    16*Ew E (n+4) (fun u => ge1 c u.length) [true] := tree_le (ge1_mono c) (ge1_nonneg c) none n

lemma dep_meas {X : R → ℝ} (hX : DepN n X) : Measurable X := hX.measurable.mono (Fil.le n) le_rfl
lemma meas_ge {X : R → ℝ} (hX : DepN n X) (c : ℝ) :
    fm {v | c ≤ X v} = ENNReal.ofReal (∫ v, (if c ≤ X v then (1:ℝ) else 0) ∂fm) := by
  have m : MeasurableSet {v | c ≤ X v} := measurableSet_le measurable_const (dep_meas hX)
  have : (fun v => if c ≤ X v then (1:ℝ) else 0) = Set.indicator {v | c ≤ X v} fun _ => 1 := by
    ext v; simp [Set.indicator]
  rw [this,integral_indicator_const _ m]; simp

/-- **Lemma 2.5**, the comparison: β(X_(n+1) ≥ c) ≤ 16 β(Λ_(n+5) ≥ 16c/27). -/
theorem tail_meas (c : ℝ) (n : ℕ) : fm {v | c ≤ Xe n v} ≤ 16*fm {v | 16/27*c ≤ lr (n+4) v} := by
  rw [meas_ge (Xe_dep n),meas_ge (lr_dep (n+4)),show (16:ENNReal) = ENNReal.ofReal 16 by simp,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := tail_le (c*(6*(3/2)^n)) (n+1)
  rw [← int_ch,← int_ch] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have : c ≤ Xe n v ↔ c*(6*(3/2)^n) ≤ (((ch Pd [] v (n+1)).length+4:ℕ):ℝ) := by
      rw [Xe_eq,le_div_iff₀ (by positivity)]; unfold yy; push_cast; rfl
    simp only [ge1,this]
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have : 16/27*c ≤ lr (n+4) v ↔ c*(6*(3/2)^n) ≤ ((ch E [true] v (n+1+4)).length:ℝ) := by
      rw [ch_E,lr,le_div_iff₀ (by positivity),LL,pow_add]
      constructor <;> intro h <;> norm_num at h ⊢ <;> linarith
    simp only [ge1,this]

/-- If λ ⊥ β, then X_n → 0 in measure. -/
theorem Xe_meas (h : nm ⟂ₘ fm) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => fm {v | c ≤ Xe n v}) atTop (𝓝 0) := by
  have a := tendstoInMeasure_of_tendsto_ae (μ := fm) (f := lr)
    (fun n => (dep_meas (lr_dep n)).aestronglyMeasurable) (lr_tendsto_zero h)
  have b := (a (ENNReal.ofReal (16/27*c)) (by simpa using hc)).comp (tendsto_add_atTop_nat 4)
  have d := ENNReal.Tendsto.const_mul (a := 16) b (Or.inr (by simp))
  rw [mul_zero] at d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds d (fun _ => bot_le) fun n => ?_
  refine (tail_meas c n).trans (mul_le_mul_right (measure_mono fun v hv => ?_) _)
  change ENNReal.ofReal (16/27*c) ≤ edist (lr (n+4) v) 0
  rw [edist_dist,Real.dist_eq,sub_zero]
  exact ENNReal.ofReal_le_ofReal (le_trans hv (le_abs_self _))

/-- **Lemma 2.5**: if λ ⊥ β, then X_∞ = 0 almost surely, for the root ε. -/
theorem lemma_25 (h : nm ⟂ₘ fm) : ∀ᵐ v ∂fm, Tendsto (fun n => Xe n v) atTop (𝓝 0) := by
  have m (n : ℕ) : AEStronglyMeasurable (Xe n) fm :=
    (dep_meas (Xe_dep n)).aestronglyMeasurable
  classical
  set g : R → ℝ := fun v => if q : ∃ c, Tendsto (fun n => Xe n v) atTop (𝓝 c) then q.choose else 0
  have hg : ∀ᵐ v ∂fm, Tendsto (fun n => Xe n v) atTop (𝓝 (g v)) := by
    filter_upwards [Xe_conv] with v q
    simp only [g,dite_eq_left q]; exact q.choose_spec
  have a := tendstoInMeasure_of_tendsto_ae m hg
  have b : TendstoInMeasure fm Xe atTop (fun _ => (0:ℝ)) := by
    refine tendstoInMeasure_of_ne_top fun ε e0 et => ?_
    have := Xe_meas h (c := ε.toReal) (ENNReal.toReal_pos e0.ne' et)
    refine this.congr fun n => congrArg fm (Set.ext fun v => ?_)
    change _ ↔ ε ≤ edist (Xe n v) 0
    rw [edist_dist,Real.dist_eq,sub_zero,abs_of_pos (Xe_pos n v),ENNReal.le_ofReal_iff_toReal_le et (Xe_pos n v).le]
    rfl
  filter_upwards [hg,tendstoInMeasure_ae_unique a b] with v p q
  rwa [q] at p

/-! ### Proposition 5.1 -/

lemma meas_real (h : nm ⟂ₘ fm) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => ∫ v, (if c ≤ Xe n v then (1:ℝ) else 0) ∂fm) atTop (𝓝 0) := by
  have a := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (Xe_meas h hc)
  refine a.congr fun n => ?_
  rw [Function.comp,meas_ge (Xe_dep n),ENNReal.toReal_ofReal]
  exact integral_nonneg fun v => by change (0:ℝ) ≤ if _ then _ else _; split_ifs <;> norm_num

lemma ind_dep (c : ℝ) (n : ℕ) : DepN n fun v => if c ≤ Xe n v then (1:ℝ) else 0 :=
  fun v w a => by
    have e : Xe n v = Xe n w := Xe_dep n v w a
    change (if c ≤ Xe n v then (1:ℝ) else 0) = if c ≤ Xe n w then (1:ℝ) else 0
    rw [e]

lemma ph_split {T x : ℝ} (hT : 1 < T) (hx : 0 < x) :
    x ≤ 1/4+T*(if 1/4 ≤ x then 1 else 0)+(ph x+1)/Real.log T := by
  have L := Real.log_pos hT
  have p1 : 0 ≤ ph x+1 := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
    rw [Real.log_inv] at this
    have q := mul_le_mul_of_nonneg_left this hx.le
    rw [mul_sub,mul_inv_cancel₀ hx.ne'] at q
    unfold ph; linarith
  have p2 := div_nonneg p1 L.le
  split_ifs with h
  · by_cases k : x ≤ T
    · linarith
    · have : x ≤ (ph x+1)/Real.log T := by
        rw [le_div_iff₀ L]; unfold ph
        nlinarith [Real.log_le_log (by linarith) (not_le.1 k).le]
      linarith
  · linarith

/-- **Proposition 5.1**, the entropy term: if λ ⊥ β, then E φ(X_n) → ∞ for the root ε. -/
theorem prop_51_ph (h : nm ⟂ₘ fm) : Tendsto (Ep none) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  set T : ℝ := Real.exp (2*(|M|+1)) with hT
  have T1 : 1 < T := Real.one_lt_exp_iff.2 (by positivity)
  have lT : Real.log T = 2*(|M|+1) := Real.log_exp _
  have L := Real.log_pos T1
  have u := (meas_real h (c := 1/4) (by norm_num)).eventually_lt_const
    (show (0:ℝ) < 1/(4*T) by positivity)
  filter_upwards [u] with n hn
  have dp : DepN n fun v => ph (Xe n v) := fun v w a => congrArg ph (Xe_dep n v w a)
  have i1 := (ind_dep (1/4) n).integrable (μ := fm)
  have i2 := dp.integrable (μ := fm)
  have e : Ep none n = ∫ v, ph (Xe n v) ∂fm := (Xe_int n ph).symm
  have m : ∫ v, Xe n v ∂fm ≤ ∫ v, (1/4+T*(if 1/4 ≤ Xe n v then (1:ℝ) else 0)+(ph (Xe n v)+1)/Real.log T) ∂fm :=
    integral_mono (Xe_dep n).integrable
      (((integrable_const _).add (i1.const_mul T)).add ((i2.add (integrable_const 1)).div_const _))
      fun v => ph_split T1 (Xe_pos n v)
  have s1 : ∫ v, (1/4+T*(if 1/4 ≤ Xe n v then (1:ℝ) else 0)+(ph (Xe n v)+1)/Real.log T) ∂fm =
      ∫ v, (1/4+T*(if 1/4 ≤ Xe n v then (1:ℝ) else 0)) ∂fm+∫ v, (ph (Xe n v)+1)/Real.log T ∂fm :=
    integral_add ((integrable_const _).add (i1.const_mul T)) ((i2.add (integrable_const 1)).div_const _)
  have s2 : ∫ v, (1/4+T*(if 1/4 ≤ Xe n v then (1:ℝ) else 0)) ∂fm =
      ∫ _, (1/4:ℝ) ∂fm+∫ v, T*(if 1/4 ≤ Xe n v then (1:ℝ) else 0) ∂fm :=
    integral_add (integrable_const _) (i1.const_mul T)
  have s3 : ∫ v, (ph (Xe n v)+1) ∂fm = ∫ v, ph (Xe n v) ∂fm+∫ _, (1:ℝ) ∂fm :=
    integral_add i2 (integrable_const 1)
  rw [s1,s2,integral_div (Real.log T),s3,integral_const_mul,← e,Xe_mean] at m
  simp only [integral_const,probReal_univ,one_smul] at m
  have b : T*∫ v, (if 1/4 ≤ Xe n v then (1:ℝ) else 0) ∂fm ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_left hn.le (by positivity)).trans (le_of_eq ?_)
    field_simp
  have c : 1/2 ≤ (Ep none n+1)/Real.log T := by linarith
  rw [le_div_iff₀ L,lT] at c
  linarith [le_abs_self M]

lemma pw_split {c x : ℝ} (hx : 0 < x) :
    c^(-DD)*(1-if c ≤ x then 1 else 0) ≤ x^(-DD) := by
  have p := Real.rpow_pos_of_pos hx (-DD)
  split_ifs with h
  · linarith
  · rw [sub_zero,mul_one]
    exact Real.rpow_le_rpow_of_nonpos hx (not_le.1 h).le (by linarith [DD_pos])

/-- E X_(n+1)^(−D) is the moment of (1.3). -/
lemma EX_Xe (n : ℕ) : EX (n+1) = ∫ v, Xe n v^(-DD) ∂fm := by
  rw [Xe_int n fun x => x^(-DD),EX_Ew,Ew_snoc]
  simp only [yy_Pd,add_self_div_two]
  rw [← Ew_mul,← Ew_mul]
  congr 1
  funext u
  have q : (2:ℝ)^n = (((3:ℝ)/2)^n)^DD := by
    rw [← Real.rpow_natCast (3/2),← Real.rpow_mul (by norm_num),mul_comm,Real.rpow_mul (by norm_num),
      q_DD,Real.rpow_natCast]
  have z6 : zz [] = 6 := by norm_num [zz]
  have s : (6:ℝ)^DD = 4^DD*2 := by
    rw [← q_DD,← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  rw [Xx,z6,Real.rpow_neg (div_pos (zz_pos u) (by positivity)).le,
    Real.div_rpow (zz_pos u).le (by positivity),Real.mul_rpow (by norm_num) (by positivity),← q,s,
    Real.rpow_neg (zz_pos u).le,pow_succ,inv_div]
  ring

/-- **Proposition 5.1**, the moment: if λ ⊥ β, then E X_n^(−D) → ∞. -/
theorem prop_51_EX (h : nm ⟂ₘ fm) : Tendsto EX atTop atTop := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_atTop.2 fun M => ?_
  have d := DD_pos
  set A : ℝ := 2*(|M|+1) with hA
  have A0 : 0 < A := by positivity
  set c : ℝ := A^(-1/DD) with hc
  have c0 : 0 < c := Real.rpow_pos_of_pos A0 _
  have cA : c^(-DD) = A := by
    rw [hc,← Real.rpow_mul A0.le,show -1/DD*(-DD) = 1 by field_simp,Real.rpow_one]
  filter_upwards [(meas_real h c0).eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with n hn
  have i1 := (ind_dep c n).integrable (μ := fm)
  have dp : DepN n fun v => Xe n v^(-DD) := fun v w a => congrArg (·^(-DD)) (Xe_dep n v w a)
  rw [EX_Xe]
  have m : ∫ v, c^(-DD)*(1-if c ≤ Xe n v then (1:ℝ) else 0) ∂fm ≤ ∫ v, Xe n v^(-DD) ∂fm :=
    integral_mono (((integrable_const 1).sub i1).const_mul _) dp.integrable fun v => pw_split (Xe_pos n v)
  have s : ∫ v, (1-if c ≤ Xe n v then (1:ℝ) else 0) ∂fm =
      ∫ _, (1:ℝ) ∂fm-∫ v, (if c ≤ Xe n v then (1:ℝ) else 0) ∂fm := integral_sub (integrable_const 1) i1
  rw [integral_const_mul,s,cA] at m
  simp only [integral_const,probReal_univ,one_smul] at m
  nlinarith [le_abs_self M,abs_nonneg M]

end Kol.Cr
