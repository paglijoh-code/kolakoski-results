import KcKey
import EsBridge
import DkGamma

/-! `results/measures/keane-criteria`, Section 2.3 and Appendix A.4: `T^R_{m,n}` is a mean over `ν`
of a difference of shares, and its limit in `n` is the mean, over the ergodic components, of the
distance between the laws of the type and of the mirror type at depth `m`. -/
namespace Kol.Kc
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Kol.Es Kol.Sr Finset MeasureTheory Filter Topology
variable {x : ℤ → Bool} {ξ : Measure (ℤ → Bool)} {m n d : ℕ}

lemma g_eq (s : List Bool) : ∀ w : List Bool, Od.g val w s = Bf w s := by
  have X (c : Bool) (w : List Bool) : Od.X val c w = E c w := by
    induction w generalizing c with
    | nil => rfl
    | cons t w ih => rw [Od.X_cons,ih]; rfl
  induction s with
  | nil => intro w; rfl
  | cons t s ih => intro w; rw [Od.g,ih,X]; rfl

/-- The constituents are the types of the places of the top word. -/
lemma cut_ty (w s : List Bool) : cut w s = (List.range w.length).map (ty val w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    rw [cut,ih,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    congr 1
    · simp [ty]
    · refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply,ty,List.getD_cons_succ,List.take_succ_cons]
      rw [← g_eq s [a],← Od.g_append]; rfl

lemma ac_ct (d : ℕ) {T : List Bool} (h : T ≠ []) (u : List Bool) :
    ac d T u = ct val (Wty (T.take (d+1))) (T.drop (d+1)) u := by
  cases T with
  | nil => exact absurd rfl h
  | cons c t =>
    rw [ac,cs,cut_ty,ct,List.count,List.countP_map,List.take_succ_cons,List.drop_succ_cons,
      List.countP_eq_length_filter]
    change _ = ((List.range _).filter _).length
    congr 1
    refine List.filter_congr fun i _ => ?_
    simp only [Wty,beq_eq_decide,Function.comp_apply]
    congr

/-- The share of the type `v` in the big tile. -/
lemma pt_ac (m d : ℕ) (hx : x ∈ Xs) (v : List Bool) :
    pt m (m+d) v x = ac d (kz (m+d) x) v*Lty v/Lty (kz (m+d) x) := by
  rw [share m d hx,ac_ct d (by simp [kz])]

lemma Lpos {w : List Bool} (h : w ∈ KS n) : (0:ℝ) < Lty w := by
  exact_mod_cast Lty_pos w (ne_KS h)

/-- `T^R` as a mean over `ν`. -/
theorem TR_eq (m d : ℕ) : TR m (m+d) =
    (∑ v ∈ KS m, ∫ x, |pt m (m+d) v x-pt m (m+d) (mi v) x| ∂nu)/2 := by
  have e (v : List Bool) : ∫ x, |pt m (m+d) v x-pt m (m+d) (mi v) x| ∂nu =
      (Lty v:ℝ)*(∑ w ∈ KS (m+d), |(ac d w v:ℝ)-ac d w (mi v)|)/(2*3^(m+d)) := by
    have a : ∫ x, |pt m (m+d) v x-pt m (m+d) (mi v) x| ∂nu =
        ∫ x, (fun w => |(ac d w v:ℝ)-ac d w (mi v)| * Lty v/Lty w) (kz (m+d) x) ∂nu := by
      refine integral_congr_ae ?_
      filter_upwards [ae_Xs nu_mem] with x hx
      have p := Lpos (kz_mem_KS (m+d) x)
      change |_| = _
      rw [pt_ac m d hx,pt_ac m d hx,Lty_mi,← sub_div,← sub_mul,abs_div,abs_mul,Nat.abs_cast,
        Nat.abs_cast]
    rw [a,(fm_kz (m+d)).int_eq (kz_mem_KS (m+d))
      fun w => |(ac d w v:ℝ)-ac d w (mi v)| * Lty v/Lty w,mul_sum,sum_div]
    refine sum_congr rfl fun w hw => ?_
    have p := Lpos hw
    rw [nu_kz hw,HH]; field_simp
  rw [TR,Nat.add_sub_cancel_left,sum_congr rfl fun v _ => e v,← sum_div,div_div]
  congr 1; ring

/-- The distance between the laws of the type and of its mirror image, at depth `m`. -/
noncomputable def mg (m : ℕ) (ξ : Measure (ℤ → Bool)) : ℝ :=
  (∑ v ∈ KS m, |ξ.real {x | kz m x = v}-ξ.real {x | kz m x = mi v}|)/2

lemma measurable_kp_real {E : Set (ℤ → Bool)} (hE : MeasurableSet E) :
    Measurable fun ω => (Kp ω).real E :=
  ((Measure.measurable_coe hE).comp measurable_Kp).ennreal_toReal

/-- The shares in a large tile converge in mean to the masses in the ergodic component. -/
theorem share_limit (m : ℕ) (v : List Bool) :
    Tendsto (fun n => ∫ x, |pt m n v x-(Kp x).real {y | kz m y = v}| ∂nu) atTop (𝓝 0) := by
  have hE := measurableSet_kz_eq m v
  have mf (n : ℕ) : Measurable fun x => |pt m n v x-(Kp x).real {y | kz m y = v}| :=
    ((measurable_pt m n v).sub (measurable_kp_real hE)).abs
  have b (n : ℕ) (x : ℤ → Bool) (hx : x ∈ Xs) (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
      |pt m n v x-c| ≤ 1 := by
    have := pt_nonneg m n v hx
    have := pt_le m n v hx
    rw [abs_le]; constructor <;> linarith
  have i (n : ℕ) : Integrable (fun x => |pt m n v x-(Kp x).real {y | kz m y = v}|) nu := by
    refine Integrable.of_bound (mf n).aestronglyMeasurable 1 ?_
    filter_upwards [ae_Xs nu_mem,kp_good] with x hx g
    have := MX.prob g.1
    rw [Real.norm_eq_abs,abs_abs]
    exact b n x hx _ measureReal_nonneg measureReal_le_one
  have e (n : ℕ) : ∫ x, |pt m n v x-(Kp x).real {y | kz m y = v}| ∂nu =
      ∫ ω, ∫ x, |pt m n v x-(Kp ω).real {y | kz m y = v}| ∂Kp ω ∂nu := by
    rw [int_comp (i n)]
    refine integral_congr_ae ?_
    filter_upwards [kp_own] with ω h
    refine integral_congr_ae ?_
    filter_upwards [h] with x h
    rw [h]
  have mF (n : ℕ) : AEStronglyMeasurable
      (fun ω => ∫ x, |pt m n v x-(Kp ω).real {y | kz m y = v}| ∂Kp ω) nu := by
    have q : AEStronglyMeasurable
        (fun ω => ∫ x, |pt m n v x-(Kp x).real {y | kz m y = v}| ∂Kp ω) nu :=
      ((mf n).stronglyMeasurable.integral_kernel (κ := cK nu)).aestronglyMeasurable
    refine q.congr ?_
    filter_upwards [kp_own] with ω h
    refine integral_congr_ae ?_
    filter_upwards [h] with x h
    rw [h]
  simp only [e]
  rw [show (0:ℝ) = ∫ _, (0:ℝ) ∂nu by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) mF (integrable_const _) (fun n => ?_) ?_
  · filter_upwards [kp_good] with ω g
    have := MX.prob g.1
    refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
    filter_upwards [ae_Xs g.1] with x hx
    rw [Real.norm_eq_abs,abs_abs]
    exact b n x hx _ measureReal_nonneg measureReal_le_one
  · filter_upwards [kp_good] with ω g
    have := tendsto_tavg g.1 g.2 (meas_ind m v) fun x => by
      by_cases h : kz m x = v <;> simp [Set.indicator,h]
    have r : ∫ y, ({y | kz m y = v}.indicator (fun _ => (1:ℝ))) y ∂Kp ω =
        (Kp ω).real {y | kz m y = v} := by
      rw [integral_indicator_const _ hE,smul_eq_mul,mul_one]
    rw [r] at this
    exact this

/-- **The limit of `T^R_{m,n}` in `n`.** -/
theorem TR_limit (m : ℕ) : Tendsto (fun n => TR m n) atTop (𝓝 (∫ ω, mg m (Kp ω) ∂nu)) := by
  have hE (v : List Bool) := measurableSet_kz_eq m v
  have mk (v : List Bool) := measurable_kp_real (hE v)
  have ik (v : List Bool) : Integrable
      (fun ω => |(Kp ω).real {x | kz m x = v}-(Kp ω).real {x | kz m x = mi v}|) nu := by
    refine Integrable.of_bound ((mk v).sub (mk (mi v))).abs.aestronglyMeasurable 1 ?_
    filter_upwards [kp_good] with ω g
    have := MX.prob g.1
    have a := measureReal_nonneg (μ := Kp ω) (s := {x | kz m x = v})
    have b := measureReal_nonneg (μ := Kp ω) (s := {x | kz m x = mi v})
    have c := measureReal_le_one (μ := Kp ω) (s := {x | kz m x = v})
    have d := measureReal_le_one (μ := Kp ω) (s := {x | kz m x = mi v})
    rw [Real.norm_eq_abs,abs_abs,abs_le]; constructor <;> linarith
  have ip (n : ℕ) (v u : List Bool) : Integrable (fun x => |pt m n v x-(Kp x).real {y | kz m y = u}|) nu := by
    refine Integrable.of_bound ((measurable_pt m n v).sub (mk u)).abs.aestronglyMeasurable 1 ?_
    filter_upwards [ae_Xs nu_mem,kp_good] with x hx g
    have := MX.prob g.1
    have a := measureReal_nonneg (μ := Kp x) (s := {y | kz m y = u})
    have b := measureReal_le_one (μ := Kp x) (s := {y | kz m y = u})
    have c := pt_nonneg m n v hx
    have d := pt_le m n v hx
    rw [Real.norm_eq_abs,abs_abs,abs_le]; constructor <;> linarith
  have iq (n : ℕ) (v : List Bool) : Integrable (fun x => |pt m n v x-pt m n (mi v) x|) nu := by
    refine Integrable.of_bound ((measurable_pt m n v).sub (measurable_pt m n _)).abs.aestronglyMeasurable 1 ?_
    filter_upwards [ae_Xs nu_mem] with x hx
    have a := pt_nonneg m n (mi v) hx
    have b := pt_le m n (mi v) hx
    have c := pt_nonneg m n v hx
    have d := pt_le m n v hx
    rw [Real.norm_eq_abs,abs_abs,abs_le]; constructor <;> linarith
  have one (v : List Bool) : Tendsto (fun n => ∫ x, |pt m n v x-pt m n (mi v) x| ∂nu) atTop
      (𝓝 (∫ ω, |(Kp ω).real {x | kz m x = v}-(Kp ω).real {x | kz m x = mi v}| ∂nu)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have z := (share_limit m v).add (share_limit m (mi v))
    rw [add_zero] at z
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) z
    rw [Real.dist_eq,← integral_sub (iq n v) (ik v),← integral_add (ip n v v) (ip n (mi v) (mi v))]
    refine abs_integral_le_integral_abs.trans (integral_mono ((iq n v).sub (ik v)).abs
      ((ip n v v).add (ip n (mi v) (mi v))) fun x => ?_)
    change |(|_|-|_|)| ≤ _
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [sub_sub_sub_comm]
    exact abs_sub _ _
  have s : ∫ ω, mg m (Kp ω) ∂nu =
      (∑ v ∈ KS m, ∫ ω, |(Kp ω).real {x | kz m x = v}-(Kp ω).real {x | kz m x = mi v}| ∂nu)/2 := by
    simp only [mg]
    rw [integral_div,integral_finsetSum _ fun v _ => ik v]
  rw [s]
  refine ((tendsto_finsetSum (KS m) fun v _ => one v).div_const 2).congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (TR_eq m d).symm

end Kol.Kc
