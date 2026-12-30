import EsSigned
import SrTower

/-! even-stretches, Theorem 3 and the remark: with d free the criterion is equivalent to ergodicity. -/
namespace Kol.Es
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
variable {x : ℤ → Bool}

/-- The mean distance of the share of the type w from its frequency. -/
noncomputable def ds (n H : ℕ) (w : List Bool) : ℝ := ∫ x, |Sr.pt n H w x-HH n w| ∂nu

/-- Birkhoff's theorem along the tiles. -/
lemma ds_small (h : Ergodic (zsh 1) nu) (n : ℕ) {w : List Bool} (hw : w ∈ KS n) :
    Tendsto (fun H => ds n H w) atTop (𝓝 0) := by
  have M := measurableSet_kz_eq n w
  have t := tendsto_tavg nu_mem h (φ := {y | kz n y = w}.indicator fun _ => (1:ℝ))
    (measurable_const.indicator M) fun x => by
      by_cases k : x ∈ {y | kz n y = w} <;> simp [k]
  rw [integral_indicator_const _ M,smul_eq_mul,mul_one,nu_kz hw] at t
  exact t

lemma ds_int (n H : ℕ) (w : List Bool) : Integrable (fun x => |Sr.pt n H w x-HH n w|) nu := by
  refine Integrable.abs (Integrable.sub ?_ (integrable_const _))
  refine .of_bound (Sr.measurable_pt n H w).aestronglyMeasurable 1 ?_
  filter_upwards [ae_Xs nu_mem] with x hx
  have a := Sr.pt_nonneg n H w hx
  have b := Sr.pt_le n H w hx
  change |Sr.pt n H w x| ≤ 1
  exact abs_le.2 ⟨by linarith,b⟩

/-- The shares among the cells are close to 2^{−(n+1)} when the shares among the places are close to
their frequencies. -/
lemma share_close (n d : ℕ) (hx : x ∈ Xs) {u : List Bool} (hu : u ∈ KS n) :
    |qq d (kz (n+d) x) u-1/2^(n+1)| ≤ 2^(n+2)*∑ w ∈ KS n, |Sr.pt n (n+d) w x-HH n w| := by
  have l := ln_pos (n+d) hx
  have ne : (kz (n+d) x).take (d+1) ≠ [] := by
    rw [kz_take]; intro h; have := length_kz d (DD^[n] x); rw [h] at this; simp at this
  have a : (0:ℝ) < Lty ((kz (n+d) x).take (d+1)) := Nat.cast_pos.2 (Lty_pos _ ne)
  set κ' := (Lty ((kz (n+d) x).take (d+1)):ℝ)/ln (n+d) x with hκ
  have k0 : 0 < κ' := by positivity
  have L (w) (h : w ∈ KS n) : (1:ℝ) ≤ Lty w ∧ (Lty w:ℝ) ≤ 2^(n+1) := by
    have e := mem_KS.1 h
    refine ⟨Nat.one_le_cast.2 (Lty_pos w (by rintro rfl; simp at e)),?_⟩
    have := Sr.Lty_two w; rw [e] at this; exact_mod_cast this
  have r (w) (h : w ∈ KS n) : Sr.pt n (n+d) w x = qq d (kz (n+d) x) w*κ'*Lty w := by
    have := three_one n d hx w
    rw [hκ,← mul_div_assoc,div_mul_eq_mul_div,eq_div_iff l.ne',this]
  have s : ∑ w ∈ KS n, qq d (kz (n+d) x) w = 1 := by
    have hy : ((kz (n+d) x).drop (d+1)).length = n := by rw [List.length_drop,length_kz]; omega
    have := ct_sum (v := val) hy (Wty ((kz (n+d) x).take (d+1)))
    unfold qq; rw [← Finset.sum_div,div_eq_one_iff_eq a.ne']
    exact_mod_cast this
  set ρ' : ℝ := 1/(2*3^n) with hρ
  have cl (w) (h : w ∈ KS n) : |qq d (kz (n+d) x) w*κ'-ρ'| ≤ |Sr.pt n (n+d) w x-HH n w| := by
    have e : Sr.pt n (n+d) w x-HH n w = (qq d (kz (n+d) x) w*κ'-ρ')*Lty w := by
      rw [r w h,HH,hρ]; ring
    rw [e,abs_mul,abs_of_nonneg (by linarith [(L w h).1] : (0:ℝ) ≤ Lty w)]
    exact le_mul_of_one_le_right (abs_nonneg _) (L w h).1
  set E := ∑ w ∈ KS n, |Sr.pt n (n+d) w x-HH n w| with hE
  have c1 : |qq d (kz (n+d) x) u*κ'-ρ'| ≤ E :=
    (cl u hu).trans (Finset.single_le_sum (f := fun w => |Sr.pt n (n+d) w x-HH n w|) (fun _ _ => abs_nonneg _) hu)
  have c2 : |κ'-2^(n+1)*ρ'| ≤ E := by
    have : κ'-2^(n+1)*ρ' = ∑ w ∈ KS n, (qq d (kz (n+d) x) w*κ'-ρ') := by
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,s,Finset.sum_const,card_KS,nsmul_eq_mul]; push_cast; ring
    rw [this]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum cl)
  have k1 : 1 ≤ 2^(n+1)*κ' := by
    have p := Sr.pt_sum n (n+d) hx
    rw [← p,← one_mul κ',← s,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun w h => ?_
    rw [r w h,mul_comm]
    exact mul_le_mul_of_nonneg_right (L w h).2 (mul_nonneg (qq_nonneg _ _ _) k0.le)
  have t : (0:ℝ) < 2^(n+1) := by positivity
  have t1 : (1:ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
  have E0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e : (qq d (kz (n+d) x) u-1/2^(n+1))*κ' =
      (qq d (kz (n+d) x) u*κ'-ρ')-(κ'-2^(n+1)*ρ')/2^(n+1) := by field_simp; ring
  have b : |(qq d (kz (n+d) x) u-1/2^(n+1))| * κ' ≤ 2*E := by
    have q : |(qq d (kz (n+d) x) u-1/2^(n+1))| * κ' = |(qq d (kz (n+d) x) u-1/2^(n+1))*κ'| := by
      rw [abs_mul,abs_of_pos k0]
    rw [q,e]
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos t]
    have := (div_le_self (abs_nonneg _) t1).trans c2
    linarith
  calc _ ≤ |(qq d (kz (n+d) x) u-1/2^(n+1))| * (2^(n+1)*κ') := le_mul_of_one_le_right (abs_nonneg _) k1
    _ = 2^(n+1)*(|(qq d (kz (n+d) x) u-1/2^(n+1))| * κ') := by ring
    _ ≤ 2^(n+1)*(2*E) := mul_le_mul_of_nonneg_left b t.le
    _ = _ := by ring

/-- The change of law has total mass 1. -/
lemma weight_one (n d : ℕ) : ∫ x, (3/2)^n/ln n x*(1:ℝ) ∂nu = 1 := by
  refine (change_of_law n d fun _ _ => 1).symm.trans (Eq.trans ?_ (sum_len d))
  refine Finset.sum_congr rfl fun t ht => ?_
  have s : (0:ℝ) < Lty t := Nat.cast_pos.2 (Lty_pos t (by rintro rfl; have := mem_KS.1 ht; simp at this))
  have : av n (fun y => ∑ u ∈ KS n, (ct val (Wty t) y u:ℝ)/Lty t*1) = 1 := by
    refine Eq.trans ?_ (av_const n 1)
    refine av_congr fun y hy => ?_
    rw [← Finset.sum_mul,mul_one,← Finset.sum_div,div_eq_one_iff_eq s.ne']
    exact_mod_cast ct_sum hy (Wty t)
  rw [this,mul_one]

lemma F_close (n d : ℕ) : |FF n d-1/2^(n+1)| ≤ (3/2)^n*(2^(n+2)*∑ w ∈ KS n, ds n (n+d) w) := by
  have w (f : List Bool → List Bool → ℝ) :
      Integrable (fun x => (3/2)^n/ln n x*f (kz (n+d) x) (kz n x)) nu := by
    refine (int_two (η := nu) n d fun T u => (3/2)^n/(Lty u:ℝ)*f T u).congr ?_
    filter_upwards [ae_Xs nu_mem] with x hx; rw [ln_eq n hx]
  have i1 := w (qq d)
  have i2 := (w fun _ _ => 1).mul_const (1/2^(n+1))
  have e : FF n d-1/2^(n+1) = ∫ x, ((3/2)^n/ln n x*qq d (kz (n+d) x) (kz n x)-
      (3/2)^n/ln n x*1*(1/2^(n+1))) ∂nu := by
    rw [integral_sub i1 i2,integral_mul_const,weight_one n d,F_site,one_mul]
  have j : Integrable (fun x => ∑ w ∈ KS n, |Sr.pt n (n+d) w x-HH n w|) nu :=
    integrable_finsetSum _ fun w _ => ds_int n (n+d) w
  rw [e]
  refine (abs_integral_le_integral_abs).trans ?_
  have g : (3/2)^n*(2^(n+2)*∑ w ∈ KS n, ds n (n+d) w) =
      ∫ x, (3/2)^n*(2^(n+2)*∑ w ∈ KS n, |Sr.pt n (n+d) w x-HH n w|) ∂nu := by
    rw [integral_const_mul,integral_const_mul,integral_finsetSum _ fun w _ => ds_int n (n+d) w]; rfl
  rw [g]
  refine integral_mono_ae (i1.sub i2).abs ((j.const_mul _).const_mul _) ?_
  filter_upwards [ae_Xs nu_mem] with x hx
  have l := one_le_ln n hx
  have c := share_close n d hx (kz_mem_KS n x)
  have : (3/2)^n/ln n x*qq d (kz (n+d) x) (kz n x)-(3/2)^n/ln n x*1*(1/2^(n+1)) =
      (3/2)^n/ln n x*(qq d (kz (n+d) x) (kz n x)-1/2^(n+1)) := by ring
  change |_| ≤ _
  rw [this,abs_mul,abs_of_nonneg (by positivity)]
  exact mul_le_mul (div_le_self (by positivity) l) c (abs_nonneg _) (by positivity)

/-- **Theorem 3** for F: if ν is ergodic, 2^{n+1}F(n,d) → 1 as d → ∞. -/
theorem three_F (h : Ergodic (zsh 1) nu) (n : ℕ) :
    Tendsto (fun d => 2^(n+1)*FF n d) atTop (𝓝 1) := by
  have a : Tendsto (fun d => ∑ w ∈ KS n, ds n (n+d) w) atTop (𝓝 (∑ w ∈ KS n, 0)) :=
    tendsto_finsetSum _ fun w hw => (ds_small h n hw).comp (tendsto_add_atTop_nat n |>.congr fun d => add_comm d n)
  have b := ((a.const_mul (2^(n+2))).const_mul ((3/2)^n))
  rw [Finset.sum_const_zero,mul_zero,mul_zero] at b
  have c : Tendsto (fun d => FF n d-1/2^(n+1)) atTop (𝓝 0) := squeeze_zero_norm (F_close n) b
  have e := (c.add_const (1/2^(n+1))).const_mul (2^(n+1))
  simp only [sub_add_cancel,zero_add] at e
  rwa [mul_one_div_cancel (by positivity)] at e

/-- **Theorem 3** for Z: if ν is ergodic, Z(n,d) → 0 as d → ∞, for each n ≥ 1. -/
theorem three_Z (h : Ergodic (zsh 1) nu) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun d => ZZ n d) atTop (𝓝 0) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have := (three_F h (m+1)).sub (three_F h m)
  rw [sub_self] at this
  refine this.congr fun d => ?_
  have := two_one_rec m d
  rw [show m+1+1 = m+2 from rfl]; linarith

/-! ### With d free the criterion is equivalent to ergodicity -/
lemma bdd_F (n : ℕ) : BddBelow (range (FF n)) := ⟨_,by rintro _ ⟨d,rfl⟩; exact F_ge n d⟩
lemma bdd_Z (m : ℕ) : BddBelow (range (ZZ (m+1))) := ⟨0,by rintro _ ⟨d,rfl⟩; exact Z_nonneg m d⟩

theorem inf_F (h : Ergodic (zsh 1) nu) (n : ℕ) : ⨅ d, FF n d = 1/2^(n+1) := by
  have a := (tendsto_atTop_ciInf (prop_four_F n) (bdd_F n)).const_mul (2^(n+1))
  have := tendsto_nhds_unique a (three_F h n)
  rw [eq_div_iff (by positivity),mul_comm]; exact this

theorem inf_Z (h : Ergodic (zsh 1) nu) {n : ℕ} (hn : 1 ≤ n) : ⨅ d, ZZ n d = 0 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  exact tendsto_nhds_unique (tendsto_atTop_ciInf (prop_four_Z m) (bdd_Z m)) (three_Z h hn)

/-- If ν is not ergodic, inf_d F(n,d) > 2^{−0.402n} for all large n. -/
theorem inf_F_not (h : ¬ Ergodic (zsh 1) nu) :
    ∀ᶠ n : ℕ in atTop, (2:ℝ)^(-(0.402*(n:ℝ))) < ⨅ d, FF n d := by
  have a := theorem_b h
  have b : D < 1.76/10^4 := D_hand
  filter_upwards [theorem_one (η := 1/10^4) (by norm_num),eventually_gt_atTop 0] with n c n0
  refine lt_of_lt_of_le ((Real.rpow_lt_rpow_left_iff one_lt_two).2 (neg_lt_neg ?_)) (le_ciInf c)
  refine mul_lt_mul_of_pos_right ?_ (Nat.cast_pos.2 n0)
  norm_num at a b ⊢; linarith

/-- If ν is not ergodic, inf_d Z(n,d) > 2^{0.598n} for all large n. -/
theorem inf_Z_not (h : ¬ Ergodic (zsh 1) nu) :
    ∀ᶠ n : ℕ in atTop, (2:ℝ)^(0.598*(n:ℝ)) < ⨅ d, ZZ n d := by
  have a := theorem_b h
  have b : D < 1.76/10^4 := D_hand
  filter_upwards [theorem_two (h := by linarith) (η := 1/10^4) (by norm_num),eventually_gt_atTop 0] with n c n0
  refine lt_of_lt_of_le ((Real.rpow_lt_rpow_left_iff one_lt_two).2 ?_) (le_ciInf c)
  refine mul_lt_mul_of_pos_right ?_ (Nat.cast_pos.2 n0)
  norm_num at a b ⊢; linarith

/-- **With d free the criterion for F is equivalent to ergodicity.** -/
theorem free_F : Ergodic (zsh 1) nu ↔ ∃ᶠ n : ℕ in atTop, ∃ d, FF n d ≤ (2:ℝ)^(-(0.402*(n:ℝ))) := by
  refine ⟨fun h => Eventually.frequently ?_,fun h => (one_a h).1⟩
  filter_upwards with n
  have k : (⨅ d, FF n d) < (2:ℝ)^(-(0.402*(n:ℝ))) := by
    rw [inf_F h,one_div,← Real.rpow_natCast,← Real.rpow_neg two_pos.le]
    refine (Real.rpow_lt_rpow_left_iff one_lt_two).2 ?_
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    push_cast; linarith
  obtain ⟨d,a⟩ := exists_lt_of_ciInf_lt k
  exact ⟨d,a.le⟩

/-- **With d free the criterion for Z is equivalent to ergodicity.** -/
theorem free_Z : Ergodic (zsh 1) nu ↔ ∃ᶠ n : ℕ in atTop, ∃ d, ZZ n d ≤ (2:ℝ)^(0.598*(n:ℝ)) := by
  refine ⟨fun h => Eventually.frequently ?_,two_a⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have k : (⨅ d, ZZ n d) < (2:ℝ)^(0.598*(n:ℝ)) := by rw [inf_Z h hn]; positivity
  obtain ⟨d,a⟩ := exists_lt_of_ciInf_lt k
  exact ⟨d,a.le⟩

end Kol.Es
#print axioms Kol.Es.three_Z
#print axioms Kol.Es.free_F
#print axioms Kol.Es.free_Z
