import HdHar
import HdSix

/-!
# measures/history-density, Theorem 2: the limit of the harmonic sums

The row has the law ν and the column at site 0 has a law that depends on the letter x₀ only (`MK K`).
* `long_mean`: Step 1, partial summation.
* `decor`: Step 2, the density and the top of the tile are independent in the limit.
* `sum_lim`: Steps 1–3, E Σ_j 1/j → γ·E[g], for sets S of sites with the density g.
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology Kol.Uq
open Dk hiding pt
open FG hiding Q
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open Kol.Fx (gw)
open scoped ENNReal

variable {x y : ℤ → Bool}

/-- The column law as a kernel of the row: it depends on the letter only. -/
noncomputable def kn (K : Bool → Measure R) : Kernel (ℤ → Bool) R :=
  (Kernel.ofFunOfCountable K).comap (fun x => x 0) (measurable_pi_apply 0)
lemma kn_apply (K : Bool → Measure R) (x : ℤ → Bool) : kn K x = K (x 0) := rfl

variable {K : Bool → Measure R} [hK : ∀ a, IsProbabilityMeasure (K a)]
instance : IsMarkovKernel (kn K) := ⟨fun x => by rw [kn_apply]; infer_instance⟩

/-- Row ν, column K_{x₀}. -/
noncomputable def MK (K : Bool → Measure R) : Measure Z := nu ⊗ₘ kn K
instance : IsProbabilityMeasure (MK K) := by unfold MK; infer_instance

lemma mk_fst : MeasurePreserving Prod.fst (MK K) nu := ⟨measurable_fst,Measure.fst_compProd _ _⟩
lemma mk_row {p : (ℤ → Bool) → Prop} (h : ∀ᵐ x ∂nu, p x) : ∀ᵐ z ∂(MK K), p z.1 :=
  (mk_fst (K := K)).quasiMeasurePreserving.ae h
lemma mk_int {f : (ℤ → Bool) → ℝ} (m : Measurable f) : ∫ z, f z.1 ∂(MK K) = ∫ x, f x ∂nu := by
  have := integral_map (μ := MK K) (φ := Prod.fst) measurable_fst.aemeasurable (f := f) m.aestronglyMeasurable
  rw [← this,(mk_fst (K := K)).map_eq]

open Classical in
/-- The sum of 1/j over the sites j ∈ S of the second half, for site 0 in the first half. -/
noncomputable def Xt (S : Set ℤ) (h : ℕ) (x : ℤ → Bool) : ℝ :=
  ∑ j ∈ Finset.Ico (tn h x) (tn (h+1) x), S.indicator (fun _ => (1:ℝ)) (j:ℤ)/j
/-- The part with j ≥ δ·(distance to the end). -/
noncomputable def Lg (δ : ℝ) (S : Set ℤ) (h : ℕ) (x : ℤ → Bool) : ℝ :=
  ∑ j ∈ (Finset.Ico (tn h x) (tn (h+1) x)).filter (fun j : ℕ => δ*tn (h+1) x ≤ j), S.indicator (fun _ => (1:ℝ)) (j:ℤ)/j

lemma ind_nonneg (S : Set ℤ) (j : ℕ) : 0 ≤ S.indicator (fun _ => (1:ℝ)) (j:ℤ)/j :=
  div_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (Nat.cast_nonneg _)
lemma ind_le (S : Set ℤ) (j : ℕ) : S.indicator (fun _ => (1:ℝ)) (j:ℤ)/j ≤ 1/j :=
  div_le_div_of_nonneg_right (indicator_le_self' (fun _ _ => zero_le_one) _) (Nat.cast_nonneg _)

lemma Xt_split (δ : ℝ) (S : Set ℤ) (h : ℕ) (x : ℤ → Bool) : Lg δ S h x ≤ Xt S h x ∧ Xt S h x ≤ Lg δ S h x+Yt δ h x := by
  have e := Finset.sum_filter_add_sum_filter_not (Finset.Ico (tn h x) (tn (h+1) x)) (fun j : ℕ => δ*tn (h+1) x ≤ j)
    fun j : ℕ => S.indicator (fun _ => (1:ℝ)) (j:ℤ)/j
  have a : 0 ≤ ∑ j ∈ (Finset.Ico (tn h x) (tn (h+1) x)).filter (fun j : ℕ => ¬δ*tn (h+1) x ≤ j),
    S.indicator (fun _ => (1:ℝ)) (j:ℤ)/j := Finset.sum_nonneg fun j _ => ind_nonneg S j
  have b : ∑ j ∈ (Finset.Ico (tn h x) (tn (h+1) x)).filter (fun j : ℕ => ¬δ*tn (h+1) x ≤ j),
    S.indicator (fun _ => (1:ℝ)) (j:ℤ)/j ≤ Yt δ h x := Finset.sum_le_sum fun j _ => ind_le S j
  unfold Lg Xt
  constructor <;> linarith
lemma Lg_nonneg (δ : ℝ) (S : Set ℤ) (h : ℕ) (x : ℤ → Bool) : 0 ≤ Lg δ S h x := Finset.sum_nonneg fun j _ => ind_nonneg S j
lemma Lg_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) (S : Set ℤ) (h : ℕ) (hx : x ∈ Xs) : Lg δ S h x ≤ 1-Real.log δ :=
  (Finset.sum_le_sum fun j _ => ind_le S j).trans (harm_bd h0 h1 (tn_pos h hx) (tn_mono h hx))
lemma Xt_nonneg (S : Set ℤ) (h : ℕ) (x : ℤ → Bool) : 0 ≤ Xt S h x := Finset.sum_nonneg fun j _ => ind_nonneg S j
lemma Xt_le (S : Set ℤ) (h : ℕ) (hx : x ∈ Xs) : Xt S h x ≤ (2^(h+1):ℕ) := by
  refine (Finset.sum_le_sum fun j _ => ind_le S j).trans ?_
  rw [Hm'_sub (tn_pos h hx) (tn_mono h hx)]
  have := Hm'_nonneg (tn h x)
  have := (Hm'_le (tn (h+1) x)).trans (Nat.cast_le.2 (tn_le _ hx))
  linarith

section meas
variable {S : Z → Set ℤ} (mS : ∀ j, MeasurableSet {z | j ∈ S z})
include mS
lemma meas_ind (j : ℕ) : Measurable fun z => (S z).indicator (fun _ => (1:ℝ)) (j:ℤ)/(j:ℝ) := by
  classical
  have : (fun z => (S z).indicator (fun _ => (1:ℝ)) (j:ℤ)/(j:ℝ)) =
      fun z => {z | (j:ℤ) ∈ S z}.indicator (fun _ => (1:ℝ)) z/(j:ℝ) := by
    funext z; simp only [indicator_apply,Set.mem_ofPred_eq]
  rw [this]
  exact (measurable_const.indicator (mS j)).div_const _
lemma meas_sums (F : ℕ → ℕ → Finset ℕ) (h : ℕ) :
    Measurable fun z : Z => ∑ j ∈ F (tn h z.1) (tn (h+1) z.1), (S z).indicator (fun _ => (1:ℝ)) (j:ℤ)/(j:ℝ) := by
  have a : Measurable fun p : Z × (ℕ × ℕ) => ∑ j ∈ F p.2.1 p.2.2, (S p.1).indicator (fun _ => (1:ℝ)) (j:ℤ)/(j:ℝ) :=
    measurable_from_prod_countable_left fun q => Finset.measurable_fun_sum (F q.1 q.2) fun j _ => meas_ind mS j
  exact a.comp (measurable_id.prodMk
    (((measurable_tn h).comp measurable_fst).prodMk ((measurable_tn (h+1)).comp measurable_fst)))
lemma meas_Xt (h : ℕ) : Measurable fun z : Z => Xt (S z) h z.1 := meas_sums mS (fun a b => Finset.Ico a b) h
lemma meas_Lg (δ : ℝ) (h : ℕ) : Measurable fun z : Z => Lg δ (S z) h z.1 :=
  meas_sums mS (fun a b => (Finset.Ico a b).filter fun j : ℕ => δ*b ≤ j) h
end meas

/-- **Partial summation** (Step 1), for one row. -/
lemma long_pt {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) {S : Set ℤ} {g : ℝ} (hx : x ∈ Xs)
    (ex : ∀ R : ℕ, ∃ m, tl m x ≤ -(R:ℤ) ∧ (R:ℤ) ≤ th m x)
    (H : Tendsto (fun N : ℕ => (cn 1 S N:ℝ)/N) atTop (𝓝 g)) :
    Tendsto (fun h => Lg δ S h x-g*Wd δ h x) atTop (𝓝 0) := by
  classical
  have hb := (tn_top ex hx).comp (tendsto_add_atTop_nat 1)
  have H' : Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, (S.indicator (fun _ => (1:ℝ)) (j:ℤ)-g))/N) atTop (𝓝 0) := by
    have q := H.sub_const g
    rw [sub_self] at q
    refine q.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have n0 : (N:ℝ) ≠ 0 := by positivity
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have : (cn 1 S N:ℝ) = ∑ j ∈ Finset.range N, S.indicator (fun _ => (1:ℝ)) (j:ℤ) := by
      unfold cn
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun j _ => by rw [one_mul,indicator_apply]
    rw [← this]; field_simp
  have a := cut_null H' h0 h1 (fun h => tn_pos h hx) (fun h => tn_mono h hx) hb
  have b := (cut_log h0 h1 (fun h => tn_pos h hx) (fun h => tn_mono h hx) hb).const_mul g
  have c := a.add b
  rw [mul_zero,add_zero] at c
  refine c.congr fun h => ?_
  unfold Lg Wd
  rw [mul_sub,Finset.mul_sum,← add_sub_assoc,← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

lemma abs_W {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) (h : ℕ) (hx : x ∈ Xs) : ‖Wd δ h x‖ ≤ -Real.log δ := by
  rw [Real.norm_of_nonneg (Wd_nonneg h0 h1 h hx)]; exact Wd_le h0 h x

variable {g : Z → ℝ}

lemma int_gW (mg : Measurable g) (bg : ∀ z, ‖g z‖ ≤ 1) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) (h : ℕ) :
    Integrable (fun z => g z*Wd δ h z.1) (MK K) :=
  .of_bound (mg.mul ((measurable_Wd δ h).comp measurable_fst)).aestronglyMeasurable (-Real.log δ)
    ((mk_row (ae_Xs nu_mem)).mono fun z hz => by
      rw [norm_mul]
      exact (mul_le_mul (bg z) (abs_W h0 h1 h hz) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

/-- **Step 1**, in mean. -/
theorem long_mean {S : Z → Set ℤ} (mS : ∀ j, MeasurableSet {z | j ∈ S z}) (mg : Measurable g) (bg : ∀ z, ‖g z‖ ≤ 1)
    (H : ∀ᵐ z ∂(MK K), Tendsto (fun N : ℕ => (cn 1 (S z) N:ℝ)/N) atTop (𝓝 (g z))) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1)
    {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ h in atTop, |∫ z, Xt (S z) h z.1 ∂(MK K)-∫ z, g z*Wd δ h z.1 ∂(MK K)| ≤ δ+ε := by
  have iL (h : ℕ) : Integrable (fun z => Lg δ (S z) h z.1) (MK K) :=
    .of_bound (meas_Lg mS δ h).aestronglyMeasurable (1-Real.log δ) ((mk_row (ae_Xs nu_mem)).mono fun z hz => by
      rw [Real.norm_of_nonneg (Lg_nonneg _ _ _ _)]; exact Lg_le h0 h1 _ h hz)
  have iX (h : ℕ) : Integrable (fun z => Xt (S z) h z.1) (MK K) :=
    .of_bound (meas_Xt mS h).aestronglyMeasurable _ ((mk_row (ae_Xs nu_mem)).mono fun z hz => by
      rw [Real.norm_of_nonneg (Xt_nonneg _ _ _)]; exact Xt_le _ h hz)
  have iY (h : ℕ) : Integrable (fun z : Z => Yt δ h z.1) (MK K) :=
    .of_bound ((measurable_Yt δ h).comp measurable_fst).aestronglyMeasurable _ ((mk_row (ae_Xs nu_mem)).mono fun z hz => by
      show ‖Yt δ h z.1‖ ≤ _
      rw [Real.norm_of_nonneg (Yt_nonneg _ _ _)]; exact Yt_le _ h hz)
  have t := tendsto_integral_of_dominated_convergence (μ := MK K)
    (F := fun h z => Lg δ (S z) h z.1-g z*Wd δ h z.1) (f := fun _ => (0:ℝ)) (fun _ => 1-Real.log δ+(-Real.log δ))
    (fun h => ((iL h).sub (int_gW mg bg h0 h1 h)).aestronglyMeasurable) (integrable_const _) (fun h => by
      filter_upwards [mk_row (ae_Xs nu_mem)] with z hz
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [Real.norm_of_nonneg (Lg_nonneg _ _ _ _)]; exact Lg_le h0 h1 _ h hz
      · rw [norm_mul]
        exact (mul_le_mul (bg z) (abs_W h0 h1 h hz) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)) (by
      filter_upwards [mk_row (ae_Xs nu_mem),mk_row (ae_exhaust nu_mem),H] with z hz ex q
      exact long_pt h0 h1 hz ex q)
  rw [integral_zero] at t
  filter_upwards [(tendsto_order.1 t).1 (-ε) (by linarith),(tendsto_order.1 t).2 ε e0] with h a b
  rw [integral_sub (iL h) (int_gW mg bg h0 h1 h)] at a b
  have l := integral_mono (iL h) (iX h) fun z => (Xt_split δ (S z) h z.1).1
  have u := integral_mono (iX h) ((iL h).add (iY h)) fun z => (Xt_split δ (S z) h z.1).2
  have s : ∫ z, (Lg δ (S z) h z.1+Yt δ h z.1) ∂(MK K) ≤ ∫ z, Lg δ (S z) h z.1 ∂(MK K)+δ := by
    rw [integral_add (iL h) (iY h),mk_int (measurable_Yt δ h)]
    exact add_le_add le_rfl (short_le h0 h)
  have u := u.trans s
  beta_reduce at l
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 800000 in
/-- **Step 2.** If g is the limit in mean of functions of x₀, the digits D₀, …, D_{r−1} and the column, then g and
the top of the tile are independent in the limit. -/
theorem decor (mg : Measurable g) (bg : ∀ z, ‖g z‖ ≤ 1) {G : ℕ → Z → ℝ} (mG : ∀ r, Measurable (G r))
    (bG : ∀ r z, ‖G r z‖ ≤ 1)
    (dep : ∀ r, ∀ x ∈ Xs, ∀ y ∈ Xs, x 0 = y 0 → addr r x = addr r y → ∀ s, G r (x,s) = G r (y,s))
    (lim : ∀ᵐ z ∂(MK K), Tendsto (fun r => G r z) atTop (𝓝 (g z))) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    Tendsto (fun h => ∫ z, g z*Wd δ h z.1 ∂(MK K)-(∫ z, g z ∂(MK K))*∫ x, Wd δ h x ∂nu) atTop (𝓝 0) := by
  set C := -Real.log δ
  have C0 : 0 ≤ C := neg_nonneg.2 (Real.log_nonpos h0.le h1)
  have ig : Integrable g (MK K) := .of_bound mg.aestronglyMeasurable 1 (.of_forall bg)
  have iG (r : ℕ) : Integrable (G r) (MK K) := .of_bound (mG r).aestronglyMeasurable 1 (.of_forall (bG r))
  have t := tendsto_integral_of_dominated_convergence (μ := MK K) (F := fun r z => ‖g z-G r z‖) (f := fun _ => (0:ℝ))
    (fun _ => (2:ℝ)) (fun r => (ig.sub (iG r)).norm.aestronglyMeasurable) (integrable_const _)
    (fun r => .of_forall fun z => by
      rw [norm_norm]; exact (norm_sub_le _ _).trans ((add_le_add (bg z) (bG r z)).trans_eq (by norm_num)))
    (lim.mono fun z q => by
      have := (tendsto_const_nhds (x := g z)).sub q
      rw [sub_self] at this; exact tendsto_norm_zero.comp this)
  rw [integral_zero] at t
  rw [Metric.tendsto_atTop]
  intro ε e0
  obtain ⟨r,hr⟩ := ((tendsto_order.1 t).2 (ε/(4*(C+1))) (by positivity)).exists
  set η := ∫ z, ‖g z-G r z‖ ∂(MK K)
  have hη : C*η ≤ ε/4 := by
    have η0 : 0 ≤ η := integral_nonneg fun _ => norm_nonneg _
    have := (mul_le_mul_of_nonneg_left hr.le (by linarith : 0 ≤ C+1))
    have e : (C+1)*(ε/(4*(C+1))) = ε/4 := by field_simp
    rw [e] at this; nlinarith
  -- the independent part
  have bW (h : ℕ) : ∀ᵐ x ∂nu, ‖Wd δ h x‖ ≤ C := (ae_Xs nu_mem).mono fun x hx => abs_W h0 h1 h hx
  have mW (h : ℕ) : Measurable fun x => Wd δ h (DD^[r] x) := (measurable_Wd δ h).comp (measurable_DD.iterate r)
  have iW (h : ℕ) : Integrable (Wd δ h) nu := .of_bound (measurable_Wd δ h).aestronglyMeasurable C (bW h)
  have ind (h : ℕ) : ∫ z, G r z*Wd δ h (DD^[r] z.1) ∂(MK K) = (∫ z, G r z ∂(MK K))*∫ x, Wd δ h x ∂nu := by
    have i : Integrable (fun z : Z => G r z*Wd δ h (DD^[r] z.1)) (MK K) :=
      .of_bound ((mG r).mul ((mW h).comp measurable_fst)).aestronglyMeasurable C
        ((mk_row (ae_it r (bW h))).mono fun z hz => by
          rw [norm_mul]; exact (mul_le_mul (bG r z) hz (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have a : ∫ z, G r z*Wd δ h (DD^[r] z.1) ∂(MK K) = ∫ x, (∫ s, G r (x,s) ∂(K (x 0)))*Wd δ h (DD^[r] x) ∂nu := by
      unfold MK at i ⊢
      rw [Measure.integral_compProd i]
      exact integral_congr_ae (.of_forall fun x =>
        show ∫ s, G r (x,s)*Wd δ h (DD^[r] x) ∂(K (x 0)) = _ from integral_mul_const _ _)
    have b : ∫ z, G r z ∂(MK K) = ∫ x, ∫ s, G r (x,s) ∂(K (x 0)) ∂nu := by
      have := iG r
      unfold MK at this ⊢
      exact Measure.integral_compProd this
    rw [a,b]
    exact indep r (φ := fun x => ∫ s, G r (x,s) ∂(K (x 0))) (fun x hx y hy q w => by
      show ∫ s, G r (x,s) ∂(K (x 0)) = ∫ s, G r (y,s) ∂(K (y 0))
      rw [q]; exact integral_congr_ae (.of_forall fun s => dep r x hx y hy q w s)) (measurable_Wd δ h) (bW h) (Wd_cpl δ h)
  have one (h : ℕ) : ∫ x, Wd δ h (DD^[r] x) ∂nu = ∫ x, Wd δ h x ∂nu := by
    have := indep r (φ := fun _ => 1) (fun _ _ _ _ _ _ => rfl) (measurable_Wd δ h) (bW h) (Wd_cpl δ h)
    simpa using this
  -- the two tops are close in mean
  have n := tendsto_integral_of_dominated_convergence (μ := nu) (F := fun h x => ‖Wd δ (r+h) x-Wd δ h (DD^[r] x)‖)
    (f := fun _ => (0:ℝ)) (fun _ => C+C)
    (fun h => ((measurable_Wd δ (r+h)).sub (mW h)).norm.aestronglyMeasurable) (integrable_const _)
    (fun h => by
      filter_upwards [bW (r+h),ae_it r (bW h)] with x a b
      rw [norm_norm]; exact (norm_sub_le _ _).trans (add_le_add a b))
    ((top_near h0 r).mono fun x q => tendsto_norm_zero.comp q)
  rw [integral_zero] at n
  obtain ⟨H,hH⟩ := eventually_atTop.1 ((tendsto_order.1 n).2 (ε/8) (by positivity))
  refine ⟨r+H,fun k hk => ?_⟩
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ k by omega)
  have w := hH h (by omega)
  set v := ∫ x, ‖Wd δ (r+h) x-Wd δ h (DD^[r] x)‖ ∂nu
  rw [dist_zero_right]
  have iD : Integrable (fun x => Wd δ h (DD^[r] x)) nu := .of_bound (mW h).aestronglyMeasurable C (ae_it r (bW h))
  have i1 : Integrable (fun z : Z => (g z-G r z)*Wd δ (r+h) z.1) (MK K) := by
    refine ((int_gW (K := K) mg bg h0 h1 (r+h)).sub (int_gW (K := K) (mG r) (bG r) h0 h1 (r+h))).congr
      (.of_forall fun z => ?_)
    show g z*Wd δ (r+h) z.1-G r z*Wd δ (r+h) z.1 = (g z-G r z)*Wd δ (r+h) z.1; ring
  have i3 : Integrable (fun z : Z => G r z*Wd δ h (DD^[r] z.1)) (MK K) :=
    .of_bound ((mG r).mul ((mW h).comp measurable_fst)).aestronglyMeasurable C
      ((mk_row (ae_it r (bW h))).mono fun z hz => by
        rw [norm_mul]; exact (mul_le_mul (bG r z) hz (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have i2 : Integrable (fun z : Z => G r z*(Wd δ (r+h) z.1-Wd δ h (DD^[r] z.1))) (MK K) := by
    refine ((int_gW (K := K) (mG r) (bG r) h0 h1 (r+h)).sub i3).congr (.of_forall fun z => ?_)
    show G r z*Wd δ (r+h) z.1-G r z*Wd δ h (DD^[r] z.1) = G r z*(Wd δ (r+h) z.1-Wd δ h (DD^[r] z.1)); ring
  have i12 : Integrable (fun z : Z => (g z-G r z)*Wd δ (r+h) z.1+G r z*(Wd δ (r+h) z.1-Wd δ h (DD^[r] z.1))) (MK K) :=
    i1.add i2
  have e : ∫ z, g z*Wd δ (r+h) z.1 ∂(MK K) = ∫ z, (g z-G r z)*Wd δ (r+h) z.1 ∂(MK K)+
      ∫ z, G r z*(Wd δ (r+h) z.1-Wd δ h (DD^[r] z.1)) ∂(MK K)+(∫ z, G r z ∂(MK K))*∫ x, Wd δ h x ∂nu := by
    rw [← ind,← integral_add i1 i2,← integral_add i12 i3]
    refine integral_congr_ae (.of_forall fun z => ?_)
    beta_reduce; ring
  have b1 : ‖∫ z, (g z-G r z)*Wd δ (r+h) z.1 ∂(MK K)‖ ≤ C*η := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae i1.norm ((ig.sub (iG r)).norm.const_mul C) ((mk_row (bW (r+h))).mono fun z hz => ?_)
    show ‖_*_‖ ≤ C*‖g z-G r z‖
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  have mD : Measurable fun x => ‖Wd δ (r+h) x-Wd δ h (DD^[r] x)‖ := ((measurable_Wd δ (r+h)).sub (mW h)).norm
  have b2 : ‖∫ z, G r z*(Wd δ (r+h) z.1-Wd δ h (DD^[r] z.1)) ∂(MK K)‖ ≤ v := by
    refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (mk_int (K := K) mD).le)
    have i4 : Integrable (fun z : Z => ‖Wd δ (r+h) z.1-Wd δ h (DD^[r] z.1)‖) (MK K) :=
      .of_bound (mD.comp measurable_fst).aestronglyMeasurable (C+C) (by
        filter_upwards [mk_row (bW (r+h)),mk_row (ae_it r (bW h))] with z a b
        rw [norm_norm]; exact (norm_sub_le _ _).trans (add_le_add a b))
    refine integral_mono i2.norm i4 fun z => ?_
    · show ‖G r z*(Wd δ (r+h) z.1-Wd δ h (DD^[r] z.1))‖ ≤ ‖Wd δ (r+h) z.1-Wd δ h (DD^[r] z.1)‖
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (bG r z) (norm_nonneg _)).trans_eq (one_mul _)
  have b3 : ‖∫ x, Wd δ h x ∂nu-∫ x, Wd δ (r+h) x ∂nu‖ ≤ v := by
    rw [← one,norm_sub_rev,← integral_sub (iW _) iD]
    exact norm_integral_le_integral_norm _
  have b4 : ‖∫ z, G r z ∂(MK K)-∫ z, g z ∂(MK K)‖ ≤ η := by
    rw [norm_sub_rev,← integral_sub ig (iG r)]
    exact norm_integral_le_integral_norm _
  have b5 : ‖∫ x, Wd δ (r+h) x ∂nu‖ ≤ C := by
    have := norm_integral_le_of_norm_le_const (bW (r+h))
    rwa [probReal_univ,mul_one] at this
  have b6 : ‖∫ z, G r z ∂(MK K)‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := MK K) (.of_forall (bG r))
    rwa [probReal_univ,mul_one] at this
  rw [e]
  set A := ∫ z, G r z ∂(MK K)
  set B := ∫ x, Wd δ h x ∂nu
  set B' := ∫ x, Wd δ (r+h) x ∂nu
  set I := ∫ z, g z ∂(MK K)
  have p1 : ‖A*(B-B')‖ ≤ v := by
    rw [norm_mul]; exact (mul_le_mul b6 b3 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have p2 : ‖(A-I)*B'‖ ≤ C*η := by
    rw [norm_mul,mul_comm C]
    exact mul_le_mul b4 b5 (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  rw [Real.norm_eq_abs,abs_le] at b1 b2 p1 p2
  rw [Real.norm_eq_abs,abs_lt]
  have q : A*B-I*B' = A*(B-B')+(A-I)*B' := by ring
  constructor <;> linarith [b1.1,b1.2,b2.1,b2.2,p1.1,p1.2,p2.1,p2.2]

/-- The share of S among the first `tn r x` sites. -/
noncomputable def Gr (N : ℕ∞) (r : ℕ) (z : Z) : ℝ := (rt 1 (Sw N z) (tn r z.1)).toReal
lemma Gr_le (N : ℕ∞) (r : ℕ) (z : Z) : ‖Gr N r z‖ ≤ 1 := by
  unfold Gr
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (rt_le _ _ _)
lemma meas_at {F : ℕ → Z → ℝ} (m : ∀ n, Measurable (F n)) (r : ℕ) : Measurable fun z : Z => F (tn r z.1) z := by
  have a : Measurable fun p : Z × ℕ => F p.2 p.1 := measurable_from_prod_countable_left fun n => m n
  exact a.comp (measurable_id.prodMk ((measurable_tn r).comp measurable_fst))
lemma measurable_Gr (N : ℕ∞) (r : ℕ) : Measurable (Gr N r) :=
  meas_at (F := fun n z => (rt 1 (Sw N z) n).toReal) (fun n => (measurable_rt 1 N n).ennreal_toReal) r
lemma Gr_dep (N : ℕ∞) (r : ℕ) (hx : x ∈ Xs) (hy : y ∈ Xs) (q : x 0 = y 0) (w : addr r x = addr r y) (s : R) :
    Gr N r (x,s) = Gr N r (y,s) := by
  classical
  obtain ⟨a,b,c⟩ := addr_eq r hx hy w
  have t : tn r x = tn r y := by unfold tn; rw [b]
  have p := tl_nonpos_th_pos r hx
  have eq (k : ℕ) (hk : k < tn r x) : x k = y k := by
    have := tn_cast r hx
    have := c k (by omega) (by omega)
    rwa [q,Bool.xor_left_inj] at this
  unfold Gr rt
  show (ENNReal.ofReal ((cn 1 (Sw N (x,s)) (tn r x):ℝ)/(tn r x:ℕ))).toReal =
    (ENNReal.ofReal ((cn 1 (Sw N (y,s)) (tn r y):ℝ)/(tn r y:ℕ))).toReal
  rw [← t]
  congr 4
  unfold cn
  refine congrArg Finset.card (Finset.filter_congr fun k hk => ?_)
  have hk := Finset.mem_range.1 hk
  have e : wd x 0 k = wd y 0 k := by
    unfold wd
    congr 1; funext i
    have := eq i (by omega)
    rwa [zero_add]
  show (x (1*(k:ℤ)) = x 0 ∧ ∀ m : ℕ, (m:ℕ∞) < N → cr x (1*(k:ℤ)) s m = s m) ↔
    (y (1*(k:ℤ)) = y 0 ∧ ∀ m : ℕ, (m:ℕ∞) < N → cr y (1*(k:ℤ)) s m = s m)
  rw [one_mul,cr_nat,cr_nat,e,eq k hk,q]

/-- **Steps 1–3**: the harmonic sums converge to γ·E[d_n]. -/
theorem sum_lim (N : ℕ∞) (H : ∀ᵐ z ∂(MK K), Tendsto (rt 1 (Sw N z)) atTop (𝓝 (D 1 N z))) :
    Tendsto (fun h => ∫ z, Xt (Sw N z) h z.1 ∂(MK K)) atTop (𝓝 (gam*∫ z, (D 1 N z).toReal ∂(MK K))) := by
  have mg : Measurable fun z => (D 1 N z).toReal := (measurable_D 1 N).ennreal_toReal
  have bg : ∀ z, ‖(D 1 N z).toReal‖ ≤ 1 := D_real_le N
  set I := ∫ z, (D 1 N z).toReal ∂(MK K)
  have I1 : |I| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := MK K) (.of_forall bg)
    rwa [probReal_univ,mul_one] at this
  rw [Metric.tendsto_atTop']
  intro ε e0
  obtain ⟨δ,d0,d1,de⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 6*δ < ε := ⟨min 1 (ε/7),by positivity,min_le_left _ _,by
    have := min_le_right 1 (ε/7); linarith⟩
  have a := long_mean (K := K) (g := fun z => (D 1 N z).toReal) (fun j => meas_Sw N j) mg bg
    (H.mono fun z q => rt_real (D_ne 1 N z) q) d0 d1 d0
  have b := long_mean (K := K) (S := fun _ => univ) (g := fun _ => 1) (fun j => by simp) measurable_const (fun _ => by simp)
    (.of_forall fun z => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : cn 1 univ n = n := by unfold cn; simp
      rw [this,div_self]; positivity) d0 d1 d0
  have c := decor (K := K) (g := fun z => (D 1 N z).toReal) mg bg (measurable_Gr N) (Gr_le N)
    (fun r x hx y hy q w s => Gr_dep N r hx hy q w s) (by
      filter_upwards [H,mk_row (ae_Xs nu_mem),mk_row (ae_exhaust nu_mem)] with z q hz ex
      exact ((ENNReal.tendsto_toReal (D_ne 1 N z)).comp q).comp (tn_top ex hz)) d0 d1
  have m := mean_top
  refine (eventually_atTop.1 ?_).imp fun n hn k hk => hn k hk.le
  filter_upwards [a,b,(tendsto_order.1 c).1 (-δ) (by linarith),(tendsto_order.1 c).2 δ d0,
    (tendsto_order.1 m).1 (gam-δ) (by linarith),(tendsto_order.1 m).2 (gam+δ) (by linarith)] with h a b c c' m m'
  have u : ∫ z, Xt univ h z.1 ∂(MK K) = ∫ x, At h x ∂nu := by
    have : ∀ x, Xt univ h x = At h x := fun x => Finset.sum_congr rfl fun j _ => by rw [indicator_of_mem (mem_univ _)]
    rw [integral_congr_ae (.of_forall fun z : Z => this z.1)]
    exact mk_int (f := At h) (meas_two (fun a b => ∑ j ∈ Finset.Ico a b, (1:ℝ)/j) h)
  have w : ∫ z : Z, 1*Wd δ h z.1 ∂(MK K) = ∫ x, Wd δ h x ∂nu := by
    simp only [one_mul]; exact mk_int (measurable_Wd δ h)
  rw [u,w] at b
  rw [Real.dist_eq]
  set X := ∫ z, Xt (Sw N z) h z.1 ∂(MK K)
  set A := ∫ x, At h x ∂nu
  set W := ∫ x, Wd δ h x ∂nu
  set V := ∫ z, (D 1 N z).toReal*Wd δ h z.1 ∂(MK K)
  have p : |I*(W-gam)| ≤ 3*δ := by
    rw [abs_mul]
    have : |W-gam| ≤ 3*δ := by
      rw [abs_le] at b ⊢; constructor <;> linarith [b.1,b.2]
    exact (mul_le_mul I1 this (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have e : X-gam*I = (X-V)+(V-I*W)+I*(W-gam) := by ring
  rw [abs_le] at a p
  rw [e,abs_lt]
  constructor <;> linarith [a.1,a.2,p.1,p.2]
end Kol.Hd
