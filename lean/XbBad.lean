import XbStep
import SrCorR
import XbRare

/-! exact-birth, Step 2: the unlikely events. -/
namespace Kol.Xb
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Kol.Sr Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool}

/-! ### Convergence in probability -/

lemma in_prob {F : ℕ → (ℤ → Bool) → ℝ} {c : ℝ} (mF : ∀ n, Measurable (F n))
    (h : ∀ᵐ x ∂nu, Tendsto (fun n => F n x) atTop (𝓝 c)) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n => nu.real {x | s ≤ |F n x-c|}) atTop (𝓝 0) := by
  have := MX.prob nu_mem
  have a := tendstoInMeasure_of_tendsto_ae (μ := nu) (g := fun _ => c)
    (fun n => (mF n).aestronglyMeasurable) h
  have b := (tendstoInMeasure_iff_dist.1 a) s hs
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp b
  simpa [Function.comp_def,Real.dist_eq,measureReal_def] using this

lemma squeeze {f g : ℕ → ℝ} (h0 : ∀ n, 0 ≤ f n) (h : ∀ᶠ n in atTop, f n ≤ g n)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg (.of_forall h0) h

lemma exp_zero {r : ℝ} (hr : r < 0) (C : ℝ) :
    Tendsto (fun d : ℕ => C*Real.exp (r*d)) atTop (𝓝 0) := by
  have a : Tendsto (fun d : ℕ => r*(d:ℝ)) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hr
  have := (Real.tendsto_exp_atBot.comp a).const_mul C
  simpa [Function.comp_def] using this

/-! ### Few copies -/

lemma share_low_one {η : Law} (hη : η ∈ MX) {m H : ℕ} (h : m ≤ H) {c : ℝ} (hc : 0 ≤ c) :
    η.real {x | pt m H (kz m x) x < c*fq η m (kz m x)} ≤ c := by
  classical
  have := MX.prob hη
  have q : ∀ v ∈ KS m, η.real ({x | pt m H (kz m x) x < c*fq η m (kz m x)} ∩ {x | kz m x = v}) ≤
      c*fq η m v := by
    intro v _
    let B := {x | pt m H v x < c*fq η m v}
    have mB : MeasurableSet B := measurableSet_lt (measurable_pt m H v) measurable_const
    let φ : (ℤ → Bool) → ℝ := {y | kz m y = v}.indicator fun _ => 1
    let g : (ℤ → Bool) → ℝ := B.indicator fun _ => 1
    have mφ : Measurable φ := meas_ind m v
    have mg : Measurable g := measurable_const.indicator mB
    have b1 (S : Set (ℤ → Bool)) (x) : |S.indicator (fun _ => (1:ℝ)) x| ≤ 1 := by
      by_cases h : x ∈ S <;> simp [h]
    have e := integral_tileAvg_mul hη H mφ mg (b1 _) (b1 _) fun x hx z z1 z2 => by
      have k := kz_const H x hx z z1 z2
      have p := pt_type h (zsh_mem_Xs hx z) hx k v
      by_cases w : x ∈ B
      · have : zsh z x ∈ B := by change pt m H v (zsh z x) < _; rw [p]; exact w
        exact (indicator_of_mem this _).trans (indicator_of_mem w fun _ => (1:ℝ)).symm
      · have : zsh z x ∉ B := by change ¬(pt m H v (zsh z x) < _); rw [p]; exact w
        exact (indicator_of_notMem this _).trans (indicator_of_notMem w fun _ => (1:ℝ)).symm
    have r : ∫ x, φ x*g x ∂η =
        η.real ({x | pt m H (kz m x) x < c*fq η m (kz m x)} ∩ {x | kz m x = v}) := by
      have s : {x | pt m H (kz m x) x < c*fq η m (kz m x)} ∩ {x | kz m x = v} =
          {x | kz m x = v} ∩ B := by
        ext x
        constructor
        · rintro ⟨a,b⟩
          have b : kz m x = v := b
          exact ⟨b,by have a : pt m H (kz m x) x < c*fq η m (kz m x) := a; rwa [b] at a⟩
        · rintro ⟨b,a⟩
          have b : kz m x = v := b
          exact ⟨by change pt m H (kz m x) x < c*fq η m (kz m x); rwa [b],b⟩
      rw [s,← integral_indicator_one ((measurableSet_kz_eq m v).inter mB)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      change φ x*g x = _
      by_cases h1 : kz m x = v <;> by_cases h2 : x ∈ B
      · rw [indicator_of_mem (s := {x | kz m x = v} ∩ B) ⟨h1,h2⟩]; simp [φ,g,h1,h2]
      · rw [indicator_of_notMem (s := {x | kz m x = v} ∩ B) (fun q => h2 q.2)]; simp [g,h2]
      · rw [indicator_of_notMem (s := {x | kz m x = v} ∩ B) (fun q => h1 q.1)]; simp [φ,h1]
      · rw [indicator_of_notMem (s := {x | kz m x = v} ∩ B) (fun q => h1 q.1)]; simp [φ,h1]
    rw [← r,← e]
    have f0 : 0 ≤ c*fq η m v := mul_nonneg hc (fq_nonneg _ _)
    have le : ∫ x, tileAvg H φ x*g x ∂η ≤ ∫ _, c*fq η m v ∂η := by
      refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
      · filter_upwards [ae_Xs hη] with x hx
        exact mul_nonneg (pt_nonneg m H v hx) (indicator_nonneg (fun _ _ => zero_le_one) _)
      · refine .of_forall fun x => ?_
        change tileAvg H φ x*g x ≤ _
        by_cases w : x ∈ B
        · simp only [g,indicator_of_mem w,mul_one]; exact le_of_lt w
        · simp only [g,indicator_of_notMem w,mul_zero]; exact f0
    simpa using le
  rw [← (fm_kz m).sum_mass (fun x => kz_mem_KS m x)]
  refine (Finset.sum_le_sum q).trans ?_
  rw [← Finset.mul_sum,fq_sum hη m,mul_one]

/-- The share of the type at site 0 is rarely much smaller than its probability. -/
lemma share_low {m H : ℕ} (h : m ≤ H) {c : ℝ} (hc : 0 ≤ c) :
    nu.real {x | pt m H (kz m x) x < c*Real.exp (-Sr.ph m x)} ≤ c := by
  have := MX.prob nu_mem
  have mS : MeasurableSet {x | pt m H (kz m x) x < c*Real.exp (-Sr.ph m x)} :=
    measurableSet_lt (meas_key m (F := fun v x => pt m H v x) fun v => measurable_pt m H v)
      (measurable_const.mul (Sr.measurable_ph m).neg.exp)
  have i : Integrable ({x | pt m H (kz m x) x < c*Real.exp (-Sr.ph m x)}.indicator (fun _ => (1:ℝ))) nu :=
    (integrable_const (1:ℝ)).indicator mS
  have o := integral_indicator_one (μ := nu) mS
  rw [← o]
  refine (int_comp i).trans_le ?_
  have le : ∀ᵐ ω ∂nu, ∫ x, {x | pt m H (kz m x) x < c*Real.exp (-Sr.ph m x)}.indicator (fun _ => (1:ℝ)) x ∂Kp ω
      ≤ c := by
    filter_upwards [kp_good,kp_self] with ω g s
    have := MX.prob g.1
    refine (le_of_eq (integral_indicator_one (μ := Kp ω) mS)).trans ?_
    refine le_trans (le_of_eq (measureReal_congr ?_)) (share_low_one g.1 h hc)
    filter_upwards [s,fq_pos g.1 m] with x a p
    have e : Real.exp (-Sr.ph m x) = fq (Kp ω) m (kz m x) := by rw [Sr.ph,neg_neg,a,Real.exp_log p]
    change (pt m H (kz m x) x < c*Real.exp (-Sr.ph m x)) ↔ (pt m H (kz m x) x < c*fq (Kp ω) m (kz m x))
    rw [e]
  refine (integral_mono_ae (inner_int i) (integrable_const c) le).trans ?_
  simp

/-- m = ⌊λd⌋. -/
noncomputable def md (l : ℝ) (d : ℕ) : ℕ := ⌊l*d⌋₊

lemma md_div {l : ℝ} (hl : 0 < l) : Tendsto (fun d : ℕ => (md l d:ℝ)/d) atTop (𝓝 l) :=
  (tendsto_nat_floor_mul_div_atTop hl.le).comp tendsto_natCast_atTop_atTop

lemma md_top {l : ℝ} (hl : 0 < l) : Tendsto (md l) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hl)

lemma scale {l : ℝ} (hl : 0 < l) {f : ℕ → ℝ} {c : ℝ} (h : Tendsto (fun n => f n/n) atTop (𝓝 c)) :
    Tendsto (fun d : ℕ => f (md l d)/d) atTop (𝓝 (c*l)) := by
  refine ((h.comp (md_top hl)).mul (md_div hl)).congr' ?_
  filter_upwards [(md_top hl).eventually_ge_atTop 1] with d hd
  have : (md l d:ℝ) ≠ 0 := by exact_mod_cast (by omega : md l d ≠ 0)
  change f (md l d)/(md l d)*((md l d)/d) = _
  field_simp

lemma scale_add {l : ℝ} (hl : 0 < l) {f : ℕ → ℝ} {c : ℝ} (h : Tendsto (fun n => f n/n) atTop (𝓝 c)) :
    Tendsto (fun d : ℕ => f (md l d+d)/d) atTop (𝓝 (c*(l+1))) := by
  have t : Tendsto (fun d => md l d+d) atTop atTop := tendsto_atTop_mono (fun d => Nat.le_add_left d _) tendsto_id
  refine ((h.comp t).mul ((md_div hl).add_const 1)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have h1 : (d:ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h2 : (md l d:ℝ)+d ≠ 0 := by
    have : (0:ℝ) ≤ md l d := Nat.cast_nonneg _
    have : (0:ℝ) < d := by exact_mod_cast hd
    positivity
  change f (md l d+d)/((md l d+d:ℕ):ℝ)*((md l d)/d+1) = _
  push_cast
  field_simp

/-- **Few copies**: the count of copies of the m-cell in the (m+d)-cell is rarely below
exp((g-λb-s)d), where b is the entropy rate. -/
theorem few_copies {l : ℝ} (hl : 0 < l) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun d : ℕ => nu.real {x | (NN (md l d) (md l d+d) x:ℝ) <
      Real.exp ((gam-bal*Real.log 2*l-s)*d)}) atTop (𝓝 0) := by
  have := MX.prob nu_mem
  let G : ℕ → (ℤ → Bool) → ℝ := fun d x =>
    Real.log (ln (md l d+d) x)/d-Real.log (ln (md l d) x)/d-Sr.ph (md l d) x/d
  let A := gam-bal*Real.log 2*l
  have mG (d) : Measurable (G d) :=
    (((measurable_ln _).log.div_const _).sub ((measurable_ln _).log.div_const _)).sub
      ((Sr.measurable_ph _).div_const _)
  have ae : ∀ᵐ x ∂nu, Tendsto (fun d => G d x) atTop (𝓝 A) := by
    filter_upwards [growth,corollary_R_a] with x a b
    have := ((scale_add hl a).sub (scale hl a)).sub (scale hl b)
    convert this using 2
    change gam-bal*Real.log 2*l = _; ring
  have p := in_prob mG ae (half_pos hs)
  have q := exp_zero (r := -(s/2)) (by linarith) 1
  refine squeeze (fun _ => measureReal_nonneg) ?_ (by simpa using p.add q)
  filter_upwards [eventually_ge_atTop 1] with d hd
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  rw [show -(s/2*(d:ℝ)) = -(s/2)*d by ring]
  refine le_trans ?_ (add_le_add_right (share_low (m := md l d) (H := md l d+d) (by omega)
    (Real.exp_nonneg _)) _)
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) (measureReal_union_le _ _)
  filter_upwards [ae_Xs nu_mem] with x hx h
  by_cases w : s/2 ≤ |G d x-A|
  · exact .inl w
  refine .inr ?_
  have w := (abs_lt.1 (not_le.1 w)).1
  have p1 := ln_pos (md l d) hx
  have p2 := ln_pos (md l d+d) hx
  have h : (NN (md l d) (md l d+d) x:ℝ) < Real.exp ((A-s)*d) := h
  have gd : (A-s/2)*d < Real.log (ln (md l d+d) x)-Real.log (ln (md l d) x)-Sr.ph (md l d) x := by
    have : (A-s/2)*d < G d x*d := mul_lt_mul_of_pos_right (by linarith) d0
    refine this.trans_le (le_of_eq ?_)
    simp only [G]; field_simp
  have u : Real.exp ((A-s/2)*d) <
      ln (md l d+d) x/ln (md l d) x*Real.exp (-Sr.ph (md l d) x) := by
    refine (Real.exp_lt_exp.2 gd).trans_le (le_of_eq ?_)
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_sub,Real.exp_log p1,Real.exp_log p2]
  change pt (md l d) (md l d+d) (kz (md l d) x) x < Real.exp (-(s/2)*d)*Real.exp (-Sr.ph (md l d) x)
  rw [share_eq (by omega) hx,div_lt_iff₀ p2]
  have v : Real.exp ((A-s)*d) = Real.exp (-(s/2)*d)*Real.exp ((A-s/2)*d) := by
    rw [← Real.exp_add]; congr 1; ring
  have e0 := Real.exp_pos (-(s/2)*d)
  calc _ < Real.exp ((A-s)*d)*ln (md l d) x := mul_lt_mul_of_pos_right h p1
    _ ≤ Real.exp (-(s/2)*d)*(ln (md l d+d) x/ln (md l d) x*Real.exp (-Sr.ph (md l d) x))*ln (md l d) x := by
      rw [v]; gcongr
    _ = _ := by field_simp

/-! ### Long tiles and edges, m rows up -/

lemma long_tile {l : ℝ} {t : ℝ} (ht : 0 < t) :
    Tendsto (fun d : ℕ => nu.real {x | Real.exp ((gam+t)*d) < ln d (DD^[md l d] x)}) atTop (𝓝 0) := by
  have := MX.prob nu_mem
  have p := in_prob (fun n => (measurable_ln n).log.div_const _) growth ht
  refine squeeze (fun _ => measureReal_nonneg) ?_ p
  filter_upwards [eventually_ge_atTop 1] with d hd
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have i := iter_inv (md l d) (E := {y | Real.exp ((gam+t)*d) < ln d y})
    (measurableSet_lt measurable_const (measurable_ln d)) (by
      ext y; change _ < ln d (cpl y) ↔ _ < ln d y; rw [Es.ln_cpl])
  refine (le_of_eq i).trans (measureReal_mono (fun x h => ?_) (measure_ne_top _ _))
  have h : Real.exp ((gam+t)*d) < ln d x := h
  have := (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans h)).2 h
  have := (lt_div_iff₀ d0).2 this
  change t ≤ |Real.log (ln d x)/d-gam|
  exact le_trans (by linarith) (le_abs_self _)

lemma edge_count (n : ℕ) {D L : ℝ} (hD : 0 ≤ D) (hL : 0 < L) (c : List Bool → ℕ → ℕ)
    (hc : ∀ v, Set.InjOn (c v) (Finset.range (Lty v))) (h1 : ∀ v j, j < Lty v → 1 ≤ c v j) :
    nu.real {x | (c (kz n x) (tc n x):ℝ) < D ∧ L ≤ Lty (kz n x)} ≤ D/L := by
  classical
  have := MX.prob nu_mem
  have f := (fm_kz n).pair (fm_tc n)
  have mS := f.set {q | (c q.1 q.2:ℝ) < D ∧ L ≤ Lty q.1}
  have a := int_place n fun v j => if (c v j:ℝ) < D ∧ L ≤ Lty v then 1 else 0
  have e : nu.real {x | (c (kz n x) (tc n x):ℝ) < D ∧ L ≤ Lty (kz n x)} =
      ∫ x, (if (c (kz n x) (tc n x):ℝ) < D ∧ L ≤ Lty (kz n x) then 1 else 0) ∂nu := by
    refine (integral_indicator_one (μ := nu) mS).symm.trans (integral_congr_ae (.of_forall fun x => ?_))
    by_cases h : (c (kz n x) (tc n x):ℝ) < D ∧ L ≤ Lty (kz n x)
    · exact (indicator_of_mem (s := {x | (c (kz n x) (tc n x):ℝ) < D ∧ L ≤ Lty (kz n x)}) h _).trans
        (ite_eq_left h).symm
    · exact (indicator_of_notMem (s := {x | (c (kz n x) (tc n x):ℝ) < D ∧ L ≤ Lty (kz n x)}) h _).trans
        (ite_eq_right h).symm
  rw [e,a]
  have q : ∀ v ∈ KS n, ∑ j ∈ Finset.range (Lty v), (if (c v j:ℝ) < D ∧ L ≤ Lty v then (1:ℝ) else 0) ≤
      D/L*Lty v := by
    intro v _
    by_cases w : L ≤ Lty v
    · simp only [w,and_true]
      rw [Finset.sum_boole]
      have k : ((Finset.range (Lty v)).filter fun j => (c v j:ℝ) < D).card ≤ ⌊D⌋₊ := by
        have := Finset.card_le_card_of_injOn (c v)
          (s := (Finset.range (Lty v)).filter fun j => (c v j:ℝ) < D) (t := Finset.Icc 1 ⌊D⌋₊)
          (fun j hj => by
            have hj := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
            exact Finset.mem_coe.2 (Finset.mem_Icc.2
              ⟨h1 v j (Finset.mem_range.1 hj.1),Nat.le_floor hj.2.le⟩))
          ((hc v).mono fun j hj => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1)
        simpa using this
      have k' : (((Finset.range (Lty v)).filter fun j => (c v j:ℝ) < D).card:ℝ) ≤ D :=
        (Nat.cast_le.2 k).trans (Nat.floor_le hD)
      refine k'.trans ?_
      rw [div_mul_eq_mul_div,le_div_iff₀ hL]
      exact mul_le_mul_of_nonneg_left w hD
    · simp only [w,and_false,ite_false,Finset.sum_const_zero]; positivity
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum q) (by positivity)).trans (le_of_eq ?_)
  rw [← Finset.mul_sum,sum_L]; field_simp

/-- The site is rarely close to an end of its (d-1)-cell. -/
lemma edges {l : ℝ} {t : ℝ} (ht : 0 < t) :
    Tendsto (fun d : ℕ => nu.real {x | (th (d-1) (DD^[md l d] x):ℝ) < Real.exp ((gam-t)*d) ∨
      ((1-tl (d-1) (DD^[md l d] x):ℤ):ℝ) < Real.exp ((gam-t)*d)}) atTop (𝓝 0) := by
  have := MX.prob nu_mem
  have gr : ∀ᵐ x ∂nu, Tendsto (fun d : ℕ => Real.log (ln (d-1) x)/d) atTop (𝓝 gam) := by
    filter_upwards [growth] with x a
    have u : Tendsto (fun d : ℕ => ((d-1:ℕ):ℝ)/d) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with d hd
      have : (d:ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      rw [Nat.cast_sub hd]; field_simp; simp
    have := (a.comp (tendsto_sub_atTop_nat 1)).mul u
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with d hd
    have : ((d-1:ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : d-1 ≠ 0)
    change Real.log (ln (d-1) x)/((d-1:ℕ):ℝ)*(((d-1:ℕ):ℝ)/d) = _
    field_simp
  have p := in_prob (fun n => (measurable_ln (n-1)).log.div_const _) gr (half_pos ht)
  have q := exp_zero (r := -(t/2)) (by linarith) 2
  refine squeeze (fun _ => measureReal_nonneg) ?_ (by simpa using p.add q)
  filter_upwards [eventually_ge_atTop 1] with d hd
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  let E : Set (ℤ → Bool) := {y | (th (d-1) y:ℝ) < Real.exp ((gam-t)*d) ∨
      ((1-tl (d-1) y:ℤ):ℝ) < Real.exp ((gam-t)*d)}
  have mE : MeasurableSet E :=
    (measurableSet_lt ((measurable_of_countable fun z : ℤ => (z:ℝ)).comp (measurable_th _)) measurable_const).union
      (measurableSet_lt ((measurable_of_countable fun z : ℤ => ((1-z:ℤ):ℝ)).comp (measurable_tl _))
        measurable_const)
  refine (le_of_eq (iter_inv (md l d) mE (by
    ext y; change (_ < _ ∨ _ < _) ↔ (_ < _ ∨ _ < _); rw [Es.th_cpl,tl_cpl]))).trans ?_
  let D := Real.exp ((gam-t)*d)
  let L := Real.exp ((gam-t/2)*d)
  have a1 := edge_count (d-1) (D := D) (L := L) (Real.exp_nonneg _) (Real.exp_pos _)
    (fun v j => Lty v-j) (fun v i hi j hj h => by
      have := Finset.mem_range.1 (Finset.mem_coe.1 hi)
      have := Finset.mem_range.1 (Finset.mem_coe.1 hj)
      have h : Lty v-i = Lty v-j := h
      omega) (fun v j h => by omega)
  have a2 := edge_count (d-1) (D := D) (L := L) (Real.exp_nonneg _) (Real.exp_pos _)
    (fun _ j => j+1) (fun v i hi j hj h => Nat.succ_injective h) (fun v j h => by omega)
  have r : D/L = Real.exp (-(t/2)*d) := by
    change Real.exp _/Real.exp _ = _
    rw [← Real.exp_sub]; congr 1; ring
  rw [r] at a1 a2
  have le : nu.real E ≤ nu.real ({x | t/2 ≤ |Real.log (ln (d-1) x)/d-gam|} ∪
      ({x | ((Lty (kz (d-1) x)-tc (d-1) x:ℕ):ℝ) < D ∧ L ≤ Lty (kz (d-1) x)} ∪
        {x | ((tc (d-1) x+1:ℕ):ℝ) < D ∧ L ≤ Lty (kz (d-1) x)})) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_Xs nu_mem] with x hx h
    by_cases w : L ≤ Lty (kz (d-1) x)
    · have t1 := tc_eq (d-1) hx
      have t2 := ln_int (d-1) hx
      refine .inr (h.imp (fun h => ⟨?_,w⟩) fun h => ⟨?_,w⟩)
      · have : ((Lty (kz (d-1) x)-tc (d-1) x:ℕ):ℤ) = th (d-1) x := by omega
        have : ((Lty (kz (d-1) x)-tc (d-1) x:ℕ):ℝ) = (th (d-1) x:ℝ) := by exact_mod_cast this
        rw [this]; exact h
      · have : ((tc (d-1) x+1:ℕ):ℤ) = 1-tl (d-1) x := by omega
        have : ((tc (d-1) x+1:ℕ):ℝ) = ((1-tl (d-1) x:ℤ):ℝ) := by exact_mod_cast this
        rw [this]; exact h
    · refine .inl ?_
      rw [← ln_eq (d-1) hx] at w
      have := (Real.log_lt_iff_lt_exp (ln_pos (d-1) hx)).2 (not_le.1 w)
      have := (div_lt_iff₀ d0).2 this
      change t/2 ≤ |Real.log (ln (d-1) x)/d-gam|
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
  refine le.trans ((measureReal_union_le _ _).trans (add_le_add_right ?_ _))
  refine (measureReal_union_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
  rw [show -(t/2*(d:ℝ)) = -(t/2)*d by ring]; ring

end Kol.Xb
#print axioms Kol.Xb.few_copies
#print axioms Kol.Xb.edges
