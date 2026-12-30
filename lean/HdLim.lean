import HdRet
import HdCount

/-!
# measures/history-density: the copies have a density

For every law with `Lw` and every direction σ:
* `dens`: almost surely the copies of site 0 in the direction σ have a density, and it is `d σ z`, the limit of the
  densities of the n-types;
* `kac_eq`: over {d ≥ e}, e > 0, the mean of d·(distance to the next copy) is exactly P(d ≥ e).
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Dk FG Filter Topology Kol.Uq
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open scoped ENNReal

/-! ### The positions of the copies -/

noncomputable def ps (σ : ℤ) (i : ℕ) (z : Z) : ℕ := ∑ k ∈ Finset.range i, Gn σ ((Sf σ)^[k] z)

section
variable {σ : ℤ} {z : Z} (h : ∀ k, Ga σ ⊤ ((Sf σ)^[k] z) ≠ ⊤)
include h

lemma ps_iter (i : ℕ) : (Sf σ)^[i] z = mv (σ*Hd.ps σ i z) z ∧ σ*Hd.ps σ i z ∈ Sw ⊤ z := by
  induction i with
  | zero =>
    have e : σ*((Hd.ps σ 0 z : ℕ):ℤ) = 0 := by simp [Hd.ps]
    rw [e,mv_zero]; exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | succ i ih =>
    have e : Hd.ps σ (i+1) z = Hd.ps σ i z+Gn σ ((Sf σ)^[i] z) := Finset.sum_range_succ _ _
    have g := (Gn_spec (h i)).1.2
    have e' : σ*((Hd.ps σ (i+1) z : ℕ):ℤ) = σ*Hd.ps σ i z+σ*Gn σ ((Sf σ)^[i] z) := by rw [e]; push_cast; ring
    constructor
    · rw [Function.iterate_succ_apply',Sf,e',← mv_mv,← ih.1]
    · rw [e']
      refine (Sw_mv ih.2 _).1 ?_
      rw [ih.1] at g ⊢
      exact g

lemma ps_mono : StrictMono fun i => Hd.ps σ i z := strictMono_nat_of_lt_succ fun i => by
  have e : Hd.ps σ (i+1) z = Hd.ps σ i z+Gn σ ((Sf σ)^[i] z) := Finset.sum_range_succ _ _
  have := (Gn_spec (h i)).1.1
  show Hd.ps σ i z < Hd.ps σ (i+1) z
  omega

lemma ps_all {k : ℕ} (hk : σ*k ∈ Sw ⊤ z) : ∃ i, Hd.ps σ i z = k := by
  classical
  have ex : ∃ j, k < Hd.ps σ j z := ⟨k+1,(ps_mono h).le_apply (x := k+1)⟩
  have a := Nat.find_spec ex
  obtain ⟨i,hi⟩ : ∃ i, Nat.find ex = i+1 := Nat.exists_eq_succ_of_ne_zero fun q => by
    rw [q] at a; simp [Hd.ps] at a
  have b := not_lt.1 (Nat.find_min ex (m := i) (by omega))
  rw [hi] at a
  have e : Hd.ps σ (i+1) z = Hd.ps σ i z+Gn σ ((Sf σ)^[i] z) := Finset.sum_range_succ _ _
  refine ⟨i,le_antisymm b (not_lt.1 fun lt => ?_)⟩
  refine (Gn_spec (h i)).2 (k-Hd.ps σ i z) (by omega) ⟨by omega,?_⟩
  rw [(ps_iter h i).1]
  refine (Sw_mv (ps_iter h i).2 _).2 ?_
  rwa [Nat.cast_sub b,mul_sub,add_sub_cancel]

lemma cn_ps (N i : ℕ) : i < cn σ (Sw ⊤ z) N ↔ Hd.ps σ i z < N := by
  classical
  have ex : ∃ j, N ≤ Hd.ps σ j z := ⟨N,(ps_mono h).le_apply⟩
  have M := ps_mono h
  have c : cn σ (Sw ⊤ z) N = Nat.find ex := by
    have : ((Finset.range N).filter fun k : ℕ => σ*(k:ℤ) ∈ Sw ⊤ z) = (Finset.range (Nat.find ex)).image fun i => Hd.ps σ i z := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image]
      constructor
      · rintro ⟨a,b⟩
        obtain ⟨i,hi⟩ := ps_all h b
        refine ⟨i,?_,hi⟩
        by_contra q
        have := (Nat.find_spec ex).trans (M.monotone (not_lt.1 q))
        omega
      · rintro ⟨i,a,rfl⟩
        exact ⟨not_le.1 (Nat.find_min ex a),(ps_iter h i).2⟩
    unfold cn
    rw [this,Finset.card_image_of_injective _ M.injective,Finset.card_range]
  rw [c]
  constructor
  · exact fun q => not_le.1 (Nat.find_min ex q)
  · intro q
    by_contra r
    have := (Nat.find_spec ex).trans (M.monotone (not_lt.1 r))
    omega
end

/-! ### The density -/

lemma orbit {κ : Measure Z} {f : Z → Z} (hf : MeasurePreserving f κ κ) {p : Z → Prop} (h : ∀ᵐ z ∂κ, p z) :
    ∀ᵐ z ∂κ, ∀ k : ℕ, p (f^[k] z) := ae_all_iff.2 fun k => (hf.iterate k).quasiMeasurePreserving.ae h

theorem on_Ev {μ : Measure Z} [IsFiniteMeasure μ] (h : Lw μ) (σ : ℤ) {e : ℝ≥0∞} (e0 : e ≠ 0) :
    (∀ᵐ z ∂μ.restrict (Ev σ e), Tendsto (rt σ (Sw ⊤ z)) atTop (𝓝 (d σ z))) ∧
    ∫⁻ z in Ev σ e, d σ z*(Ga σ ⊤ z : ℝ≥0∞) ∂μ = μ (Ev σ e) := by
  have mE := meas_Ev σ e
  have S := Sf_mp h σ e0
  have k := kac_top h σ e
  set κ := μ.restrict (Ev σ e) with hκ
  have fin := Ga_fin h σ e0
  rw [← hκ] at fin
  have mg : Measurable fun z => (Gn σ z : ℝ) := measurable_from_top.comp (measurable_Gn σ)
  have mF : Measurable fun z => (d σ z).toReal*(Gn σ z : ℝ) := (measurable_d σ).ennreal_toReal.mul mg
  have ne (z : Z) : d σ z ≠ ⊤ := ((d_one σ z).trans_lt ENNReal.one_lt_top).ne
  have cF : (fun z => ENNReal.ofReal ((d σ z).toReal*(Gn σ z : ℝ))) =ᵐ[κ] fun z => d σ z*(Ga σ ⊤ z : ℝ≥0∞) := by
    filter_upwards [fin] with z hz
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (ne z),ENNReal.ofReal_natCast]
    congr 1
    conv_rhs => rw [Gn_eq hz]
    rfl
  have IF : ∫⁻ z, ENNReal.ofReal ((d σ z).toReal*(Gn σ z : ℝ)) ∂κ ≤ κ univ := by
    rw [lintegral_congr_ae cF,hκ,Measure.restrict_apply_univ]; exact k
  have iF : Integrable (fun z => (d σ z).toReal*(Gn σ z : ℝ)) κ := by
    refine ⟨mF.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z => by positivity)]
    exact IF.trans_lt (measure_lt_top _ _)
  have ig : Integrable (fun z => (Gn σ z : ℝ)) κ := by
    have em : min e 1 ≠ 0 := by simp [e0]
    have et : min e 1 ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
    have ep : 0 < (min e 1).toReal := ENNReal.toReal_pos em et
    refine (iF.const_mul (min e 1).toReal⁻¹).mono' mg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem mE] with z hz
    have : (min e 1).toReal ≤ (d σ z).toReal := ENNReal.toReal_mono (ne z) ((min_le_left _ _).trans hz)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),← mul_assoc]
    refine le_mul_of_one_le_left (Nat.cast_nonneg _) ?_
    rw [inv_mul_eq_div]; exact (one_le_div ep).2 this
  have dm : ∀ᵐ z ∂κ, d σ (Sf σ z) = d σ z := by
    filter_upwards [fin,ae_restrict_of_ae (d_move h σ)] with z a b
    exact b _ (Gn_spec a).1.2
  have A : ∀ᵐ z ∂κ, 0 < ∫ y, (Gn σ y : ℝ) ∂Kz (Sf σ) κ z ∧
      Tendsto (fun N : ℕ => (cn σ (Sw ⊤ z) N : ℝ)/N) atTop (𝓝 (∫ y, (Gn σ y : ℝ) ∂Kz (Sf σ) κ z)⁻¹) := by
    filter_upwards [birk S mg ig,orbit S fin] with z a b
    have a' : Tendsto (fun i : ℕ => (Hd.ps σ i z : ℝ)/i) atTop (𝓝 (∫ y, (Gn σ y : ℝ) ∂Kz (Sf σ) κ z)) :=
      a.congr fun i => by rw [birk_eq,Hd.ps]; push_cast; rfl
    have p : 1 ≤ ∫ y, (Gn σ y : ℝ) ∂Kz (Sf σ) κ z := by
      refine ge_of_tendsto a' ?_
      filter_upwards [eventually_gt_atTop 0] with i hi
      rw [one_le_div (by exact_mod_cast hi)]
      exact_mod_cast (ps_mono b).le_apply (x := i)
    have p' := lt_of_lt_of_le one_pos p
    exact ⟨p',density_of_range (by simp [Hd.ps]) p' a' (cn_ps b)⟩
  have B : ∀ᵐ z ∂κ, (d σ z).toReal*∫ y, (Gn σ y : ℝ) ∂Kz (Sf σ) κ z =
      ∫ y, (d σ y).toReal*(Gn σ y : ℝ) ∂Kz (Sf σ) κ z := by
    filter_upwards [birk S mg ig,birk S mF iF,orbit S dm] with z a b c
    have c' (i : ℕ) : d σ ((Sf σ)^[i] z) = d σ z := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply',c i,ih]
    refine tendsto_nhds_unique (a.const_mul _) (b.congr fun i => ?_)
    rw [birk_eq,birk_eq,← mul_div_assoc,Finset.mul_sum]
    simp only [c']
  have T : ∫⁻ z, ENNReal.ofReal ((d σ z).toReal*∫ y, (Gn σ y : ℝ) ∂Kz (Sf σ) κ z) ∂κ =
      ∫⁻ z, ENNReal.ofReal ((d σ z).toReal*(Gn σ z : ℝ)) ∂κ := by
    rw [split (f := Sf σ) mF.ennreal_ofReal]
    refine lintegral_congr_ae ?_
    have i' : ∀ᵐ z ∂κ, Integrable (fun y => (d σ y).toReal*(Gn σ y : ℝ)) (Kz (Sf σ) κ z) := iF.condExpKernel_ae
    filter_upwards [B,i'] with z a b
    rw [a]
    exact ofReal_integral_eq_lintegral_ofReal b (.of_forall fun y => by positivity)
  have G : ∀ᵐ z ∂κ, (1:ℝ≥0∞) ≤ ENNReal.ofReal ((d σ z).toReal*∫ y, (Gn σ y : ℝ) ∂Kz (Sf σ) κ z) := by
    filter_upwards [A] with z ⟨p,t⟩
    have t' : Tendsto (rt σ (Sw ⊤ z)) atTop (𝓝 (ENNReal.ofReal (∫ y, (Gn σ y : ℝ) ∂Kz (Sf σ) κ z)⁻¹)) :=
      ENNReal.tendsto_ofReal t
    have l := D_top_le σ z
    rw [D,t'.limsup_eq] at l
    have l' := (ENNReal.ofReal_le_iff_le_toReal (ne z)).1 l
    rw [ENNReal.one_le_ofReal]
    calc (1:ℝ) = (∫ y, (Gn σ y : ℝ) ∂Kz (Sf σ) κ z)⁻¹*∫ y, (Gn σ y : ℝ) ∂Kz (Sf σ) κ z := (inv_mul_cancel₀ p.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right l' p.le
  have mm : AEMeasurable (fun z => ENNReal.ofReal ((d σ z).toReal*∫ y, (Gn σ y : ℝ) ∂Kz (Sf σ) κ z)) κ :=
    ((measurable_d σ).ennreal_toReal.mul mg.stronglyMeasurable.integral_kernel.measurable).ennreal_ofReal.aemeasurable
  have one : ∫⁻ _, (1:ℝ≥0∞) ∂κ = κ univ := lintegral_one
  have E := ae_eq_of_ae_le_of_lintegral_le G (by rw [one]; exact measure_ne_top _ _) mm (by rw [T,one]; exact IF)
  refine ⟨?_,?_⟩
  · filter_upwards [A,E] with z ⟨p,t⟩ q
    have q' : (d σ z).toReal*∫ y, (Gn σ y : ℝ) ∂Kz (Sf σ) κ z = 1 := ENNReal.ofReal_eq_one.1 q.symm
    have r : (∫ y, (Gn σ y : ℝ) ∂Kz (Sf σ) κ z)⁻¹ = (d σ z).toReal := (eq_inv_of_mul_eq_one_left q').symm
    rw [r] at t
    have := ENNReal.tendsto_ofReal t
    rwa [ENNReal.ofReal_toReal (ne z)] at this
  · refine le_antisymm k ?_
    rw [← lintegral_congr_ae cF,← T]
    calc μ (Ev σ e) = ∫⁻ _, (1:ℝ≥0∞) ∂κ := by rw [one,hκ,Measure.restrict_apply_univ]
      _ ≤ _ := lintegral_mono_ae G

/-- **Theorem 1(a)** for one direction. -/
theorem dens {μ : Measure Z} [IsFiniteMeasure μ] (h : Lw μ) (σ : ℤ) :
    ∀ᵐ z ∂μ, Tendsto (rt σ (Sw ⊤ z)) atTop (𝓝 (d σ z)) := by
  have a : ∀ᵐ z ∂μ, ∀ n : ℕ, z ∈ Ev σ (n:ℝ≥0∞)⁻¹ → Tendsto (rt σ (Sw ⊤ z)) atTop (𝓝 (d σ z)) :=
    ae_all_iff.2 fun n => (ae_restrict_iff' (meas_Ev σ _)).1 (on_Ev h σ (by simp)).1
  filter_upwards [a] with z hz
  by_cases p : d σ z = 0
  · rw [p]
    refine tendsto_of_le_liminf_of_limsup_le bot_le ?_
    exact (D_top_le σ z).trans p.le
  · obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt p
    exact hz n hn.le

theorem kac_eq {μ : Measure Z} [IsFiniteMeasure μ] (h : Lw μ) (σ : ℤ) {e : ℝ≥0∞} (e0 : e ≠ 0) :
    ∫⁻ z in Ev σ e, d σ z*(Ga σ ⊤ z : ℝ≥0∞) ∂μ = μ (Ev σ e) := (on_Ev h σ e0).2

theorem d_symm {μ : Measure Z} (h : Lw μ) (σ : ℤ) : ∀ᵐ z ∂μ, d (-σ) z = d σ z := by
  filter_upwards [ae_all_iff.2 (D_symm h σ)] with z hz
  exact iInf_congr hz

end Kol.Hd
