import CrThm

/-! critical-order, the limit X_∞ and its moment. -/
namespace Kol.Cr
open Kol.Dk hiding Y
open Kol.CX Filter Topology Finset MeasureTheory
open Kol.DZ.Ray hiding EX
variable {n k : ℕ} {F : ℝ → ℝ} {c B : ℝ}

lemma Xi_ex : ∃ X : R → ℝ, Measurable X ∧ (∀ v, 0 ≤ X v) ∧
    ∀ᵐ v ∂fm, Tendsto (fun n => Xe n v) atTop (𝓝 (X v)) := by
  obtain ⟨X,hX,h⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n => (dep_meas (Xe_dep n)).aemeasurable) Xe_conv
  refine ⟨fun v => max (X v) 0,hX.max measurable_const,fun v => le_max_right _ _,?_⟩
  filter_upwards [h] with v hv
  rwa [max_eq_left (ge_of_tendsto' hv fun n => (Xe_pos n v).le)]

/-- X_∞ for the root ε, a function on the space of phases. -/
noncomputable def Xi : R → ℝ := Xi_ex.choose
lemma Xi_meas : Measurable Xi := Xi_ex.choose_spec.1
lemma Xi_nonneg (v : R) : 0 ≤ Xi v := Xi_ex.choose_spec.2.1 v
/-- X_n → X_∞ almost surely. -/
theorem Xi_lim : ∀ᵐ v ∂fm, Tendsto (fun n => Xe n v) atTop (𝓝 (Xi v)) := Xi_ex.choose_spec.2.2

lemma F_dep (F : ℝ → ℝ) (n : ℕ) : DepN n fun v => F (Xe n v) :=
  fun v w a => congrArg F (Xe_dep n v w a)
lemma F_int (F : ℝ → ℝ) (n : ℕ) : Integrable (fun v => F (Xe n v)) fm := (F_dep F n).integrable

/-- E F(X_k) grows with k for convex F. -/
lemma conv_mono (hF : ConvexOn ℝ (Set.Ici 0) F) : Monotone fun n => ∫ v, F (Xe n v) ∂fm := by
  refine monotone_nat_of_le_succ fun n => ?_
  have h := setIntegral_flp (n := n) (S := Set.univ) MeasurableSet.univ (F_int F (n+1))
  simp only [setIntegral_univ] at h
  have m : ∫ v, 2*F (Xe n v) ∂fm ≤ ∫ v, (F (Xe (n+1) v)+F (Xe (n+1) (flp n v))) ∂fm := by
    refine integral_mono ((F_int F n).const_mul 2) (Integrable.add (F_int F (n+1)) ?_) fun v => ?_
    · refine DepN.integrable (n := n+1) fun v w a => ?_
      have : Agr (n+1) (flp n v) (flp n w) := flp_congr a
      exact F_dep F (n+1) _ _ this
    · have c := hF.2 (Xe_pos (n+1) v).le (Xe_pos (n+1) (flp n v)).le
        (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
      simp only [smul_eq_mul] at c
      rw [← mul_add,Xe_flp,show 1/2*(2*Xe n v) = Xe n v by ring] at c
      change 2*F (Xe n v) ≤ _
      linarith
  rw [integral_const_mul] at m
  linarith

lemma bdd_lim (hF : ContinuousOn F (Set.Ici 0)) (hB : ∀ x, 0 ≤ x → |F x| ≤ B) :
    Tendsto (fun n => ∫ v, F (Xe n v) ∂fm) atTop (𝓝 (∫ v, F (Xi v) ∂fm)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (F_int F n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun v => hB _ (Xe_pos n v).le) ?_
  filter_upwards [Xi_lim] with v hv
  exact ((hF (Xi v) (Xi_nonneg v)).tendsto).comp
    (tendsto_nhdsWithin_iff.2 ⟨hv,Eventually.of_forall fun n => (Xe_pos n v).le⟩)

/-- E F(X_k) ≤ E F(X_∞) for bounded continuous convex F. -/
lemma conv_le (h : ConvexOn ℝ (Set.Ici 0) F) (hF : ContinuousOn F (Set.Ici 0))
    (hB : ∀ x, 0 ≤ x → |F x| ≤ B) (n : ℕ) : ∫ v, F (Xe n v) ∂fm ≤ ∫ v, F (Xi v) ∂fm :=
  (conv_mono h).ge_of_tendsto (bdd_lim hF hB) n

lemma EX_01 : EX 0 = EX 1 := by
  rw [EX_Xe 0]; simp only [Xe_zero,Real.one_rpow,integral_const,probReal_univ,one_smul]
  rw [EX_Ew,Ew]; norm_num [yy]
  rw [← Real.rpow_add (by norm_num)]; simp

/-- Convexity of (x+ε)^(−D). -/
lemma conv_pow {e : ℝ} (he : 0 < e) : ConvexOn ℝ (Set.Ici 0) fun x : ℝ => (x+e)^(-DD) := by
  refine ⟨convex_Ici 0,fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : 0 < x+e := add_pos_of_nonneg_of_pos hx he
  have hy' : 0 < y+e := add_pos_of_nonneg_of_pos hy he
  simp only [smul_eq_mul]
  have r : a*x+b*y+e = a*(x+e)+b*(y+e) := by linear_combination -e*hab
  have hz : 0 < a*(x+e)+b*(y+e) := by
    rw [← r]; exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)) he
  have L : a*Real.log (x+e)+b*Real.log (y+e) ≤ Real.log (a*(x+e)+b*(y+e)) := by
    have := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 hx') (Set.mem_Ioi.2 hy') ha hb hab
    simpa only [smul_eq_mul] using this
  have X := convexOn_exp.2 (Set.mem_univ (Real.log (x+e)*(-DD))) (Set.mem_univ (Real.log (y+e)*(-DD))) ha hb hab
  simp only [smul_eq_mul] at X
  rw [r,Real.rpow_def_of_pos hz,Real.rpow_def_of_pos hx',Real.rpow_def_of_pos hy']
  refine le_trans (Real.exp_le_exp.2 ?_) X
  have := mul_le_mul_of_nonneg_right L DD_pos.le
  linarith

/-- x^(−D) with 0^(−D) = ∞. -/
noncomputable def pD (x : ℝ) : ENNReal := ENNReal.ofReal x^(-DD)
lemma pD_pos {x : ℝ} (h : 0 < x) : pD x = ENNReal.ofReal (x^(-DD)) := ENNReal.ofReal_rpow_of_pos h
lemma pD_cont : Continuous pD := (ENNReal.continuous_rpow_const).comp ENNReal.continuous_ofReal
lemma pD_anti {x y : ℝ} (h : x ≤ y) : pD y ≤ pD x := by
  unfold pD
  rw [ENNReal.rpow_neg,ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) DD_pos.le)
lemma pD_EX (n : ℕ) : ∫⁻ v, pD (Xe n v) ∂fm = ENNReal.ofReal (EX (n+1)) := by
  rw [EX_Xe,ofReal_integral_eq_lintegral_ofReal (F_int (fun x => x^(-DD)) n)
    (ae_of_all _ fun v => Real.rpow_nonneg (Xe_pos n v).le _)]
  exact lintegral_congr fun v => pD_pos (Xe_pos n v)

lemma EX_le_lim (n : ℕ) : ENNReal.ofReal (EX (n+1)) ≤ ∫⁻ v, pD (Xi v) ∂fm := by
  rw [← pD_EX]
  set e : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
  have e0 (j : ℕ) : 0 < e j := by positivity
  have T : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have step (j : ℕ) : ∫⁻ v, pD (Xe n v+e j) ∂fm ≤ ∫⁻ v, pD (Xi v) ∂fm := by
    have cF : ContinuousOn (fun x : ℝ => (x+e j)^(-DD)) (Set.Ici 0) :=
      (continuousOn_id.add continuousOn_const).rpow_const fun x hx =>
        Or.inl (add_pos_of_nonneg_of_pos hx (e0 j)).ne'
    have bF : ∀ x : ℝ, 0 ≤ x → |(x+e j)^(-DD)| ≤ (e j)^(-DD) := fun x hx => by
      rw [abs_of_nonneg (Real.rpow_nonneg (add_nonneg hx (e0 j).le) _)]
      exact Real.rpow_le_rpow_of_nonpos (e0 j) (by linarith) (by linarith [DD_pos])
    have c := conv_le (conv_pow (e0 j)) cF bF n
    have iX : Integrable (fun v => (Xi v+e j)^(-DD)) fm :=
      (integrable_const ((e j)^(-DD))).mono' ((Xi_meas.add_const _).pow_const _).aestronglyMeasurable
        (ae_of_all _ fun v => bF _ (Xi_nonneg v))
    have l (Z : R → ℝ) (h : ∀ v, 0 ≤ Z v) (i : Integrable (fun v => (Z v+e j)^(-DD)) fm) :
        ∫⁻ v, pD (Z v+e j) ∂fm = ENNReal.ofReal (∫ v, (Z v+e j)^(-DD) ∂fm) := by
      rw [ofReal_integral_eq_lintegral_ofReal i
        (ae_of_all _ fun v => Real.rpow_nonneg (add_nonneg (h v) (e0 j).le) _)]
      exact lintegral_congr fun v => pD_pos (add_pos_of_nonneg_of_pos (h v) (e0 j))
    rw [l (Xe n) (fun v => (Xe_pos n v).le) (F_int (fun x => (x+e j)^(-DD)) n)]
    refine (ENNReal.ofReal_le_ofReal c).trans ?_
    rw [← l Xi Xi_nonneg iX]
    exact lintegral_mono fun v => pD_anti (by linarith [e0 j])
  have lim (v : R) : liminf (fun j => pD (Xe n v+e j)) atTop = pD (Xe n v) := by
    have := (T.const_add (Xe n v)); rw [add_zero] at this
    exact ((pD_cont.tendsto _).comp this).liminf_eq
  calc ∫⁻ v, pD (Xe n v) ∂fm = ∫⁻ v, liminf (fun j => pD (Xe n v+e j)) atTop ∂fm :=
        lintegral_congr fun v => (lim v).symm
    _ ≤ liminf (fun j => ∫⁻ v, pD (Xe n v+e j) ∂fm) atTop :=
        lintegral_liminf_le fun j => pD_cont.measurable.comp ((dep_meas (Xe_dep n)).add_const _)
    _ ≤ liminf (fun _ : ℕ => ∫⁻ v, pD (Xi v) ∂fm) atTop := liminf_le_liminf (Eventually.of_forall step)
    _ = _ := liminf_const _

/-- **The lemma on X_∞**: E X_∞^(−D) = m = sup E X_k^(−D), with 0^(−D) = ∞. -/
theorem moment_lim : ∫⁻ v, pD (Xi v) ∂fm = ⨆ k, ENNReal.ofReal (EX k) := by
  refine le_antisymm ?_ (iSup_le fun k => ?_)
  · calc ∫⁻ v, pD (Xi v) ∂fm = ∫⁻ v, liminf (fun j => pD (Xe j v)) atTop ∂fm := by
          refine lintegral_congr_ae ?_
          filter_upwards [Xi_lim] with v hv
          exact ((pD_cont.tendsto _).comp hv).liminf_eq.symm
      _ ≤ liminf (fun j => ∫⁻ v, pD (Xe j v) ∂fm) atTop :=
          lintegral_liminf_le fun j => pD_cont.measurable.comp (dep_meas (Xe_dep j))
      _ ≤ liminf (fun _ : ℕ => ⨆ k, ENNReal.ofReal (EX k)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun j => by
            rw [pD_EX]; exact le_iSup (fun k => ENNReal.ofReal (EX k)) (j+1))
      _ = _ := liminf_const _
  · cases k with
    | zero => rw [EX_01]; exact EX_le_lim 0
    | succ n => exact EX_le_lim n

/-- E X_k^(−D) increases with k. -/
theorem EX_mono : Monotone fun n => EX (n+1) := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [EX_Xe]
  obtain ⟨e,he⟩ : ∃ e : ℕ → ℝ, e = fun j : ℕ => 1/((j:ℝ)+1) := ⟨_,rfl⟩
  have T : Tendsto e atTop (𝓝 0) := he ▸ tendsto_one_div_add_atTop_nhds_zero_nat
  have L (k : ℕ) : Tendsto (fun j => ∫ v, (Xe k v+e j)^(-DD) ∂fm) atTop (𝓝 (∫ v, Xe k v^(-DD) ∂fm)) := by
    refine tendsto_integral_of_dominated_convergence (fun v => Xe k v^(-DD))
      (fun j => (F_int (fun x => (x+e j)^(-DD)) k).aestronglyMeasurable) (F_int (fun x => x^(-DD)) k)
      (fun j => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => ?_)
    · have : 0 < e j := by rw [he]; positivity
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [Xe_pos k v]) _)]
      exact Real.rpow_le_rpow_of_nonpos (Xe_pos k v) (by linarith) (by linarith [DD_pos])
    · have := T.const_add (Xe k v); rw [add_zero] at this
      exact this.rpow_const (Or.inl (Xe_pos k v).ne')
  exact le_of_tendsto_of_tendsto' (L n) (L (n+1)) fun j =>
    conv_mono (conv_pow (show 0 < e j by rw [he]; positivity)) n.le_succ

end Kol.Cr
