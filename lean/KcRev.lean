import KcLaw

/-! `results/measures/keane-criteria`, Section 2.2: Lemma 4, Theorem 5 and Theorem 6. -/
namespace Kol.Kc
open Kol.TT Kol.TZ Kol.FG Kol.DZ.Ray Kol.Aer Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.FL (Gd nuP Kp kp_good kp_iter measurable_Kp)
open Kol.DZ.Ray (cpl_MX)
open Kol.OM (cpl Dz_cpl cpl_cpl exists_rs_eq)
open scoped ENNReal
variable {x y z : ℤ → Bool} {μ ξ η m : Measure (ℤ → Bool)} {Φ Ψ : (ℤ → Bool) → ℤ → Bool}

/-! ### Reflection of laws -/

lemma measurable_rf : Measurable rf := measurable_pi_iff.2 fun _ => measurable_pi_apply _

lemma rf_Xs : rf x ∈ Xs ↔ x ∈ Xs := ⟨fun h => by simpa using rf_mem_Xs h, rf_mem_Xs⟩
lemma rf_B2 : rf z ∈ B2 ↔ z ∈ B2 := ⟨fun h => by simpa using rf_mem h, rf_mem⟩
lemma rf_Bs : rf z ∈ Bs ↔ z ∈ Bs := isRS_rf
lemma cpl_B2 : cpl z ∈ B2 ↔ z ∈ B2 := ⟨fun h => by simpa [cpl_cpl] using cpl_mem h, cpl_mem⟩

lemma zsh_rf (a : ℤ) (x : ℤ → Bool) : zsh a (rf x) = rf (zsh (-a) x) := by
  funext k; simp only [zsh_apply, rf]; congr 1; ring

lemma mapP (h : Measurable Φ) (hξ : ξ ∈ MX) : IsProbabilityMeasure (ξ.map Φ) := by
  have := MX.prob hξ
  exact ⟨by rw [Measure.map_apply h .univ, Set.preimage_univ, measure_univ]⟩

theorem rf_MX (hξ : ξ ∈ MX) : ξ.map rf ∈ MX := by
  refine ⟨mapP measurable_rf hξ, ⟨measurable_zsh 1, Measure.ext fun E hE => ?_⟩, ?_⟩
  · rw [Measure.map_apply (measurable_zsh 1) hE,
      Measure.map_apply measurable_rf (measurable_zsh 1 hE), Measure.map_apply measurable_rf hE,
      ← (mp_zsh hξ (-1)).measure_preimage (measurable_rf hE).nullMeasurableSet]
    congr 1; ext x
    simp only [Set.mem_preimage]; rw [zsh_rf]
  · rw [Measure.map_apply measurable_rf measurableSet_Xs.compl]
    exact measure_mono_null (t := Xsᶜ) (fun x h h' => h (rf_mem_Xs h')) hξ.2.2

theorem rf_gd (h : Gd ξ) : Gd (ξ.map rf) := by
  refine ⟨rf_MX h.1, erg_mk (rf_MX h.1).2.1 fun T hT hfT => ?_⟩
  have iT : FG.Inv T := ⟨hT, hfT⟩
  rw [Measure.map_apply measurable_rf hT, Measure.map_apply measurable_rf hT.compl]
  refine erg_or h.2 (A := rf ⁻¹' T) ⟨measurable_rf hT, ?_⟩
  ext x
  change rf (zsh 1 x) ∈ T ↔ rf x ∈ T
  rw [← iT.iff (-1) (rf x), zsh_rf, neg_neg]

/-- **Lemma 4** for R. -/
theorem Palm_rf (hξ : ξ ∈ MX) : Palm (ξ.map rf) = (Palm ξ).map rf := by
  refine Measure.ext fun E hE => ?_
  rw [Palm_apply _ hE, Measure.map_apply measurable_rf hE, Palm_apply _ (measurable_rf hE),
    Measure.map_apply measurable_rf measurableSet_Bs,
    Measure.map_apply measurable_rf (measurableSet_Bs.inter (measurable_Dz hE))]
  congr 1
  · congr 2; ext x; exact rf_Bs
  · refine measure_congr ?_
    filter_upwards [ae_Xs hξ] with x hx
    change (rf x ∈ Bs ∧ Dz (rf x) ∈ E) ↔ x ∈ Bs ∧ rf (Dz x) ∈ E
    rw [rf_Bs]
    exact and_congr_right fun h => by rw [Dz_rf (noTri_of_mem_Xs hx) h]

lemma rf_iter (hξ : ξ ∈ MX) (j : ℕ) : Palm^[j] (ξ.map rf) = (Palm^[j] ξ).map rf := by
  induction j generalizing ξ with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Palm_rf hξ, ih (MX.palm_mem hξ), Function.iterate_succ_apply]

lemma map_cr (ξ : Measure (ℤ → Bool)) : (ξ.map rf).map cpl = (ξ.map cpl).map rf := by
  rw [Measure.map_map measurable_cpl' measurable_rf, Measure.map_map measurable_rf measurable_cpl']
  rfl

/-- **Dekking's law is invariant under reflection.** -/
theorem nu_rf : nu.map rf = nu :=
  eq_nu (rf_MX nu_mem) fun j => by rw [rf_iter nu_mem, map_cr, nu_allSym j]

lemma rb_map (hΦ : Measurable Φ) (h : ∀ z, Φ z ∈ B2 ↔ z ∈ B2) (ξ : Measure (ℤ → Bool)) :
    rb (ξ.map Φ) = (rb ξ).map Φ := by
  refine Measure.ext fun E hE => ?_
  have e : Φ ⁻¹' B2 = B2 := by ext z; exact h z
  rw [rb_apply, Measure.map_apply hΦ meas_B2, Measure.map_apply hΦ (meas_B2.inter hE), preimage_inter,
    Measure.map_apply hΦ hE, rb_apply, e]

/-! ### The two involutions are good -/

lemma meas_choose {b : (ℤ → Bool) → Bool} (hb : Measurable b) {f : Bool → (ℤ → Bool) → ℤ → Bool}
    (hf : ∀ c, Measurable (f c)) : Measurable fun z => f (b z) z := by
  have : (fun z => f (b z) z) = fun z => if b z = true then f true z else f false z := by
    funext z; cases b z <;> rfl
  rw [this]
  exact (hf true).ite (hb (measurableSet_singleton true)) (hf false)

lemma meas_l0 : Measurable fun z : ℤ → Bool => z 0 := measurable_pi_apply 0
lemma meas_d0 : Measurable fun z : ℤ → Bool => Dz z 0 := meas_l0.comp measurable_Dz

theorem good_Iw : Good Iw where
  meas := meas_choose (f := fun c z => lf c (cpl (Dz z))) meas_l0 fun c =>
    (measurable_lf c).comp (measurable_cpl'.comp measurable_Dz)
  mem _ := Iw_mem
  comm _ := S2_Iw
  orb _ h _ := Iw_shift h
  law E hE := pres id measurable_id Measure.map_id
    (Function.Involutive.toPerm (fun p : Bool × Bool => (!p.1, p.2)) fun p => by simp)
    (fun z hz => ⟨Iw_mem hz, by rw [(Iw_co hz).1, (Iw_co hz).2.1]; rfl, (Iw_co hz).2.2⟩) hE

theorem good_Iv : Good Iv where
  meas := by
    refine meas_choose (f := fun c z => lf c (lf (Dz z 0) (cpl (Dz (Dz z)))))
      (b := fun z => z 0 ^^ !Dz z 0) ?_ fun c => (measurable_lf c).comp ?_
    · exact (measurable_of_countable fun p : Bool × Bool => p.1 ^^ !p.2).comp
        (meas_l0.prodMk meas_d0)
    · exact meas_choose (f := fun c z => lf c (cpl (Dz (Dz z)))) meas_d0 fun c =>
        (measurable_lf c).comp (measurable_cpl'.comp (measurable_Dz.comp measurable_Dz))
  mem _ := Iv_mem
  comm _ := S2_Iv
  orb _ h _ := Iv_shift h
  law E hE := pres cpl measurable_cpl' nu_cpl
    (Function.Involutive.toPerm (fun p : Bool × Bool => (p.1, p.2 ^^ !p.1)) fun p => by
      rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl)
    (fun z hz => ⟨Iv_mem hz, by rw [(Iv_co hz).1, (Iv_co hz).2.1]; rfl, (Iv_co hz).2.2⟩) hE

/-- **Lemma 3(c)**: the four maps preserve `ν` on the roots. -/
theorem three_c_maps {E : Set (ℤ → Bool)} (hE : MeasurableSet E) :
    nu (B2 ∩ cpl ⁻¹' E) = nu (B2 ∩ E) ∧ nu (B2 ∩ Iw ⁻¹' E) = nu (B2 ∩ E) ∧
    nu (B2 ∩ Iv ⁻¹' E) = nu (B2 ∩ E) ∧ nu (B2 ∩ rf ⁻¹' E) = nu (B2 ∩ E) := by
  have k {Φ : (ℤ → Bool) → ℤ → Bool} (h : Measurable Φ) (h' : ∀ z, Φ z ∈ B2 ↔ z ∈ B2)
      (n : nu.map Φ = nu) : nu (B2 ∩ Φ ⁻¹' E) = nu (B2 ∩ E) := by
    conv_rhs => rw [← n, Measure.map_apply h (meas_B2.inter hE)]
    congr 1; ext z; exact and_congr_left fun _ => (h' z).symm
  exact ⟨k measurable_cpl' (fun _ => cpl_B2) nu_cpl, good_Iw.law E hE, good_Iv.law E hE,
    k measurable_rf (fun _ => rf_B2) nu_rf⟩

/-! ### The maps on laws -/

lemma ae_rb (h : ∀ z ∈ B2, Φ z = Ψ z) (ξ : Measure (ℤ → Bool)) : Φ =ᵐ[rb ξ] Ψ := by
  filter_upwards [show ∀ᵐ z ∂rb ξ, z ∈ B2 from rb_null ξ] with z hz using h z hz

lemma La_La (hΦ : Good Φ) (h : ∀ z ∈ B2, Φ (Φ z) = z) (hξ : ξ ∈ MX) : La Φ (La Φ ξ) = ξ := by
  refine (La_eq hΦ (La_mem hΦ hξ) hξ ?_).symm
  rw [rb_La hΦ hξ, Measure.map_map hΦ.meas hΦ.meas,
    Measure.map_congr (show Φ ∘ Φ =ᵐ[rb ξ] id from ae_rb h ξ), Measure.map_id]

lemma rb_rf (ξ : Measure (ℤ → Bool)) : rb (ξ.map rf) = (rb ξ).map rf :=
  rb_map measurable_rf (fun _ => rf_B2) ξ
lemma rb_cpl (ξ : Measure (ℤ → Bool)) : rb (ξ.map cpl) = (rb ξ).map cpl :=
  rb_map measurable_cpl' (fun _ => cpl_B2) ξ

/-- **(2.4)**: `Cξ = IRIRξ`. -/
theorem two_four (hξ : ξ ∈ MX) : La Iv ((La Iv (ξ.map rf)).map rf) = ξ.map cpl := by
  have g := good_Iv
  have a := rf_MX hξ
  have b := La_mem g a
  have c := rf_MX b
  refine (La_eq g c (cpl_MX hξ) ?_).symm
  rw [rb_cpl, rb_rf, rb_La g a, rb_rf, Measure.map_map g.meas measurable_rf,
    Measure.map_map g.meas measurable_rf,
    Measure.map_map (g.meas.comp measurable_rf) (g.meas.comp measurable_rf)]
  exact Measure.map_congr (ae_rb (fun z hz => (Iv_rf hz).symm) ξ)

/-- Pointwise: if an ergodic law and its image under I are reversible, the law is symmetric. -/
theorem sym_of_rev (hξ : ξ ∈ MX) (h : ξ.map rf = ξ) (h' : (La Iv ξ).map rf = La Iv ξ) :
    ξ.map cpl = ξ := by
  have := two_four hξ
  rw [h, h', La_La good_Iv (fun _ => Iv_Iv) hξ] at this
  exact this.symm

/-! ### Lemma 4 -/

lemma B2_Bs : B2 ⊆ Bs := fun _ h => h.2.1

lemma mB_Palm (hξ : ξ ∈ MX) : mB (Palm ξ) = (rb ξ).map Dz := by
  have := MX.prob hξ
  have p : ξ Bs ≠ 0 := fun h => B2_pos hξ (measure_mono_null B2_Bs h)
  have t : ξ Bs ≠ ∞ := measure_ne_top _ _
  have e (E : Set (ℤ → Bool)) : ξ (Bs ∩ Dz ⁻¹' (E ∩ Bs)) = ξ (B2 ∩ Dz ⁻¹' E) := by
    refine measure_congr ?_
    filter_upwards [ae_Xs hξ] with x hx
    change (IsRS x 0 ∧ Dz x ∈ E ∧ IsRS (Dz x) 0) ↔ ((x ∈ Xs ∧ IsRS x 0 ∧ IsRS (Dz x) 0) ∧ Dz x ∈ E)
    tauto
  refine Measure.ext fun E hE => ?_
  have e1 := e univ
  rw [univ_inter, Set.preimage_univ, inter_univ] at e1
  rw [mB_apply, Palm_apply _ measurableSet_Bs, Palm_apply _ (hE.inter measurableSet_Bs), e, e1,
    Measure.map_apply measurable_Dz hE, rb_apply,
    ENNReal.mul_inv (.inr (measure_ne_top _ _)) (.inr (B2_pos hξ)), inv_inv]
  calc ξ Bs * (ξ B2)⁻¹ * ((ξ Bs)⁻¹ * ξ (B2 ∩ Dz ⁻¹' E))
      = (ξ Bs * (ξ Bs)⁻¹) * ((ξ B2)⁻¹ * ξ (B2 ∩ Dz ⁻¹' E)) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel p t, one_mul]

lemma rb_mB (hη : η ∈ MX) {E : Set (ℤ → Bool)} :
    rb η E = (mB η B2)⁻¹ * mB η (B2 ∩ E) := by
  have := MX.prob hη
  have p : η Bs ≠ 0 := fun h => B2_pos hη (measure_mono_null B2_Bs h)
  have t : η Bs ≠ ∞ := measure_ne_top _ _
  rw [mB_apply, mB_apply, inter_eq_self_of_subset_left B2_Bs,
    inter_eq_self_of_subset_left (inter_subset_left.trans B2_Bs), rb_apply,
    ENNReal.mul_inv (.inr (measure_ne_top _ _)) (.inr (B2_pos hη)), inv_inv]
  calc (η B2)⁻¹ * η (B2 ∩ E) = (η Bs * (η Bs)⁻¹) * ((η B2)⁻¹ * η (B2 ∩ E)) := by
        rw [ENNReal.mul_inv_cancel p t, one_mul]
    _ = _ := by ring

/-- For maps which preserve the roots inside the run starts, the two induced definitions agree. -/
lemma rb_of_mB (hη : η ∈ MX) (hξ : ξ ∈ MX) (hΦ : Measurable Φ)
    (h : ∀ z ∈ Xs, z ∈ Bs → (Φ z ∈ B2 ↔ z ∈ B2)) (e : mB η = (mB ξ).map Φ) :
    rb η = (rb ξ).map Φ := by
  have k {E : Set (ℤ → Bool)} (hE : MeasurableSet E) : mB η (B2 ∩ E) = mB ξ (B2 ∩ Φ ⁻¹' E) := by
    rw [e, Measure.map_apply hΦ (meas_B2.inter hE), mB_apply, mB_apply]
    congr 1
    refine measure_congr ?_
    filter_upwards [ae_Xs hξ] with z hz
    change ((Φ z ∈ B2 ∧ Φ z ∈ E) ∧ z ∈ Bs) ↔ ((z ∈ B2 ∧ Φ z ∈ E) ∧ z ∈ Bs)
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨(h z hz c).1 a, b⟩, c⟩
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨(h z hz c).2 a, b⟩, c⟩
  refine Measure.ext fun E hE => ?_
  have k1 := k .univ
  rw [Set.preimage_univ, inter_univ] at k1
  rw [rb_mB hη, k1, k hE, Measure.map_apply hΦ hE, rb_mB hξ]

lemma Iw_B2 (hz : z ∈ Xs) (h : z ∈ Bs) : Iw z ∈ B2 ↔ z ∈ B2 := by
  refine ⟨fun h' => ⟨hz, h, ?_⟩, Iw_mem⟩
  have := h'.2.2
  rw [(Iw_base hz h).2] at this
  exact isRS_cpl.1 this

/-- **Lemma 4** for I₁: `D(I₁ξ) = C(Dξ)`. -/
theorem Palm_Iw (hξ : ξ ∈ MX) : Palm (La Iw ξ) = (Palm ξ).map cpl := by
  have h1 := La_mem good_Iw hξ
  have h2 := MX.palm_mem hξ
  refine rb_inj (MX.palm_mem h1) (cpl_MX h2) ?_
  rw [rb_cpl]
  refine rb_of_mB (MX.palm_mem h1) h2 measurable_cpl' (fun _ _ _ => cpl_B2) ?_
  rw [mB_Palm h1, mB_Palm hξ, rb_La good_Iw hξ, Measure.map_map measurable_Dz good_Iw.meas,
    Measure.map_map measurable_cpl' measurable_Dz]
  exact Measure.map_congr (ae_rb (fun z hz => (three_d hz).2.1) ξ)

/-- **Lemma 4** for I: `D(Iξ) = I₁(Dξ)`. -/
theorem Palm_Iv (hξ : ξ ∈ MX) : Palm (La Iv ξ) = La Iw (Palm ξ) := by
  have h1 := La_mem good_Iv hξ
  have h2 := MX.palm_mem hξ
  refine La_eq good_Iw h2 (MX.palm_mem h1) ?_
  refine rb_of_mB (MX.palm_mem h1) h2 good_Iw.meas (fun _ => Iw_B2) ?_
  rw [mB_Palm h1, mB_Palm hξ, rb_La good_Iv hξ, Measure.map_map measurable_Dz good_Iv.meas,
    Measure.map_map good_Iw.meas measurable_Dz]
  exact Measure.map_congr (ae_rb (fun z hz => (three_d hz).2.2.1) ξ)

end Kol.Kc
