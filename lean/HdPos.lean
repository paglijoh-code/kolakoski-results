import HdAbel
import HdFour
import EsRow
import DkBack

/-!
# measures/history-density, Theorem 2: the top of the tile and the lower digits

`th h x` is the distance from site 0 to the end of its h-cell. If site 0 lies in the first half of its (h+1)-cell, then
`th h x` is the distance to the start of the second half, and otherwise `th h x = th (h+1) x`.

* `growth_En`: the starts of the r-cells grow linearly.
* `top_near`: th_{r+h}(x)/th_{r+h+1}(x) differs from the same quotient for Δ^r x at the height h by o(1).
* `indep`: a function of the letter and the first r digits is independent of a symmetric function of Δ^r x.
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology Kol.Uq
open Dk hiding pt
open FG hiding Q
open FL (Kp kp_good)
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open OM (cpl)
open scoped ENNReal

variable {x y : ℤ → Bool}

lemma growth_En (r : ℕ) : ∀ᵐ x ∂nu, ∃ c : ℝ, 0 < c ∧ Tendsto (fun k : ℕ => (Dk.En r x k:ℝ)/k) atTop (𝓝 c) := by
  classical
  filter_upwards [visits (Sr.meas_tl r),kp_good,ae_Xs nu_mem] with x v g hx
  have p : 0 < (Kp x).real {x | tl r x = 0} := Sr.aa_pos r g.1
  set c := (Kp x).real {x | tl r x = 0}
  have w := v (tl r x)
  set x' := zsh (tl r x) x with hx'
  have b := tl_nonpos_th_pos r hx
  have h0 : tl r x' = 0 := by
    have := (tile_zsh r hx (z := tl r x) ⟨le_rfl,by omega⟩).1
    rw [sub_self] at this; exact this
  have hy : x' ∈ Xs := zsh_mem_Xs hx _
  have m := ds_mono r hy
  have w := w.comp m.tendsto_atTop
  have e (k : ℕ) : Dk.En r x k = tl r x+ds r x' k := by
    have a := Dk.En_zsh r hx (z := tl r x) (i := 0) (by rw [Dk.En_zero,zero_add,Dk.En_one]; exact ⟨le_rfl,by omega⟩) k
    have d := ds_cast r hy k
    rw [Dk.En_zero,h0] at d
    rw [zero_add] at a
    rw [d,hx',a]; ring
  have q : Tendsto (fun k : ℕ => (ds r x' k:ℝ)/k) atTop (𝓝 c⁻¹) := by
    refine (w.inv₀ p.ne').congr fun N => ?_
    have := card_cells m (start_iff r hy h0) N
    rw [Finset.filter_true,Finset.card_range] at this
    have : vis {x | tl r x = 0} (ds r x' N) x' = N := by rw [vis_card]; exact_mod_cast this
    show (vis _ _ _/_)⁻¹ = _
    rw [this,inv_div]
  refine ⟨c⁻¹,inv_pos.2 p,?_⟩
  have := (tendsto_const_div_atTop_nhds_zero_nat (tl r x:ℝ)).add q
  rw [zero_add] at this
  refine this.congr fun k => ?_
  rw [e k]; push_cast; ring

/-- The distance from site 0 to the end of its h-cell. -/
def tn (h : ℕ) (x : ℤ → Bool) : ℕ := (th h x).toNat
lemma tn_cast (h : ℕ) (hx : x ∈ Xs) : (tn h x:ℤ) = th h x :=
  Int.toNat_of_nonneg (tl_nonpos_th_pos h hx).2.le
lemma tn_pos (h : ℕ) (hx : x ∈ Xs) : 1 ≤ tn h x := by
  have := tn_cast h hx; have := (tl_nonpos_th_pos h hx).2; omega
lemma tn_mono (h : ℕ) (hx : x ∈ Xs) : tn h x ≤ tn (h+1) x := by
  have := tn_cast h hx; have := tn_cast (h+1) hx; have := (tile_mono h hx).2; omega
lemma tn_top (ex : ∀ R : ℕ, ∃ m, tl m x ≤ -(R:ℤ) ∧ (R:ℤ) ≤ th m x) (hx : x ∈ Xs) :
    Tendsto (fun h => tn h x) atTop atTop :=
  tendsto_atTop_atTop_of_monotone (monotone_nat_of_le_succ fun h => tn_mono h hx) fun R => by
    obtain ⟨m,_,q⟩ := ex R
    exact ⟨m,by have := tn_cast m hx; omega⟩
lemma measurable_tn (h : ℕ) : Measurable (tn h) := (measurable_from_top (f := Int.toNat)).comp (measurable_th h)
lemma tn_cpl (h : ℕ) (x : ℤ → Bool) : tn h (cpl x) = tn h x := by unfold tn; rw [Es.th_cpl]

/-- The top of the tile: −log max(a/b, δ), where b is the distance to the end of the (h+1)-cell and a the distance to
the start of its second half; it is 0 if there is no second half after site 0. -/
noncomputable def Wd (δ : ℝ) (h : ℕ) (x : ℤ → Bool) : ℝ := -Real.log (max ((tn h x:ℝ)/tn (h+1) x) δ)

lemma measurable_Wd (δ : ℝ) (h : ℕ) : Measurable (Wd δ h) := by
  have a : Measurable fun x => (tn h x:ℝ) := (measurable_from_top (f := fun n : ℕ => (n:ℝ))).comp (measurable_tn h)
  have b : Measurable fun x => (tn (h+1) x:ℝ) := (measurable_from_top (f := fun n : ℕ => (n:ℝ))).comp (measurable_tn _)
  exact (((a.div b).max measurable_const).log).neg
lemma Wd_cpl (δ : ℝ) (h : ℕ) (x : ℤ → Bool) : Wd δ h (cpl x) = Wd δ h x := by unfold Wd; rw [tn_cpl,tn_cpl]
lemma Wd_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) (h : ℕ) (hx : x ∈ Xs) : 0 ≤ Wd δ h x := by
  refine neg_nonneg.2 (Real.log_nonpos (h0.le.trans (le_max_right _ _)) (max_le ?_ h1))
  exact div_le_one_of_le₀ (Nat.cast_le.2 (tn_mono h hx)) (Nat.cast_nonneg _)
lemma Wd_le {δ : ℝ} (h0 : 0 < δ) (h : ℕ) (x : ℤ → Bool) : Wd δ h x ≤ -Real.log δ :=
  neg_le_neg (Real.log_le_log h0 (le_max_right _ _))

lemma ae_it (r : ℕ) {p : (ℤ → Bool) → Prop} (h : ∀ᵐ x ∂nu, p x) : ∀ᵐ x ∂nu, p (DD^[r] x) := by
  have q : QuasiMeasurePreserving DD nu nu := ⟨measurable_DD.aemeasurable,np_ac⟩
  exact (q.iterate r).ae h

/-- **The top of the tile is nearly a function of Δ^r x.** -/
theorem top_near {δ : ℝ} (h0 : 0 < δ) (r : ℕ) :
    ∀ᵐ x ∂nu, Tendsto (fun h => Wd δ (r+h) x-Wd δ h (DD^[r] x)) atTop (𝓝 0) := by
  filter_upwards [growth_En r,ae_Xs nu_mem,ae_it r (ae_Xs nu_mem),ae_it r (ae_exhaust nu_mem)] with x ⟨c,c0,g⟩ hx hy ex
  have q := ratio_near c0 g (a := fun h => tn h (DD^[r] x)) (b := fun h => tn (h+1) (DD^[r] x)) (fun h => tn_pos h hy)
    (fun h => tn_mono h hy) ((tn_top ex hy).comp (tendsto_add_atTop_nat 1))
  have e (h : ℕ) : (Dk.En r x (tn h (DD^[r] x):ℕ):ℝ) = tn (r+h) x := by
    have a : (tn (r+h) x:ℤ) = Dk.En r x (tn h (DD^[r] x):ℕ) := by
      rw [tn_cast _ hx,tn_cast _ hy,← Dk.En_one,← Dk.En_one,Sr.En_comp]
    exact_mod_cast a.symm
  have q := (tendsto_norm_zero.comp q).div_const δ
  rw [zero_div] at q
  refine squeeze_zero_norm (fun h => ?_) q
  have l := log_max (u := (tn (r+h) x:ℝ)/tn (r+h+1) x) (v := (tn h (DD^[r] x):ℝ)/tn (h+1) (DD^[r] x)) h0
  rw [abs_sub_comm] at l
  have k : Wd δ (r+h) x-Wd δ h (DD^[r] x) = Real.log (max ((tn h (DD^[r] x):ℝ)/tn (h+1) (DD^[r] x)) δ)-
      Real.log (max ((tn (r+h) x:ℝ)/tn (r+h+1) x) δ) := by unfold Wd; ring
  have g : ‖(Dk.En r x (tn h (DD^[r] x):ℕ):ℝ)/Dk.En r x (tn (h+1) (DD^[r] x):ℕ)-
      (tn h (DD^[r] x):ℝ)/tn (h+1) (DD^[r] x)‖/δ = |(tn (r+h) x:ℝ)/tn (r+h+1) x-
      (tn h (DD^[r] x):ℝ)/tn (h+1) (DD^[r] x)|/δ := by rw [e,e]; rfl
  rw [k]
  exact l.trans_eq g.symm

/-! ### Independence -/

lemma half_int {G : (ℤ → Bool) → ℝ} (mG : Measurable G) (iG : Integrable G nu) (c : ∀ x, G (cpl x) = G x) (b : Bool) :
    ∫ x in at0 b, G x ∂nu = 1/2*∫ x, G x ∂nu := by
  have s := integral_add_compl (meas_at0 true) iG
  have k : (at0 true)ᶜ = at0 false := by
    ext x; simp only [at0,Set.mem_compl_iff,Set.mem_ofPred_eq]; cases x 0 <;> simp
  have h : ∫ x in at0 true, G x ∂nu = ∫ x in at0 false, G x ∂nu := by
    conv_lhs => rw [← nu_cpl]
    rw [setIntegral_map (meas_at0 true) mG.aestronglyMeasurable measurable_cpl'.aemeasurable]
    have : cpl ⁻¹' at0 true = at0 false := by
      ext x; simp only [at0,Set.mem_preimage,Set.mem_ofPred_eq,cpl]; cases x 0 <;> simp
    rw [this]; simp only [c]
  rw [k] at s
  cases b <;> linarith

lemma cell_int {G : (ℤ → Bool) → ℝ} (mG : Measurable G) (iG : Integrable G nu) (c : ∀ x, G (cpl x) = G x) (r : ℕ)
    (a : Bool) (z : Fin r → Fin 3) : ∫ x in Dk.cell r a z, G (DD^[r] x) ∂nu = (1/3)^r*(1/2*∫ x, G x ∂nu) := by
  have m := measurable_DD.iterate r
  have e : (nu.restrict (Dk.cell r a z)).map DD^[r] = ENNReal.ofReal ((1/3)^r) • nu.restrict (at0 (top r a z)) := by
    ext E hE
    rw [Measure.map_apply m hE,Measure.restrict_apply (m hE),smul_apply,Measure.restrict_apply hE,smul_eq_mul,
      inter_comm,← ofReal_measureReal,cell_law hE,ENNReal.ofReal_mul (by positivity),ofReal_measureReal]
  have q := integral_map (μ := nu.restrict (Dk.cell r a z)) m.aemeasurable (f := G) mG.aestronglyMeasurable
  rw [← q,e,integral_smul_measure,half_int mG iG c,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]

lemma cell_sum' (r : ℕ) (F : Bool × (Fin r → Fin 3) → ℝ) {G : (ℤ → Bool) → ℝ} (mG : Measurable G) {C : ℝ}
    (bG : ∀ᵐ x ∂nu, ‖G x‖ ≤ C) (c : ∀ x, G (cpl x) = G x) :
    ∫ x, F (x 0,addr r x)*G (DD^[r] x) ∂nu = (∑ p, F p)*((1/3)^r*(1/2*∫ x, G x ∂nu)) := by
  have iG : Integrable G nu := .of_bound mG.aestronglyMeasurable C bG
  have iG' : Integrable (fun x => G (DD^[r] x)) nu :=
    .of_bound (mG.comp (measurable_DD.iterate r)).aestronglyMeasurable C (ae_it r bG)
  have e : (fun x => F (x 0,addr r x)*G (DD^[r] x)) =
      fun x => ∑ p : Bool × (Fin r → Fin 3), (Dk.cell r p.1 p.2).indicator (fun x => F p*G (DD^[r] x)) x := by
    funext x
    rw [Finset.sum_eq_single (x 0,addr r x)]
    · rw [indicator_of_mem]; exact ⟨rfl,rfl⟩
    · rintro p _ hp
      refine indicator_of_notMem (fun q : x ∈ at0 p.1 ∩ {x | addr r x = p.2} => hp (Prod.ext ?_ ?_)) _
      exacts [Eq.symm q.1,Eq.symm q.2]
    · exact fun q => (q (Finset.mem_univ _)).elim
  rw [e,integral_finsetSum _ fun p _ => (iG'.const_mul _).indicator (meas_cell _ _ _),Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_indicator (meas_cell _ _ _),integral_const_mul,cell_int mG iG c]

/-- **Independence.** -/
theorem indep (r : ℕ) {φ G : (ℤ → Bool) → ℝ} (hφ : ∀ x ∈ Xs, ∀ y ∈ Xs, x 0 = y 0 → addr r x = addr r y → φ x = φ y)
    (mG : Measurable G) {C : ℝ} (bG : ∀ᵐ x ∂nu, ‖G x‖ ≤ C) (c : ∀ x, G (cpl x) = G x) :
    ∫ x, φ x*G (DD^[r] x) ∂nu = (∫ x, φ x ∂nu)*∫ x, G x ∂nu := by
  classical
  let F : Bool × (Fin r → Fin 3) → ℝ := fun p =>
    if h : ∃ x ∈ Xs, x 0 = p.1 ∧ addr r x = p.2 then φ h.choose else 0
  have hF : ∀ x ∈ Xs, φ x = F (x 0,addr r x) := fun x hx => by
    have h : ∃ y ∈ Xs, y 0 = x 0 ∧ addr r y = addr r x := ⟨x,hx,rfl,rfl⟩
    have := h.choose_spec
    show _ = dite _ _ _
    rw [dite_eq_left h]
    exact hφ x hx _ this.1 this.2.1.symm this.2.2.symm
  have a := cell_sum' r F mG bG c
  have b := cell_sum' r F (G := fun _ => 1) measurable_const (C := 1) (.of_forall fun _ => by simp) fun _ => rfl
  simp only [mul_one,integral_const,probReal_univ,smul_eq_mul] at b
  rw [integral_congr_ae ((ae_Xs nu_mem).mono fun x hx => show φ x*_ = F (x 0,addr r x)*G (DD^[r] x) by rw [hF x hx]),
    integral_congr_ae ((ae_Xs nu_mem).mono hF),a,b]
  ring
end Kol.Hd
