import UqHeight

/-!
# structure/unique-or-repeated, formula (5)

`cl h j x` is the length of the j-th h-cell to the right of the h-cell of site 0. Its mean ratio to the length of
the h-cell of site 0 is 1, for every j ∈ ℤ. The proof sums over the sites of the other cell and moves site 0 there.
-/

namespace Kol.Uq
open MeasureTheory Set TT Dk FG Filter Topology
open TZ hiding lt
open scoped ENNReal

def cl (h : ℕ) (j : ℤ) (x : ℤ → Bool) : ℤ := Dk.En h x (j+1)-Dk.En h x j

lemma measurable_En (h : ℕ) (k : ℤ) : Measurable fun x : ℤ → Bool => Dk.En h x k := by
  induction h with
  | zero => exact measurable_const
  | succ h ih =>
    have a : Measurable fun x : ℤ → Bool => rs (hd x) (Dk.En h (DD x) k) := by
      refine measurable_to_countable' fun v => ?_
      have : (fun x : ℤ → Bool => rs (hd x) (Dk.En h (DD x) k)) ⁻¹' {v} =
          ⋃ m : ℤ, {x | Dk.En h (DD x) k = m} ∩ {x | rs (hd x) m = v} := by
        ext x; simp only [mem_preimage,mem_singleton_iff,mem_iUnion,mem_inter_iff,Set.mem_ofPred_eq]
        exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨m,p,q⟩ => by rw [p]; exact q⟩
      rw [this]
      exact .iUnion fun m => (measurableSet_eq_fun (ih.comp measurable_DD) measurable_const).inter
        (measurableSet_eq_fun ((measurable_rs m).comp measurable_hd) measurable_const)
    exact measurable_st.add a

lemma cl_pos (h : ℕ) (j : ℤ) {x : ℤ → Bool} (hx : x ∈ Xs) : 0 < cl h j x := by
  have := Dk.En_mono h hx (show j < j+1 by omega); unfold cl; omega

noncomputable def gm (h : ℕ) (j : ℤ) (x : ℤ → Bool) (z : ℤ) : ℝ≥0∞ :=
  {x | Dk.En h x j ≤ z ∧ z < Dk.En h x (j+1)}.indicator (fun x => ENNReal.ofReal ((cl h 0 x : ℝ)⁻¹)) x

lemma cell_sum {a b : ℤ} (h : a ≤ b) (c : ℝ≥0∞) (f : ℤ → ℝ≥0∞) (e : ∀ z, a ≤ z → z < b → f z = c)
    (o : ∀ z, ¬ (a ≤ z ∧ z < b) → f z = 0) : ∑' z, f z = ENNReal.ofReal (b-a)*c := by
  rw [tsum_eq_sum (s := Finset.Ico a b) fun z hz => o z fun k => hz (Finset.mem_Ico.2 k),
    Finset.sum_congr rfl fun z hz => e z (Finset.mem_Ico.1 hz).1 (Finset.mem_Ico.1 hz).2,Finset.sum_const,
    Int.card_Ico,nsmul_eq_mul]
  congr 1
  rw [← ENNReal.ofReal_natCast]; congr 1
  have := Int.toNat_of_nonneg (sub_nonneg.2 h)
  exact_mod_cast this

lemma out_sum (h : ℕ) (j : ℤ) {x : ℤ → Bool} (hx : x ∈ Xs) :
    ∑' z, gm h j x z = ENNReal.ofReal ((cl h j x : ℝ)/cl h 0 x) := by
  have p := cl_pos h j hx
  have := cell_sum (f := gm h j x) (a := Dk.En h x j) (b := Dk.En h x (j+1)) (by unfold cl at p; omega) (ENNReal.ofReal ((cl h 0 x : ℝ)⁻¹))
    (fun z a b => Set.indicator_of_mem (s := {x | Dk.En h x j ≤ z ∧ z < Dk.En h x (j+1)}) ⟨a,b⟩ _)
    (fun z k => Set.indicator_of_notMem (s := {x | Dk.En h x j ≤ z ∧ z < Dk.En h x (j+1)}) k _)
  rw [this,← ENNReal.ofReal_mul ]
  · rw [div_eq_mul_inv]; congr 2; unfold cl; push_cast; rfl
  · unfold cl at p; exact_mod_cast p.le

lemma in_sum (h : ℕ) (j : ℤ) {x : ℤ → Bool} (hx : x ∈ Xs) : ∑' z, gm h j (zsh z x) (-z) = 1 := by
  have p := cl_pos h (-j) hx
  have mo := Dk.En_mono h hx
  have t := tl_nonpos_th_pos h hx
  rw [← Dk.En_zero,← Dk.En_one] at t
  have p' : (0:ℝ) < cl h (-j) x := by exact_mod_cast p
  have key (z i : ℤ) (hz : Dk.En h x i ≤ z ∧ z < Dk.En h x (i+1)) :
      (Dk.En h (zsh z x) j ≤ -z ∧ -z < Dk.En h (zsh z x) (j+1)) ↔ i = -j := by
    rw [Dk.En_zsh h hx hz,Dk.En_zsh h hx hz]
    constructor
    · rintro ⟨a,b⟩
      by_contra c
      rcases lt_or_gt_of_ne c with c | c
      · have := mo.monotone (show i+(j+1) ≤ 0 by omega); omega
      · have := mo.monotone (show 1 ≤ i+j by omega); omega
    · rintro rfl
      rw [neg_add_cancel,show -j+(j+1) = 1 by ring]; omega
  rw [cell_sum (a := Dk.En h x (-j)) (b := Dk.En h x (-j+1)) (by unfold cl at p; omega)
    (ENNReal.ofReal ((cl h (-j) x : ℝ)⁻¹)) _ (fun z a b => ?_) fun z k => ?_,
    ← ENNReal.ofReal_mul (by unfold cl at p; exact_mod_cast p.le)]
  · rw [show ((Dk.En h x (-j+1):ℝ)-Dk.En h x (-j)) = cl h (-j) x by unfold cl; push_cast; rfl,mul_inv_cancel₀ p'.ne',
      ENNReal.ofReal_one]
  · rw [gm,Set.indicator_of_mem (show zsh z x ∈ {x | Dk.En h x j ≤ -z ∧ -z < Dk.En h x (j+1)} from (key z _ ⟨a,b⟩).2 rfl)]
    congr 3
    unfold cl
    rw [Dk.En_zsh h hx ⟨a,b⟩,Dk.En_zsh h hx ⟨a,b⟩,zero_add,add_zero]; ring
  · obtain ⟨i,hi⟩ := exists_idx (fun k => mo (show k < k+1 by omega)) z
    refine Set.indicator_of_notMem (fun g => k ?_) _
    obtain rfl := (key z i hi).1 g
    exact hi

/-- **Formula (5).** -/
theorem means (h : ℕ) (j : ℤ) : ∫ x, (cl h j x : ℝ)/cl h 0 x ∂nu = 1 := by
  have mc (i : ℤ) : Measurable fun x => (cl h i x : ℝ) :=
    measurable_from_top.comp ((measurable_En h (i+1)).sub (measurable_En h i))
  have mg (z : ℤ) : Measurable fun x => gm h j x z :=
    ((mc 0).inv.ennreal_ofReal).indicator ((measurableSet_le (measurable_En h j) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_En h (j+1))))
  have e : ∫⁻ x, ENNReal.ofReal ((cl h j x : ℝ)/cl h 0 x) ∂nu = 1 := by
    calc _ = ∫⁻ x, ∑' z, gm h j x z ∂nu :=
          lintegral_congr_ae (by filter_upwards [ae_Xs nu_mem] with x hx; exact (out_sum h j hx).symm)
      _ = ∑' z, ∫⁻ x, gm h j x z ∂nu := lintegral_tsum fun z => (mg z).aemeasurable
      _ = ∑' z : ℤ, ∫⁻ x, gm h j x (-z) ∂nu := ((Equiv.neg ℤ).tsum_eq fun z => ∫⁻ x, gm h j x z ∂nu).symm
      _ = ∑' z : ℤ, ∫⁻ x, gm h j (zsh z x) (-z) ∂nu :=
          tsum_congr fun z => ((mp_zsh nu_mem z).lintegral_comp (mg (-z))).symm
      _ = ∫⁻ x, ∑' z : ℤ, gm h j (zsh z x) (-z) ∂nu :=
          (lintegral_tsum fun z => ((mg (-z)).comp (measurable_zsh z)).aemeasurable).symm
      _ = ∫⁻ _, 1 ∂nu :=
          lintegral_congr_ae (by filter_upwards [ae_Xs nu_mem] with x hx; exact in_sum h j hx)
      _ = 1 := by simp
  have ms : Measurable fun x => (cl h j x : ℝ)/cl h 0 x := (mc j).div (mc 0)
  rw [integral_eq_lintegral_of_nonneg_ae ?_ ms.aestronglyMeasurable,e,ENNReal.toReal_one]
  filter_upwards [ae_Xs nu_mem] with x hx
  exact div_nonneg (by exact_mod_cast (cl_pos h j hx).le) (by exact_mod_cast (cl_pos h 0 hx).le)

end Kol.Uq
