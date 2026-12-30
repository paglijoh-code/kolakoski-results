/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KcOdd
import SrInfo

/-!
# Corollary 15: the length test

`results/measures/keane-criteria`, Corollary 15. The energy of an odd observable on the tiles of
the rows converges along a row limit, and it stays bounded below when the limit is not symmetric.
For this second fact the note uses the ergodic decomposition; here it follows from the fact that
long keys decide invariant sets (`key_approx`).
-/

namespace Kol
namespace Kc

open Finset Filter Topology MeasureTheory Kol.Keane
open Kol.FG
open Kol.TZ (tl th tileAvg)
open Kol.TT (zsh MX)
open Kol.OM (cpl)

variable {g : List Bool → ℝ} {j : ℕ} {μ : Measure (ℤ → Bool)}

/-! ### The energies of the rows and their limits -/

/-- The mean energy of the `d`-tiles of row `r`. -/
noncomputable def Vf (g : List Bool → ℝ) (j d r : ℕ) : ℝ := Uf g j d (r - d) / N r

lemma sum_TL (n s : ℕ) : ∑ a ∈ row s, (TL (n + 1) a : ℝ) = N (s + (n + 1)) := by
  classical
  have h := Lm_univ n s
  rw [Lm, div_eq_one_iff_eq (N_pos' _).ne'] at h
  simp only [Set.mem_univ, Finset.filter_true] at h
  rw [← h]
  exact Finset.sum_congr rfl fun a _ => by rw [TL_succ]

lemma avg_le (hg1 : ∀ y, |g y| ≤ 1) (d : ℕ) {x : ℤ → Bool} (hx : x ∈ TT.Xs) :
    |tileAvg d (ob g j) x| ≤ 1 := TZ.tileAvg_abs_le d (fun _ => hg1 _) hx

lemma av_sq (hg1 : ∀ y, |g y| ≤ 1) (d a : ℕ) : av g j d a ^ 2 ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).2 (avg_le hg1 d (lp_mem d a))

lemma Vf_nonneg (d r : ℕ) : 0 ≤ Vf g j d r :=
  div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (N_pos' r).le

lemma Vf_le (hg1 : ∀ y, |g y| ≤ 1) {n r : ℕ} (h : n + 1 ≤ r) : Vf g j (n + 1) r ≤ 1 := by
  rw [Vf, div_le_one (N_pos' r)]
  have := sum_TL n (r - (n + 1))
  rw [Nat.sub_add_cancel h] at this
  rw [← this]
  exact Finset.sum_le_sum fun a _ =>
    mul_le_of_le_one_right (Nat.cast_nonneg _) (av_sq hg1 _ _)

lemma key_fun (g : List Bool → ℝ) {d : ℕ} (h : j ≤ d) :
    ∃ F : List Bool → ℝ, ∀ x ∈ TT.Xs, tileAvg d (ob g j) x ^ 2 = F (kz d x) := by
  classical
  refine ⟨fun y => if hh : ∃ x ∈ TT.Xs, kz d x = y then
    tileAvg d (ob g j) hh.choose ^ 2 else 0, fun x hx => ?_⟩
  have hh : ∃ x' ∈ TT.Xs, kz d x' = kz d x := ⟨x, hx, rfl⟩
  dsimp only
  rw [dite_eq_left hh, avg_type g h hh.choose_spec.1 hx hh.choose_spec.2]

lemma length_keyK' (d a : ℕ) : (keyK d a).length = d + 1 := by
  rw [← lp_kz, length_kz]

lemma Vf_lim (hμ : μ ∈ LL) (g : List Bool → ℝ) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (hT : ∀ S : Set (ℤ → Bool), IsClopen S → Tendsto (fun r => (rho r).real S) U (𝓝 (μ.real S)))
    {d : ℕ} (h : j ≤ d) :
    Tendsto (Vf g j d) U (𝓝 (∫ x, tileAvg d (ob g j) x ^ 2 ∂μ)) := by
  classical
  have hM := LL_subset_MX hμ
  have := MX.prob hM
  obtain ⟨F, hF⟩ := key_fun g h
  have e1 : ∫ x, tileAvg d (ob g j) x ^ 2 ∂μ = ∑ y ∈ KS d, μ.real {x | kz d x = y} * F y := by
    rw [← (Sr.fm_kz d).int_eq (kz_mem_KS d) F]
    refine integral_congr_ae ?_
    filter_upwards [TZ.ae_Xs hM] with x hx using hF x hx
  have h1 : Tendsto (fun r => ∑ y ∈ KS d, (rho r).real {x | kz d x = y} * F y) U
      (𝓝 (∑ y ∈ KS d, μ.real {x | kz d x = y} * F y)) :=
    tendsto_finsetSum _ fun y _ => (hT _ (isClopen_kz d y)).mul_const _
  rw [e1]
  refine h1.congr' (hU (eventually_atTop.2 ⟨d, fun r hr => ?_⟩))
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have e2 : ∀ y, (rho (s + d)).real {x | kz d x = y} =
      (∑ a ∈ row s with keyK d a = y, (TL d a : ℝ)) / N (s + d) := fun y => by
    have := rho_kz d s {y}
    simp only [Set.mem_singleton_iff] at this
    exact this
  rw [Vf, Nat.add_sub_cancel, Uf, ← Finset.sum_fiberwise_of_maps_to (g := keyK d) (t := KS d)
    fun a _ => mem_KS.2 (length_keyK' d a), Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [e2, div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [av, hF _ (lp_mem d a), lp_kz, (Finset.mem_filter.1 ha).2]

/-! ### The energy of a law that is not symmetric -/

lemma sym_cpl (hμ : μ ∈ MX) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    (sym μ).real (cpl ⁻¹' S) = (sym μ).real S := by
  have h1 := sym_real hμ hS
  have h2 := sym_real hμ (TZ.measurable_cpl hS)
  have : cpl ⁻¹' (cpl ⁻¹' S) = S := by ext x; simp [OM.cpl_cpl]
  rw [this] at h2; linarith

lemma kz_cpl_iff (n : ℕ) (x y : ℤ → Bool) :
    kz (n + 1) (cpl x) = kz (n + 1) (cpl y) ↔ kz (n + 1) x = kz (n + 1) y := by
  rw [kz_cpl, kz_cpl, kz_succ, kz_succ]
  constructor <;> intro h <;> obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  · rw [h1, Bool.not_inj (List.singleton_inj.1 h2)]
  · rw [h1, List.singleton_inj.1 h2]

lemma measurable_avg (g : List Bool → ℝ) (j d : ℕ) : Measurable (tileAvg d (ob g j)) :=
  TZ.measurable_tileAvg d ((Sr.fm_kz j).measurable g)

lemma avg_int [IsFiniteMeasure μ] (hμ : μ ∈ MX) (hg1 : ∀ y, |g y| ≤ 1) (d : ℕ) :
    Integrable (fun x => tileAvg d (ob g j) x ^ 2) μ := by
  refine Integrable.of_bound ((measurable_avg g j d).pow_const 2).aestronglyMeasurable 1 ?_
  filter_upwards [TZ.ae_Xs hμ] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_one_iff_abs_le_one _).2 (avg_le hg1 d hx)

/-- The energy of an odd observable does not change when the law is symmetrized. -/
lemma sym_energy (hμ : μ ∈ MX) (hg1 : ∀ y, |g y| ≤ 1) (hg : ∀ x, ob g j (cpl x) = -ob g j x)
    (d : ℕ) : ∫ x, tileAvg d (ob g j) x ^ 2 ∂(sym μ) = ∫ x, tileAvg d (ob g j) x ^ 2 ∂μ := by
  have := MX.prob hμ
  have e : (fun x => tileAvg d (ob g j) x ^ 2) ∘ cpl = fun x => tileAvg d (ob g j) x ^ 2 := by
    funext x; simp only [Function.comp, avg_cpl hg, neg_sq]
  have hm := (measurable_avg g j d).pow_const 2
  have hi := avg_int (g := g) (j := j) hμ hg1 d
  have hi' : Integrable (fun x => tileAvg d (ob g j) x ^ 2) (μ.map cpl) :=
    (integrable_map_measure hm.aestronglyMeasurable TZ.measurable_cpl.aemeasurable).2 (by rw [e]; exact hi)
  have e2 : ∫ x, tileAvg d (ob g j) x ^ 2 ∂(μ.map cpl) = ∫ x, tileAvg d (ob g j) x ^ 2 ∂μ := by
    rw [integral_map TZ.measurable_cpl.aemeasurable hm.aestronglyMeasurable]
    exact congrArg (fun F => ∫ x, F x ∂μ) e
  rw [sym, integral_smul_measure, integral_add_measure hi hi', e2]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- **A law that is not symmetric has an odd observable whose energy on long tiles stays
bounded below.** -/
theorem energy_low (hμ : μ ∈ MX) (h : ¬ FG.Sym μ) : ∃ (g : List Bool → ℝ) (j : ℕ) (c : ℝ), 0 < c ∧
    (∀ y, |g y| ≤ 1) ∧ (∀ x, ob g j (cpl x) = -ob g j x) ∧
    ∀ d, c ≤ ∫ x, tileAvg d (ob g j) x ^ 2 ∂μ := by
  classical
  have hP := MX.prob hμ
  unfold FG.Sym at h
  push Not at h
  obtain ⟨A, hA, h0⟩ := h
  have hs := sym_mem hμ
  have hPs := MX.prob hs
  set σ := sym μ with hσ
  have hAm := hA.inv.meas
  have ha : 0 < σ.real A := by
    have h1 := sym_real hμ hAm
    have h2 : 0 < μ.real A :=
      ENNReal.toReal_pos h0 (measure_ne_top _ _)
    have h3 : 0 ≤ μ.real (cpl ⁻¹' A) := measureReal_nonneg
    linarith
  set a := σ.real A
  obtain ⟨n, hn⟩ := ((tendsto_add_atTop_iff_nat 1).2 (key_approx hs hA.inv)).eventually
    (gt_mem_nhds (show 0 < a / 4 by positivity)) |>.exists
  set A' := cpl ⁻¹' A
  have hA'm : MeasurableSet A' := TZ.measurable_cpl hAm
  have hd : A' ⊆ Aᶜ := fun x hx hx' => hA.disj x hx' hx
  have hd' : A ⊆ A'ᶜ := fun x hx hx' => hA.disj x hx hx'
  set K : List Bool → Set (ℤ → Bool) := fun y => {x | kz (n + 1) x = y} with hK
  have hKm : ∀ y, MeasurableSet (K y) := fun y => measurableSet_kz_eq _ y
  set S : Set (List Bool) := {y | σ.real (Aᶜ ∩ K y) < σ.real (A ∩ K y)} with hS
  set S' : Set (List Bool) := {y | σ.real (A'ᶜ ∩ K y) < σ.real (A' ∩ K y)} with hS'
  have hdis : ∀ y ∈ S', y ∉ S := fun y h1 h2 => by
    have h3 : σ.real (A' ∩ K y) ≤ σ.real (Aᶜ ∩ K y) :=
      measureReal_mono (Set.inter_subset_inter_left _ hd)
    have h4 : σ.real (A ∩ K y) ≤ σ.real (A'ᶜ ∩ K y) :=
      measureReal_mono (Set.inter_subset_inter_left _ hd')
    simp only [hS, hS', Set.mem_ofPred_eq] at h1 h2
    linarith
  have hKc : ∀ x, cpl ⁻¹' K (kz (n + 1) (cpl x)) = K (kz (n + 1) x) := fun x => by
    ext z; exact kz_cpl_iff n z x
  have hflip : ∀ x, kz (n + 1) (cpl x) ∈ S ↔ kz (n + 1) x ∈ S' := fun x => by
    simp only [hS, hS', Set.mem_ofPred_eq]
    rw [← sym_cpl hμ (hAm.compl.inter (hKm _)), ← sym_cpl hμ (hAm.inter (hKm _)),
      Set.preimage_inter, Set.preimage_inter, hKc, Set.preimage_compl]
  have hflip' : ∀ x, kz (n + 1) (cpl x) ∈ S' ↔ kz (n + 1) x ∈ S := fun x => by
    rw [← hflip, OM.cpl_cpl]
  set g : List Bool → ℝ := fun y => (if y ∈ S then 1 else 0) - if y ∈ S' then 1 else 0 with hg
  have hg1 : ∀ y, |g y| ≤ 1 := fun y => by
    simp only [hg]; split_ifs <;> norm_num
  have hodd : ∀ x, ob g (n + 1) (cpl x) = -ob g (n + 1) x := fun x => by
    simp only [ob, hg, hflip, hflip', neg_sub]
  refine ⟨g, n + 1, (a / 2) ^ 2, by positivity, hg1, hodd, fun d => ?_⟩
  rw [← sym_energy hμ hg1 hodd d]
  -- the mass of `A` outside `S`
  have hbad : σ.real (A ∩ {x | kz (n + 1) x ∉ S}) ≤ a / 4 := by
    refine le_trans ?_ hn.le
    rw [← sum_kz (n + 1) (A ∩ {x | kz (n + 1) x ∉ S}), kerr]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : y ∈ S
    · have : A ∩ {x | kz (n + 1) x ∉ S} ∩ {x | kz (n + 1) x = y} = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨-, h1⟩, h2⟩; exact h1 (h2 ▸ hy)
      rw [this, measureReal_empty]
      exact le_min measureReal_nonneg measureReal_nonneg
    · have h1 : σ.real (A ∩ K y) ≤ σ.real (Aᶜ ∩ K y) := not_lt.1 hy
      refine le_trans (measureReal_mono (Set.inter_subset_inter_left _ Set.inter_subset_left)) ?_
      exact le_min le_rfl h1
  have hSm : ∀ T : Set (List Bool), MeasurableSet {x : ℤ → Bool | kz (n + 1) x ∈ T} :=
    fun T => measurableSet_kz _ T
  have hgood : a ≤ σ.real (A ∩ {x | kz (n + 1) x ∈ S}) + a / 4 := by
    have := measureReal_inter_add_sdiff (μ := σ) (s := A) (hSm S)
    have h2 : A \ {x | kz (n + 1) x ∈ S} = A ∩ {x | kz (n + 1) x ∉ S} := rfl
    rw [h2] at this
    change σ.real A ≤ _
    linarith
  have hbad' : σ.real (A ∩ {x | kz (n + 1) x ∈ S'}) ≤ a / 4 :=
    (measureReal_mono (Set.inter_subset_inter_right A
      (show {x : ℤ → Bool | kz (n + 1) x ∈ S'} ⊆ {x | kz (n + 1) x ∉ S} from
        fun x hx => hdis _ hx))).trans hbad
  set I : (ℤ → Bool) → ℝ := A.indicator fun _ => 1 with hI
  have hIm : Measurable I := measurable_const.indicator hAm
  have hI1 : ∀ x, |I x| ≤ 1 := fun x => by
    by_cases hx : x ∈ A <;> simp [hI, hx]
  have e1 : ∫ x, tileAvg d (ob g (n + 1)) x * I x ∂σ = ∫ x, ob g (n + 1) x * I x ∂σ := by
    refine TZ.integral_tileAvg_mul hs d ((Sr.fm_kz (n + 1)).measurable g) hIm (fun _ => hg1 _) hI1
      fun x _ z _ _ => ?_
    simp only [hI, Set.indicator, hA.inv.iff z x]
  have e2 : ∫ x, ob g (n + 1) x * I x ∂σ =
      σ.real (A ∩ {x | kz (n + 1) x ∈ S}) - σ.real (A ∩ {x | kz (n + 1) x ∈ S'}) := by
    have : (fun x => ob g (n + 1) x * I x) = fun x =>
        (A ∩ {x | kz (n + 1) x ∈ S}).indicator (fun _ => (1 : ℝ)) x -
          (A ∩ {x | kz (n + 1) x ∈ S'}).indicator (fun _ => (1 : ℝ)) x := by
      funext x
      by_cases h1 : x ∈ A <;> by_cases h2 : kz (n + 1) x ∈ S <;>
        by_cases h3 : kz (n + 1) x ∈ S' <;> simp [ob, hg, hI, Set.indicator, h1, h2, h3]
    rw [this, integral_sub ((integrable_const _).indicator (hAm.inter (hSm S)))
      ((integrable_const _).indicator (hAm.inter (hSm S'))),
      integral_indicator_const _ (hAm.inter (hSm S)),
      integral_indicator_const _ (hAm.inter (hSm S'))]
    simp
  set t := ∫ x, tileAvg d (ob g (n + 1)) x * I x ∂σ with ht
  have ht1 : a / 2 ≤ t := by rw [e1, e2]; linarith
  have hiT : Integrable (fun x => tileAvg d (ob g (n + 1)) x * I x) σ := by
    refine Integrable.of_bound ((measurable_avg g (n + 1) d).mul hIm).aestronglyMeasurable 1 ?_
    filter_upwards [TZ.ae_Xs hs] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (avg_le hg1 d hx)).trans (hI1 x)
  have h5 : ∫ x, (2 * t * (tileAvg d (ob g (n + 1)) x * I x) - t ^ 2) ∂σ ≤
      ∫ x, tileAvg d (ob g (n + 1)) x ^ 2 ∂σ := by
    refine integral_mono ((hiT.const_mul _).sub (integrable_const _)) (avg_int hs hg1 d)
      fun x => ?_
    by_cases hx : x ∈ A
    · simp only [hI, Set.indicator_of_mem hx, mul_one]
      nlinarith [sq_nonneg (tileAvg d (ob g (n + 1)) x - t)]
    · simp only [hI, Set.indicator_of_notMem hx, mul_zero]
      nlinarith [sq_nonneg (tileAvg d (ob g (n + 1)) x), sq_nonneg t]
  rw [integral_sub (hiT.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    ← ht, probReal_univ, one_smul] at h5
  nlinarith

/-! ### The length test -/

/-- `J(α)`: the least value of `Σ_A π_A u_A η_m(A)` over the weights `0 ≤ u_A ≤ 1` with
`Σ_A π_A u_A = α`. -/
noncomputable def Web.J {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (G : Web κ ι) (m : ℕ) (α : ℝ) : ℝ :=
  sInf {v | ∃ u : ι → ℝ, (∀ A, 0 ≤ u A ∧ u A ≤ 1) ∧ ∑ A, G.M A / G.W * u A = α ∧
    v = ∑ A, G.M A / G.W * u A * G.eta m A}

/-- `J_{r,d}(α)` with walk length `m`, for the length version of the walk. -/
noncomputable def Jlen (r d k m : ℕ) (α : ℝ) : ℝ := (lnw (d - 1) k (r - d - k)).J m α

section
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (G : Web κ ι)

lemma Web.J_bdd (m : ℕ) (α : ℝ) : ∀ v ∈ {v | ∃ u : ι → ℝ, (∀ A, 0 ≤ u A ∧ u A ≤ 1) ∧
    ∑ A, G.M A / G.W * u A = α ∧ v = ∑ A, G.M A / G.W * u A * G.eta m A}, 0 ≤ v := by
  rintro v ⟨u, hu, -, rfl⟩
  exact Finset.sum_nonneg fun A _ => mul_nonneg (mul_nonneg (div_nonneg (G.M_nonneg A) G.W_nonneg)
    (hu A).1) (G.eta_nonneg m A)

lemma Web.J_nonneg (m : ℕ) (α : ℝ) : 0 ≤ G.J m α := Real.sInf_nonneg (G.J_bdd m α)

lemma Web.J_le (m : ℕ) {α : ℝ} (u : ι → ℝ) (hu : ∀ A, 0 ≤ u A ∧ u A ≤ 1)
    (h : ∑ A, G.M A / G.W * u A = α) : G.J m α ≤ ∑ A, G.M A / G.W * u A * G.eta m A :=
  csInf_le ⟨0, G.J_bdd m α⟩ ⟨u, hu, h, rfl⟩

lemma Web.J_le_R (hW : 0 < G.W) (m : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : G.J m α ≤ G.R m := by
  refine (G.J_le m (fun _ => α) (fun _ => ⟨h0, h1⟩) ?_).trans (Finset.sum_le_sum fun A _ => ?_)
  · rw [← Finset.sum_mul, ← Finset.sum_div, G.sum_M, div_self hW.ne', one_mul]
  · refine mul_le_mul_of_nonneg_right ?_ (G.eta_nonneg m A)
    exact mul_le_of_le_one_right (div_nonneg (G.M_nonneg A) G.W_nonneg) h1

lemma Web.R_le_one (hW : 0 < G.W) (m : ℕ) : G.R m ≤ 1 := by
  have : ∑ A, G.M A / G.W = 1 := by rw [← Finset.sum_div, G.sum_M, div_self hW.ne']
  rw [← this]
  exact Finset.sum_le_sum fun A _ =>
    mul_le_of_le_one_right (div_nonneg (G.M_nonneg A) G.W_nonneg) (G.eta_le_one m A)
end

lemma lnw_W_pos (n k q : ℕ) : 0 < (lnw n k q).W := by rw [lnw_W]; exact N_pos' _

lemma Jlen_nonneg (r d k m : ℕ) (α : ℝ) : 0 ≤ Jlen r d k m α := Web.J_nonneg _ _ _

lemma Jlen_le_Rlen (r d k m : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    Jlen r d k m α ≤ Rlen r d k m := Web.J_le_R _ (lnw_W_pos _ _ _) m h0 h1

lemma Jlen_le_one (r d k m : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : Jlen r d k m α ≤ 1 :=
  (Jlen_le_Rlen r d k m h0 h1).trans (Web.R_le_one _ (lnw_W_pos _ _ _) m)

/-- One age of the length test against one odd observable. -/
lemma J_step (hg1 : ∀ y, |g y| ≤ 1) (hg : ∀ x, ob g j (cpl x) = -ob g j x) {n k r : ℕ} (m : ℕ)
    (hj : j ≤ n + 1) (hr : n + 1 + k ≤ r) {α : ℝ} (h0 : 0 < α) (hV : α ≤ Vf g j (n + 1 + k) r) :
    Jlen r (n + 1) k m α ≤ 2 * m * (Vf g j (n + 1) r - Vf g j (n + 1 + k) r) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have eq : q + (n + 1 + k) - (n + 1) - k = q := by omega
  rw [Jlen, Nat.add_sub_cancel, eq]
  set V := Vf g j (n + 1 + k) (q + (n + 1 + k)) with hVd
  have hV0 : 0 < V := h0.trans_le hV
  have hW : (lnw n k q).W = N (q + (n + 1 + k)) := by rw [lnw_W]; congr 2; omega
  have hN := N_pos' (q + (n + 1 + k))
  have hc : α / V ≤ 1 := (div_le_one hV0).2 hV
  have hc0 : 0 ≤ α / V := by positivity
  have hb := b_two (g := g) (j := j) hg n k q m hj
  set b : {x // x ∈ row q} → ℝ := fun A => av g j (n + 1 + k) A with hbd
  have eU : Uf g j (n + 1 + k) q = V * N (q + (n + 1 + k)) := by
    rw [hVd, Vf, Nat.add_sub_cancel, div_mul_cancel₀ _ hN.ne']
  have eU' : Uf g j (n + 1) (q + k) = Vf g j (n + 1) (q + (n + 1 + k)) * N (q + (n + 1 + k)) := by
    rw [Vf, div_mul_cancel₀ _ hN.ne', show q + (n + 1 + k) - (n + 1) = q + k by omega]
  have eS : ∑ A, (lnw n k q).M A * b A ^ 2 = V * N (q + (n + 1 + k)) := by
    rw [← eU, Uf, ← Finset.sum_coe_sort (row q)]
    exact Finset.sum_congr rfl fun A _ => by rw [lnw_Mval]
  refine ((lnw n k q).J_le m (fun A => α / V * b A ^ 2) (fun A => ⟨by positivity, ?_⟩) ?_).trans ?_
  · exact (mul_le_of_le_one_left (sq_nonneg _) hc).trans (av_sq hg1 _ _)
  · have : ∀ A, (lnw n k q).M A / (lnw n k q).W * (α / V * b A ^ 2) =
        α / V / (lnw n k q).W * ((lnw n k q).M A * b A ^ 2) := fun A => by ring
    rw [Finset.sum_congr rfl fun A _ => this A, ← Finset.mul_sum, eS, hW]
    field_simp
  · have : ∀ A, (lnw n k q).M A / (lnw n k q).W * (α / V * b A ^ 2) * (lnw n k q).eta m A =
        α / V / (lnw n k q).W * ((lnw n k q).M A * (lnw n k q).eta m A * b A ^ 2) := fun A => by
      ring
    rw [Finset.sum_congr rfl fun A _ => this A, ← Finset.mul_sum, hW]
    have hs0 : 0 ≤ ∑ A, (lnw n k q).M A * (lnw n k q).eta m A * b A ^ 2 :=
      Finset.sum_nonneg fun A _ => mul_nonneg (mul_nonneg ((lnw n k q).M_nonneg A)
        ((lnw n k q).eta_nonneg m A)) (sq_nonneg _)
    rw [eU, eU'] at hb
    rw [div_mul_eq_mul_div, div_le_iff₀ hN]
    refine (mul_le_of_le_one_left hs0 hc).trans (hb.trans_eq ?_)
    ring

lemma telescope (v : ℕ → ℝ) (j n k : ℕ) (h : ∀ i, i ≤ n + k → 0 ≤ v (j + i) ∧ v (j + i) ≤ 1) :
    ∑ i ∈ range n, (v (j + i) - v (j + i + k)) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 : ∑ i ∈ range n, (v (j + i + k) - v (j + i + (k + 1))) = v (j + k) - v (j + n + k) := by
      have := Finset.sum_range_sub' (fun i => v (j + i + k)) n
      rw [Nat.add_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by rw [show j + i + (k + 1) = j + (i + 1) + k by omega]
    have h3 : ∑ i ∈ range n, (v (j + i) - v (j + i + (k + 1))) =
        ∑ i ∈ range n, (v (j + i) - v (j + i + k)) +
          ∑ i ∈ range n, (v (j + i + k) - v (j + i + (k + 1))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3, h2]
    have h4 := (h k (by omega)).2
    have h5 := (h (n + k) (by omega)).1
    rw [← Nat.add_assoc] at h5
    push_cast; linarith

lemma liminf_J_nonneg (d k m : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    0 ≤ liminf (fun r => Jlen r d k m α) atTop :=
  le_liminf_of_le (isBoundedUnder_of ⟨1, fun r => Jlen_le_one r d k m h0 h1⟩ :
    IsBoundedUnder (· ≤ ·) atTop fun r => Jlen r d k m α).isCoboundedUnder_ge
    (Eventually.of_forall fun r => Jlen_nonneg r d k m α)

/-- **Corollary 15, first part.** The length test (3.7) implies `G`: `K` is generic for `ν` and
`ν` is ergodic. -/
theorem corollary15 (k : ℕ) (m : ℕ → ℕ) (hm : ∀ d, 1 ≤ m d)
    (h : ∀ α : ℚ, 0 < α → α < 1 → Tendsto (fun D => ∑ d ∈ Icc 1 D,
      liminf (fun r => Jlen r d k (m d) (α : ℝ)) atTop / m d) atTop atTop) : GG := by
  classical
  refine G_of_sym fun μ hμ => ?_
  by_contra hs
  obtain ⟨g, j, c, hc, hg1, hg, hE⟩ := energy_low (LL_subset_MX hμ) hs
  obtain ⟨U, hU, hT⟩ := LL_tables hμ
  obtain ⟨α, ha0, ha⟩ := exists_rat_btwn (lt_min hc one_pos)
  have ha0' : (0 : ℝ) < α := by exact_mod_cast ha0
  have hac : (α : ℝ) < c := ha.trans_le (min_le_left _ _)
  have ha1 : (α : ℝ) < 1 := ha.trans_le (min_le_right _ _)
  set l : ℕ → ℝ := fun d => liminf (fun r => Jlen r d k (m d) (α : ℝ)) atTop with hl
  have hm' : ∀ d, (1 : ℝ) ≤ m d := fun d => by exact_mod_cast hm d
  have hm0 : ∀ d, (0 : ℝ) < m d := fun d => one_pos.trans_le (hm' d)
  have hbd : ∀ d, IsBoundedUnder (· ≥ ·) atTop fun r => Jlen r d k (m d) (α : ℝ) := fun d =>
    isBoundedUnder_of ⟨0, fun r => Jlen_nonneg r d k (m d) _⟩
  have hl1 : ∀ d, l d / m d ≤ 1 := fun d => by
    rw [div_le_one (hm0 d)]
    refine le_trans ?_ (hm' d)
    exact liminf_le_of_le (hbd d) fun b hb => by
      obtain ⟨r, hr⟩ := hb.exists
      exact hr.trans (Jlen_le_one r d k (m d) ha0'.le ha1.le)
  -- the ages from `j + 1` on
  have key : ∀ n, ∑ i ∈ range n, l (j + 1 + i) / m (j + 1 + i) ≤ 2 * k + 1 := by
    intro n
    have ev1 : ∀ i ∈ range n, ∀ᶠ r in (U : Filter ℕ),
        l (j + 1 + i) - 1 / (n + 1) < Jlen r (j + 1 + i) k (m (j + 1 + i)) α := fun i _ =>
      hU (eventually_lt_of_lt_liminf (sub_lt_self _ (by positivity)) (hbd _))
    have ev2 : ∀ i ∈ range n, ∀ᶠ r in (U : Filter ℕ), (α : ℝ) < Vf g j (j + 1 + i + k) r :=
      fun i _ => (Vf_lim hμ g hU hT (show j ≤ j + 1 + i + k by omega)).eventually
        (lt_mem_nhds (hac.trans_le (hE _)))
    have ev3 : ∀ᶠ r in (U : Filter ℕ), j + 1 + n + k ≤ r := hU (eventually_ge_atTop _)
    obtain ⟨r, ⟨h1, h2⟩, h3⟩ := (((Finset.eventually_all _).2 ev1).and
      ((Finset.eventually_all _).2 ev2)).and ev3 |>.exists
    have s1 : ∀ i ∈ range n, l (j + 1 + i) / m (j + 1 + i) ≤
        2 * (Vf g j (j + 1 + i) r - Vf g j (j + 1 + i + k) r) + 1 / (n + 1) := by
      intro i hi
      have hin := Finset.mem_range.1 hi
      have a1 := (h1 i hi).le
      have a2 := J_step (g := g) (j := j) (n := j + i) (k := k) (r := r) hg1 hg (m (j + 1 + i))
        (by omega) (by omega) ha0' (by rw [show j + i + 1 = j + 1 + i by omega]; exact (h2 i hi).le)
      rw [show j + i + 1 = j + 1 + i by omega] at a2
      rw [div_le_iff₀ (hm0 _)]
      have a3 : (0 : ℝ) < 1 / (n + 1) := by positivity
      nlinarith [hm' (j + 1 + i)]
    refine (Finset.sum_le_sum s1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have t1 := telescope (fun d => Vf g j d r) (j + 1) n k fun i hi =>
      ⟨Vf_nonneg _ _, by
        rw [show j + 1 + i = j + i + 1 by omega]; exact Vf_le hg1 (by omega)⟩
    have t2 : (n : ℝ) * (1 / (n + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith
  have h7 := h α (by exact_mod_cast ha0') (by exact_mod_cast ha1)
  obtain ⟨D, hD1, hD⟩ := ((h7.eventually_gt_atTop ((j : ℝ) + (2 * k + 1))).and
    (eventually_ge_atTop j)).exists
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hD
  have e1 : ∑ d ∈ Icc 1 (j + n), l d / m d =
      ∑ i ∈ range j, l (1 + i) / m (1 + i) + ∑ i ∈ range n, l (j + 1 + i) / m (j + 1 + i) := by
    rw [show Icc 1 (j + n) = Ico 1 (1 + (j + n)) by ext x; simp only [mem_Icc, mem_Ico]; omega,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [show 1 + (j + i) = j + 1 + i by omega]
  have e2 : ∑ i ∈ range j, l (1 + i) / m (1 + i) ≤ j := by
    refine (Finset.sum_le_sum fun i _ => hl1 (1 + i)).trans ?_
    simp
  have e3 := key n
  change _ < ∑ d ∈ Icc 1 (j + n), l d / m d at hD1
  rw [e1] at hD1
  linarith

/-- **Corollary 15, second part.** The length test never holds with bounded walk lengths. -/
theorem corollary15_bounded (k M : ℕ) (m : ℕ → ℕ) (hm : ∀ d, 1 ≤ m d) (hM : ∀ d, m d ≤ M) :
    ¬ ∀ α : ℚ, 0 < α → α < 1 → Tendsto (fun D => ∑ d ∈ Icc 1 D,
      liminf (fun r => Jlen r d k (m d) (α : ℝ)) atTop / m d) atTop atTop := by
  intro h
  have hG := (corollary15 k m hm h).1
  have h0 : (0 : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by norm_num
  have h1 : ((1 / 2 : ℚ) : ℝ) ≤ 1 := by norm_num
  obtain ⟨D, hD⟩ := ((h (1 / 2) (by norm_num) (by norm_num)).eventually_gt_atTop
    (#(words ((2 * M + 2) * (2 ^ k - 1))) : ℝ)).exists
  refine absurd hD (not_lt.2 (le_trans ?_ (theorem14_bound hG k M m hM D)))
  rw [show Icc 1 D = Ico 1 (1 + D) by ext x; simp only [mem_Icc, mem_Ico]; omega,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [Nat.add_comm 1 n]
  have a0 := liminf_J_nonneg (n + 1) k (m (n + 1)) h0 h1
  refine (div_le_self a0 (by exact_mod_cast hm (n + 1))).trans ?_
  have b1 : IsBoundedUnder (· ≤ ·) atTop fun r => Rlen r (n + 1) k (m (n + 1)) :=
    isBoundedUnder_of ⟨1, fun r => Web.R_le_one _ (lnw_W_pos _ _ _) _⟩
  have b2 : IsBoundedUnder (· ≥ ·) atTop fun r => Jlen r (n + 1) k (m (n + 1)) ((1 / 2 : ℚ) : ℝ) :=
    isBoundedUnder_of ⟨0, fun r => Jlen_nonneg _ _ _ _ _⟩
  have b3 : IsBoundedUnder (· ≤ ·) atTop fun r => Jlen r (n + 1) k (m (n + 1)) ((1 / 2 : ℚ) : ℝ) :=
    isBoundedUnder_of ⟨1, fun r => Jlen_le_one _ _ _ _ h0 h1⟩
  exact (liminf_le_limsup b3 b2).trans (limsup_le_limsup
    (Eventually.of_forall fun r => Jlen_le_Rlen r _ k _ h0 h1) b2.isCoboundedUnder_le b1)

end Kc
end Kol
