/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.AddressTile
import KolakoskiCore.LiftZ
import KolakoskiCore.AddressSpectrum
import Foundations.MeasureTheory.Rearrangement

/-!
# The address spectrum dilates by the mean letter (`address-spectrum`, Proposition 2.1, Theorem A)

* `siteLaw ν`: the law of a site of the expansion of `ν` (a parent site and an offset in its run);
  `sAddr_lift`: its address; `qm_zero`, `qm_one`, `qm_two`: **Proposition 2.1**;
  `pm_succ`: the `(m+1)`-address law of `μ` is that of the expansion of its Palm derivative.
* `fr p`: the decreasing unit-step function `f[p]`; `dil s f`: the dilation `D_s f`.
* `theoremA_i`: `f[q_{m+1}] = D_3 f[p_m]` for a complement-invariant law.
* `theoremA_ii_bound`, `theoremA_ii`: `‖f[q_{m+1}] - D_b f[p_m]‖₁ ≤ (6 e_m + t_m) / b → 0` for an
  ergodic law that is not complement-invariant.
* `cor_2_6`, `cor_2_7`: the two corollaries for chains of derivatives.
-/

namespace Kol
namespace TZ

open TT Set MeasureTheory Filter Topology
open OM (cpl)
open scoped ENNReal

variable {μ ν : Measure (ℤ → Bool)}

/-! ### The expansion -/

/-- Law of a site of the expanded word: the parent `y` is chosen with weight `y₀ / b`, then the
offset uniformly in its run. -/
noncomputable def siteLaw (ν : Measure (ℤ → Bool)) : Measure ((ℤ → Bool) × Fin 2) :=
  ENNReal.ofReal (mb ν)⁻¹ • (ν.map (fun y => (y, (0 : Fin 2))) +
    (ν.restrict {y | y 0 = true}).map (fun y => (y, (1 : Fin 2))))

/-- Digit of a site of the expansion. -/
def sDig (s : (ℤ → Bool) × Fin 2) : Fin 3 := if s.2 = 1 then 2 else if s.1 0 = true then 1 else 0

/-- Address of a site of the expansion. -/
def sAddr (m : ℕ) (s : (ℤ → Bool) × Fin 2) : Fin (m + 1) → Fin 3 :=
  Fin.cons (sDig s) (addr m s.1)

/-- `q_{m+1}`: the address probabilities of the expansion. -/
noncomputable def qm (ν : Measure (ℤ → Bool)) (m : ℕ) (w : Fin (m + 1) → Fin 3) : ℝ :=
  (siteLaw ν).real {s | sAddr m s = w}

lemma st_of_isRS {x : ℤ → Bool} (h0 : IsRS x 0) : st x = 0 := by
  rcases st_cases x with ⟨_, h⟩ | ⟨h, _⟩
  · exact absurd h (by simpa [IsRS] using h0)
  · exact h

lemma hd_of_isRS {x : ℤ → Bool} (h0 : IsRS x 0) : hd x = x := by
  rw [hd, st_of_isRS h0]; funext z; simp

/-- The address of a site of an expanded word is `sAddr`, whatever the colour of its first run. -/
theorem sAddr_lift (m : ℕ) {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (i : Fin 2)
    (hi : i = 1 → Dz x 0 = true) : addr (m + 1) (zsh (i : ℕ) x) = sAddr m (Dz x, i) := by
  have hin : InRun x ((i : ℕ) : ℤ) 0 := by
    refine ⟨by rw [st_of_isRS h0, rs_zero]; omega, ?_⟩
    rw [st_of_isRS h0, hd_of_isRS h0, rs_succ_eq hx h0, rs_zero]
    fin_cases i
    · cases Dz x 0 <;> simp [val]
    · rw [hi rfl]; simp [val]
  have hD : DD (zsh (i : ℕ) x) = Dz x := by
    rw [hin.DD_eq hx, DD, hd_of_isRS h0]; funext z; simp
  have hs : st (zsh (i : ℕ) x) = -((i : ℕ) : ℤ) := by
    rw [hin.st_eq hx, st_of_isRS h0, rs_zero]; ring
  rw [addr_succ, sAddr, hD]
  congr 1
  have h2 := dig_eq_two_iff (x := zsh (i : ℕ) x)
  have h3 := DD_zero (hx.zsh (i : ℕ))
  rw [hD] at h3
  rw [hs] at h2
  fin_cases i
  · have : dig (zsh ((0 : ℕ) : ℤ) x) ≠ 2 := fun h => by have := h2.mp h; simp at this
    simp only [sDig]
    revert h3 this
    change Dz x 0 = decide (dig (zsh ((0 : ℕ) : ℤ) x) ≠ 0) → _ →
      dig (zsh ((0 : ℕ) : ℤ) x) = if (0 : Fin 2) = 1 then 2 else if Dz x 0 = true then 1 else 0
    generalize dig (zsh ((0 : ℕ) : ℤ) x) = d; generalize Dz x 0 = c
    revert c d; decide
  · exact h2.mpr (by simp)

/-- Every word of the hull has an expansion whose origin starts a run, with either colour. -/
lemma exists_expansion (c : Bool) {y : ℤ → Bool} (hy : y ∈ Xs) :
    ∃ x ∈ Xs, IsRS x 0 ∧ x 0 = c ∧ Dz x = y := by
  have := LZ.exists_smooth_lift c hy
  tauto

lemma mb_pos (hν : ν ∈ MX) : 0 < mb ν := by have := (mb_bounds hν).1; linarith

lemma siteLaw_apply {T : Set ((ℤ → Bool) × Fin 2)}
    (h0 : MeasurableSet {y : ℤ → Bool | (y, (0 : Fin 2)) ∈ T})
    (h1 : MeasurableSet {y : ℤ → Bool | (y, (1 : Fin 2)) ∈ T}) (hν : ν ∈ MX) :
    (siteLaw ν).real T = (ν.real {y | (y, (0 : Fin 2)) ∈ T} +
      ν.real {y | (y, (1 : Fin 2)) ∈ T ∧ y 0 = true}) / mb ν := by
  have := MX.prob hν
  have hT : MeasurableSet T := by
    have : T = {s | s.1 ∈ {y : ℤ → Bool | (y, (0 : Fin 2)) ∈ T} ∧ s.2 = 0} ∪
        {s | s.1 ∈ {y : ℤ → Bool | (y, (1 : Fin 2)) ∈ T} ∧ s.2 = 1} := by
      ext ⟨y, i⟩; fin_cases i <;> simp
    rw [this]
    exact ((measurable_fst h0).inter (measurable_snd (measurableSet_singleton 0))).union
      ((measurable_fst h1).inter (measurable_snd (measurableSet_singleton 1)))
  have m0 : Measurable fun y : ℤ → Bool => (y, (0 : Fin 2)) := measurable_id.prodMk measurable_const
  have m1 : Measurable fun y : ℤ → Bool => (y, (1 : Fin 2)) := measurable_id.prodMk measurable_const
  rw [measureReal_def, siteLaw, smul_apply, add_apply, Measure.map_apply m0 hT,
    Measure.map_apply m1 hT, Measure.restrict_apply (m1 hT), smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (mb_pos hν).le),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), div_eq_inv_mul]
  rfl

/-- The site law is a probability. -/
lemma siteLaw_univ (hν : ν ∈ MX) : (siteLaw ν).real univ = 1 := by
  have := MX.prob hν
  rw [siteLaw_apply (by simp) (by simp) hν]
  simp only [mem_univ, true_and, ofPred_true, probReal_univ]
  exact div_self (mb_pos hν).ne'

lemma qm_cons (hν : ν ∈ MX) (m : ℕ) (d : Fin 3) (u : Fin m → Fin 3) :
    qm ν m (Fin.cons d u) = pl ν m u (decide (d ≠ 0)) / mb ν := by
  have hs0 : {y : ℤ → Bool | (y, (0 : Fin 2)) ∈ {s | sAddr m s = Fin.cons d u}} =
      {y | (if y 0 = true then (1 : Fin 3) else 0) = d} ∩ {y | addr m y = u} := by
    ext y; simp only [sAddr, sDig, mem_ofPred_eq, Fin.cons_inj, mem_inter_iff]; rfl
  have hs1 : {y : ℤ → Bool | (y, (1 : Fin 2)) ∈ {s | sAddr m s = Fin.cons d u}} =
      {y | (2 : Fin 3) = d} ∩ {y | addr m y = u} := by
    ext y; simp only [sAddr, sDig, mem_ofPred_eq, Fin.cons_inj, mem_inter_iff]; rfl
  rw [qm, siteLaw_apply (by
      rw [hs0]
      exact (measurableSet_two (fun a _ => (if a = true then (1 : Fin 3) else 0) = d) 0 0).inter
        (measurableSet_addr m u)) (by
      rw [hs1]; exact (MeasurableSet.const _).inter (measurableSet_addr m u)) hν]
  congr 1
  have e1 : {y : ℤ → Bool | (y, (1 : Fin 2)) ∈ {s | sAddr m s = Fin.cons d u} ∧ y 0 = true} =
      ({y | (2 : Fin 3) = d} ∩ {y | addr m y = u}) ∩ {y | y 0 = true} := by rw [← hs1]; rfl
  rw [hs0, e1, pl]
  fin_cases d
  · rw [show ({y : ℤ → Bool | (2 : Fin 3) = ((fun i => i) (⟨0, by omega⟩ : Fin 3))} ∩
      {y | addr m y = u}) ∩ {y | y 0 = true} = ∅ by ext; simp, measureReal_empty, add_zero]
    congr 1; ext y; cases h : y 0 <;> simp [h]
  · rw [show ({y : ℤ → Bool | (2 : Fin 3) = ((fun i => i) (⟨1, by omega⟩ : Fin 3))} ∩
      {y | addr m y = u}) ∩ {y | y 0 = true} = ∅ by ext; simp, measureReal_empty, add_zero]
    congr 1; ext y; cases h : y 0 <;> simp [h]
  · rw [show {y : ℤ → Bool | (if y 0 = true then (1 : Fin 3) else 0) =
      ((fun i => i) (⟨2, by omega⟩ : Fin 3))} ∩ {y | addr m y = u} = ∅ by
        ext y; cases h : y 0 <;> simp [h], measureReal_empty, zero_add]
    congr 1; ext y; simp

/-- **Proposition 2.1**, parent letter `1`: one cell of probability `p_{u,1} / b`. -/
theorem qm_zero (hν : ν ∈ MX) (m : ℕ) (u : Fin m → Fin 3) :
    qm ν m (Fin.cons 0 u) = pl ν m u false / mb ν := qm_cons hν m 0 u

/-- **Proposition 2.1**, parent letter `2`: two cells of probability `p_{u,2} / b`. -/
theorem qm_one (hν : ν ∈ MX) (m : ℕ) (u : Fin m → Fin 3) :
    qm ν m (Fin.cons 1 u) = pl ν m u true / mb ν := qm_cons hν m 1 u

theorem qm_two (hν : ν ∈ MX) (m : ℕ) (u : Fin m → Fin 3) :
    qm ν m (Fin.cons 2 u) = pl ν m u true / mb ν := qm_cons hν m 2 u

/-- The address law of `μ` is that of the expansion of its Palm derivative. -/
theorem pm_succ (hμ : μ ∈ MX) (m : ℕ) (w : Fin (m + 1) → Fin 3) :
    pm μ (m + 1) w = qm (Palm μ) m w := by
  have := MX.prob hμ
  obtain ⟨d, u, rfl⟩ : ∃ d u, w = Fin.cons d u := ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
  rw [qm_cons (MX.palm_mem hμ)]
  set c := decide (d ≠ 0) with hc
  have hS : MeasurableSet {y : ℤ → Bool | addr m y = u ∧ y 0 = c} :=
    (measurableSet_addr m u).inter (measurableSet_letter c)
  have hB : MeasurableSet (Bs ∩ Dz ⁻¹' {y | addr m y = u ∧ y 0 = c}) :=
    measurableSet_Bs.inter (measurable_Dz hS)
  have e1 : pl (Palm μ) m u c / mb (Palm μ) =
      μ.real (Bs ∩ Dz ⁻¹' {y | addr m y = u ∧ y 0 = c}) := by
    rw [div_eq_mul_inv, ← Bs_real hμ, pl, measureReal_def, Palm_apply μ hS, ENNReal.toReal_mul,
      ENNReal.toReal_inv, measureReal_def, measureReal_def, mul_comm, mul_inv_cancel_left₀]
    exact ENNReal.toReal_ne_zero.mpr ⟨MX.Bs_pos hμ, measure_ne_top _ _⟩
  rw [e1, pm]
  by_cases hd2 : d = 2
  · rw [measureReal_def, measureReal_def, ← (mp_zsh hμ (-1)).measure_preimage hB.nullMeasurableSet]
    congr 1; refine measure_congr ?_
    filter_upwards [ae_Xs hμ] with x hx
    have hN := noTri_of_mem_Xs hx
    have hc' : c = true := by rw [hc, hd2]; rfl
    change addr (m + 1) x = Fin.cons d u ↔
      (zsh (-1) x ∈ Bs ∧ addr m (Dz (zsh (-1) x)) = u ∧ Dz (zsh (-1) x) 0 = c)
    rw [addr_succ, Fin.cons_inj, hd2, dig_eq_two_iff, hc']
    constructor
    · rintro ⟨h1, h2⟩
      have hh : hd x = zsh (-1) x := by rw [hd, h1]
      have h3 : DD x = Dz (zsh (-1) x) := by rw [DD, hh]
      refine ⟨mem_Bs_iff.mpr (hh ▸ isRS_hd hN), h3 ▸ h2, ?_⟩
      rw [← h3, DD_zero hN, dig_eq_two_iff.mpr h1]; rfl
    · rintro ⟨h1, h2, h3⟩
      have h4 : x (-1) = x 0 := by simpa [Dz] using h3
      have h5 : st x = -1 := by rw [st, ite_eq_left h4]
      exact ⟨h5, by rw [DD, hd, h5]; exact h2⟩
  · refine measureReal_congr ?_
    filter_upwards [ae_Xs hμ] with x hx
    have hN := noTri_of_mem_Xs hx
    change addr (m + 1) x = Fin.cons d u ↔ (x ∈ Bs ∧ addr m (Dz x) = u ∧ Dz x 0 = c)
    rw [addr_succ, Fin.cons_inj]
    have h6 := dig_eq_two_iff (x := x)
    have h7 := DD_zero hN
    constructor
    · rintro ⟨h1, h2⟩
      have h5 : st x = 0 := by
        rcases st_cases x with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd (h6.mpr h) (h1 ▸ hd2)
        · exact h
      have hh : hd x = x := by rw [hd, h5]; funext z; simp
      have h3 : DD x = Dz x := by rw [DD, hh]
      refine ⟨mem_Bs_iff.mpr (hh ▸ isRS_hd hN), h3 ▸ h2, ?_⟩
      rw [← h3, h7, h1]
    · rintro ⟨h1, h2, h3⟩
      have h0 := mem_Bs_iff.mp h1
      have h4 : DD x = Dz x := by rw [DD, hd_of_isRS h0]
      rw [h4, h3, hc] at h7
      rw [st_of_isRS h0] at h6
      refine ⟨?_, h4 ▸ h2⟩
      have h8 : dig x ≠ 2 := fun h => by have := h6.mp h; omega
      revert h7 h8 hd2; generalize dig x = e; clear * -; revert d e; decide

/-! ### Decreasing rearrangements -/

section Fr

variable {ι : Type*} [Fintype ι]

/-- `f[p]`: the decreasing unit-step function of a finite family, padded with zeros. -/
noncomputable def fr (p : ι → ℝ) : ℝ → ℝ := AS.stepF (Finset.univ.toList.map p)

/-- Number of cells above height `t`. -/
noncomputable def Nt (p : ι → ℝ) (t : ℝ) : ℝ := ∑ i, if t < p i then 1 else 0

lemma lt_getD_iff {L : List ℝ} (hL : L.Pairwise (· ≥ ·)) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    t < L.getD n 0 ↔ n < L.countP (fun a => decide (t < a)) := by
  induction L generalizing n with
  | nil => simpa using ht
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    by_cases h : t < a
    · rw [List.countP_cons_of_pos (by simpa using h)]
      cases n with
      | zero => simpa using h
      | succ n => rw [List.getD_cons_succ, ih hL.2]; omega
    · have h0 : L.countP (fun a => decide (t < a)) = 0 :=
        List.countP_eq_zero.mpr fun b hb => by
          simpa using (hL.1 b hb).trans (not_lt.mp h)
      rw [List.countP_cons_of_neg (by simpa using h), h0]
      cases n with
      | zero => simpa using h
      | succ n => rw [List.getD_cons_succ, ih hL.2, h0]; simp

lemma sortDesc_pairwise (l : List ℝ) : (AS.sortDesc l).Pairwise (· ≥ ·) := by
  have := List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≥ b))
    (fun a b c h1 h2 => by simp at *; linarith) (fun a b => by simp; exact le_total _ _) l
  exact this.imp fun h => by simpa using h

/-- `f[p]` is the decreasing function with distribution function `Nt p`. -/
theorem isRearr_fr {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) : IsRearr (fr p) (Nt p) := by
  have hN : ∀ t, Nt p t =
      ((AS.sortDesc (Finset.univ.toList.map p)).countP (fun a => decide (t < a)) : ℕ) := fun t => by
    rw [AS.sortDesc, (List.mergeSort_perm _ _).countP_eq, List.countP_map, Nt, Finset.sum_boole]
    congr 1
    rw [List.countP_eq_length_filter, ← Finset.length_toList]
    refine List.Perm.length_eq ?_
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      ((Finset.nodup_toList _).filter _)).mpr fun a => by simp
  refine ⟨(measurable_of_countable fun n : ℕ => (AS.sortDesc (Finset.univ.toList.map p)).getD n 0).comp
    Nat.measurable_floor, fun x _ => ?_, fun t _ => ?_, fun x t hx ht => ?_⟩
  · change 0 ≤ (AS.sortDesc _).getD _ 0
    rw [List.getD_eq_getElem?_getD]
    cases h : (AS.sortDesc (Finset.univ.toList.map p))[⌊x⌋₊]? with
    | none => simp
    | some a =>
      have := (List.mergeSort_perm _ _).mem_iff.mp (List.mem_of_getElem? h)
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp this
      exact hp i
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  · rw [hN, ← Nat.floor_lt hx]
    exact lt_getD_iff (sortDesc_pairwise _) ht _

end Fr

/-- The dilation `(D_s f)(x) = s⁻¹ f(x/s)`. -/
noncomputable def dil (s : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := s⁻¹ * f (x / s)

/-- The `L¹` distance on `[0, ∞)`. -/
noncomputable def dL (f g : ℝ → ℝ) : ℝ≥0∞ := ∫⁻ x in Ici (0 : ℝ), ‖f x - g x‖ₑ

lemma isRearr_ext {f g F : ℝ → ℝ} (hf : IsRearr f F) (hg : IsRearr g F) {x : ℝ} (hx : 0 ≤ x) :
    f x = g x := by
  have h : ∀ t, 0 ≤ t → (t < f x ↔ t < g x) := fun t ht =>
    (hf.lt_iff x t hx ht).trans (hg.lt_iff x t hx ht).symm
  refine le_antisymm ?_ ?_ <;> by_contra hc <;> push Not at hc
  · exact lt_irrefl _ ((h _ (hg.nonneg x hx)).mp hc)
  · exact lt_irrefl _ ((h _ (hf.nonneg x hx)).mpr hc)

lemma qm_nonneg (m : ℕ) (w : Fin (m + 1) → Fin 3) : 0 ≤ qm ν m w := measureReal_nonneg

lemma Nt_qm (hν : ν ∈ MX) (m : ℕ) (t : ℝ) : Nt (qm ν m) t = ∑ u : Fin m → Fin 3,
    ((if t < pl ν m u false / mb ν then (1 : ℝ) else 0) +
      2 * (if t < pl ν m u true / mb ν then 1 else 0)) := by
  rw [Nt, ← (Fin.consEquiv fun _ : Fin (m + 1) => Fin 3).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fin.sum_univ_three]
  change (if t < qm ν m (Fin.cons 0 u) then (1 : ℝ) else 0) +
    (if t < qm ν m (Fin.cons 1 u) then 1 else 0) + (if t < qm ν m (Fin.cons 2 u) then 1 else 0) = _
  rw [qm_zero hν, qm_one hν, qm_two hν]; ring

/-! ### Theorem A(i) -/

lemma pl_symm (hs : ν.map cpl = ν) (m : ℕ) (u : Fin m → Fin 3) (c : Bool) :
    pl ν m u (!c) = pl ν m u c := by
  have hS : MeasurableSet {x : ℤ → Bool | addr m x = u ∧ x 0 = c} :=
    (measurableSet_addr m u).inter (measurableSet_letter c)
  rw [pl, pl]; conv_rhs => rw [← hs]
  rw [measureReal_def, measureReal_def, Measure.map_apply measurable_cpl hS]
  congr 2; ext x
  simp only [mem_ofPred_eq, mem_preimage, addr_cpl]
  change _ ∧ _ ↔ _ ∧ (!(x 0)) = c
  cases x 0 <;> cases c <;> simp

lemma mb_symm (hν : ν ∈ MX) (hs : ν.map cpl = ν) : mb ν = 3 / 2 := by
  have h1 := freq_add hν
  have h2 : ν.real {x | x 0 = false} = freq ν := by
    rw [freq]; conv_rhs => rw [← hs]
    rw [measureReal_def, measureReal_def, Measure.map_apply measurable_cpl (measurableSet_letter true)]
    congr 2; ext x; change x 0 = false ↔ (!(x 0)) = true; cases x 0 <;> simp
  unfold mb; linarith

/-- **Theorem A(i).** For a complement-invariant law `b = 3/2` and `f[q_{m+1}] = D_3 f[p_m]`. -/
theorem theoremA_i (hν : ν ∈ MX) (hs : ν.map cpl = ν) :
    mb ν = 3 / 2 ∧ ∀ m, ∀ x, 0 ≤ x → fr (qm ν m) x = dil 3 (fr (pm ν m)) x := by
  have := MX.prob hν
  refine ⟨mb_symm hν hs, fun m x hx => ?_⟩
  have h1 := isRearr_fr (qm_nonneg (ν := ν) m)
  have h2 := (isRearr_fr (pm_nonneg (μ := ν) m)).dilate (show (0 : ℝ) < 3 by norm_num)
  have h3 : Nt (qm ν m) = fun t => 3 * Nt (pm ν m) (3 * t) := by
    funext t
    rw [Nt_qm hν, Nt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e1 : pl ν m u true = pl ν m u false := pl_symm hs m u false
    have e2 : (t < pl ν m u false / mb ν) = (3 * t < pm ν m u) := by
      rw [pm_eq, e1, mb_symm hν hs]; refine propext ⟨fun h => ?_, fun h => ?_⟩ <;>
        · field_simp at *; linarith
    rw [e1]; simp only [e2]; split_ifs <;> norm_num
  rw [h3] at h1
  exact isRearr_ext h1 h2 hx

/-! ### Theorem A(ii) -/

/-- One replacement: the cost of a rectangle `(a, 1)` against `(P, π)`. -/
lemma lintegral_step_le {a P π : ℝ} (ha : 0 ≤ a) (haP : a ≤ P) (h0 : 0 ≤ π) (h1 : π ≤ 1) :
    ∫⁻ t in Ici (0 : ℝ), ‖(if t < a then (1 : ℝ) else 0) - π * (if t < P then 1 else 0)‖ₑ ≤
      ENNReal.ofReal (a * (1 - π) + (P - a) * π) := by
  calc _ ≤ ∫⁻ t, ((Ico 0 a).indicator (fun _ => ENNReal.ofReal (1 - π)) t +
        (Ico a P).indicator (fun _ => ENNReal.ofReal π) t) := by
        rw [← lintegral_indicator measurableSet_Ici]
        refine lintegral_mono fun t => ?_
        by_cases ht : 0 ≤ t
        · rw [indicator_of_mem (mem_Ici.mpr ht)]
          by_cases h2 : t < a
          · rw [indicator_of_mem (mem_Ico.mpr ⟨ht, h2⟩), ite_eq_left h2,
              ite_eq_left (h2.trans_le haP), Real.eNorm_eq_ofReal_abs, mul_one,
              abs_of_nonneg (by linarith)]
            exact le_self_add
          · rw [ite_eq_right h2]
            by_cases h3 : t < P
            · rw [indicator_of_mem (mem_Ico.mpr ⟨not_lt.mp h2, h3⟩), ite_eq_left h3,
                Real.eNorm_eq_ofReal_abs, mul_one, zero_sub, abs_neg, abs_of_nonneg h0]
              exact le_add_self
            · rw [ite_eq_right h3]; simp
        · rw [indicator_of_notMem (by simpa using ht)]; exact zero_le
    _ = _ := by
        rw [lintegral_add_left (measurable_const.indicator measurableSet_Ico),
          lintegral_indicator_const measurableSet_Ico, lintegral_indicator_const measurableSet_Ico,
          Real.volume_Ico, Real.volume_Ico, ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
        congr 1; ring

/-- Replacing the two rectangles of a parent costs at most `6 min(p₁, p₂)`. -/
lemma lintegral_replace_le {p₁ p₂ : ℝ} (h1 : 0 ≤ p₁) (h2 : 0 ≤ p₂) :
    ∫⁻ t in Ici (0 : ℝ), ‖(((if t < p₁ then (1 : ℝ) else 0) + 2 * (if t < p₂ then 1 else 0)) -
      (p₁ + 2 * p₂) / (p₁ + p₂) * (if t < p₁ + p₂ then 1 else 0))‖ₑ ≤
      ENNReal.ofReal (6 * min p₁ p₂) := by
  set P := p₁ + p₂ with hP
  rcases (show 0 ≤ P by positivity).eq_or_lt with h0 | h0
  · have a1 : p₁ = 0 := by linarith
    have a2 : p₂ = 0 := by linarith
    refine le_of_eq_of_le ?_ (zero_le)
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ici fun t ht => ?_, lintegral_zero]
    have : ¬ t < 0 := not_lt.mpr ht
    simp [a1, a2, ← h0, this]
  have b1 : ∀ a, 0 ≤ a → a ≤ P → a * (1 - a / P) + (P - a) * (a / P) ≤ 2 * min a (P - a) := by
    intro a ha haP
    have e : a * (1 - a / P) + (P - a) * (a / P) = 2 * (a * (P - a) / P) := by field_simp; ring
    rw [e]; refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by norm_num)
    · rw [div_le_iff₀ h0]; exact mul_le_mul_of_nonneg_left (by linarith) ha
    · rw [div_le_iff₀ h0]; nlinarith
  have s1 := lintegral_step_le h1 (show p₁ ≤ P by linarith) (div_nonneg h1 h0.le)
    ((div_le_one h0).mpr (by linarith))
  have s2 := lintegral_step_le h2 (show p₂ ≤ P by linarith) (div_nonneg h2 h0.le)
    ((div_le_one h0).mpr (by linarith))
  have m1 : ∀ a : ℝ, Measurable fun t : ℝ => (if t < a then (1 : ℝ) else 0) := fun a =>
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have mm : ∀ a c : ℝ, Measurable fun t : ℝ =>
      ‖(if t < a then (1 : ℝ) else 0) - c * (if t < P then 1 else 0)‖ₑ := fun a c =>
    ((m1 a).sub ((m1 P).const_mul c)).eNorm
  calc _ ≤ ∫⁻ t in Ici (0 : ℝ),
        (‖(if t < p₁ then (1 : ℝ) else 0) - p₁ / P * (if t < P then 1 else 0)‖ₑ +
          2 * ‖(if t < p₂ then (1 : ℝ) else 0) - p₂ / P * (if t < P then 1 else 0)‖ₑ) := by
        refine lintegral_mono fun t => ?_
        have e : (((if t < p₁ then (1 : ℝ) else 0) + 2 * (if t < p₂ then 1 else 0)) -
            (p₁ + 2 * p₂) / P * (if t < P then 1 else 0)) =
            ((if t < p₁ then (1 : ℝ) else 0) - p₁ / P * (if t < P then 1 else 0)) +
            2 * ((if t < p₂ then (1 : ℝ) else 0) - p₂ / P * (if t < P then 1 else 0)) := by ring
        rw [e]
        refine (eNorm_add_le _ _).trans (add_le_add_right (le_of_eq ?_) _)
        rw [eNorm_mul, Real.eNorm_eq_ofReal_abs 2]; norm_num
    _ ≤ ENNReal.ofReal (2 * min p₁ (P - p₁)) + 2 * ENNReal.ofReal (2 * min p₂ (P - p₂)) := by
        rw [lintegral_add_left (mm _ _), lintegral_const_mul _ (mm _ _)]
        exact add_le_add (s1.trans (ENNReal.ofReal_le_ofReal (b1 _ h1 (by linarith))))
          (mul_le_mul_right (s2.trans (ENNReal.ofReal_le_ofReal (b1 _ h2 (by linarith)))) _)
    _ = _ := by
        rw [show P - p₁ = p₂ by rw [hP]; ring, show P - p₂ = p₁ by rw [hP]; ring, min_comm p₂ p₁]
        have hm : 0 ≤ min p₁ p₂ := le_min h1 h2
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- The size-bias term (5): with ties grouped by the value of the probability. -/
lemma tie_bound (hν : ν ∈ MX) (m : ℕ) :
    ∑ z ∈ Finset.univ.image (pm ν m), |∑ u ∈ Finset.univ.filter (fun u => pm ν m u = z),
      (pl ν m u false + 2 * pl ν m u true - mb ν * pm ν m u)| ≤ tm ν m := by
  have := MX.prob hν
  have hb := mb_bounds hν
  set a : (ℤ → Bool) → ℝ := fun x => lt x - mb ν with ha
  have ham : Measurable a := measurable_lt.sub_const _
  have ha1 : ∀ x, |a x| ≤ 1 := fun x => by
    have := lt_bounds x; rw [abs_le]; constructor <;> simp only [ha] <;> linarith
  let g : ℝ → (ℤ → Bool) → ℝ := fun z x => if pm ν m (addr m x) = z then 1 else 0
  have hgm : ∀ z, Measurable (g z) := fun z =>
    (measurable_of_countable fun u : Fin m → Fin 3 => if pm ν m u = z then (1 : ℝ) else 0).comp
      (measurable_addr m)
  have hg1 : ∀ z x, |g z x| ≤ 1 := fun z x => by
    simp only [g]; split_ifs <;> norm_num
  have hg0 : ∀ z x, 0 ≤ g z x := fun z x => by simp only [g]; split_ifs <;> norm_num
  -- the sum over a tie class is an integral
  have e1 : ∀ z, ∑ u ∈ Finset.univ.filter (fun u => pm ν m u = z),
      (pl ν m u false + 2 * pl ν m u true - mb ν * pm ν m u) = ∫ x, a x * g z x ∂ν := by
    intro z
    have hc : ∀ (S : Set (ℤ → Bool)) (c : ℝ), MeasurableSet S →
        ∫ x, S.indicator (fun _ => c) x ∂ν = c * ν.real S := fun S c hS => by
      rw [integral_indicator hS]; simp [mul_comm]
    have hS : ∀ u c, MeasurableSet {x : ℤ → Bool | addr m x = u ∧ x 0 = c} := fun u c =>
      (measurableSet_addr m u).inter (measurableSet_letter c)
    have hi : ∀ (S : Set (ℤ → Bool)) (c : ℝ), MeasurableSet S →
        Integrable (S.indicator (fun _ => c)) ν := fun S c hS => (integrable_const _).indicator hS
    have h1 : ∀ u, pl ν m u false + 2 * pl ν m u true - mb ν * pm ν m u =
        ∫ x, ({x | addr m x = u ∧ x 0 = false}.indicator (fun _ => 1 - mb ν) x +
          {x | addr m x = u ∧ x 0 = true}.indicator (fun _ => 2 - mb ν) x) ∂ν := fun u => by
      rw [integral_add (hi _ _ (hS u _)) (hi _ _ (hS u _)), hc _ _ (hS u _), hc _ _ (hS u _), pm_eq]
      unfold pl; ring
    simp only [h1]
    refine (integral_finsetSum _ fun u _ => (hi _ _ (hS u _)).add (hi _ _ (hS u _))).symm.trans ?_
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h2 : ∀ u, ({x | addr m x = u ∧ x 0 = false}.indicator (fun _ => 1 - mb ν) x +
        {x | addr m x = u ∧ x 0 = true}.indicator (fun _ => 2 - mb ν) x) =
        if addr m x = u then a x else 0 := fun u => by
      simp only [indicator, mem_ofPred_eq, ha, lt]
      by_cases h : addr m x = u <;> cases x 0 <;> simp [h, val]
    refine (Finset.sum_congr rfl fun u _ => h2 u).trans ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    split_ifs <;> simp
  have e2 : ∀ z, |∫ x, a x * g z x ∂ν| ≤ ∫ x, |tileAvg m lt x - mb ν| * g z x ∂ν := by
    intro z
    rw [← integral_tileAvg_mul hν m ham (hgm z) ha1 (hg1 z) fun x hx w h1 h2 => by
      simp only [g]; rw [pm_addr_zsh hν m hx ⟨h1, h2⟩]]
    refine abs_integral_le_integral_abs.trans (le_of_eq (integral_congr_ae ?_))
    filter_upwards [ae_Xs hν] with x hx
    rw [abs_mul, abs_of_nonneg (hg0 z x), tileAvg_sub_const m lt _ hx]
  simp only [e1]
  refine (Finset.sum_le_sum fun z _ => e2 z).trans (le_of_eq ?_)
  have hB : Measurable fun x => |tileAvg m lt x - mb ν| :=
    continuous_abs.measurable.comp ((measurable_tileAvg m measurable_lt).sub_const _)
  rw [← integral_finsetSum _ fun z _ => ?_, tm]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ∑ z ∈ _, _ = _
    rw [← Finset.mul_sum, Finset.sum_ite_eq]
    simp
  · refine Integrable.of_bound (hB.mul (hgm z)).aestronglyMeasurable 1 ?_
    filter_upwards [ae_Xs hν] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_abs, ← tileAvg_sub_const m lt _ hx]
    exact (mul_le_mul (tileAvg_abs_le m ha1 hx) (hg1 z x) (abs_nonneg _) zero_le_one).trans
      (one_mul 1).le

/-- **Theorem A(ii), quantitative form**: `‖f[q_{m+1}] - D_b f[p_m]‖₁ ≤ (6 e_m + t_m) / b`. -/
theorem theoremA_ii_bound (hν : ν ∈ MX) (m : ℕ) :
    dL (fr (qm ν m)) (dil (mb ν) (fr (pm ν m))) ≤
      ENNReal.ofReal ((6 * em ν m + tm ν m) / mb ν) := by
  have := MX.prob hν
  have hb := mb_pos hν
  set b := mb ν with hbd
  have h1 := isRearr_fr (qm_nonneg (ν := ν) m)
  have h2 := (isRearr_fr (pm_nonneg (μ := ν) m)).dilate hb
  rw [dL, show (∫⁻ x in Ici (0 : ℝ), ‖fr (qm ν m) x - dil b (fr (pm ν m)) x‖ₑ) = _ from
    lintegral_enorm_sub_eq h1 h2]
  let P1 : (Fin m → Fin 3) → ℝ := fun u => pl ν m u false / b
  let P2 : (Fin m → Fin 3) → ℝ := fun u => pl ν m u true / b
  have p1 : ∀ u, 0 ≤ P1 u := fun u => div_nonneg (pl_nonneg m u _) hb.le
  have p2 : ∀ u, 0 ≤ P2 u := fun u => div_nonneg (pl_nonneg m u _) hb.le
  have pp : ∀ u, P1 u + P2 u = pm ν m u / b := fun u => by rw [pm_eq, add_div]
  let c : (Fin m → Fin 3) → ℝ := fun u => (P1 u + 2 * P2 u) / (P1 u + P2 u)
  let I : ℝ → ℝ → ℝ := fun a t => if t < a then 1 else 0
  have mI : ∀ a, Measurable (I a) := fun a =>
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  let H1 : (Fin m → Fin 3) → ℝ → ℝ := fun u t =>
    (I (P1 u) t + 2 * I (P2 u) t) - c u * I (P1 u + P2 u) t
  let V := Finset.univ.image (pm ν m)
  let W : ℝ → ℝ := fun z => ∑ u ∈ Finset.univ.filter (fun u => pm ν m u = z), (c u - b)
  have mH : ∀ u, Measurable (H1 u) := fun u =>
    ((mI _).add ((mI _).const_mul _)).sub ((mI _).const_mul _)
  have dec : ∀ t, Nt (qm ν m) t - b * Nt (pm ν m) (b * t) =
      ∑ u, H1 u t + ∑ z ∈ V, W z * I (z / b) t := by
    intro t
    have e1 : ∑ z ∈ V, W z * I (z / b) t = ∑ u, (c u - b) * I (P1 u + P2 u) t := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := V) (g := pm ν m)
        (fun u _ => Finset.mem_image_of_mem _ (Finset.mem_univ u))]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [pp, (Finset.mem_filter.mp hu).2]
    rw [e1, Nt_qm hν, Nt, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e2 : (if b * t < pm ν m u then (1 : ℝ) else 0) = I (P1 u + P2 u) t := by
      simp only [I]; rw [pp]; simp only [lt_div_iff₀' hb]
    rw [e2]; simp only [H1, I, P1, P2]; ring
  calc ∫⁻ t in Ici (0 : ℝ), ‖Nt (qm ν m) t - b * Nt (pm ν m) (b * t)‖ₑ
      ≤ ∫⁻ t in Ici (0 : ℝ), (∑ u, ‖H1 u t‖ₑ + ∑ z ∈ V, ‖W z * I (z / b) t‖ₑ) := by
        refine lintegral_mono fun t => ?_
        rw [dec]
        exact (eNorm_add_le _ _).trans (add_le_add (eNorm_sum_le _ _) (eNorm_sum_le _ _))
    _ = (∑ u, ∫⁻ t in Ici (0 : ℝ), ‖H1 u t‖ₑ) +
          ∑ z ∈ V, ∫⁻ t in Ici (0 : ℝ), ‖W z * I (z / b) t‖ₑ := by
        rw [lintegral_add_left (Finset.measurable_fun_sum _ fun u _ => (mH u).eNorm),
          lintegral_finsetSum _ fun u _ => (mH u).eNorm,
          lintegral_finsetSum _ fun z _ => ((mI _).const_mul _).eNorm]
    _ ≤ ∑ u, ENNReal.ofReal (6 * min (P1 u) (P2 u)) +
          ∑ z ∈ V, ENNReal.ofReal (|W z| * (z / b)) := by
        refine add_le_add (Finset.sum_le_sum fun u _ => lintegral_replace_le (p1 u) (p2 u))
          (Finset.sum_le_sum fun z _ => ?_)
        calc ∫⁻ t in Ici (0 : ℝ), ‖W z * I (z / b) t‖ₑ
            ≤ ∫⁻ t, (Ico 0 (z / b)).indicator (fun _ => ENNReal.ofReal |W z|) t := by
              rw [← lintegral_indicator measurableSet_Ici]
              refine lintegral_mono fun t => ?_
              by_cases ht : 0 ≤ t
              · rw [indicator_of_mem (mem_Ici.mpr ht)]
                by_cases h : t < z / b
                · rw [indicator_of_mem (mem_Ico.mpr ⟨ht, h⟩)]
                  simp only [I, h, ite_true, mul_one]; rw [Real.eNorm_eq_ofReal_abs]
                · simp only [I, h, ite_false, mul_zero]; simp
              · rw [indicator_of_notMem (by simpa using ht)]; exact zero_le
          _ = _ := by
              rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico, sub_zero,
                ← ENNReal.ofReal_mul (abs_nonneg _)]
    _ ≤ ENNReal.ofReal (6 * em ν m / b) + ENNReal.ofReal (tm ν m / b) := by
        have hV : ∀ z ∈ V, 0 ≤ z := fun z hz => by
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hz; exact pm_nonneg m u
        refine add_le_add (le_of_eq ?_) ?_
        · rw [← ENNReal.ofReal_sum_of_nonneg fun u _ =>
            mul_nonneg (by norm_num) (le_min (p1 u) (p2 u))]
          congr 1
          rw [← Finset.mul_sum, mul_div_assoc, em, Finset.sum_div]
          congr 1; refine Finset.sum_congr rfl fun u _ => ?_
          exact min_div_div_right hb.le _ _
        · rw [← ENNReal.ofReal_sum_of_nonneg fun z hz =>
            mul_nonneg (abs_nonneg _) (div_nonneg (hV z hz) hb.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (tie_bound hν m) hb.le)
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun z hz => ?_
          rw [← mul_div_assoc, ← abs_of_nonneg (hV z hz), ← abs_mul, abs_of_nonneg (hV z hz)]
          congr 2
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [← (Finset.mem_filter.mp hu).2]
          rcases (pm_nonneg (μ := ν) m u).eq_or_lt with h0 | h0
          · have := pm_eq (μ := ν) m u
            have q1 := pl_nonneg (μ := ν) m u false
            have q2 := pl_nonneg (μ := ν) m u true
            have r1 : pl ν m u false = 0 := by linarith
            have r2 : pl ν m u true = 0 := by linarith
            rw [← h0, r1, r2]; ring
          · have e3 : c u = (pl ν m u false + 2 * pl ν m u true) / pm ν m u := by
              simp only [c]; rw [pp]; simp only [P1, P2]; field_simp
            rw [e3]; field_simp; rfl
    _ = _ := by
        have h0 : 0 ≤ em ν m :=
          Finset.sum_nonneg fun u _ => le_min (pl_nonneg m u _) (pl_nonneg m u _)
        have h3 : 0 ≤ tm ν m := integral_nonneg fun _ => abs_nonneg _
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **Theorem A(ii).** For an ergodic law that is not complement-invariant,
`‖f[q_{m+1}] - D_b f[p_m]‖₁ → 0`. -/
theorem theoremA_ii (hν : ν ∈ MX) (he : Ergodic (zsh 1) ν) (hne : ν.map cpl ≠ ν) :
    Tendsto (fun m => dL (fr (qm ν m)) (dil (mb ν) (fr (pm ν m)))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
    (theoremA_ii_bound hν)
  have h := (((tendsto_em hν he hne).const_mul 6).add (tendsto_tm hν he)).div_const (mb ν)
  simpa using ENNReal.tendsto_ofReal h

/-! ### Corollaries -/

/-- The Palm derivative of an ergodic law is ergodic. -/
theorem palm_ergodic (hμ : μ ∈ MX) (he : Ergodic (zsh 1) μ) : Ergodic (zsh 1) (Palm μ) := by
  have := MX.prob hμ
  have := MX.prob (MX.palm_mem hμ)
  refine Ergodic.of_preimage_eq (MX.palm_mem hμ).2.1 fun S hS hinv => ?_
  have hT : MeasurableSet (DD ⁻¹' S) := measurable_DD hS
  have hinv' : ∀ y, zsh 1 y ∈ S ↔ y ∈ S := fun y => by
    change y ∈ zsh 1 ⁻¹' S ↔ _; rw [hinv]
  have hTi : zsh 1 ⁻¹' (DD ⁻¹' S) =ᵐ[μ] DD ⁻¹' S := by
    filter_upwards [ae_Xs hμ] with x hx
    have hN := noTri_of_mem_Xs hx
    change DD (zsh 1 x) ∈ S ↔ DD x ∈ S
    obtain ⟨k, hk⟩ := exists_inRun hN 1
    rw [hk.DD_eq hN]
    have hz : ∀ (n : ℕ) y, zsh n y ∈ S ↔ y ∈ S := fun n => by
      induction n with
      | zero => intro y; simp
      | succ n ih => intro y; rw [Nat.cast_succ, ← zsh_zsh, ih, hinv']
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact hz n _
    · rw [← hz n (zsh (-(n : ℤ)) (DD x)), zsh_zsh]; simp
  have h01 := he.toPreErgodic.ae_mem_or_ae_notMem hT.nullMeasurableSet hTi
  rw [eventuallyEmptyOrUniv_iff]
  have hB : ∀ P : Set (ℤ → Bool), MeasurableSet P → (∀ᵐ x ∂μ, DD x ∈ P) → ∀ᵐ y ∂(Palm μ), y ∈ P := by
    intro P hP h
    rw [ae_iff] at h ⊢
    change Palm μ Pᶜ = 0
    rw [Palm_apply μ hP.compl, mul_eq_zero]
    right
    refine measure_mono_null ?_ h
    rintro x ⟨h1, h2⟩
    have h0 := mem_Bs_iff.mp h1
    change DD x ∉ P
    rw [DD, hd_of_isRS h0]; exact h2
  rcases h01 with h | h
  · exact Or.inl (hB S hS h)
  · exact Or.inr (hB Sᶜ hS.compl h)

/-- **Corollary 2.6.** If a law and all its Palm derivatives are complement-invariant, the
`m`-address is exactly uniform. -/
theorem cor_2_6 (hμ : μ ∈ MX) (hs : ∀ j, (Palm^[j] μ).map cpl = Palm^[j] μ) (m : ℕ)
    (w : Fin m → Fin 3) : pm μ m w = (1 / 3) ^ m := by
  induction m generalizing μ with
  | zero =>
    have := MX.prob hμ
    rw [pm, show {x : ℤ → Bool | addr 0 x = w} = univ from
      eq_univ_of_forall fun x => Subsingleton.elim _ _]
    simp
  | succ m ih =>
    have hP := MX.palm_mem hμ
    have := MX.prob hP
    have h1 := ih hP (fun j => by simpa only [Function.iterate_succ_apply] using hs (j + 1))
    have hs1 : (Palm μ).map cpl = Palm μ := hs 1
    obtain ⟨d, u, rfl⟩ : ∃ d u, w = Fin.cons d u := ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    have h2 := pl_symm hs1 m u false
    have h3 := pm_eq (μ := Palm μ) m u
    rw [h1 u] at h3
    rw [pm_succ hμ, qm_cons hP, mb_symm hP hs1]
    have h4 : pl (Palm μ) m u (decide (d ≠ 0)) = (1 / 3) ^ m / 2 := by
      cases decide (d ≠ 0) <;> simp only [Bool.not_false] at h2 <;> linarith
    rw [h4]; ring

lemma measurable_fr {ι : Type*} [Fintype ι] (p : ι → ℝ) : Measurable (fr p) :=
  (measurable_of_countable fun n : ℕ => (AS.sortDesc (Finset.univ.toList.map p)).getD n 0).comp
    Nat.measurable_floor

lemma measurable_dil {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ) : Measurable (dil s f) :=
  (hf.comp (measurable_id.div_const s)).const_mul _

lemma dil_dil (s t : ℝ) (f : ℝ → ℝ) : dil s (dil t f) = dil (s * t) f := by
  funext x; simp only [dil]; rw [mul_inv, div_div, mul_assoc]

lemma dil_one (f : ℝ → ℝ) : dil 1 f = f := by funext x; simp [dil]

/-- Dilations are `L¹` isometries. -/
lemma dL_dil {s : ℝ} (hs : 0 < s) (f g : ℝ → ℝ) : dL (dil s f) (dil s g) = dL f g := by
  have h := lintegral_map_equiv (μ := volume)
    ((Ici (0 : ℝ)).indicator fun x => ‖f x - g x‖ₑ)
    (Homeomorph.mulLeft₀ s⁻¹ (inv_ne_zero hs.ne')).toMeasurableEquiv
  have h2 := Real.smul_map_volume_mul_left (inv_ne_zero hs.ne')
  rw [dL, dL, ← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici]
  conv_rhs => rw [← h2, lintegral_smul_measure]
  change _ = _ * ∫⁻ a, _ ∂Measure.map (fun x => s⁻¹ * x) volume
  change ∫⁻ a, _ ∂Measure.map (fun x => s⁻¹ * x) volume = _ at h
  rw [h, abs_of_pos (inv_pos.mpr hs), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  change _ = _ * (Ici (0 : ℝ)).indicator _ (s⁻¹ * x)
  by_cases hx : 0 ≤ x
  · rw [indicator_of_mem (mem_Ici.mpr hx), indicator_of_mem (mem_Ici.mpr (by positivity)),
      ← abs_of_pos (inv_pos.mpr hs), ← Real.eNorm_eq_ofReal_abs, ← eNorm_mul,
      abs_of_pos (inv_pos.mpr hs)]
    simp only [dil]; rw [div_eq_inv_mul]; congr 1; ring
  · have : ¬ 0 ≤ s⁻¹ * x := by
      push Not at hx ⊢; exact mul_neg_of_pos_of_neg (inv_pos.mpr hs) hx
    rw [indicator_of_notMem (by simpa using hx), indicator_of_notMem (by simpa using this), mul_zero]

lemma dL_triangle {f g k : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    dL f k ≤ dL f g + dL g k := by
  rw [dL, dL, dL, ← lintegral_add_left (f := fun x => ‖f x - g x‖ₑ) (hf.sub hg).eNorm]
  refine lintegral_mono fun x => ?_
  rw [show f x - k x = (f x - g x) + (g x - k x) by ring]; exact eNorm_add_le _ _

open Classical in
/-- The dilation factor of a law: `3` if it is complement-invariant, its mean letter otherwise. -/
noncomputable def sfac (ν : Measure (ℤ → Bool)) : ℝ := if ν.map cpl = ν then 3 else mb ν

lemma sfac_pos (hν : ν ∈ MX) : 0 < sfac ν := by
  rw [sfac]; split_ifs
  · norm_num
  · exact mb_pos hν

/-- Theorem A for the address law of `μ` and its Palm derivative. -/
theorem step_tendsto (hμ : μ ∈ MX) (he : Ergodic (zsh 1) μ) :
    Tendsto (fun m => dL (fr (pm μ (m + 1))) (dil (sfac (Palm μ)) (fr (pm (Palm μ) m))))
      atTop (𝓝 0) := by
  have hP := MX.palm_mem hμ
  have e : ∀ m, pm μ (m + 1) = qm (Palm μ) m := fun m => funext (pm_succ hμ m)
  simp only [e, sfac]
  split_ifs with h
  · refine tendsto_const_nhds.congr fun m => ?_
    rw [dL, setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ici fun x hx => ?_, lintegral_zero]
    simp only
    rw [(theoremA_i hP h).2 m x hx]; simp
  · exact theoremA_ii hP (palm_ergodic hμ he) h

/-- **Corollary 2.7.** With `ν_j` the `j`-th derivative of `ν₀` and `s_j` its dilation factor,
`‖f[p_{m+k}(ν₀)] - D_{s₁⋯s_k} f[p_m(ν_k)]‖₁ → 0` for every fixed `k`. -/
theorem cor_2_7 (hμ : μ ∈ MX) (he : Ergodic (zsh 1) μ) (k : ℕ) :
    Tendsto (fun m => dL (fr (pm μ (m + k)))
      (dil (∏ j ∈ Finset.range k, sfac (Palm^[j + 1] μ)) (fr (pm (Palm^[k] μ) m)))) atTop (𝓝 0) := by
  induction k generalizing μ with
  | zero =>
    refine tendsto_const_nhds.congr fun m => ?_
    simp [dil_one, dL]
  | succ k ih =>
    have hP := MX.palm_mem hμ
    have h1 := (step_tendsto hμ he).comp (tendsto_add_atTop_nat k)
    have h2 := ih hP (palm_ergodic hμ he)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun m => ?_
    refine (dL_triangle (measurable_fr _) (measurable_dil (measurable_fr (pm (Palm μ) (m + k)))
      (sfac (Palm μ)))).trans (add_le_add le_rfl (le_of_eq ?_))
    rw [Finset.prod_range_succ', mul_comm, ← dil_dil]
    exact dL_dil (sfac_pos hP) _ _

end TZ
end Kol
