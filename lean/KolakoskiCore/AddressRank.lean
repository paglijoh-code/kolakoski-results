/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.AddressDilation

/-!
# The covering rank (`address-spectrum`, section 1 and Theorem B(a)–(b))

* `Fm p x = ∫₀ˣ f[p]`; `coverable_iff`: for `x ≥ 0`, mass `u` can be covered with width `x` iff
  `u ≤ F_p(x)`. So `AS.rank p u` is the note's `R(u) = min {x : F_p(x) ≥ u}`.
* `abs_Fm_sub_le`: `|F_q(s x) - F_p(x)| ≤ ‖f[q] - D_s f[p]‖₁`.
* `rank_le_of_dL`, `rank_ge_of_dL`: the consequences for ranks.
* `isProj_pm`: forgetting the last digit projects the `(m+1)`-address law to the `m`-address law.
-/

namespace Kol
namespace TZ

open TT Set MeasureTheory Filter Topology
open AS (Coverable rank)
open scoped ENNReal

section Rank

variable {ι : Type*} [Fintype ι]

/-- `F_p(x) = ∫₀ˣ f[p]`, the mass of the heaviest `x` cells. -/
noncomputable def Fm (p : ι → ℝ) (x : ℝ) : ℝ := ∫ y in Ico 0 x, fr p y

/-- Width of `[0, x)` inside the unit cell `[i, i+1)`. -/
noncomputable def cw (x : ℝ) (i : ℕ) : ℝ := max 0 (min x (i + 1) - i)

lemma cw_bounds (x : ℝ) (i : ℕ) : 0 ≤ cw x i ∧ cw x i ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [min_le_right x ((i : ℝ) + 1)])⟩

lemma sum_cw {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : ∑ i ∈ Finset.range n, cw x i = min x n := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, cw]; push_cast
    rcases le_total x n with h | h
    · rw [min_eq_left h, min_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith [le_min h (show (n : ℝ) ≤ n + 1 by linarith)])]
      ring

/-- A decreasing enumeration of the cells. -/
lemma exists_sorted (p : ι → ℝ) : ∃ (n : ℕ) (e : Fin n ≃ ι), (∀ i j, i ≤ j → p (e j) ≤ p (e i)) ∧
    ∀ y, 0 ≤ y → fr p y = ∑ i : Fin n, (Ico (i : ℝ) (i + 1)).indicator (fun _ => p (e i)) y := by
  classical
  let e0 := (Fintype.equivFin ι).symm
  let σ := Tuple.sort fun i => -p (e0 i)
  have hm := Tuple.monotone_sort fun i => -p (e0 i)
  have hanti : ∀ i j : Fin (Fintype.card ι), i ≤ j → p ((σ.trans e0) j) ≤ p ((σ.trans e0) i) :=
    fun i j hij => by simpa using hm hij
  refine ⟨_, σ.trans e0, hanti, fun y hy => ?_⟩
  set e := σ.trans e0
  have hL : AS.sortDesc (Finset.univ.toList.map p) = List.ofFn fun i => p (e i) := by
    have hp : (AS.sortDesc (Finset.univ.toList.map p)).Perm (List.ofFn fun i => p (e i)) := by
      refine (List.mergeSort_perm _ _).trans ?_
      rw [show (List.ofFn fun i => p (e i)) = (List.ofFn e).map p from List.map_ofFn.symm]
      refine List.Perm.map _ ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
        (List.nodup_ofFn.mpr e.injective)).mpr fun a => ?_)
      simp only [Finset.mem_toList, Finset.mem_univ, List.mem_ofFn, true_iff]
      exact ⟨e.symm a, by simp⟩
    refine hp.eq_of_pairwise' (r := (· ≥ ·)) (sortDesc_pairwise _) ?_
    rw [List.pairwise_ofFn]; exact fun i j hij => hanti i j hij.le
  rw [fr, AS.stepF, hL, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  have hi : ∀ i : ℕ, y ∈ Ico (i : ℝ) (i + 1) ↔ ⌊y⌋₊ = i := fun i => (Nat.floor_eq_iff hy).symm
  by_cases h : ⌊y⌋₊ < Fintype.card ι
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨⌊y⌋₊, h⟩]
    · rw [indicator_of_mem ((hi _).mpr rfl)]; rfl
    · intro b _ hb
      exact indicator_of_notMem (fun hh => hb (Fin.ext ((hi b).mp hh).symm)) _
    · simp
  · rw [dite_eq_right h, Finset.sum_eq_zero]
    · rfl
    · intro b _
      exact indicator_of_notMem (fun hh => h (by rw [(hi b).mp hh]; exact b.2)) _

/-- `F_p(x)` as a finite sum. -/
lemma exists_Fm (p : ι → ℝ) : ∃ (n : ℕ) (e : Fin n ≃ ι), (∀ i j, i ≤ j → p (e j) ≤ p (e i)) ∧
    ∀ x, Fm p x = ∑ i : Fin n, cw x i * p (e i) := by
  obtain ⟨n, e, h1, h2⟩ := exists_sorted p
  refine ⟨n, e, h1, fun x => ?_⟩
  rw [Fm, setIntegral_congr_fun measurableSet_Ico fun y hy => h2 y hy.1,
    integral_finsetSum _ fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      setIntegral_const, smul_eq_mul, Ico_inter_Ico, measureReal_def, Real.volume_Ico,
      max_eq_left (Nat.cast_nonneg _), ENNReal.toReal_ofReal', cw, max_comm, min_comm]
  · exact (integrable_const _).indicator measurableSet_Ico

/-- The covering problem is solved by the heaviest cells. -/
theorem coverable_iff {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {x u : ℝ} (hx : 0 ≤ x) :
    Coverable p x u ↔ u ≤ Fm p x := by
  obtain ⟨n, e, h1, h2⟩ := exists_Fm p
  have hs : ∑ i : Fin n, cw x i = min x n := by
    rw [Fin.sum_univ_eq_sum_range (fun i => cw x i), sum_cw hx]
  rw [h2]
  constructor
  · rintro ⟨φ, hφ, hw, hm⟩
    refine hm.trans ?_
    rw [← e.sum_comp fun i => φ i * p i]
    rw [← e.sum_comp fun i => φ i] at hw
    by_cases hk : ⌊x⌋₊ < n
    · set k : Fin n := ⟨⌊x⌋₊, hk⟩
      have hxn : x < n := (Nat.floor_lt hx).mp hk
      rw [min_eq_left hxn.le] at hs
      have hkx : (k : ℝ) ≤ x := Nat.floor_le hx
      have hkx' : x < k + 1 := Nat.lt_floor_add_one x
      have key : ∀ i, (φ (e i) - cw x i) * (p (e i) - p (e k)) ≤ 0 := fun i => by
        rcases lt_trichotomy i k with h | h | h
        · have : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h
          have hc : cw x i = 1 := by rw [cw, min_eq_right (by linarith)]; norm_num
          rw [hc]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hφ (e i)).2])
            (by linarith [h1 i k h.le])
        · rw [h]; simp
        · have : ((k : ℕ) : ℝ) + 1 ≤ i := by exact_mod_cast h
          have hc : cw x i = 0 := by
            rw [cw, min_eq_left (by linarith), max_eq_left (by linarith)]
          rw [hc]
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith [(hφ (e i)).1])
            (by linarith [h1 k i h.le])
      have h3 := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => key i
      have h4 : ∑ i, (φ (e i) - cw x i) * (p (e i) - p (e k)) =
          (∑ i, φ (e i) * p (e i) - ∑ i : Fin n, cw x i * p (e i)) -
            p (e k) * (∑ i, φ (e i) - ∑ i : Fin n, cw x i) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h4, hs] at h3
      have h5 := mul_nonpos_of_nonneg_of_nonpos (hp (e k)) (sub_nonpos.mpr hw)
      linarith
    · have hxn : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp (not_lt.mp hk)
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hp _)
      have : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
      have hc : cw x i = 1 := by rw [cw, min_eq_right (by linarith)]; norm_num
      rw [hc]; exact (hφ _).2
  · intro h
    refine ⟨fun a => cw x (e.symm a), fun a => cw_bounds _ _, ?_, h.trans (le_of_eq ?_)⟩
    · rw [← e.sum_comp]; simp only [Equiv.symm_apply_apply]; rw [hs]; exact min_le_left _ _
    · rw [← e.sum_comp]; simp only [Equiv.symm_apply_apply]

/-- `AS.rank` is the note's covering rank. -/
theorem rank_eq {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (u : ℝ) :
    rank p u = sInf {x | 0 ≤ x ∧ u ≤ Fm p x} := by
  rw [rank]; congr 1; ext x
  exact and_congr_right fun hx => coverable_iff hp hx

lemma integrableOn_fr {p : ι → ℝ} (x : ℝ) : IntegrableOn (fr p) (Ico 0 x) := by
  obtain ⟨n, e, -, h2⟩ := exists_sorted p
  refine IntegrableOn.congr_fun (f := fun y => ∑ i : Fin n,
    (Ico (i : ℝ) (i + 1)).indicator (fun _ => p (e i)) y) ?_ (fun y hy => (h2 y hy.1).symm)
    measurableSet_Ico
  exact integrable_finsetSum _ fun i _ => (integrable_const _).indicator measurableSet_Ico

/-- **Theorem B(b), first step**: the `L¹` distance controls the partial masses uniformly. -/
theorem abs_Fm_sub_le {κ : Type*} [Fintype κ] {p : ι → ℝ} {q : κ → ℝ} {s δ : ℝ} (hs : 0 < s)
    (hδ : 0 ≤ δ) (h : dL (fr q) (dil s (fr p)) ≤ ENNReal.ofReal δ) (x : ℝ) :
    |Fm q (s * x) - Fm p x| ≤ δ := by
  have e1 : Fm p x = ∫ y in Ico 0 (s * x), dil s (fr p) y := by
    have h1 : (∫ y in Ico 0 (s * x), dil s (fr p) y) =
        ∫ y, s⁻¹ * (Ico 0 x).indicator (fr p) (y / s) := by
      rw [← integral_indicator measurableSet_Ico]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change _ = s⁻¹ * (Ico 0 x).indicator (fr p) (y / s)
      by_cases hy : y ∈ Ico 0 (s * x)
      · rw [indicator_of_mem hy, indicator_of_mem
          (mem_Ico.mpr ⟨div_nonneg hy.1 hs.le, (div_lt_iff₀' hs).mpr hy.2⟩), dil]
      · rw [indicator_of_notMem hy, indicator_of_notMem, mul_zero]
        rintro ⟨h1, h2⟩
        exact hy ⟨by have := mul_nonneg hs.le h1; rwa [mul_div_cancel₀ _ hs.ne'] at this,
          (div_lt_iff₀' hs).mp h2⟩
    rw [h1, integral_const_mul, Measure.integral_comp_div (fun y => (Ico 0 x).indicator (fr p) y),
      abs_of_pos hs, smul_eq_mul, inv_mul_cancel_left₀ hs.ne', integral_indicator measurableSet_Ico]
    rfl
  have i2 : IntegrableOn (dil s (fr p)) (Ico 0 (s * x)) := by
    have := ((integrableOn_fr (p := p) x).integrable_indicator measurableSet_Ico).comp_div hs.ne'
    refine ((this.const_mul s⁻¹).integrableOn (s := Ico 0 (s * x))).congr_fun (fun y hy => ?_)
      measurableSet_Ico
    simp only [dil]
    rw [indicator_of_mem (mem_Ico.mpr ⟨div_nonneg hy.1 hs.le, (div_lt_iff₀' hs).mpr hy.2⟩)]
  rw [Fm, e1, ← integral_sub (integrableOn_fr _) i2]
  have h3 := eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (Ico 0 (s * x)))
    fun y => fr q y - dil s (fr p) y
  have h4 := (h3.trans (lintegral_mono_set Ico_subset_Ici_self)).trans h
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hδ] at h4

lemma feasible {p : ι → ℝ} (h1 : ∑ i, p i = 1) {u : ℝ} (hu : u ≤ 1) :
    ∃ x, 0 ≤ x ∧ Coverable p x u :=
  ⟨Fintype.card ι, Nat.cast_nonneg _, fun _ => 1, fun _ => by norm_num, by simp, by simpa [h1]⟩

lemma rank_bdd (p : ι → ℝ) (u : ℝ) : BddBelow {x | 0 ≤ x ∧ Coverable p x u} := ⟨0, fun _ h => h.1⟩

lemma rank_le {p : ι → ℝ} {x u : ℝ} (hx : 0 ≤ x) (h : Coverable p x u) : rank p u ≤ x :=
  csInf_le (rank_bdd p u) ⟨hx, h⟩

/-- The rank is at least the mass. -/
lemma le_rank {p : ι → ℝ} (h1 : ∑ i, p i = 1) (hp : ∀ i, 0 ≤ p i) {u : ℝ} (hu : u ≤ 1) :
    u ≤ rank p u := by
  refine le_csInf (feasible h1 hu) fun x hx => ?_
  obtain ⟨φ, hφ, hw, hm⟩ := hx.2
  refine hm.trans (le_trans (Finset.sum_le_sum fun i _ => ?_) hw)
  exact mul_le_of_le_one_right (hφ i).1
    (h1 ▸ Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i))

/-- The infimum is attained: `R(u) = min {x : F_p(x) ≥ u}`. -/
theorem rank_attained {p : ι → ℝ} (h1 : ∑ i, p i = 1) (hp : ∀ i, 0 ≤ p i) {u : ℝ} (hu : u ≤ 1) :
    0 ≤ rank p u ∧ u ≤ Fm p (rank p u) := by
  obtain ⟨n, e, -, h2⟩ := exists_Fm p
  have hc : Continuous (Fm p) := by
    rw [show Fm p = fun x => ∑ i : Fin n, cw x i * p (e i) from funext h2]
    unfold cw; fun_prop
  have hcl : IsClosed {x | 0 ≤ x ∧ u ≤ Fm p x} :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_const hc)
  obtain ⟨x, hx⟩ := feasible h1 hu
  rw [rank_eq hp]
  exact hcl.csInf_mem ⟨x, hx.1, (coverable_iff hp hx.1).mp hx.2⟩ ⟨0, fun _ h => h.1⟩

lemma rank_mono_mass {p : ι → ℝ} (h1 : ∑ i, p i = 1) {u v : ℝ} (huv : u ≤ v) (hv : v ≤ 1) :
    rank p u ≤ rank p v :=
  le_csInf (feasible h1 hv) fun _ hx => rank_le hx.1 (by
    obtain ⟨φ, hφ, hw, hm⟩ := hx.2; exact ⟨φ, hφ, hw, huv.trans hm⟩)

/-- **Theorem B(b)**: `R_q(u) ≤ s R_p(v)` when `‖f[q] - D_s f[p]‖₁ ≤ v - u`. -/
theorem rank_le_of_dL {κ : Type*} [Fintype κ] {p : ι → ℝ} {q : κ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, p i = 1) {s u v : ℝ} (hs : 0 < s) (huv : u ≤ v) (hv : v ≤ 1)
    (h : dL (fr q) (dil s (fr p)) ≤ ENNReal.ofReal (v - u)) : rank q u ≤ s * rank p v := by
  rw [← div_le_iff₀' hs]
  refine le_csInf (feasible h1 hv) fun x hx => ?_
  rw [div_le_iff₀' hs]
  refine rank_le (mul_nonneg hs.le hx.1) ((coverable_iff hq (mul_nonneg hs.le hx.1)).mpr ?_)
  have h2 := (coverable_iff hp hx.1).mp hx.2
  have h3 := abs_le.mp (abs_Fm_sub_le hs (sub_nonneg.mpr huv) h x)
  linarith [h3.1]

/-- **Theorem B(b)**: `s R_p(u) ≤ R_q(v)` when `‖f[q] - D_s f[p]‖₁ ≤ v - u`. -/
theorem rank_ge_of_dL {κ : Type*} [Fintype κ] {p : ι → ℝ} {q : κ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1) {s u v : ℝ} (hs : 0 < s) (huv : u ≤ v) (hv : v ≤ 1)
    (h : dL (fr q) (dil s (fr p)) ≤ ENNReal.ofReal (v - u)) : s * rank p u ≤ rank q v := by
  refine le_csInf (feasible h1 hv) fun x hx => ?_
  rw [← le_div_iff₀' hs]
  have hx' : 0 ≤ x / s := div_nonneg hx.1 hs.le
  refine rank_le hx' ((coverable_iff hp hx').mpr ?_)
  have h2 := (coverable_iff hq hx.1).mp hx.2
  have h3 := abs_le.mp (abs_Fm_sub_le hs (sub_nonneg.mpr huv) h (x / s))
  rw [mul_div_cancel₀ _ hs.ne'] at h3
  linarith [h3.2]

end Rank

variable {μ : Measure (ℤ → Bool)}

lemma sum_pm [IsProbabilityMeasure μ] (m : ℕ) : ∑ u, pm μ m u = 1 := by
  have := sum_addr_inter (μ := μ) m univ
  simpa [pm] using this

/-- Forgetting the last digit. -/
lemma isProj_pm [IsProbabilityMeasure μ] (m : ℕ) :
    AS.IsProj (fun w : Fin (m + 1) → Fin 3 => fun i : Fin m => w i.castSucc) (pm μ m)
      (pm μ (m + 1)) := by
  intro v
  have h := sum_addr_inter (μ := μ) (m + 1) {x | addr m x = v}
  rw [pm, ← h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hr : ∀ x : ℤ → Bool, addr (m + 1) x = w → addr m x = fun i => w i.castSucc :=
    fun x hx => by funext i; rw [← hx]; rfl
  split_ifs with hw
  · rw [pm]; congr 1; ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, (hr x hx).trans hw⟩⟩
  · rw [show {x : ℤ → Bool | addr (m + 1) x = w} ∩ {x | addr m x = v} = ∅ from
      eq_empty_of_forall_notMem fun x hx => hw ((hr x hx.1).symm.trans hx.2), measureReal_empty]

lemma card_children (m : ℕ) (v : Fin m → Fin 3) : (Finset.univ.filter
    fun w : Fin (m + 1) → Fin 3 => (fun i : Fin m => w i.castSucc) = v).card ≤ 3 := by
  calc _ ≤ (Finset.univ : Finset (Fin 3)).card := by
        refine Finset.card_le_card_of_injOn (fun w => w (Fin.last m)) (fun _ _ => Finset.mem_univ _) ?_
        intro w hw w' hw' h
        have h1 := (Finset.mem_filter.mp hw).2
        have h2 := (Finset.mem_filter.mp hw').2
        funext i
        refine Fin.lastCases h (fun i => ?_) i
        exact congrFun (h1.trans h2.symm) i
    _ = 3 := by simp

/-- `R_m(u)`: the covering rank of the `m`-address law. -/
noncomputable def Rk (μ : Measure (ℤ → Bool)) (m : ℕ) (u : ℝ) : ℝ := rank (pm μ m) u

/-- **Theorem B(a)**: `R_m ≤ R_{m+1} ≤ 3 R_m`. -/
theorem Rk_mono [IsProbabilityMeasure μ] (m : ℕ) {u : ℝ} (hu : u ≤ 1) :
    Rk μ m u ≤ Rk μ (m + 1) u ∧ Rk μ (m + 1) u ≤ 3 * Rk μ m u :=
  AS.rank_mono (isProj_pm m) (pm_nonneg _) (card_children m) (feasible (sum_pm _) hu)

/-- For a fixed law the `L¹` dilation iterates. -/
theorem fixed_dL (hμ : μ ∈ MX) (he : Ergodic (zsh 1) μ) (hne : μ.map OM.cpl ≠ μ)
    (hf : Palm μ = μ) (h : ℕ) :
    Tendsto (fun m => dL (fr (pm μ (m + h))) (dil (mb μ ^ h) (fr (pm μ m)))) atTop (𝓝 0) := by
  have hit : ∀ j, Palm^[j] μ = μ := fun j => Function.iterate_fixed hf j
  have := cor_2_7 hμ he h
  simpa only [hit, sfac, hne, ite_false, Finset.prod_const, Finset.card_range] using this

/-- **Theorem B(b)** for a biased fixed law. -/
theorem fixed_rank (hμ : μ ∈ MX) (he : Ergodic (zsh 1) μ) (hne : μ.map OM.cpl ≠ μ)
    (hf : Palm μ = μ) {u v : ℝ} (huv : u < v) (hv : v ≤ 1) (h : ℕ) :
    ∀ᶠ m in atTop, Rk μ (m + h) u ≤ mb μ ^ h * Rk μ m v ∧ mb μ ^ h * Rk μ m u ≤ Rk μ (m + h) v := by
  have := MX.prob hμ
  have h1 := (fixed_dL hμ he hne hf h).eventually
    (ge_mem_nhds (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)))
  filter_upwards [h1] with m hm
  exact ⟨rank_le_of_dL (pm_nonneg _) (pm_nonneg _) (sum_pm _) (pow_pos (mb_pos hμ) _) huv.le hv hm,
    rank_ge_of_dL (pm_nonneg _) (pm_nonneg _) (sum_pm _) (pow_pos (mb_pos hμ) _) huv.le hv hm⟩

end TZ
end Kol
