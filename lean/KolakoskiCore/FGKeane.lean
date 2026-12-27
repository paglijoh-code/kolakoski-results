/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FGCap
import KolakoskiCore.TargetsCore
import KolakoskiCore.DekkingWalk

/-!
# four-guess-dichotomy §3: one weighted test for Keane

* `VK`, `AK`, `ZK`: `V_{r,h}`, `A_{r,h,n}`, `Z_{r,h,n}` read off the rows of `K` (`n = m + 3`);
* `W4`: `limsup_h sup_{n ≥ max(h,3)} liminf_r Z_{r,h,n} > 0`;
* **`theorem1a`: `W4 → Keane`** (`Tgt.Keane`: the density of `2` in `K` is `1/2`);
* `balanced_of_W4`: under `W4` almost every ergodic component of every row limit is balanced;
* `W4_value_of_GG`: under `G` the left side of `W4` is `1/2`;
* **`prop3_1`**: the exact value `η max_{μ ∈ L} ∫ b² dπ_μ` of the unnormalised version.
-/

namespace Kol
namespace FG

open TT TZ Set MeasureTheory Filter Topology SymbolicDynamics

variable {μ : Measure (ℤ → Bool)}

/-- `V_{r,h}`. -/
noncomputable def VK (r h : ℕ) : ℝ := ∑ y ∈ KS h, QK r h y * eK y ^ 2

/-- `A_{r,h,n}`, `n = m + 3`. -/
noncomputable def AK (r h m : ℕ) : ℝ := ∑ y ∈ KS h, eK y ^ 2 * FK r h y m

open scoped Classical in
/-- `Z_{r,h,n}`, `n = m + 3`; `1/2` if `V_{r,h} = 0`. -/
noncomputable def ZK (r h m : ℕ) : ℝ := if VK r h = 0 then 1 / 2 else AK r h m / VK r h

lemma VK_eq (r h : ℕ) : VK r h = VV (rho r) h := by simp only [VK, VV, QK_eq]
lemma AK_eq (r h m : ℕ) : AK r h m = AA (rho r) h m := by simp only [AK, AA, FK_eq]

lemma VV_le_one [IsProbabilityMeasure μ] (h : ℕ) : VV μ h ≤ 1 := by
  have h1 := sum_kz (μ := μ) h univ
  simp only [univ_inter, probReal_univ] at h1
  rw [← h1]
  exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_right measureReal_nonneg (eK_sq_le y)

lemma VK_nonneg (r h : ℕ) : 0 ≤ VK r h := by rw [VK_eq]; exact VV_nonneg h
lemma VK_le_one (r h : ℕ) : VK r h ≤ 1 := by rw [VK_eq]; exact VV_le_one h
lemma AK_nonneg (r h m : ℕ) : 0 ≤ AK r h m := by rw [AK_eq]; exact AA_nonneg h m
lemma two_AK_le (r h m : ℕ) : 2 * AK r h m ≤ VK r h := by rw [AK_eq, VK_eq]; exact two_AA_le h m

lemma ZK_nonneg (r h m : ℕ) : 0 ≤ ZK r h m := by
  unfold ZK; split_ifs
  · norm_num
  · exact div_nonneg (AK_nonneg _ _ _) (VK_nonneg _ _)

/-- `Z ≤ 1/2`. -/
lemma ZK_le (r h m : ℕ) : ZK r h m ≤ 1 / 2 := by
  unfold ZK; split_ifs with h0
  · exact le_rfl
  · rw [div_le_iff₀ ((VK_nonneg r h).lt_of_ne' h0)]; linarith [two_AK_le r h m]

lemma tendsto_VK {ι : Type*} {l : Filter ι} {r : ι → ℕ} (h : ∀ S : Set (ℤ → Bool), IsClopen S →
    Tendsto (fun j => (rho (r j)).real S) l (𝓝 (μ.real S))) (i : ℕ) :
    Tendsto (fun j => VK (r j) i) l (𝓝 (VV μ i)) :=
  tendsto_finsetSum _ fun y _ => (tendsto_QK h i y).mul_const _

lemma tendsto_AK {ι : Type*} {l : Filter ι} {r : ι → ℕ} (h : ∀ S : Set (ℤ → Bool), IsClopen S →
    Tendsto (fun j => (rho (r j)).real S) l (𝓝 (μ.real S))) (i m : ℕ) :
    Tendsto (fun j => AK (r j) i m) l (𝓝 (AA μ i m)) :=
  tendsto_finsetSum _ fun y _ => (tendsto_FK h i y m).const_mul _

/-! ### `∫ b² dπ_μ` and the compactness argument -/

/-- `∫ b(ξ)² dπ_μ(ξ)`, `π_μ` the law of the ergodic component. -/
noncomputable def bsq (μ : Measure (ℤ → Bool)) [IsFiniteMeasure μ] : ℝ :=
  ∫ ω, bias (cmp μ ω) ^ 2 ∂μ

/-- `∫ b² dπ_μ` for `μ ∈ L`, as a function on all measures. -/
noncomputable def Bsq (μ : Measure (ℤ → Bool)) : ℝ := ⨅ h, VV μ h

lemma VV_antitone (hμ : μ ∈ MX) : Antitone (VV μ) := antitone_nat_of_succ_le (VV_anti hμ)

lemma bdd_VV : BddBelow (range (VV μ)) := ⟨0, by rintro _ ⟨h, rfl⟩; exact VV_nonneg h⟩

lemma Bsq_eq (hμ : μ ∈ MX) [IsFiniteMeasure μ] : Bsq μ = bsq μ :=
  tendsto_nhds_unique (tendsto_atTop_ciInf (VV_antitone hμ) bdd_VV) (tendsto_VV hμ)

lemma tendsto_VV' (hμ : μ ∈ MX) : Tendsto (VV μ) atTop (𝓝 (Bsq μ)) :=
  tendsto_atTop_ciInf (VV_antitone hμ) bdd_VV

lemma Bsq_le (h : ℕ) : Bsq μ ≤ VV μ h := ciInf_le bdd_VV h

lemma Bsq_nonneg : 0 ≤ Bsq μ := le_ciInf fun h => VV_nonneg h

/-- The row limits as probability measures. -/
def LP : Set (ProbabilityMeasure (ℤ → Bool)) := {ν | MapClusterPt ν atTop rhoP}

lemma mem_LP {ν : ProbabilityMeasure (ℤ → Bool)} (h : ν ∈ LP) : (ν : Measure (ℤ → Bool)) ∈ LL :=
  ⟨ν, rfl, h⟩

lemma isCompact_LP : IsCompact LP := (isClosed_setOfPred_clusterPt).isCompact

lemma continuous_VV (h : ℕ) : Continuous fun ν : ProbabilityMeasure (ℤ → Bool) =>
    VV (ν : Measure (ℤ → Bool)) h := by
  rw [continuous_iff_continuousAt]; intro ν
  exact tendsto_finsetSum _ fun y _ =>
    (BD.tendsto_real (μs := fun ν => ν) tendsto_id (isClopen_kz h y)).mul_const _

/-- Nested superlevel sets. -/
lemma exists_Bsq_ge {c : ℝ} (h : ∀ i, ∃ μ ∈ LL, c ≤ VV μ i) : ∃ μ ∈ LL, c ≤ Bsq μ := by
  have h' : ∀ i, ∃ ν ∈ LP, c ≤ VV (ν : Measure (ℤ → Bool)) i := fun i => by
    obtain ⟨_, ⟨ν, rfl, hν⟩, hc⟩ := h i; exact ⟨ν, hν, hc⟩
  choose ν hν hc using h'
  obtain ⟨ν', hν', hcl⟩ := isCompact_LP.exists_mapClusterPt (f := atTop) (u := ν)
    (by exact (tendsto_principal.mpr (.of_forall hν)))
  refine ⟨ν', mem_LP hν', le_ciInf fun i => ?_⟩
  obtain ⟨ψ, hψ, ht⟩ := hcl.tendsto_subseq
  refine ge_of_tendsto (((continuous_VV i).tendsto ν').comp ht) ?_
  filter_upwards [eventually_ge_atTop i] with j hj
  exact (hc (ψ j)).trans (VV_antitone (LL_subset_MX (mem_LP (hν _))) (hj.trans hψ.le_apply))

/-- A bound met by infinitely many rows is met by a row limit. -/
lemma exists_LL_ge {c : ℝ} {i : ℕ} (h : ∃ᶠ r in atTop, c ≤ VK r i) : ∃ μ ∈ LL, c ≤ VV μ i := by
  have : (atTop ⊓ 𝓟 {r | c ≤ VK r i}).NeBot := frequently_mem_iff_neBot.mp h
  let U := Ultrafilter.of (atTop ⊓ 𝓟 {r | c ≤ VK r i})
  have hU : (U : Filter ℕ) ≤ atTop ⊓ 𝓟 {r | c ≤ VK r i} := Ultrafilter.of_le _
  obtain ⟨ν, hν⟩ := exists_lim U
  refine ⟨ν, LL_iff.mpr ⟨U, hU.trans inf_le_left, hν⟩, ?_⟩
  refine ge_of_tendsto (tendsto_VK (r := id) (fun S hS => BD.tendsto_real hν hS) i) ?_
  exact hU (mem_inf_of_right (mem_principal_self _))

/-- The maximum of `∫ b² dπ_μ` over the row limits is attained. -/
lemma exists_max : ∃ μ ∈ LL, ∀ μ' ∈ LL, Bsq μ' ≤ Bsq μ := by
  have hne : LP.Nonempty := by obtain ⟨_, ν, rfl, hν⟩ := LL_nonempty; exact ⟨ν, hν⟩
  have hbd : BddAbove (Bsq '' LL) := ⟨1, by
    rintro _ ⟨μ, hμ, rfl⟩
    have := MX.prob (LL_subset_MX hμ)
    exact (Bsq_le 0).trans (VV_le_one 0)⟩
  obtain ⟨μ, hμ, h⟩ := exists_Bsq_ge (c := sSup (Bsq '' LL)) fun i => by
    obtain ⟨ν, hν, hm⟩ := isCompact_LP.exists_isMaxOn hne (continuous_VV i).continuousOn
    refine ⟨ν, mem_LP hν, csSup_le (LL_nonempty.image _) ?_⟩
    rintro _ ⟨_, ⟨ν', rfl, hν'⟩, rfl⟩
    exact (Bsq_le i).trans (hm hν')
  exact ⟨μ, hμ, fun μ' hμ' => (le_csSup hbd ⟨μ', hμ', rfl⟩).trans h⟩

/-! ### The condition `(W4)` -/

/-- The left side of `(W4)`: `limsup_h sup_{n ≥ max(h,3)} liminf_r Z_{r,h,n}`. -/
noncomputable def W4val : ℝ :=
  limsup (fun h => ⨆ m : {m : ℕ // h ≤ m + 3}, liminf (fun r => ZK r h m) atTop) atTop

/-- **(W4).** -/
def W4 : Prop := 0 < W4val

instance (h : ℕ) : Nonempty {m : ℕ // h ≤ m + 3} := ⟨⟨h, by omega⟩⟩

lemma liminf_ZK_nonneg (h m : ℕ) : 0 ≤ liminf (fun r => ZK r h m) atTop :=
  le_liminf_of_le (isCoboundedUnder_ge_of_le _ fun r => ZK_le r h m)
    (.of_forall fun r => ZK_nonneg r h m)

lemma liminf_ZK_le (h m : ℕ) : liminf (fun r => ZK r h m) atTop ≤ 1 / 2 :=
  liminf_le_of_le (isBoundedUnder_of ⟨0, fun r => ZK_nonneg r h m⟩) fun b hb => by
    obtain ⟨r, hr⟩ := hb.exists; exact hr.trans (ZK_le r h m)

lemma liminf_le_subseq {a : ℕ → ℝ} {C c L : ℝ} (h1 : ∀ r, a r ≤ C) (h2 : ∀ r, c ≤ a r) {r : ℕ → ℕ}
    (hr : StrictMono r) (h : Tendsto (a ∘ r) atTop (𝓝 L)) : liminf a atTop ≤ L := by
  rw [← h.liminf_eq]
  have : liminf (a ∘ r) atTop = liminf a (map r atTop) := rfl
  rw [this]
  exact liminf_le_liminf_of_le hr.tendsto_atTop
    (isBoundedUnder_of ⟨c, h2⟩) (isCoboundedUnder_ge_of_le _ h1)

/-- Under `(W4)` every row limit has `∫ b² dπ_μ = 0`. -/
theorem Bsq_zero_of_W4 (h : W4) (hμ : μ ∈ LL) : Bsq μ = 0 := by
  by_contra h0
  have hI : 0 < Bsq μ := Bsq_nonneg.lt_of_ne' h0
  have hM := LL_subset_MX hμ
  obtain ⟨r, hr, ht⟩ := LL_subseq hμ
  have hle : ∀ ε > (0 : ℝ), W4val ≤ ε := fun ε hε => by
    refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := 0) fun i =>
      Real.iSup_nonneg fun m => liminf_ZK_nonneg i m) ?_
    filter_upwards [AA_small hM (mul_pos hε hI)] with i hi
    refine ciSup_le fun m => ?_
    have hV : 0 < VV μ i := hI.trans_le (Bsq_le i)
    have hZ : Tendsto ((fun r => ZK r i m) ∘ r) atTop (𝓝 (AA μ i m / VV μ i)) := by
      refine ((tendsto_AK ht i m).div (tendsto_VK ht i) hV.ne').congr' ?_
      filter_upwards [(tendsto_VK ht i).eventually_const_lt hV] with j hj
      simp [ZK, hj.ne']
    refine (liminf_le_subseq (fun r => ZK_le r i m) (fun r => ZK_nonneg r i m) hr hZ).trans ?_
    rw [div_le_iff₀ hV]
    exact (hi m m.2).trans (mul_le_mul_of_nonneg_left (Bsq_le i) hε.le)
  have := hle (W4val / 2) (half_pos h)
  have h : 0 < W4val := h
  linarith

/-- Under `(W4)` almost every ergodic component of every row limit is balanced. -/
theorem balanced_of_W4 (h : W4) (hμ : μ ∈ LL) [IsFiniteMeasure μ] :
    ∀ᵐ ω ∂μ, bias (cmp μ ω) = 0 := by
  have hM := LL_subset_MX hμ
  obtain ⟨g, hgm, -, -, hg1, hb, -⟩ := exists_bias hM
  have h0 := Bsq_zero_of_W4 h hμ
  rw [Bsq_eq hM, bsq, integral_congr_ae (g := fun ω => g ω ^ 2)
    (by filter_upwards [hb] with ω h; rw [h]), integral_eq_zero_iff_of_nonneg
    (fun _ => sq_nonneg _) (Integrable.of_bound (hgm.pow_const 2).aestronglyMeasurable 1
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hg1 x)))] at h0
  filter_upwards [hb, h0] with ω h1 h2
  rw [h1]; simpa using h2

/-! ### From balanced row limits to the density -/

/-- Partial sums of the signs of `K`. -/
noncomputable def SS (n : ℕ) : ℝ := ∑ s ∈ Finset.range n, sl (zsh (s : ℤ) Kz)

lemma sl_Kz (s : ℕ) : sl (zsh (s : ℤ) Kz) = if k s then 1 else -1 := by
  simp [sl, zsh, Kz_nat]

lemma SS_eq (n : ℕ) : SS n = Tgt.Sdisc n := by
  induction n with
  | zero => simp [SS, Tgt.Sdisc, pre]
  | succ n ih =>
    rw [SS, Finset.sum_range_succ, ← SS, ih, sl_Kz, Tgt.Sdisc, Tgt.Sdisc, pre_succ]
    cases k n <;> simp [List.count_append] <;> ring

lemma keyAt_eq {h i s : ℕ} (hs : P^[h] i ≤ s ∧ s < P^[h] (i + 1)) : keyAt h s = keyK h i := by
  rw [← kz_site, (kz_Kz h hs).1]

lemma eK_keyK (h i : ℕ) : ((P^[h] (i + 1) - P^[h] i : ℕ) : ℝ) * eK (keyK h i) =
    SS (P^[h] (i + 1)) - SS (P^[h] i) := by
  have hlt := Dek.P_iter_lt h i
  obtain ⟨e1, e2, e3⟩ := kz_Kz h (a := i) (s := P^[h] i) ⟨le_rfl, hlt⟩
  have hx : zsh ((P^[h] i : ℕ) : ℤ) Kz ∈ Xs := zsh_mem_Xs Kz_mem_Xs _
  set p := P^[h] i
  set q := P^[h] (i + 1)
  have hn : (th h (zsh (p : ℤ) Kz) - tl h (zsh (p : ℤ) Kz)).toNat = q - p := by rw [e2, e3]; omega
  have hl : Lty (keyK h i) = q - p := by
    have h1 := ln_eq h hx
    rw [ln, e1, e2, e3] at h1
    have h2 : ((Lty (keyK h i) : ℕ) : ℝ) = ((q - p : ℕ) : ℝ) := by
      rw [← h1, Nat.cast_sub hlt.le]; push_cast; ring
    exact_mod_cast h2
  have h0 : ((q - p : ℕ) : ℝ) ≠ 0 := by
    have : 0 < q - p := by omega
    positivity
  rw [eK, hl, mul_div_cancel₀ _ h0, ← e1, ← wd_tile h hx, hn, d_wd, e2]
  have : SS q = SS p + ∑ j ∈ Finset.range (q - p), sl (zsh ((p + j : ℕ) : ℤ) Kz) := by
    unfold SS; rw [← Finset.sum_range_add]; congr 2; omega
  rw [this, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zsh_zsh]; congr 2; push_cast; ring

/-- Over complete tiles the sign sums to the tile means. -/
lemma SS_tiles (h i : ℕ) : SS (P^[h] i) = ∑ s ∈ Finset.range (P^[h] i), eK (keyAt h s) := by
  induction i with
  | zero => rw [Function.iterate_fixed P_zero h]; simp [SS]
  | succ i ih =>
    have hlt := Dek.P_iter_lt h i
    have e := eK_keyK h i
    rw [← Finset.sum_range_add_sum_Ico _ hlt.le, ← ih,
      Finset.sum_congr rfl fun s hs => by rw [keyAt_eq (Finset.mem_Ico.mp hs)],
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, e]
    ring

lemma abs_SS_sub {a b : ℕ} (h : a ≤ b) : |SS b - SS a| ≤ (b - a : ℕ) := by
  have : SS b - SS a = ∑ s ∈ Finset.Ico a b, sl (zsh (s : ℤ) Kz) := by
    unfold SS; rw [← Finset.sum_range_add_sum_Ico _ h]; ring
  rw [this]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun s _ =>
    abs_sl _).trans ?_)
  simp

lemma keyAt_mem (h s : ℕ) : keyAt h s ∈ KS h := by rw [← kz_site]; exact kz_mem_KS h _

lemma sum_row_sq (r h : ℕ) : ∑ s ∈ row r, eK (keyAt h s) ^ 2 = N r * VK r h := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := KS h) (g := keyAt h) fun s _ => keyAt_mem h s, VK,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2], Finset.sum_const,
    nsmul_eq_mul, QK]
  have := (N_real_pos r).ne'
  field_simp

lemma sum_row_abs {r h : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hV : VK r h ≤ ε ^ 2) :
    ∑ s ∈ row r, |eK (keyAt h s)| ≤ ε * N r := by
  have hN := N_real_pos r
  have h1 := sq_sum_le_card_mul_sum_sq (s := row r) (f := fun s => |eK (keyAt h s)|)
  simp only [sq_abs] at h1
  rw [sum_row_sq, card_row] at h1
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  calc _ ≤ _ := h1
    _ ≤ (N r : ℝ) * (N r * ε ^ 2) := by gcongr
    _ = _ := by ring

/-- If all row limits have balanced components, the density of `2` in `K` is `1/2`. -/
theorem keane_of_Bsq (h : ∀ μ ∈ LL, Bsq μ = 0) : Tgt.Keane := by
  have key : ∀ ε > (0 : ℝ), ∃ C, ∀ M : ℕ, |SS M| ≤ 2 * ε * M + C := by
    intro ε hε
    obtain ⟨i, hi⟩ : ∃ i, ∀ᶠ r in atTop, VK r i < ε ^ 2 := by
      by_contra hc; push Not at hc
      obtain ⟨μ, hμ, hge⟩ := exists_Bsq_ge (c := ε ^ 2) fun i => exists_LL_ge (hc i)
      rw [h μ hμ] at hge
      have := pow_pos hε 2; linarith
    obtain ⟨C, hC⟩ := prefix_bound (f := fun s => |eK (keyAt i s)|) (fun _ => abs_nonneg _) hε.le
      (hi.mono fun r hr => sum_row_abs hε.le hr.le)
    refine ⟨C + 2 ^ i, fun M => ?_⟩
    obtain ⟨h1, h2⟩ := anc_spec i M
    have h3 := Dek.P_iter_sub_le i (anc i M) 1
    have h4 := abs_SS_sub h1
    have h5 : ((M - P^[i] (anc i M) : ℕ) : ℝ) ≤ 2 ^ i := by exact_mod_cast (by omega)
    have h6 : |SS (P^[i] (anc i M))| ≤ 2 * ε * M + C := by
      rw [SS_tiles]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((hC _).trans ?_)
      have : ((P^[i] (anc i M) : ℕ) : ℝ) ≤ M := by exact_mod_cast h1
      gcongr
    calc |SS M| = |SS (P^[i] (anc i M)) + (SS M - SS (P^[i] (anc i M)))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  rw [Tgt.Keane, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨C, hC⟩ := key (ε / 4) (by positivity)
  obtain ⟨M0, hM0⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨M0 + 1, fun M hM => ?_⟩
  have hM1 : (M0 : ℝ) + 1 ≤ M := by exact_mod_cast hM
  have hMp : (0 : ℝ) < M := by have := Nat.cast_nonneg (α := ℝ) M0; linarith
  rw [div_lt_iff₀ hε] at hM0
  rw [Real.dist_eq, sub_zero, ← SS_eq, abs_div, abs_of_pos hMp, div_lt_iff₀ hMp]
  have := hC M
  nlinarith

/-- **Theorem 1a.** `(W4)` implies Keane's conjecture. -/
theorem theorem1a (h : W4) : Tgt.Keane := keane_of_Bsq fun _ hμ => Bsq_zero_of_W4 h hμ

/-! ### The value under `G` -/

/-- Under `G` the left side of `(W4)` is `1/2`. -/
theorem W4_value_of_GG (h : GG) : W4val = 1 / 2 := by
  have ht : ∀ S : Set (ℤ → Bool), IsClopen S →
      Tendsto (fun r => (rho (id r)).real S) atTop (𝓝 (nu.real S)) := fun S hS => h.tables hS
  have hall : ∀ i, (⨆ m : {m : ℕ // i ≤ m + 3}, liminf (fun r => ZK r i m) atTop) = 1 / 2 := by
    intro i
    have hbd : BddAbove (range fun m : {m : ℕ // i ≤ m + 3} => liminf (fun r => ZK r i m) atTop) :=
      ⟨1 / 2, by rintro _ ⟨m, rfl⟩; exact liminf_ZK_le i m⟩
    refine le_antisymm (ciSup_le fun m => liminf_ZK_le i m) ?_
    rcases (VV_nonneg (μ := nu) i).eq_or_lt with h0 | h0
    · have he : ∀ y ∈ KS i, eK y ^ 2 = 0 := fun y hy => by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
          mul_nonneg measureReal_nonneg (sq_nonneg (eK y))).mp h0.symm y hy
        rw [nu_kz hy] at this
        exact (mul_eq_zero.mp this).resolve_left (HH_pos hy).ne'
      have hZ : ∀ r m, ZK r i m = 1 / 2 := fun r m => by
        have : VK r i = 0 := Finset.sum_eq_zero fun y hy => by rw [he y hy, mul_zero]
        simp [ZK, this]
      refine le_ciSup_of_le hbd ⟨i, by omega⟩ ?_
      simp [hZ]
    · have hZ : ∀ m, liminf (fun r => ZK r i m) atTop = AA nu i m / VV nu i := fun m => by
        refine Tendsto.liminf_eq (((tendsto_AK ht i m).div (tendsto_VK ht i) h0.ne').congr' ?_)
        filter_upwards [(tendsto_VK ht i).eventually_const_lt h0] with j hj
        have : VK j i ≠ 0 := hj.ne'
        simp [ZK, this]
      have hA : Tendsto (fun m => AA nu i m / VV nu i) atTop (𝓝 (1 / 2)) := by
        have : Tendsto (AA nu i) atTop (𝓝 (∑ y ∈ KS i, eK y ^ 2 * (nu.real {x | kz i x = y} / 2))) :=
          tendsto_finsetSum _ fun y _ => (tendsto_FF_nu h.2 i y).const_mul _
        have h2 := this.div_const (VV nu i)
        have e : ∑ y ∈ KS i, eK y ^ 2 * (nu.real {x | kz i x = y} / 2) = VV nu i / 2 := by
          rw [VV, Finset.sum_div]; exact Finset.sum_congr rfl fun y _ => by ring
        rw [e] at h2
        convert h2 using 2; field_simp
      refine le_of_tendsto hA ?_
      filter_upwards [eventually_ge_atTop i] with m hm
      rw [← hZ]
      exact le_ciSup hbd (⟨m, by omega⟩ : {m : ℕ // i ≤ m + 3})
  simp [W4val, hall]

/-! ### Proposition 3.1 -/

/-- `[η V_{r,h} - A_{r,h,n}]₊`, `n = m + 3`. -/
noncomputable def br (η : ℝ) (r h m : ℕ) : ℝ := max (η * VK r h - AK r h m) 0

lemma br_nonneg (η : ℝ) (r h m : ℕ) : 0 ≤ br η r h m := le_max_right _ _

lemma br_le {η : ℝ} (h0 : 0 < η) (r h m : ℕ) : br η r h m ≤ η * VK r h :=
  max_le (by linarith [AK_nonneg r h m]) (mul_nonneg h0.le (VK_nonneg r h))

lemma br_le' {η : ℝ} (h0 : 0 < η) (r h m : ℕ) : br η r h m ≤ η :=
  (br_le h0 r h m).trans (mul_le_of_le_one_right h0.le (VK_le_one r h))

/-- **Proposition 3.1.** For every `η > 0` the iterated limits `lim_h liminf_n limsup_r` and
`lim_h limsup_n limsup_r` of `[η V_{r,h} - A_{r,h,n}]₊` both equal `η max_{μ ∈ L} ∫ b² dπ_μ`, and the
maximum is attained. -/
theorem prop3_1 : ∃ M, IsGreatest (Bsq '' LL) M ∧ ∀ η > (0 : ℝ),
    Tendsto (fun h => liminf (fun m => limsup (fun r => br η r h m) atTop) atTop) atTop
      (𝓝 (η * M)) ∧
    Tendsto (fun h => limsup (fun m => limsup (fun r => br η r h m) atTop) atTop) atTop
      (𝓝 (η * M)) := by
  obtain ⟨μ, hμ, hmax⟩ := exists_max
  refine ⟨Bsq μ, ⟨⟨μ, hμ, rfl⟩, by rintro _ ⟨μ', h, rfl⟩; exact hmax μ' h⟩, fun η hη => ?_⟩
  have hM := LL_subset_MX hμ
  obtain ⟨r, hr, ht⟩ := LL_subseq hμ
  have hs0 : ∀ h m, 0 ≤ limsup (fun r => br η r h m) atTop := fun h m =>
    le_limsup_of_le (isBoundedUnder_of ⟨η, fun r => br_le' hη r h m⟩) fun b hb => by
      obtain ⟨r, hr⟩ := hb.exists; exact (br_nonneg η r h m).trans hr
  have hs1 : ∀ h m, limsup (fun r => br η r h m) atTop ≤ η := fun h m =>
    limsup_le_of_le (isCoboundedUnder_le_of_le _ fun r => br_nonneg η r h m)
      (.of_forall fun r => br_le' hη r h m)
  have lower : ∀ ε > (0 : ℝ), ∀ᶠ h in atTop, ∀ m, h ≤ m + 3 →
      η * Bsq μ - ε ≤ limsup (fun r => br η r h m) atTop := fun ε hε => by
    filter_upwards [AA_small hM hε] with h hh m hm
    refine le_trans ?_ (le_limsup_subseq (fun r => br_le' hη r h m) (fun r => br_nonneg η r h m) hr
      (((tendsto_VK ht h).const_mul η |>.sub (tendsto_AK ht h m)).max tendsto_const_nhds))
    refine le_trans ?_ (le_max_left _ _)
    have := mul_le_mul_of_nonneg_left (Bsq_le (μ := μ) h) hη.le
    linarith [hh m hm]
  have upper : ∀ ε > (0 : ℝ), ∀ᶠ h in atTop, ∀ m,
      limsup (fun r => br η r h m) atTop ≤ η * (Bsq μ + ε) := fun ε hε => by
    have : ∃ i, ∀ᶠ r in atTop, VK r i < Bsq μ + ε / 2 := by
      by_contra hc; push Not at hc
      obtain ⟨μ', hμ', hge⟩ := exists_Bsq_ge fun i => exists_LL_ge (hc i)
      linarith [hmax μ' hμ']
    obtain ⟨i, hi⟩ := this
    filter_upwards [eventually_ge_atTop i] with h hh m
    have hev : ∀ᶠ r in atTop, VK r h < Bsq μ + ε := by
      by_contra hc
      have hc' : ∃ᶠ r in atTop, Bsq μ + ε ≤ VK r h := by
        rw [not_eventually] at hc; exact hc.mono fun r hr => not_lt.mp hr
      obtain ⟨μ', hμ', hge⟩ := exists_LL_ge hc'
      obtain ⟨r', hr', ht'⟩ := LL_subseq hμ'
      have h1 := VV_antitone (LL_subset_MX hμ') hh
      have h2 : VV μ' i ≤ Bsq μ + ε / 2 := le_of_tendsto (tendsto_VK ht' i)
        ((hr'.tendsto_atTop.eventually hi).mono fun _ h => h.le)
      linarith
    exact limsup_le_of_le (isCoboundedUnder_le_of_le _ fun r => br_nonneg η r h m)
      (hev.mono fun r hr => (br_le hη r h m).trans (mul_le_mul_of_nonneg_left hr.le hη.le))
  have sand : ∀ ε > (0 : ℝ), ∀ᶠ h in atTop,
      η * Bsq μ - ε ≤ liminf (fun m => limsup (fun r => br η r h m) atTop) atTop ∧
      liminf (fun m => limsup (fun r => br η r h m) atTop) atTop ≤
        limsup (fun m => limsup (fun r => br η r h m) atTop) atTop ∧
      limsup (fun m => limsup (fun r => br η r h m) atTop) atTop ≤ η * Bsq μ + ε := fun ε hε => by
    filter_upwards [lower ε hε, upper (ε / η) (by positivity)] with h h1 h2
    refine ⟨?_, liminf_le_limsup (isBoundedUnder_of ⟨η, hs1 h⟩) (isBoundedUnder_of ⟨0, hs0 h⟩), ?_⟩
    · refine le_liminf_of_le (isCoboundedUnder_ge_of_le _ (hs1 h)) ?_
      filter_upwards [eventually_ge_atTop h] with m hm using h1 m (by omega)
    · refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (hs0 h)) (.of_forall fun m => ?_)
      refine (h2 m).trans (le_of_eq ?_); field_simp
  constructor <;>
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨H, hH⟩ := eventually_atTop.mp (sand (ε / 2) (by positivity))
    refine ⟨H, fun h hh => ?_⟩
    obtain ⟨a, b, c⟩ := hH h hh
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end FG
end Kol
