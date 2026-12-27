/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FGTab
import KolakoskiCore.FGNu

/-!
# The symmetric half of `four-guess-dichotomy` (Theorem 1, Step 5)

* `nu_kz`: under `ν` the `n`-key has law `H_n(Y) = L_n(Y) / (2·3^n)`;
* `tendsto_tavg`: tile averages of a bounded function converge in `L¹` for an ergodic law;
* `tendsto_three`: under an ergodic `ν` the last three phases are asymptotically fair given the
  older symbols;
* `tendsto_FF_nu`: `F_{ν,n}(y) → H_h(y) / 2`.
-/

namespace Kol
namespace FG

open TT TZ Set MeasureTheory Filter Topology SymbolicDynamics
open OM (cpl)
open scoped ENNReal

variable {μ : Measure (ℤ → Bool)}

/-! ### The key law of `ν` -/

lemma nu_cpl : nu.map cpl = nu := nu_allSym 0

lemma nu_Bs : nu.real Bs = 2 / 3 := by
  rw [Bs_real nu_mem, Palm_nu, mb_symm nu_mem nu_cpl]; norm_num

lemma mem_Of_succ (n : ℕ) (w : List Bool) (b : Bool) {x : ℤ → Bool} (hx : x ∈ Xs) :
    x ∈ Of (n + 1) (w ++ [b]) 0 ↔ (x ∈ Bs ∧ Dz x ∈ Of n w 0) ∧ x 0 = b := by
  have hN := noTri_of_mem_Xs hx
  have hs := strictMono_rs (noTri_hd hN) (isRS_hd hN)
  have ht := tl_nonpos n (DD_mem_Xs hx)
  have h0 : rs (hd x) 0 = 0 := rs_zero _
  simp only [Of, mem_inter_iff, Set.mem_ofPred_eq, Nat.cast_zero, neg_zero]
  have key : tl (n + 1) x = 0 ↔ st x = 0 ∧ tl n (DD x) = 0 := by
    change st x + rs (hd x) (tl n (DD x)) = 0 ↔ _
    have h1 : rs (hd x) (tl n (DD x)) ≤ 0 := h0 ▸ hs.monotone ht
    rcases st_cases x with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; constructor
      · intro h; omega
      · rintro ⟨h, -⟩; omega
    · rw [h, zero_add]
      refine ⟨fun h2 => ⟨rfl, hs.injective (h2.trans h0.symm)⟩, fun h2 => by rw [h2.2, h0]⟩
  have hB : x ∈ Bs ↔ st x = 0 := by
    rcases st_cases x with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h]; exact ⟨fun hB => absurd h' (mem_Bs_iff.mp hB), fun h => by omega⟩
    · exact ⟨fun _ => h, fun _ => h'⟩
  rw [key, hB, kz_succ]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 := List.append_inj' h1 rfl
    have hD : DD x = Dz x := by rw [DD, hd, h2, zsh_zero]
    have h5 : ph (n + 1) x = x 0 := by rw [ph, key.mpr ⟨h2, h3⟩]
    rw [← hD, ← h5]
    exact ⟨⟨h2, h4.1, h3⟩, (List.cons.inj h4.2).1⟩
  · rintro ⟨⟨h2, h3, h4⟩, h5⟩
    have hD : DD x = Dz x := by rw [DD, hd, h2, zsh_zero]
    rw [hD]
    refine ⟨?_, h2, h4⟩
    rw [h3, ph, key.mpr ⟨h2, hD ▸ h4⟩, h5]

lemma nu_Of (n : ℕ) : ∀ y ∈ KS n, nu.real (Of n y 0) = 1 / (2 * 3 ^ n) := by
  induction n with
  | zero =>
    intro y hy
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (mem_KS.mp hy)
    have h1 := mb_symm nu_mem nu_cpl
    have h2 := freq_add nu_mem
    have e : Of 0 [a] 0 = {x | x 0 = a} := by
      ext x; simp [Of, kz_zero, tl]
    unfold mb at h1
    rw [e]
    have h3 : nu.real {x | x 0 = true} = 1 / 2 := by change freq nu = _; linarith
    cases a
    · norm_num; change freq nu + _ = 1 at h2; linarith
    · rw [h3]; norm_num
  | succ n ih =>
    intro y hy
    rw [mem_KS] at hy
    obtain ⟨w, b, rfl⟩ : ∃ w b, y = w ++ [b] :=
      ⟨y.dropLast, y.getLast (by rintro rfl; simp at hy), (List.dropLast_append_getLast _).symm⟩
    have hw : w ∈ KS n := mem_KS.mpr (by simpa using hy)
    set E := Bs ∩ Dz ⁻¹' Of n w 0 with hE
    have hEm : MeasurableSet E := measurableSet_Bs.inter (measurable_Dz (measurableSet_Of n w 0))
    have e1 : ∀ b, nu.real (Of (n + 1) (w ++ [b]) 0) = nu.real (E ∩ {x | x 0 = b}) := fun b => by
      rw [measureReal_def, measureReal_def]; congr 1
      refine measure_congr ?_
      filter_upwards [ae_Xs nu_mem] with x hx
      exact mem_Of_succ n w b hx
    have e2 : nu.real (E ∩ {x | x 0 = true}) = nu.real (E ∩ {x | x 0 = false}) := by
      conv_lhs => rw [← nu_cpl]
      rw [measureReal_def, Measure.map_apply measurable_cpl' (hEm.inter (measurableSet_letter _)),
        measureReal_def]
      congr 2; ext x
      simp only [hE, mem_preimage, mem_inter_iff, OM.Dz_cpl, Set.mem_ofPred_eq]
      have h1 : cpl x ∈ Bs ↔ x ∈ Bs := by
        change (!(x (-1))) ≠ (!(x 0)) ↔ x (-1) ≠ x 0
        cases x (-1) <;> cases x 0 <;> simp
      have h2 : cpl x 0 = true ↔ x 0 = false := by change (!(x 0)) = true ↔ _; cases x 0 <;> simp
      rw [h1, h2]
    have e3 : nu.real (E ∩ {x | x 0 = true}) + nu.real (E ∩ {x | x 0 = false}) = nu.real E := by
      rw [← measureReal_inter_add_sdiff (s := E) (measurableSet_letter true)]
      congr 2; ext x; simp
    have e4 : nu.real E = 2 / 3 * (1 / (2 * 3 ^ n)) := by
      have h := Palm_real' nu_mem (measurableSet_Of n w 0)
      rw [Palm_nu, ih w hw, nu_Bs, ← hE] at h
      rw [h]; ring
    rw [e1, pow_succ]
    cases b
    · rw [e2] at e3; have : nu.real (E ∩ {x | x 0 = false}) = nu.real E / 2 := by linarith
      rw [this, e4]; field_simp
    · rw [← e2] at e3; have : nu.real (E ∩ {x | x 0 = true}) = nu.real E / 2 := by linarith
      rw [this, e4]; field_simp

/-- `H_n(Y) = L_n(Y) / (2·3^n)`. -/
noncomputable def HH (n : ℕ) (y : List Bool) : ℝ := Lty y / (2 * 3 ^ n)

/-- **The key law of `ν`.** -/
theorem nu_kz {n : ℕ} {y : List Bool} (hy : y ∈ KS n) : nu.real {x | kz n x = y} = HH n y := by
  have h := mass_key nu_mem inv_Xs n y
  have e : ∀ S : Set (ℤ → Bool), nu.real (Xs ∩ S) = nu.real S := fun S => by
    rw [measureReal_def, measureReal_def]; congr 1
    refine measure_congr ?_
    filter_upwards [ae_Xs nu_mem] with x hx
    exact and_iff_right hx
  rw [e, e, nu_Of n y hy] at h
  rw [h, HH]; ring

/-! ### Lengths one level down -/

lemma Wty_snoc {w : List Bool} (hw : w ≠ []) (t : Bool) : Wty (w ++ [t]) = E t (Wty w) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons c ts => simp [Wty, W, Wf_snoc]

lemma valsum_wd (x : ℤ → Bool) (a : ℤ) (n : ℕ) :
    (valsum (wd x a n) : ℝ) = ∑ i ∈ Finset.range n, lt (zsh (a + i) x) := by
  induction n with
  | zero => simp [valsum]
  | succ n ih =>
    rw [wd_succ, Finset.sum_range_succ, ← ih]
    simp [valsum, lt]

lemma tileAvg_lt (n : ℕ) (b : Bool) {x : ℤ → Bool} (hx : x ∈ Xs) :
    tileAvg n lt x = Lty (kz n x ++ [b]) / Lty (kz n x) := by
  have h2 := tl_nonpos_th_pos n hx
  have h3 : Lty (kz n x ++ [b]) = valsum (wd x (tl n x) (th n x - tl n x).toNat) := by
    rw [Lty, Wty_snoc (by simp [kz]), length_E, wd_tile n hx]
  rw [tileAvg, ln_eq n hx, h3, valsum_wd]
  congr 1
  symm
  refine Finset.sum_bij (fun (i : ℕ) _ => tl n x + (i : ℤ)) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
  · intro i _ j _ h; simpa using h
  · intro z hz; rw [Finset.mem_Ico] at hz
    exact ⟨(z - tl n x).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _; rfl

/-- Integrals of functions of the key. -/
lemma integral_kz [IsFiniteMeasure μ] (n : ℕ) (f : List Bool → ℝ) :
    ∫ x, f (kz n x) ∂μ = ∑ y ∈ KS n, μ.real {x | kz n x = y} * f y := by
  have e : (fun x => f (kz n x)) = fun x => ∑ y ∈ KS n, {x | kz n x = y}.indicator (fun _ => f y) x := by
    funext x
    rw [Finset.sum_eq_single_of_mem (kz n x) (kz_mem_KS n x)]
    · rw [indicator_of_mem]; rfl
    · intro y _ hy; rw [indicator_of_notMem]; exact fun h => hy h.symm
  rw [e, integral_finsetSum _ fun y _ => (integrable_const _).indicator (measurableSet_kz_eq n y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_indicator (measurableSet_kz_eq n y), setIntegral_const, smul_eq_mul]

lemma Lty_pos (w : List Bool) (hw : w ≠ []) : 0 < Lty w := by
  obtain ⟨c, ts, rfl⟩ := List.exists_cons_of_ne_nil hw
  clear hw
  suffices h : ∀ (ts u : List Bool), u ≠ [] → Wf u ts ≠ [] from
    List.length_pos_iff.mpr (h ts [c] (by simp))
  intro ts
  induction ts with
  | nil => exact fun _ h => h
  | cons t ts ih =>
    intro u hu
    refine ih _ ?_
    obtain ⟨a, u, rfl⟩ := List.exists_cons_of_ne_nil hu
    cases a <;> simp [E, val, List.replicate]

/-- Total variation of one fair step. -/
noncomputable def stp (n : ℕ) (b : Bool) : ℝ := ∑ w ∈ KS n, |2 * HH (n + 1) (w ++ [b]) - HH n w|

lemma stp_eq (n : ℕ) (b : Bool) : stp n b = 2 / 3 * tm nu n := by
  have e : tm nu n = ∫ x, |(Lty (kz n x ++ [b]) : ℝ) / Lty (kz n x) - 3 / 2| ∂nu := by
    rw [tm]; refine integral_congr_ae ?_
    filter_upwards [ae_Xs nu_mem] with x hx
    rw [tileAvg_lt n b hx, mb_symm nu_mem nu_cpl]
  rw [e, integral_kz n fun y => |(Lty (y ++ [b]) : ℝ) / Lty y - 3 / 2|, stp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hL : (0 : ℝ) < Lty w := by
    exact_mod_cast Lty_pos w (by rintro rfl; simp [mem_KS] at hw)
  have hc : (0 : ℝ) < 2 / 3 * (Lty w / (2 * 3 ^ n)) := by positivity
  rw [nu_kz hw, HH, HH, ← mul_assoc]
  conv_rhs => rw [← abs_of_pos hc, ← abs_mul]
  congr 1; rw [pow_succ]; field_simp

lemma tendsto_stp (he : Ergodic (zsh 1) nu) (b : Bool) : Tendsto (stp · b) atTop (𝓝 0) := by
  have := (tendsto_tm nu_mem he).const_mul (2 / 3)
  rw [mul_zero] at this
  exact this.congr fun n => (stp_eq n b).symm

lemma sum_KS_succ (n : ℕ) (f : List Bool → ℝ) :
    ∑ y ∈ KS (n + 1), f y = ∑ w ∈ KS n, (f (w ++ [false]) + f (w ++ [true])) := by
  have : KS (n + 1) = (KS n ×ˢ (Finset.univ : Finset Bool)).image fun p => p.1 ++ [p.2] := by
    ext y; simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, mem_KS]
    constructor
    · intro hy
      refine ⟨(y.dropLast, y.getLast (by rintro rfl; simp at hy)), by simp [hy], ?_⟩
      exact List.dropLast_append_getLast _
    · rintro ⟨p, h, rfl⟩; simp [h]
  rw [this, Finset.sum_image, Finset.sum_product]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fintype.sum_bool, add_comm]
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    have h4 := List.append_inj' h rfl
    exact Prod.ext h4.1 (List.cons.inj h4.2).1

lemma le_sum_KS_succ (n : ℕ) (b : Bool) {f : List Bool → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∑ w ∈ KS n, f (w ++ [b]) ≤ ∑ y ∈ KS (n + 1), f y := by
  rw [sum_KS_succ]
  refine Finset.sum_le_sum fun w _ => ?_
  cases b
  · linarith [hf (w ++ [true])]
  · linarith [hf (w ++ [false])]

/-- **Step 5, fair endings.** Under an ergodic `ν` the last three phases are asymptotically uniform
given the older symbols. -/
theorem tendsto_three (he : Ergodic (zsh 1) nu) (v : V3) :
    Tendsto (fun m => ∑ w ∈ KS m, |HH (m + 3) (w ++ l3 v) - HH m w / 8|) atTop (𝓝 0) := by
  obtain ⟨a, b, c⟩ := v
  have h1 := (tendsto_stp he a).div_const 8
  have h2 := ((tendsto_stp he b).comp (tendsto_add_atTop_nat 1)).div_const 4
  have h3 := ((tendsto_stp he c).comp (tendsto_add_atTop_nat 2)).div_const 2
  have h := (h1.add h2).add h3
  simp only [zero_div, add_zero] at h
  refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun m => ?_) h
  have k3 : ∑ w ∈ KS m, |2 * HH (m + 2 + 1) (w ++ [a] ++ [b] ++ [c]) - HH (m + 2) (w ++ [a] ++ [b])|
      ≤ stp (m + 2) c :=
    (le_sum_KS_succ m a (f := fun y => |2 * HH (m + 2 + 1) (y ++ [b] ++ [c]) - HH (m + 2) (y ++ [b])|)
      fun _ => abs_nonneg _).trans
      (le_sum_KS_succ (m + 1) b (f := fun y => |2 * HH (m + 2 + 1) (y ++ [c]) - HH (m + 2) y|)
        fun _ => abs_nonneg _)
  have k2 : ∑ w ∈ KS m, |2 * HH (m + 1 + 1) (w ++ [a] ++ [b]) - HH (m + 1) (w ++ [a])|
      ≤ stp (m + 1) b :=
    le_sum_KS_succ m a (f := fun y => |2 * HH (m + 1 + 1) (y ++ [b]) - HH (m + 1) y|)
      fun _ => abs_nonneg _
  have k1 : ∑ w ∈ KS m, |2 * HH (m + 1) (w ++ [a]) - HH m w| = stp m a := rfl
  calc _ ≤ ∑ w ∈ KS m, (|2 * HH (m + 1) (w ++ [a]) - HH m w| / 8 +
        |2 * HH (m + 1 + 1) (w ++ [a] ++ [b]) - HH (m + 1) (w ++ [a])| / 4 +
        |2 * HH (m + 2 + 1) (w ++ [a] ++ [b] ++ [c]) - HH (m + 2) (w ++ [a] ++ [b])| / 2) := by
        refine Finset.sum_le_sum fun w _ => ?_
        have e : w ++ l3 (a, b, c) = w ++ [a] ++ [b] ++ [c] := by simp [l3]
        rw [e]
        have a1 := abs_le.mp (le_refl |2 * HH (m + 1) (w ++ [a]) - HH m w|)
        have a2 := abs_le.mp (le_refl |2 * HH (m + 1 + 1) (w ++ [a] ++ [b]) - HH (m + 1) (w ++ [a])|)
        have a3 := abs_le.mp (le_refl
          |2 * HH (m + 2 + 1) (w ++ [a] ++ [b] ++ [c]) - HH (m + 2) (w ++ [a] ++ [b])|)
        change |HH (m + 2 + 1) (w ++ [a] ++ [b] ++ [c]) - HH m w / 8| ≤ _
        change _ ∧ 2 * HH (m + 2) (w ++ [a] ++ [b]) - HH (m + 1) (w ++ [a]) ≤ _ at a2
        rw [abs_le]
        have a2' : -|2 * HH (m + 1 + 1) (w ++ [a] ++ [b]) - HH (m + 1) (w ++ [a])| ≤
          2 * HH (m + 2) (w ++ [a] ++ [b]) - HH (m + 1) (w ++ [a]) := a2.1
        constructor <;> linarith [a1.1, a1.2, a2.2, a3.1, a3.2]
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
          ← Finset.sum_div, k1]
        simp only [Function.comp]; linarith

/-! ### Forgetting the lower key -/

/-- **Tile averages converge in `L¹`** for an ergodic law. -/
theorem tendsto_tavg (hμ : μ ∈ MX) (he : Ergodic (zsh 1) μ) {φ : (ℤ → Bool) → ℝ}
    (hφ : Measurable φ) (h01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    Tendsto (fun m => ∫ x, |tileAvg m φ x - ∫ y, φ y ∂μ| ∂μ) atTop (𝓝 0) := by
  have := MX.prob hμ
  have hi : Integrable φ μ := Integrable.of_bound hφ.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h01 x).1]; exact (h01 x).2)
  set I := ∫ y, φ y ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => (h01 x).1
  have hI1 : I ≤ 1 := by
    have := integral_mono hi (integrable_const (1 : ℝ)) fun x => (h01 x).2
    simpa using this
  set a : (ℤ → Bool) → ℝ := fun x => φ x - I with ha
  have ham : Measurable a := hφ.sub_const _
  have ha1 : ∀ x, |a x| ≤ 1 := fun x => by
    have := h01 x; rw [abs_le]; constructor <;> simp only [ha] <;> linarith
  have hLp : MemLp a 2 μ := MemLp.of_bound ham.aestronglyMeasurable 1 (ae_of_all _ ha1)
  have ha0 : ∫ x, a x ∂μ = 0 := by rw [integral_sub hi (integrable_const _)]; simp [hI]
  set T : ℕ → ℝ := fun m => ∫ x, |tileAvg m φ x - I| ∂μ
  have hF := he.tendsto_integral_abs_birkhoffAverage_sub hLp
  rw [ha0] at hF; simp only [sub_zero] at hF
  have hBm : ∀ K, Measurable (birkhoffAverage ℝ (zsh 1) a K) := fun K => by
    have : birkhoffAverage ℝ (zsh 1) a K =
        fun y => (K : ℝ)⁻¹ * ∑ i ∈ Finset.range K, a (zsh i y) := by
      funext y; simp only [birkhoffAverage, birkhoffSum, zsh_one_iterate, smul_eq_mul]
    rw [this]
    exact (Finset.measurable_fun_sum _ fun i _ => ham.comp (measurable_zsh _)).const_mul _
  have hB1 : ∀ K y, |birkhoffAverage ℝ (zsh 1) a K y| ≤ 1 := fun K y => by
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · rw [inv_mul_le_iff₀ (by exact_mod_cast hK), mul_one]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact (Finset.sum_le_sum fun i _ => ha1 _).trans (by simp)
  -- the bound for fixed `K` and `R`
  have key : ∀ m K R : ℕ, 0 < K → 0 < R → T m ≤
      ∫ x, |birkhoffAverage ℝ (zsh 1) a K x| ∂μ + 2 * K / R + μ.real (Short m R) := by
    intro m K R hK hR
    have hR' : (0 : ℝ) < R := by exact_mod_cast hR
    have hψ : Measurable fun y => |birkhoffAverage ℝ (zsh 1) a K y| :=
      continuous_abs.measurable.comp (hBm K)
    have hψ1 : ∀ y, |(|birkhoffAverage ℝ (zsh 1) a K y|)| ≤ 1 := fun y => by
      rw [abs_abs]; exact hB1 K y
    have mt := integral_tileAvg_mul hμ m hψ (g := fun _ => 1) measurable_const hψ1
      (N := 1) (by simp) (fun _ _ _ _ _ => rfl)
    simp only [mul_one] at mt
    have i1 : Integrable (tileAvg m fun y => |birkhoffAverage ℝ (zsh 1) a K y|) μ :=
      Integrable.of_bound (measurable_tileAvg m hψ).aestronglyMeasurable 1
        (by filter_upwards [ae_Xs hμ] with x hx using tileAvg_abs_le m hψ1 hx)
    have i3 : Integrable ((Short m R).indicator fun _ => (1 : ℝ)) μ :=
      (integrable_const _).indicator (measurableSet_Short m R)
    have i0 : Integrable (fun x => |tileAvg m φ x - I|) μ :=
      Integrable.of_bound (continuous_abs.measurable.comp
        ((measurable_tileAvg m hφ).sub_const _)).aestronglyMeasurable 1
        (by
          filter_upwards [ae_Xs hμ] with x hx
          rw [Real.norm_eq_abs, abs_abs, ← tileAvg_sub_const m φ _ hx]
          exact tileAvg_abs_le m ha1 hx)
    calc T m ≤ ∫ x, (tileAvg m (fun y => |birkhoffAverage ℝ (zsh 1) a K y|) x + 2 * K / R +
          (Short m R).indicator (fun _ => (1 : ℝ)) x) ∂μ := by
          refine integral_mono_ae i0 ((i1.add (integrable_const _)).add i3) ?_
          filter_upwards [ae_Xs hμ] with x hx
          have h0 : 0 ≤ tileAvg m (fun y => |birkhoffAverage ℝ (zsh 1) a K y|) x :=
            div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (ln_pos m hx).le
          change |tileAvg m φ x - I| ≤ _
          rw [← tileAvg_sub_const m φ _ hx]
          by_cases hs : x ∈ Short m R
          · rw [indicator_of_mem hs]
            have := tileAvg_abs_le m ha1 hx
            have : (0 : ℝ) ≤ 2 * K / R := by positivity
            linarith
          · rw [indicator_of_notMem hs, add_zero]
            refine (tileAvg_birkhoff m ha1 hx hK).trans (add_le_add_right ?_ _)
            refine div_le_div_of_nonneg_left (by positivity) hR' ?_
            simp only [Short, mem_ofPred_eq, not_or, not_lt] at hs
            unfold ln; exact_mod_cast (by omega : (R : ℤ) ≤ th m x - tl m x)
      _ = _ := by
          rw [integral_add (f := fun x => tileAvg m (fun y => |birkhoffAverage ℝ (zsh 1) a K y|) x +
              2 * K / R) (i1.add (integrable_const _)) i3, integral_add i1 (integrable_const _),
            mt, integral_indicator (measurableSet_Short m R)]
          simp
  have h0 : ∀ m, 0 ≤ T m := fun m => integral_nonneg fun _ => abs_nonneg _
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK, hK0⟩ := ((hF.eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity)).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨R, hR⟩ := exists_nat_gt (2 * K / (ε / 3))
  have hR0 : (0 : ℝ) < R := lt_of_le_of_lt (by positivity) hR
  have hR1 : 2 * K / (R : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ (by positivity)] at hR; rw [div_lt_iff₀ hR0]; linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_short hμ R).eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity))
  refine ⟨M, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 m)]
  have := key m K R hK0 (by exact_mod_cast hR0)
  have := hM m hm
  linarith

/-- The tables of the lower key factor, in `L¹`. -/
lemma tab_factor (hμ : μ ∈ MX) (h : ℕ) (y : List Bool) (m : ℕ) :
    ∑ u, ∑ v, |tab μ h y m u v - μ.real {x | kz h x = y} * μ.real {x | (uu m x, vv m x) = (u, v)}| ≤
      ∫ x, |tileAvg (m + 3) ({x | kz h x = y}.indicator fun _ => 1) x -
        ∫ z, {x | kz h x = y}.indicator (fun _ => (1 : ℝ)) z ∂μ| ∂μ := by
  have := MX.prob hμ
  have hSm := measurableSet_kz_eq h y
  set φ : (ℤ → Bool) → ℝ := {x | kz h x = y}.indicator fun _ => 1 with hφ
  have hφm : Measurable φ := measurable_const.indicator hSm
  have hφ1 : ∀ x, |φ x| ≤ 1 := fun x => by
    simp only [hφ, indicator]; split_ifs <;> simp
  have hI : ∫ z, φ z ∂μ = μ.real {x | kz h x = y} := by
    rw [hφ, integral_indicator hSm, setIntegral_const]; simp
  rw [hI]
  set p := μ.real {x | kz h x = y}
  let g : (Fin m → Bool) × V3 → (ℤ → Bool) → ℝ :=
    fun q => {x | (uu m x, vv m x) = q}.indicator fun _ => 1
  have hgS : ∀ q, MeasurableSet {x : ℤ → Bool | (uu m x, vv m x) = q} := fun q =>
    measurable_uv m (measurableSet_singleton q)
  have hgm : ∀ q, Measurable (g q) := fun q => measurable_const.indicator (hgS q)
  have hg1 : ∀ q x, |g q x| ≤ 1 := fun q x => by
    simp only [g, indicator]; split_ifs <;> simp
  have hg0 : ∀ q x, 0 ≤ g q x := fun q x => by
    simp only [g, indicator]; split_ifs <;> simp
  have hgt : ∀ q, ∀ x ∈ Xs, ∀ z, tl (m + 3) x ≤ z → z < th (m + 3) x → g q (zsh z x) = g q x := by
    intro q x hx z h1 h2
    have hk := kz_zsh (m + 3) hx ⟨h1, h2⟩
    have hp : ps (m + 3) (zsh z x) = ps (m + 3) x := (List.cons.inj hk).2
    have : (uu m (zsh z x), vv m (zsh z x)) = q ↔ (uu m x, vv m x) = q := by
      obtain ⟨u, v⟩ := q
      have e : ∀ x' : ℤ → Bool, (uu m x', vv m x') = (u, v) ↔ ps (m + 3) x' = List.ofFn u ++ l3 v :=
        fun x' => by rw [uv_iff]; exact Prod.mk_inj
      rw [e, e, hp]
    simp only [g, indicator, Set.mem_ofPred_eq]
    by_cases hq : (uu m x, vv m x) = q
    · rw [ite_eq_left (this.mpr hq), ite_eq_left hq]
    · rw [ite_eq_right (fun h => hq (this.mp h)), ite_eq_right hq]
  have iT : Integrable (tileAvg (m + 3) φ) μ :=
    Integrable.of_bound (measurable_tileAvg _ hφm).aestronglyMeasurable 1
      (by filter_upwards [ae_Xs hμ] with x hx using tileAvg_abs_le _ hφ1 hx)
  have iD : Integrable (fun x => |tileAvg (m + 3) φ x - p|) μ :=
    (iT.sub (integrable_const p)).abs
  have iG : ∀ q, Integrable (g q) μ := fun q => (integrable_const _).indicator (hgS q)
  have iDg : ∀ q, Integrable (fun x => |tileAvg (m + 3) φ x - p| * g q x) μ := fun q =>
    iD.mul_bdd (hgm q).aestronglyMeasurable (ae_of_all _ (hg1 q))
  have iTg : ∀ q, Integrable (fun x => tileAvg (m + 3) φ x * g q x) μ := fun q =>
    iT.mul_bdd (hgm q).aestronglyMeasurable (ae_of_all _ (hg1 q))
  have one : ∀ q : (Fin m → Bool) × V3,
      |tab μ h y m q.1 q.2 - p * μ.real {x | (uu m x, vv m x) = q}| ≤
        ∫ x, |tileAvg (m + 3) φ x - p| * g q x ∂μ := fun q => by
    have e1 : tab μ h y m q.1 q.2 = ∫ x, tileAvg (m + 3) φ x * g q x ∂μ := by
      rw [integral_tileAvg_mul hμ (m + 3) hφm (hgm q) hφ1 (hg1 q) (hgt q), tab, cell_eq]
      have : (fun x => φ x * g q x) =
          ({x | kz h x = y} ∩ {x | (uu m x, vv m x) = (q.1, q.2)}).indicator fun _ => 1 := by
        funext x; simp only [hφ, g, indicator, mem_inter_iff, Set.mem_ofPred_eq, Prod.mk.eta]
        split_ifs <;> simp_all
      rw [this, integral_indicator (hSm.inter (hgS _)), setIntegral_const]; simp
    have e2 : p * μ.real {x | (uu m x, vv m x) = q} = ∫ x, p * g q x ∂μ := by
      rw [integral_const_mul, integral_indicator (hgS q), setIntegral_const]; simp
    rw [e1, e2, ← integral_sub (iTg q) ((iG q).const_mul p)]
    refine (abs_integral_le_integral_abs).trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_)))
    change |tileAvg (m + 3) φ x * g q x - p * g q x| = _
    rw [← sub_mul, abs_mul, abs_of_nonneg (hg0 q x)]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  refine (Finset.sum_le_sum fun q _ => one q).trans (le_of_eq ?_)
  rw [← integral_finsetSum _ fun q _ => iDg q]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ∑ q, |tileAvg (m + 3) φ x - p| * g q x = _
  rw [← Finset.mul_sum]
  have : ∑ q, g q x = 1 := by
    rw [Finset.sum_eq_single (uu m x, vv m x)]
    · simp [g]
    · intro q _ hq; simp only [g]; rw [indicator_of_notMem]; exact fun h => hq h.symm
    · simp
  rw [this, mul_one]

/-! ### The limit under `ν` -/

lemma nu_uv (m : ℕ) (u : Fin m → Bool) (v : V3) :
    nu.real {x | (uu m x, vv m x) = (u, v)} =
      ∑ s : Bool, HH (m + 3) (s :: List.ofFn u ++ l3 v) := by
  have h := sum_kz (μ := nu) (m + 3) {x | (uu m x, vv m x) = (u, v)}
  rw [← h]
  have hsub : (Finset.univ : Finset Bool).image (fun s => s :: List.ofFn u ++ l3 v) ⊆ KS (m + 3) := by
    intro y hy; obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hy
    rw [mem_KS]; simp [l3]
  rw [← Finset.sum_subset hsub, Finset.sum_image]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [← nu_kz (hsub (Finset.mem_image_of_mem _ (Finset.mem_univ s)))]
    congr 1; ext x
    simp only [mem_inter_iff, Set.mem_ofPred_eq, Prod.mk.injEq, ← uv_iff]
    refine and_iff_right_of_imp fun h => ?_
    exact (List.cons.inj h).2
  · intro s _ t _ h; exact (List.cons.inj h).1
  · intro y _ hy
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff]; left
    refine measure_mono_null (t := ∅) (fun x hx => hy ?_) measure_empty
    have h1 : (uu m x, vv m x) = (u, v) := hx.1
    have h2 : kz (m + 3) x = y := hx.2
    rw [← h2, kz_eq, (Prod.mk.inj h1).1, (Prod.mk.inj h1).2]
    exact Finset.mem_image_of_mem (fun s => s :: List.ofFn u ++ l3 v) (Finset.mem_univ _)

lemma sum_KS_cons (m : ℕ) (f : List Bool → ℝ) :
    ∑ w ∈ KS m, f w = ∑ u : Fin m → Bool, ∑ s : Bool, f (s :: List.ofFn u) := by
  rw [KS, Finset.sum_image fun _ _ _ _ h => List.ofFn_injective h, Finset.sum_comm,
    ← Finset.sum_product', Finset.univ_product_univ]
  refine (Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) _ _ fun p => ?_).symm
  simp [Fin.consEquiv]

lemma sum_HH (m : ℕ) : ∑ w ∈ KS m, HH m w = 1 := by
  have h := sum_kz (μ := nu) m univ
  simp only [univ_inter, probReal_univ] at h
  rw [← h]; exact Finset.sum_congr rfl fun w hw => (nu_kz hw).symm

/-- **Step 5.** If `ν` is ergodic, `F_{ν,n}(y) → H_h(y)/2`. -/
theorem tendsto_FF_nu (he : Ergodic (zsh 1) nu) (h : ℕ) (y : List Bool) :
    Tendsto (FF nu h y) atTop (𝓝 (nu.real {x | kz h x = y} / 2)) := by
  set p := nu.real {x | kz h x = y}
  have hp0 : 0 ≤ p := measureReal_nonneg
  have t1 := (tendsto_tavg nu_mem he (φ := {x | kz h x = y}.indicator fun _ => 1)
    (measurable_const.indicator (measurableSet_kz_eq h y)) fun x => by
      simp only [indicator]; split_ifs <;> simp).comp (tendsto_add_atTop_nat 3)
  have t2 := (tendsto_finsetSum (Finset.univ : Finset V3) fun v _ => tendsto_three he v).const_mul p
  have t := t1.add t2
  simp only [Finset.sum_const_zero, mul_zero, add_zero] at t
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) t
  -- the fair table
  let q : (Fin m → Bool) → ℝ := fun u => ∑ s : Bool, HH m (s :: List.ofFn u)
  have hq : ∑ u, q u = 1 := by rw [← sum_HH m, sum_KS_cons]
  have e : p / 2 = ∑ u, min4 fun _ => p * (q u / 8) := by
    simp only [min4_const]; rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, hq]; ring
  rw [Real.dist_eq, FF, e, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun u _ => abs_min4_sub_le _ _).trans ?_
  have s1 := tab_factor nu_mem h y m
  have s2 : ∑ u, ∑ v, |p * nu.real {x | (uu m x, vv m x) = (u, v)} - p * (q u / 8)| ≤
      p * ∑ v, ∑ w ∈ KS m, |HH (m + 3) (w ++ l3 v) - HH m w / 8| := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [sum_KS_cons, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg hp0, nu_uv]
    refine mul_le_mul_of_nonneg_left ?_ hp0
    simp only [q]
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  refine le_trans ?_ (add_le_add s1 s2)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => abs_sub_le _ _ _

end FG
end Kol
