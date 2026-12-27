/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FGBias
import KolakoskiCore.FGGen
import Foundations.Dynamics.Ergodic.Decomposition

/-!
# The foundations of `four-guess-dichotomy` (§1) in the note's own terms

The proofs of the theorems use invariant sets. Here §1 is stated with ergodic components and locks.

* `Rec.mono`, `ae_of_rec`, `rec_collar`: records increase, determine the point, and are read from a
  finite collar (**Lemma 1.1(b)**; the bound `(3/4)^n` is `Aset_le`, `short_le`);
* `base_mp`, `base_ergodic`: the first-return map to the run starts (**Lemma 1.2(b)**, base system);
* `palm_ergodic`, `palm_decomp`, `palm_components`: the derivative of an ergodic law is ergodic, and
  the derivative of a mixture is the mixture of the derivatives, with weights `ξ(B)/μ(B)`; this is
  the ergodic decomposition (**Lemma 1.2(b)**);
* `Locked`, `lemma1_3a`, `lemma1_3b`, `lemma1_3`: the lock dictionary (**Lemma 1.3**);
* `lemma1_4`: no locked-free-free (**Lemma 1.4**), and `locked_after`;
* `lemma1_5`: an ergodic law with all derivatives complement-invariant is `ν` (**Lemma 1.5**);
* `sym_iff_components`: `Sym μ` says that almost every ergodic component is complement-invariant;
* `corollary1_7` (**Corollary 1.7**).
-/

namespace Kol
namespace FG

open TT TZ Set MeasureTheory Filter Topology ProbabilityTheory
open OM (cpl cpl_cpl Dz_cpl)
open MeasurableSpace (invariants invariants_le)
open scoped ENNReal

variable {μ ξ : Measure (ℤ → Bool)} {A E : Set (ℤ → Bool)}

/-! ### Records -/

/-- `x` and `y` have the same `n`-record: the same key, and the same offset in the tile. -/
def Rec (n : ℕ) (x y : ℤ → Bool) : Prop := kz n x = kz n y ∧ tl n x = tl n y

lemma rs_agree {x y : ℤ → Bool} (hx : NoTri x) (hy : NoTri y) (h0 : IsRS x 0) (h0' : IsRS y 0)
    {L : ℤ} (h : ∀ z, 0 ≤ z → z ≤ L → x z = y z) (k : ℕ) (hk : rs x k ≤ L) : rs y k = rs x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := rs_lt_succ hx h0 k
    have h2 := rs_nonneg hx h0 k
    push_cast at hk ⊢
    have e := ih (by omega)
    rw [rs_succ_eq hx h0, rs_succ_eq hy h0', e]
    have : Dz y k = Dz x k := by
      simp only [Dz, e]; rw [h _ h2 (by omega), h _ (by omega) (by omega)]
    rw [this]

lemma tl_antitone {x : ℤ → Bool} (hx : x ∈ Xs) : Antitone fun n => tl n x :=
  antitone_nat_of_succ_le fun m => (tile_mono m hx).1

/-- Equal `(n+1)`-records give equal `n`-records of the derivatives. -/
lemma Rec.DD {n : ℕ} {x y : ℤ → Bool} (hx : x ∈ Xs) (hy : y ∈ Xs) (h : Rec (n + 1) x y) :
    Rec n (TZ.DD x) (TZ.DD y) ∧ st x = st y ∧
      ∀ c, tl n (TZ.DD x) ≤ c → c ≤ 0 → rs (hd x) c = rs (hd y) c := by
  have hNx := noTri_of_mem_Xs hx
  have hNy := noTri_of_mem_Xs hy
  have hw := fun z h1 h2 => same_tile (n + 1) hx hy h.1 h.2 (z := z) h1 h2
  have hp := tl_nonpos_th_pos (n + 1) hx
  have ha := tl_nonpos n (DD_mem_Xs hx)
  have hb := tl_nonpos n (DD_mem_Xs hy)
  have mx := strictMono_rs (noTri_hd hNx) (isRS_hd hNx)
  have my := strictMono_rs (noTri_hd hNy) (isRS_hd hNy)
  set a := tl n (TZ.DD x) with ha'
  set b := tl n (TZ.DD y) with hb'
  have e1 : tl (n + 1) x = st x + rs (hd x) a := rfl
  have e2 : tl (n + 1) y = st y + rs (hd y) b := rfl
  have e3 := h.2
  have r1 : rs (hd x) a ≤ 0 := by have := mx.monotone ha; rwa [rs_zero] at this
  have r2 : rs (hd y) b ≤ 0 := by have := my.monotone hb; rwa [rs_zero] at this
  have hst : st x = st y := by
    by_cases ht : tl (n + 1) x = 0
    · have : st x ≤ 0 := by rcases st_cases x with h | h <;> omega
      have : st y ≤ 0 := by rcases st_cases y with h | h <;> omega
      omega
    · unfold st; rw [hw (-1) (by omega) (by omega), hw 0 (by omega) (by omega)]
  set T := rs (hd x) a with hT
  have hT' : rs (hd y) b = T := by omega
  have hag : ∀ z, 0 ≤ z → z ≤ -T → zsh T (hd x) z = zsh T (hd y) z := fun z h1 h2 => by
    have : st x ≤ 0 := by rcases st_cases x with h | h <;> omega
    simp only [hd, zsh_apply]; rw [← hst]; exact hw _ (by omega) (by omega)
  have key : ∀ k : ℕ, rs (hd x) (a + k) ≤ 0 → rs (hd y) (b + k) = rs (hd x) (a + k) := fun k hk => by
    have s1 := rs_shift (noTri_hd hNx) (isRS_hd hNx) a k
    have s2 := rs_shift (noTri_hd hNy) (isRS_hd hNy) b k
    rw [← hT] at s1
    rw [hT'] at s2
    have := rs_agree ((noTri_hd hNx).zsh T) ((noTri_hd hNy).zsh T)
      (isRS_zsh.mpr (by rw [zero_add]; exact isRS_rs (noTri_hd hNx) (isRS_hd hNx) a))
      (isRS_zsh.mpr (by rw [zero_add, ← hT']; exact isRS_rs (noTri_hd hNy) (isRS_hd hNy) b))
      hag k (by omega)
    omega
  have hab : b = a := by
    have := key (-a).toNat (by rw [show a + ((-a).toNat : ℤ) = 0 by omega, rs_zero])
    rw [show a + ((-a).toNat : ℤ) = 0 by omega, rs_zero, ← rs_zero (hd y)] at this
    have := my.injective this
    omega
  have hk : kz n (TZ.DD x) ++ [ph (n + 1) x] = kz n (TZ.DD y) ++ [ph (n + 1) y] := h.1
  refine ⟨⟨(List.append_inj' hk rfl).1, hab.symm⟩, hst, fun c h1 h2 => ?_⟩
  have := key (c - a).toNat (by
    rw [show a + ((c - a).toNat : ℤ) = c by omega, ← rs_zero (hd x)]; exact mx.monotone h2)
  rw [hab, show a + ((c - a).toNat : ℤ) = c by omega] at this
  exact this.symm

/-- **Lemma 1.1(b), records increase**: the `n`-record determines all younger records. -/
theorem Rec.mono {m n : ℕ} (hmn : m ≤ n) {x y : ℤ → Bool} (hx : x ∈ Xs) (hy : y ∈ Xs)
    (h : Rec n x y) : Rec m x y := by
  induction m generalizing n x y with
  | zero =>
    have := tl_nonpos_th_pos n hx
    exact ⟨by rw [kz_zero, kz_zero, same_tile n hx hy h.1 h.2 this.1 this.2], rfl⟩
  | succ m ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨h1, h2, h3⟩ := h.DD hx hy
    have h4 := ih (by omega) (DD_mem_Xs hx) (DD_mem_Xs hy) h1
    have ht : tl (m + 1) x = tl (m + 1) y := by
      change st x + rs (hd x) _ = st y + rs (hd y) _
      rw [h2, ← h4.2, h3 _ (tl_antitone (DD_mem_Xs hx) (by omega)) (tl_nonpos m (DD_mem_Xs hx))]
    refine ⟨?_, ht⟩
    have : tl (n + 1) x ≤ tl (m + 1) x := tl_antitone hx hmn
    have h5 := tl_nonpos (m + 1) hx
    have h6 := th_pos (n + 1) hx
    rw [kz_succ, kz_succ, h4.1, ph, ph, ← ht, same_tile (n + 1) hx hy h.1 h.2 this (by omega)]

/-- **Lemma 1.1(b)**: almost surely the records determine the point. -/
theorem ae_of_rec (hμ : μ ∈ MX) : ∀ᵐ x ∂μ, ∀ y ∈ Xs, (∀ n, Rec n x y) → y = x := by
  filter_upwards [ae_exhaust hμ, ae_Xs hμ] with x h hx y hy hr
  funext z
  obtain ⟨m, h1, h2⟩ := h (z.natAbs + 1)
  have a1 := le_abs_self z
  have a2 := neg_abs_le z
  exact (same_tile m hx hy (hr m).1 (hr m).2 (by push_cast at h1; omega)
    (by push_cast at h2; omega)).symm

/-- **Lemma 1.1(b)**: the `n`-record is read from a finite collar. -/
theorem rec_collar (n : ℕ) : ∃ R : ℕ, ∀ x y : ℤ → Bool, (∀ z : ℤ, |z| < R → x z = y z) →
    Rec n x y := by
  have h1 : ∀ x : ℤ → Bool, ∃ R : ℕ, ∀ y : ℤ → Bool, (∀ z : ℤ, |z| < R → x z = y z) →
      Rec n x y := fun x => by
    have ho : IsOpen ({y : ℤ → Bool | kz n y = kz n x} ∩ tl n ⁻¹' {tl n x}) :=
      (isClopen_kz n _).isOpen.inter ((isOpen_discrete _).preimage (continuous_tl n))
    obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.mp ho x ⟨rfl, rfl⟩
    refine ⟨I.sup Int.natAbs + 1, fun y hy => ?_⟩
    have : y ∈ (I : Set ℤ).pi u := fun i hi => by
      have h2 : i.natAbs ≤ I.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hi
      have h3 : |i| < ((I.sup Int.natAbs + 1 : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast Nat.lt_succ_of_le h2
      rw [← hy i h3]; exact (hu i hi).2
    exact ⟨(hI this).1.symm, (hI this).2.symm⟩
  choose R hR using h1
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun x : ℤ → Bool => {y | ∀ z : ℤ, |z| < R x → x z = y z}) (fun x _ => by
      have : {y : ℤ → Bool | ∀ z : ℤ, |z| < R x → x z = y z} =
          (Set.Ioo (-(R x : ℤ)) (R x)).pi fun z => {x z} := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_pi, mem_Ioo, mem_singleton_iff, abs_lt]
        exact forall₂_congr fun _ _ => eq_comm
      rw [this]
      exact set_pi_mem_nhds (Set.finite_Ioo _ _) fun i _ => (isOpen_discrete _).mem_nhds rfl)
  refine ⟨t.sup R, fun x y h => ?_⟩
  obtain ⟨x0, h0, hx0⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  have hle : R x0 ≤ t.sup R := Finset.le_sup h0
  have a := hR x0 x hx0
  have b := hR x0 y fun z hz => (hx0 z hz).trans (h z (by omega))
  exact ⟨a.1.symm.trans b.1, a.2.symm.trans b.2⟩

/-! ### Ergodic laws -/

lemma erg_or (he : Ergodic (zsh 1) ξ) (hA : Inv A) : ξ A = 0 ∨ ξ Aᶜ = 0 :=
  he.toPreErgodic.measure_self_or_compl_eq_zero hA.1.nullMeasurableSet (by rw [hA.2])

lemma erg_mk {α : Type*} [MeasurableSpace α] {m : Measure α} {f : α → α}
    (hf : MeasurePreserving f m m)
    (h : ∀ S, MeasurableSet S → f ⁻¹' S = S → m S = 0 ∨ m Sᶜ = 0) : Ergodic f m := by
  refine .of_preimage_eq hf fun S hS hfS => ?_
  rw [Filter.eventuallyEmptyOrUniv_iff']
  rcases h S hS hfS with h | h
  · exact .inl (ae_eq_empty.2 h)
  · exact .inr (ae_eq_univ.2 h)

/-- **Lemma 1.2(b)**: the derivative of an ergodic law is ergodic. -/
theorem palm_ergodic (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) : Ergodic (zsh 1) (Palm ξ) := by
  refine erg_mk (MX.palm_mem hξ).2.1 fun S hS hfS => ?_
  have hI : Inv S := ⟨hS, hfS⟩
  rw [palm_pull hξ hI, palm_pull hξ hI.compl]
  rcases erg_or he hI.pull with h | h
  · exact .inl h
  · exact .inr (measure_mono_null (t := (pull S)ᶜ) (fun x hx hx' => hx.2 hx'.2) h)

/-! ### The base system -/

/-- The first-return map to the run starts. -/
def fr (x : ℤ → Bool) : ℤ → Bool := zsh (val (Dz x 0)) x

/-- The base measure. -/
noncomputable def mB (μ : Measure (ℤ → Bool)) : Measure (ℤ → Bool) := (μ Bs)⁻¹ • μ.restrict Bs

lemma palm_eq_map (μ : Measure (ℤ → Bool)) : Palm μ = (mB μ).map Dz := by
  rw [Palm, mB, Measure.map_smul]
  exact measurable_Dz.aemeasurable

lemma mB_apply (μ : Measure (ℤ → Bool)) (S : Set (ℤ → Bool)) :
    mB μ S = (μ Bs)⁻¹ * μ (S ∩ Bs) := by
  rw [mB, smul_apply, Measure.restrict_apply' measurableSet_Bs, smul_eq_mul]

lemma fr_eq (x : ℤ → Bool) : fr x = if x 0 = x 1 then zsh 2 x else zsh 1 x := by
  unfold fr Dz
  by_cases h : x 0 = x 1 <;> simp [h, val]

lemma measurable_fr : Measurable fr := by
  have : fr = fun x => if x 0 = x 1 then zsh 2 x else zsh 1 x := funext fr_eq
  rw [this]
  exact Measurable.ite (measurableSet_two (· = ·) 0 1) (measurable_zsh 2) (measurable_zsh 1)

/-- The return map sends run starts to run starts and flips the letter; on the derivative it is the
shift. -/
lemma fr_spec {x : ℤ → Bool} {c : Bool} (hx : x ∈ Q c) :
    fr x ∈ Q (!c) ∧ Dz (fr x) = zsh 1 (Dz x) := next_mem_Q hx

/-- **The base measure is invariant under the return map.** -/
theorem base_mp (hμ : μ ∈ MX) : MeasurePreserving fr (mB μ) (mB μ) := by
  refine ⟨measurable_fr, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply measurable_fr hS, mB_apply, mB_apply]
  congr 1
  have hP : MeasurableSet {x : ℤ → Bool | x 0 = x 1} := measurableSet_two (· = ·) 0 1
  have hP' : MeasurableSet {x : ℤ → Bool | x (-2) = x (-1)} := measurableSet_two (· = ·) (-2) (-1)
  rw [← measure_inter_add_sdiff _ hP, ← measure_inter_add_sdiff (S ∩ Bs) hP',
    ← (mp_zsh hμ 2).measure_preimage ((hS.inter measurableSet_Bs).inter hP').nullMeasurableSet,
    ← (mp_zsh hμ 1).measure_preimage ((hS.inter measurableSet_Bs).diff hP').nullMeasurableSet]
  congr 1
  · refine measure_congr ?_
    filter_upwards [ae_Xs hμ] with x hx
    have hN := noTri_of_mem_Xs hx
    have n1 := hN (-1)
    have n2 := hN 0
    norm_num at n1 n2
    change ((fr x ∈ S ∧ x (-1) ≠ x 0) ∧ x 0 = x 1) ↔
      ((zsh 2 x ∈ S ∧ x (-1 + 2) ≠ x (0 + 2)) ∧ x (-2 + 2) = x (-1 + 2))
    simp only [show (-1 + 2 : ℤ) = 1 by norm_num, show (0 + 2 : ℤ) = 2 by norm_num,
      show (-2 + 2 : ℤ) = 0 by norm_num]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; rw [fr_eq, ite_eq_left c] at a; exact ⟨⟨a, n2 c⟩, c⟩
    · rintro ⟨⟨a, b⟩, c⟩
      rw [fr_eq, ite_eq_left c]; exact ⟨⟨a, fun h => n1 h c⟩, c⟩
  · refine congrArg _ ?_
    ext x
    change ((fr x ∈ S ∧ x (-1) ≠ x 0) ∧ ¬ x 0 = x 1) ↔
      ((zsh 1 x ∈ S ∧ x (-1 + 1) ≠ x (0 + 1)) ∧ ¬ x (-2 + 1) = x (-1 + 1))
    norm_num
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; rw [fr_eq, ite_eq_right c] at a; exact ⟨⟨a, c⟩, b⟩
    · rintro ⟨⟨a, b⟩, c⟩; rw [fr_eq, ite_eq_right b]; exact ⟨⟨a, c⟩, b⟩

lemma hd_step {x : ℤ → Bool} (hx : x ∈ Xs) :
    hd (zsh 1 x) = hd x ∨ hd (zsh 1 x) = fr (hd x) := by
  have n1 := noTri_of_mem_Xs hx (-1)
  norm_num at n1
  have e1 : hd (zsh 1 x) = if x 0 = x 1 then x else zsh 1 x := by
    have : st (zsh 1 x) = if x 0 = x 1 then -1 else 0 := by simp [st]
    rw [hd, this]
    split_ifs
    · rw [zsh_zsh]; funext z; simp
    · funext z; simp
  have e2 : hd x = if x (-1) = x 0 then zsh (-1) x else x := by
    rw [hd, st]; split_ifs
    · rfl
    · funext z; simp
  rw [e1, e2]
  by_cases h1 : x 0 = x 1
  · have h2 : ¬ x (-1) = x 0 := fun h => n1 h h1
    left; simp [h1]; exact fun h => absurd (h.trans h1.symm) h2
  · right
    by_cases h2 : x (-1) = x 0
    · rw [ite_eq_right h1, ite_eq_left h2, fr_eq]
      have : zsh (-1) x 0 = zsh (-1) x 1 := by simpa using h2
      rw [ite_eq_left this, zsh_zsh]; norm_num
    · rw [ite_eq_right h1, ite_eq_right h2, fr_eq, ite_eq_right h1]

/-- **Lemma 1.2(b), the base system.** If `μ` is ergodic, so is the return map to the run starts. -/
theorem base_ergodic (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) : Ergodic fr (mB ξ) := by
  refine erg_mk (base_mp hξ) fun S hS hfS => ?_
  have hS' : ∀ x, fr x ∈ S ↔ x ∈ S := fun x => by change x ∈ fr ⁻¹' S ↔ _; rw [hfS]
  have hI : Inv (Xs ∩ hd ⁻¹' S) := by
    refine .mk' (measurableSet_Xs.inter (measurable_hd hS)) fun x => ?_
    simp only [mem_inter_iff, inv_Xs.iff, mem_preimage]
    refine and_congr_right fun hx => ?_
    rcases hd_step hx with h | h <;> rw [h]
    exact hS' _
  have hh : ∀ x ∈ Bs, hd x = x := fun x hx => hd_of_isRS (mem_Bs_iff.mp hx)
  rcases erg_or he hI with h | h
  · left
    rw [mB_apply, measure_mono_null (s := S ∩ Bs) (t := (Xs ∩ hd ⁻¹' S) ∪ Xsᶜ) ?_ (measure_union_null h hξ.2.2), mul_zero]
    rintro x ⟨h1, h2⟩
    by_cases hx : x ∈ Xs
    · exact .inl ⟨hx, by rw [mem_preimage, hh x h2]; exact h1⟩
    · exact .inr hx
  · right
    rw [mB_apply, measure_mono_null (s := Sᶜ ∩ Bs) (t := (Xs ∩ hd ⁻¹' S)ᶜ) ?_ h, mul_zero]
    rintro x ⟨h1, h2⟩ h3
    have := h3.2; rw [mem_preimage, hh x h2] at this; exact h1 this

/-! ### The derivative of a mixture -/

/-- **Lemma 1.2(b).** If `μ` is the average of the ergodic laws `κ a`, then `Dμ` is the average of
the ergodic laws `D(κ a)` with the positive weights `κ a (B) / μ(B)`. -/
theorem palm_decomp {α : Type*} [MeasurableSpace α] {π : Measure α} {κ : Kernel α (ℤ → Bool)}
    [IsMarkovKernel κ] (hμ : μ ∈ MX) (h : π.bind κ = μ) (he : ∀ᵐ a ∂π, Ergodic (zsh 1) (κ a)) :
    (∀ᵐ a ∂π, κ a ∈ MX ∧ κ a Bs / μ Bs ≠ 0) ∧ ∃ κ' : Kernel α (ℤ → Bool), IsMarkovKernel κ' ∧
      (∀ᵐ a ∂π, κ' a = Palm (κ a)) ∧ (∀ᵐ a ∂π, Ergodic (zsh 1) (κ' a)) ∧
      (π.withDensity fun a => κ a Bs / μ Bs).bind κ' = Palm μ := by
  classical
  have := MX.prob hμ
  have hM : ∀ᵐ a ∂π, κ a ∈ MX := by
    have h1 : ∀ᵐ x ∂(π.bind κ), x ∈ Xs := by rw [h]; exact ae_Xs hμ
    filter_upwards [he, Measure.ae_ae_of_ae_comp h1] with a h2 h3
    exact ⟨inferInstance, h2.toMeasurePreserving, h3⟩
  have hB : Measurable fun a => κ a Bs := κ.measurable_coe measurableSet_Bs
  let κ0 : Kernel α (ℤ → Bool) := ⟨fun a => Palm (κ a), Measure.measurable_of_measurable_coe _
    fun S hS => by
      simp only [Palm_apply _ hS]
      exact hB.inv.mul (κ.measurable_coe (measurableSet_Bs.inter (measurable_Dz hS)))⟩
  have hs : MeasurableSet {a | κ a Bs ≠ 0} := (hB (measurableSet_singleton 0)).compl
  let κ' : Kernel α (ℤ → Bool) := Kernel.piecewise hs κ0 (Kernel.const α (Measure.dirac fun _ => true))
  have e1 : ∀ a, κ a Bs ≠ 0 → κ' a = Palm (κ a) := fun a ha => by
    simp only [κ', Kernel.piecewise_apply]; exact ite_eq_left ha
  have e2 : ∀ᵐ a ∂π, κ' a = Palm (κ a) := by
    filter_upwards [hM] with a ha; exact e1 a (MX.Bs_pos ha)
  refine ⟨?_, κ', ⟨fun a => ?_⟩, e2, ?_, ?_⟩
  · filter_upwards [hM] with a ha
    exact ⟨ha, (ENNReal.div_pos (MX.Bs_pos ha) (measure_ne_top _ _)).ne'⟩
  · by_cases ha : κ a Bs = 0
    · have : κ' a = Measure.dirac fun _ => true := by
        simp only [κ', Kernel.piecewise_apply]; exact ite_eq_right (by simpa using ha)
      rw [this]; infer_instance
    · rw [e1 a ha]
      refine ⟨?_⟩
      rw [Palm_apply _ .univ, preimage_univ, inter_univ, ENNReal.inv_mul_cancel ha (measure_ne_top _ _)]
  · filter_upwards [e2, hM, he] with a h1 h2 h3
    rw [h1]; exact palm_ergodic h2 h3
  · refine Measure.ext fun S hS => ?_
    have hm := measurableSet_Bs.inter (measurable_Dz hS)
    rw [Measure.bind_apply hS κ'.aemeasurable, lintegral_withDensity_eq_lintegral_mul _
      (hB.div_const _) (κ'.measurable_coe hS), Palm_apply μ hS]
    conv_rhs => rw [← h, Measure.bind_apply hm κ.aemeasurable, h]
    rw [← lintegral_const_mul _ (κ.measurable_coe hm)]
    refine lintegral_congr_ae ?_
    filter_upwards [e2, hM] with a h1 h2
    rw [Pi.mul_apply, h1, Palm_apply _ hS, ENNReal.div_eq_inv_mul, mul_assoc, ← mul_assoc (κ a Bs),
      ENNReal.mul_inv_cancel (MX.Bs_pos h2) (measure_ne_top _ _), one_mul]

/-- The components of `μ` as a kernel. -/
noncomputable def cK (μ : Measure (ℤ → Bool)) [IsFiniteMeasure μ] : Kernel (ℤ → Bool) (ℤ → Bool) :=
  ⟨fun ω => cmp μ ω, (condExpKernel μ (invariants (zsh 1))).measurable.mono (invariants_le _) le_rfl⟩

instance [IsFiniteMeasure μ] : IsMarkovKernel (cK μ) :=
  ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (condExpKernel μ (invariants (zsh 1)) ω))⟩

lemma bind_cK [IsFiniteMeasure μ] : μ.bind (cK μ) = μ := bind_condExpKernel_invariants (zsh 1)

lemma cK_ergodic (hμ : μ ∈ MX) [IsFiniteMeasure μ] : ∀ᵐ ω ∂μ, Ergodic (zsh 1) (cK μ ω) :=
  hμ.2.1.ae_ergodic_condExpKernel

lemma cK_mem (hμ : μ ∈ MX) [IsFiniteMeasure μ] : ∀ᵐ ω ∂μ, cK μ ω ∈ MX := by
  filter_upwards [(palm_decomp hμ bind_cK (cK_ergodic hμ)).1] with ω h using h.1

/-- **Lemma 1.2(b), null sets.** A property of almost every component of `Dμ` holds for `Dξ`, for
almost every component `ξ` of `μ`. -/
theorem palm_components (hμ : μ ∈ MX) [IsFiniteMeasure μ] [IsFiniteMeasure (Palm μ)]
    {p : Measure (ℤ → Bool) → Prop} (hp : ∀ᵐ ω ∂Palm μ, p (cmp (Palm μ) ω)) :
    ∀ᵐ ω ∂μ, p (Palm (cmp μ ω)) := by
  obtain ⟨h1, κ', hm, h2, h3, h4⟩ := palm_decomp hμ bind_cK (cK_ergodic hμ)
  have hd : Measurable fun ω => cK μ ω Bs / μ Bs :=
    ((cK μ).measurable_coe measurableSet_Bs).div_const _
  have h5 := (MX.palm_mem hμ).2.1.ae_of_ae_condExpKernel h4
    ((withDensity_absolutelyContinuous _ _).ae_le h3) hp
  rw [ae_withDensity_iff hd] at h5
  filter_upwards [h5, h1, h2] with ω a b c
  have := a b.2; rwa [c] at this

/-! ### Locks -/

/-- `f` is a lock of `η`: a sign function with `f ∘ S = -f` almost surely. -/
def IsLock (η : Measure (ℤ → Bool)) (f : (ℤ → Bool) → ℤ) : Prop :=
  Measurable f ∧ (∀ x, f x = 1 ∨ f x = -1) ∧ ∀ᵐ x ∂η, f (zsh 1 x) = - f x

/-- `η` is locked if it has a lock, and free otherwise. -/
def Locked (η : Measure (ℤ → Bool)) : Prop := ∃ f, IsLock η f

lemma ae_all_zsh (hξ : ξ ∈ MX) {p : (ℤ → Bool) → Prop} (h : ∀ᵐ x ∂ξ, p x) :
    ∀ᵐ x ∂ξ, ∀ k : ℤ, p (zsh k x) :=
  ae_all_iff.2 fun k => (mp_zsh hξ k).quasiMeasurePreserving.ae h

lemma Locked.exists_lk (hξ : ξ ∈ MX) (h : Locked ξ) : ∃ E, Lk E ∧ ξ E ≠ 0 := by
  have := MX.prob hξ
  obtain ⟨f, hm, hs, ha⟩ := h
  set E : Set (ℤ → Bool) := {x | ∀ k : ℤ, f (zsh (2 * k) x) = 1 ∧ f (zsh (2 * k + 1) x) = -1}
  have hE : MeasurableSet E := by
    have : E = ⋂ k : ℤ, ((zsh (2 * k)) ⁻¹' (f ⁻¹' {1})) ∩ ((zsh (2 * k + 1)) ⁻¹' (f ⁻¹' {-1})) := by
      ext x; simp [E]
    rw [this]
    exact .iInter fun k => (measurable_zsh _ (hm (measurableSet_singleton _))).inter
      (measurable_zsh _ (hm (measurableSet_singleton _)))
  have hL : Lk E := by
    refine ⟨hE, fun x => ?_, fun x hx h' => ?_⟩
    · simp only [E, Set.mem_ofPred_eq, zsh_zsh]
      constructor
      · intro h k; have := h (k - 1)
        rwa [show 2 * (k - 1) + (1 + 1) = 2 * k by ring,
          show 2 * (k - 1) + 1 + (1 + 1) = 2 * k + 1 by ring] at this
      · intro h k; have := h (k + 1)
        rwa [show 2 * (k + 1) = 2 * k + (1 + 1) by ring,
          show 2 * k + (1 + 1) + 1 = 2 * k + 1 + (1 + 1) by ring] at this
    · have a := (hx 0).2
      have b := (h' 0).1
      rw [zsh_zsh] at b; norm_num at a b; omega
  refine ⟨E, hL, fun h0 => ?_⟩
  have h1 : ξ (zsh 1 ⁻¹' E) = 0 := by
    rw [(mp_zsh hξ 1).measure_preimage hE.nullMeasurableSet]; exact h0
  have h2 : ξ univ = 0 := by
    refine measure_mono_null (t := E ∪ zsh 1 ⁻¹' E ∪ {x | ¬ ∀ k : ℤ, f (zsh 1 (zsh k x)) = - f (zsh k x)})
      (fun x _ => ?_) (measure_union_null (measure_union_null h0 h1) (ae_all_zsh hξ ha))
    by_cases hx : ∀ k : ℤ, f (zsh 1 (zsh k x)) = - f (zsh k x)
    · left
      have hx' : ∀ k : ℤ, f (zsh (k + 1) x) = - f (zsh k x) := fun k => by
        rw [← hx k, zsh_zsh, add_comm]
      have h2 : ∀ k : ℤ, f (zsh (2 * k) x) = f x := fun k => by
        induction k using Int.induction_on with
        | zero => simp
        | succ i ih =>
          rw [show 2 * ((i : ℤ) + 1) = 2 * i + 1 + 1 by ring, hx', hx', neg_neg, ih]
        | pred i ih =>
          rw [← ih, show 2 * (-(i : ℤ)) = 2 * (-(i : ℤ) - 1) + 1 + 1 by ring, hx', hx', neg_neg]
      rcases hs x with h | h
      · left; intro k; rw [hx', h2, h]; exact ⟨rfl, rfl⟩
      · right; intro k
        rw [zsh_zsh, zsh_zsh, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, h2, hx', h2, h]
        exact ⟨rfl, rfl⟩
    · exact .inr hx
  simp at h2

lemma Lk.locked (he : Ergodic (zsh 1) ξ) (hE : Lk E) (h0 : ξ E ≠ 0) : Locked ξ := by
  classical
  have hI : Inv (E ∪ zsh 1 ⁻¹' E) := .mk' (hE.meas.union (measurable_zsh 1 hE.meas)) fun x => by
    simp only [mem_union, mem_preimage, hE.two]; exact or_comm
  have h1 : ξ (E ∪ zsh 1 ⁻¹' E)ᶜ = 0 := (erg_or he hI).resolve_left fun h =>
    h0 (measure_mono_null subset_union_left h)
  refine ⟨fun x => if x ∈ E then 1 else -1, measurable_const.ite hE.meas measurable_const,
    fun x => by by_cases h : x ∈ E <;> simp [h], ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1] with x hx
  rw [notMem_compl_iff] at hx
  by_cases h : x ∈ E
  · simp [h, hE.disj x h]
  · have : zsh 1 x ∈ E := hx.resolve_left h
    simp [h, this]

lemma one_full (he : Ergodic (zsh 1) ξ) (hA : OneSided A) (h0 : ξ A ≠ 0) : ξ Aᶜ = 0 :=
  (erg_or he hA.inv).resolve_left h0

/-- For an ergodic law, symmetric means complement-invariant. -/
theorem sym_iff_cpl (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) : Sym ξ ↔ ξ.map cpl = ξ := by
  have := MX.prob hξ
  refine ⟨fun h => h.map_cpl hξ.2.1, fun h A hA => ?_⟩
  by_contra h0
  have h1 := one_full he hA h0
  have h2 : ξ (cpl ⁻¹' A) = ξ A := by
    conv_rhs => rw [← h]
    rw [Measure.map_apply measurable_cpl' hA.inv.meas]
  exact h0 (h2 ▸ measure_mono_null (t := Aᶜ) (fun x hx hx' => hA.disj x hx' hx) h1)

/-- Under an ergodic law, symmetric means that the derivative is free. -/
theorem sym_iff_free (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) : Sym ξ ↔ ¬ Locked (Palm ξ) := by
  constructor
  · intro h hl
    obtain ⟨E, hE, h0⟩ := hl.exists_lk (MX.palm_mem hξ)
    exact h0 (h.palm_lock hξ hE)
  · intro hl A hA
    by_contra h0
    have h1 := hA.inv.inter_Bs hξ h0
    have h2 : ∀ c, ξ (Bs ∩ Dz ⁻¹' Im A c) = 0 := fun c => by
      rw [← palm_null hξ (hA.lock c).meas]
      by_contra h
      exact hl ((hA.lock c).locked (palm_ergodic hξ he) h)
    refine h1 (measure_mono_null (t := (Bs ∩ Dz ⁻¹' Im A true) ∪ (Bs ∩ Dz ⁻¹' Im A false) ∪ Xsᶜ) ?_
      (measure_union_null (measure_union_null (h2 _) (h2 _)) hξ.2.2))
    rintro x ⟨hx, hB⟩
    by_cases hX : x ∈ Xs
    · left
      have hQ : x ∈ Q (x 0) := ⟨hX, mem_Bs_iff.mp hB, rfl⟩
      have := (mem_Im (A := A) hQ).2 hx
      cases h : x 0 <;> rw [h] at this
      · exact .inr ⟨hB, this⟩
      · exact .inl ⟨hB, this⟩
    · exact .inr hX

/-- **Lemma 1.3**: `ξ = Cξ` if and only if `Dξ` is free. -/
theorem lemma1_3 (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) : ξ.map cpl = ξ ↔ ¬ Locked (Palm ξ) := by
  rw [← sym_iff_cpl hξ he, sym_iff_free hξ he]

/-- **Lemma 1.3(a).** If `Dξ` is free, the letter at a run start is a fair coin independent of the
derived point (the base measure is `u ⊗ Dξ`), and `ξ = Cξ`. -/
theorem lemma1_3a (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) (h : ¬ Locked (Palm ξ)) :
    ξ.map cpl = ξ ∧ ∀ (c : Bool) (S : Set (ℤ → Bool)), MeasurableSet S →
      mB ξ ({x | x 0 = c} ∩ Dz ⁻¹' S) = 2⁻¹ * Palm ξ S := by
  have := MX.prob hξ
  have hc := (lemma1_3 hξ he).2 h
  refine ⟨hc, fun c S hS => ?_⟩
  have hm : ∀ c, MeasurableSet (Bs ∩ Dz ⁻¹' S ∩ {x | x 0 = c}) := fun c =>
    (measurableSet_Bs.inter (measurable_Dz hS)).inter (measurableSet_letter c)
  have e : ∀ c, ξ (Bs ∩ Dz ⁻¹' S ∩ {x | x 0 = !c}) = ξ (Bs ∩ Dz ⁻¹' S ∩ {x | x 0 = c}) := fun c => by
    conv_lhs => rw [← hc, Measure.map_apply measurable_cpl' (hm _)]
    congr 1; ext x
    simp only [mem_preimage, mem_inter_iff, mem_Bs_iff, isRS_cpl, Dz_cpl, Set.mem_ofPred_eq]
    have : cpl x 0 = !x 0 := rfl
    rw [this]; simp
  have s : ξ (Bs ∩ Dz ⁻¹' S) = 2 * ξ (Bs ∩ Dz ⁻¹' S ∩ {x | x 0 = c}) := by
    rw [← measure_inter_add_sdiff _ (measurableSet_letter c), two_mul]
    congr 1; rw [← e c]; congr 1; ext x
    simp only [Set.mem_sdiff, mem_inter_iff, Set.mem_ofPred_eq]
    cases x 0 <;> cases c <;> simp
  rw [mB_apply, Palm_apply _ hS, s, show {x : ℤ → Bool | x 0 = c} ∩ Dz ⁻¹' S ∩ Bs =
    Bs ∩ Dz ⁻¹' S ∩ {x | x 0 = c} by ext x; simp only [mem_inter_iff]; tauto]
  rw [mul_left_comm (ξ Bs)⁻¹, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

lemma exists_oneSided (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) (h : Locked (Palm ξ)) :
    ∃ E, Lk E ∧ (ξ (up E)ᶜ = 0 ∨ ξ (cpl ⁻¹' up E)ᶜ = 0) := by
  obtain ⟨E, hE, h0⟩ := h.exists_lk (MX.palm_mem hξ)
  refine ⟨E, hE, ?_⟩
  by_contra hc
  push Not at hc
  have a := (erg_or he hE.up.inv).resolve_right hc.1
  have b := (erg_or he hE.up.cpl.inv).resolve_right hc.2
  rw [Ne, palm_null hξ hE.meas] at h0
  refine h0 (measure_mono_null (t := up E ∪ (cpl ⁻¹' up E ∪ Xsᶜ)) ?_
    (measure_union_null a (measure_union_null b hξ.2.2)))
  rintro x ⟨hB, hE'⟩
  by_cases hx : x ∈ Xs
  · have hD : DD x = Dz x := by rw [DD, hd_of_isRS (mem_Bs_iff.mp hB)]
    simp only [up, mem_union, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, DD_cpl,
      cpl_mem_Xs_iff, hx, hD, true_and]
    have hE' : Dz x ∈ E := hE'
    have e : cpl x 0 = !x 0 := rfl
    rw [e]
    cases x 0 <;> simp [hE']
  · exact Or.inr (Or.inr hx)

/-- **Lemma 1.3(b).** If `Dξ` is locked then `ξ ≠ Cξ`, and the letter of the run emitted by any
position of the derived sequence is a measurable function of the derived point. -/
theorem lemma1_3b (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) (h : Locked (Palm ξ)) :
    ξ.map cpl ≠ ξ ∧ ∃ q : (ℤ → Bool) → Bool, Measurable q ∧
      ∀ᵐ x ∂ξ, x ∈ Bs → ∀ k : ℤ, x (rs x k) = q (zsh k (Dz x)) := by
  classical
  refine ⟨fun hc => (lemma1_3 hξ he).1 hc h, ?_⟩
  suffices H : ∃ q : (ℤ → Bool) → Bool, Measurable q ∧ ∀ᵐ x ∂ξ, x ∈ Bs → x 0 = q (Dz x) by
    obtain ⟨q, hq, h1⟩ := H
    refine ⟨q, hq, ?_⟩
    filter_upwards [ae_all_zsh hξ h1, ae_Xs hξ] with x h2 hx hB k
    have hN := noTri_of_mem_Xs hx
    have h0 := mem_Bs_iff.mp hB
    have := h2 (rs x k) (mem_Bs_iff.mpr (isRS_zsh.mpr (by rw [zero_add]; exact isRS_rs hN h0 k)))
    rwa [Dz_shift hN h0, zsh_apply, zero_add] at this
  obtain ⟨E, hE, h1⟩ := exists_oneSided hξ he h
  have hm : Measurable fun y : ℤ → Bool => decide (y ∈ E) :=
    measurable_to_bool (by simpa [preimage] using hE.meas)
  have key : ∀ x ∈ Bs, x ∈ up E → x 0 = decide (Dz x ∈ E) := fun x hB hx => by
    have hD : DD x = Dz x := by rw [DD, hd_of_isRS (mem_Bs_iff.mp hB)]
    rcases hx.2 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [mem_preimage, hD] at b; rw [show x 0 = true from a]; simp [b]
    · rw [mem_preimage, mem_preimage, hD] at b
      have : Dz x ∉ E := fun h => hE.disj _ h b
      rw [show x 0 = false from a]; simp [this]
  rcases h1 with h1 | h1
  · refine ⟨_, hm, ?_⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1] with x hx hB
    exact key x hB (notMem_compl_iff.mp hx)
  · refine ⟨fun y => !decide (y ∈ E), (measurable_of_countable (! ·)).comp hm, ?_⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1] with x hx hB
    have := key (cpl x) (mem_Bs_iff.mpr (isRS_cpl.mpr (mem_Bs_iff.mp hB))) (notMem_compl_iff.mp hx)
    rw [Dz_cpl] at this
    have e : cpl x 0 = !x 0 := rfl
    rw [e] at this; rw [← this, Bool.not_not]

/-! ### No locked-free-free -/

/-- An ergodic law is almost surely its own ergodic component. -/
lemma cmp_of_ergodic (hξ : ξ ∈ MX) [IsFiniteMeasure ξ] (he : Ergodic (zsh 1) ξ) :
    ∀ᵐ ω ∂ξ, cmp ξ ω = ξ := by
  have := MX.prob hξ
  have h := hξ.2.1.ae_condExpKernel_eq_of_ergodic (π := Measure.dirac ()) (κ := Kernel.const Unit ξ)
    (by rw [Measure.dirac_bind (Kernel.measurable _)]; rfl) (by simpa using he)
  simpa [cmp] using h

/-- Every ergodic law is the derivative of an ergodic law. -/
theorem exists_ergodic_lift (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) :
    ∃ η ∈ MX, Ergodic (zsh 1) η ∧ Palm η = ξ := by
  have hM := ext_mem hξ
  have := MX.prob hM
  have := MX.prob hξ
  have hP := Palm_ext hξ
  have : IsFiniteMeasure (Palm (FG.ext ξ)) := by rw [hP]; infer_instance
  have h1 : ∀ᵐ ω ∂Palm (FG.ext ξ), cmp (Palm (FG.ext ξ)) ω = Palm (FG.ext ξ) :=
    cmp_of_ergodic (by rw [hP]; exact hξ) (by rw [hP]; exact he)
  obtain ⟨ω, a, b, c⟩ := ((palm_components hM (p := (· = Palm (FG.ext ξ))) h1).and
    ((cK_mem hM).and (cK_ergodic hM))).exists
  exact ⟨_, b, c, a.trans hP⟩

/-- **Lemma 1.4 (no LFF).** An ergodic law cannot be locked while its first two derivatives are
free. -/
theorem lemma1_4 (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) (h0 : Locked ξ) (h1 : ¬ Locked (Palm ξ))
    (h2 : ¬ Locked (Palm (Palm ξ))) : False := by
  obtain ⟨η, hη, he', rfl⟩ := exists_ergodic_lift hξ he
  have s1 := (sym_iff_free hξ he).2 h1
  have s2 := (sym_iff_free (MX.palm_mem hξ) (palm_ergodic hξ he)).2 h2
  obtain ⟨E, hE, h | h⟩ := exists_oneSided hη he' h0
  · exact no_LFF hη hE.up h s1 s2
  · exact no_LFF hη hE.up.cpl h s1 s2

/-- If `ξ ≠ Cξ`, then `Dξ` is locked, and so is one of `D²ξ`, `D³ξ`. -/
theorem locked_after (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) (h : ξ.map cpl ≠ ξ) :
    Locked (Palm ξ) ∧ (Locked (Palm^[2] ξ) ∨ Locked (Palm^[3] ξ)) := by
  have h1 : Locked (Palm ξ) := by
    by_contra hc; exact h ((lemma1_3 hξ he).2 hc)
  refine ⟨h1, ?_⟩
  by_contra hc
  push Not at hc
  exact lemma1_4 (MX.palm_mem hξ) (palm_ergodic hξ he) h1 hc.1 hc.2

/-! ### Symmetric at every level, components -/

/-- **Lemma 1.5.** An ergodic law all of whose derivatives are complement-invariant is `ν`; if there
is such a law, `ν` is ergodic. -/
theorem lemma1_5 (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ)
    (h : ∀ j, (Palm^[j] ξ).map cpl = Palm^[j] ξ) : ξ = nu ∧ Ergodic (zsh 1) nu := by
  have := eq_nu hξ h
  exact ⟨this, this ▸ he⟩

lemma Sym.ae_eq (h : Sym μ) {g : (ℤ → Bool) → ℝ} (hg : Measurable[invariants (zsh 1)] g) :
    ∀ᵐ x ∂μ, g (cpl x) = g x := by
  have hq : ∀ q : ℚ, ∀ᵐ x ∂μ, (g (cpl x) < q ↔ g x < q) := fun q => by
    obtain ⟨a, b⟩ := MeasurableSpace.measurableSet_invariants.1
      (hg (measurableSet_Iio (a := (q : ℝ))))
    exact h.ae_iff ⟨a, b⟩
  filter_upwards [ae_all_iff.2 hq] with x hx
  refine le_antisymm ?_ ?_ <;> by_contra hc <;> push Not at hc
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hc
    exact absurd ((hx q).2 h1) (not_lt.2 h2.le)
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hc
    exact absurd ((hx q).1 h1) (not_lt.2 h2.le)

/-- A law is symmetric exactly when almost every ergodic component is complement-invariant. -/
theorem sym_iff_components (hμ : μ ∈ MX) [IsFiniteMeasure μ] :
    Sym μ ↔ ∀ᵐ ω ∂μ, (cmp μ ω).map cpl = cmp μ ω := by
  have := MX.prob hμ
  constructor
  · intro h
    have hcm := h.map_cpl hμ.2.1
    let κ : Kernel (ℤ → Bool) (ℤ → Bool) := (cK μ).map cpl
    have hκ : ∀ ω, κ ω = (cmp μ ω).map cpl := fun ω => Kernel.map_apply _ measurable_cpl' ω
    have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ measurable_cpl'
    have hb : μ.bind κ = μ := by
      refine Measure.ext fun S hS => ?_
      have h1 := congrArg (fun m : Measure (ℤ → Bool) => m (cpl ⁻¹' S)) (bind_cK (μ := μ))
      rw [Measure.bind_apply hS κ.aemeasurable]
      conv_rhs => rw [← hcm, Measure.map_apply measurable_cpl' hS]
      rw [← h1]
      rw [Measure.bind_apply (measurable_cpl' hS) (cK μ).aemeasurable]
      refine lintegral_congr fun ω => ?_
      rw [hκ, Measure.map_apply measurable_cpl' hS]; rfl
    have he : ∀ᵐ ω ∂μ, Ergodic (zsh 1) (κ ω) := by
      filter_upwards [cK_ergodic hμ] with ω hω
      rw [hκ]
      refine erg_mk (mp_cpl hω.toMeasurePreserving) fun S hS hfS => ?_
      rw [Measure.map_apply measurable_cpl' hS, Measure.map_apply measurable_cpl' hS.compl]
      exact erg_or hω (Inv.cpl ⟨hS, hfS⟩)
    have h1 := hμ.2.1.ae_condExpKernel_eq_of_ergodic hb he
    have h2 := hμ.2.1.ae_condExpKernel_eq_of_ergodic bind_cK (cK_ergodic hμ)
    -- the components at `x` and at `cpl x` agree on a countable π-system
    have hc := countable_generateSetAlgebra
      (MeasurableSpace.countable_countableGeneratingSet (α := ℤ → Bool))
    have hg := generateFrom_generateSetAlgebra_eq
      (𝒜 := MeasurableSpace.countableGeneratingSet (ℤ → Bool))
    rw [MeasurableSpace.generateFrom_countableGeneratingSet] at hg
    have hs : ∀ s ∈ generateSetAlgebra (MeasurableSpace.countableGeneratingSet (ℤ → Bool)),
        MeasurableSet s := fun s h => by
      have := MeasurableSpace.measurableSet_generateFrom h; rwa [hg] at this
    have h3 : ∀ᵐ x ∂μ, cmp μ (cpl x) = cmp μ x := by
      have : ∀ s ∈ generateSetAlgebra (MeasurableSpace.countableGeneratingSet (ℤ → Bool)),
          ∀ᵐ x ∂μ, (cmp μ (cpl x)).real s = (cmp μ x).real s := fun s h' =>
        h.ae_eq (g := fun x => (cmp μ x).real s)
          ((condExpKernel μ (invariants (zsh 1))).measurable_coe (hs s h')).ennreal_toReal
      have hp : ∀ x, IsProbabilityMeasure (cmp μ x) := fun x =>
        inferInstanceAs (IsProbabilityMeasure (cK μ x))
      filter_upwards [(ae_ball_iff hc).2 this] with x hx
      have := hp x
      have := hp (cpl x)
      exact ext_of_generate_finite _ hg.symm
        (fun _ hs _ ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht)
        (fun s h => (measureReal_eq_measureReal_iff).1 (hx s h)) (by simp [cmp])
    have h3' : ∀ᵐ x ∂(μ.bind (cK μ)), cmp μ (cpl x) = cmp μ x := by rwa [bind_cK]
    filter_upwards [h1, h2, Measure.ae_ae_of_ae_comp h3'] with ω a b c
    rw [hκ] at a
    have a' := ae_of_ae_map measurable_cpl'.aemeasurable a
    have : IsProbabilityMeasure (cmp μ ω) := inferInstanceAs (IsProbabilityMeasure (cK μ ω))
    have a'' : ∀ᵐ x ∂cmp μ ω, cmp μ (cpl x) = (cmp μ ω).map cpl := a'
    have b' : ∀ᵐ x ∂cmp μ ω, cmp μ x = cmp μ ω := b
    have c' : ∀ᵐ x ∂cmp μ ω, cmp μ (cpl x) = cmp μ x := c
    obtain ⟨x, hx, hy, hz⟩ := (a''.and (b'.and c')).exists
    rw [← hx, hz, hy]
  · intro h A hA
    rw [← bind_cK (μ := μ), Measure.bind_apply hA.inv.meas (cK μ).aemeasurable]
    refine (lintegral_eq_zero_iff ((cK μ).measurable_coe hA.inv.meas)).2 ?_
    filter_upwards [h, cK_mem hμ, cK_ergodic hμ] with ω a b c
    exact (sym_iff_cpl b c).2 a A hA

/-- **Corollary 1.7.** If almost every component of every row limit is complement-invariant, then
`ν` is the only row limit, it is ergodic, and `K` is generic for it. -/
theorem corollary1_7 (h : ∀ μ ∈ LL, ∀ [IsFiniteMeasure μ],
    ∀ᵐ ω ∂μ, (cmp μ ω).map cpl = cmp μ ω) : LL = {nu} ∧ Ergodic (zsh 1) nu ∧ Generic nu := by
  have hs : ∀ μ ∈ LL, Sym μ := fun μ hμ => by
    have hM := LL_subset_MX hμ
    have := MX.prob hM
    exact (sym_iff_components hM).2 (h μ hμ)
  exact ⟨(LL_eq_of_sym hs).1, (G_of_sym hs).2, (G_of_sym hs).1⟩

/-- **Corollary 1.7**, contrapositive: if `G` fails, some row limit gives positive mass to components
that are not complement-invariant. -/
theorem corollary1_7' (h : ¬ GG) : ∃ μ ∈ LL, ∃ _ : IsFiniteMeasure μ,
    ¬ ∀ᵐ ω ∂μ, (cmp μ ω).map cpl = cmp μ ω := by
  obtain ⟨μ, hμ, hs⟩ := exists_not_sym h
  have hM := LL_subset_MX hμ
  have := MX.prob hM
  exact ⟨μ, hμ, inferInstance, fun h' => hs ((sym_iff_components hM).2 h')⟩

end FG
end Kol
