/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.AddressDilation
import Mathlib.Dynamics.Ergodic.RadonNikodym

/-!
# Complement symmetry of invariant laws, without components (`four-guess-dichotomy`, §1)

An invariant set `A` is *one-sided* if it is disjoint from its complement image. A law is
*symmetric*, `Sym μ`, if every one-sided invariant set is null. (Equivalently, almost every ergodic
component is complement-invariant; see `FGNote`.) A *lock set* is a set `E` with `S⁻² E = E` and
`E ∩ S⁻¹ E = ∅`.

* `Sym.map_cpl`: a symmetric law is complement-invariant;
* `OneSided.lock`: a one-sided set for `μ` gives a lock set for the derivative (Lemma 1.3(b));
* `Sym.palm_lock`: the derivative of a symmetric law has no lock (Lemma 1.3(a));
* `no_LFF`: the no locked-free-free lemma (**Lemma 1.4**);
* `exists_two_sided_split`: a law that is not symmetric has a positive one-sided set `A` lying over
  a one-sided set one or two derivatives up.
-/

namespace Kol
namespace FG

open TT TZ Set MeasureTheory Filter Topology
open OM (cpl cpl_cpl Dz_cpl)
open scoped ENNReal

variable {μ : Measure (ℤ → Bool)} {A E : Set (ℤ → Bool)}

lemma measurable_cpl' : Measurable cpl := OM.continuous_cpl.measurable

lemma isRS_cpl {x : ℤ → Bool} {p : ℤ} : IsRS (cpl x) p ↔ IsRS x p := by simp [IsRS, cpl]

lemma cpl_mem_Xs {x : ℤ → Bool} (hx : x ∈ Xs) : cpl x ∈ Xs := by
  have hN := noTri_of_mem_Xs hx
  have h1 : cpl (hd x) ∈ Xs := by
    refine LZ.mem_Xs_of_Dz ?_ (isRS_cpl.mpr (isRS_hd hN)) ?_
    · rintro z ⟨h1, h2⟩
      exact noTri_hd hN z ⟨by simpa [cpl] using h1, by simpa [cpl] using h2⟩
    · rw [Dz_cpl]; exact Dz_mem_Xs (zsh_mem_Xs hx _) (isRS_hd hN)
  have h2 := zsh_mem_Xs h1 (-st x)
  have : zsh (-st x) (cpl (hd x)) = cpl x := by
    funext z; simp [cpl, hd]
  rwa [this] at h2

lemma cpl_mem_Xs_iff {x : ℤ → Bool} : cpl x ∈ Xs ↔ x ∈ Xs :=
  ⟨fun h => by simpa [cpl_cpl] using cpl_mem_Xs h, cpl_mem_Xs⟩

/-! ### Invariant sets -/

/-- Measurable, strictly shift-invariant sets. -/
def Inv (A : Set (ℤ → Bool)) : Prop := MeasurableSet A ∧ zsh 1 ⁻¹' A = A

lemma Inv.meas (h : Inv A) : MeasurableSet A := h.1

lemma Inv.iff (h : Inv A) (z : ℤ) (x : ℤ → Bool) : zsh z x ∈ A ↔ x ∈ A := by
  have h1 : ∀ y, zsh 1 y ∈ A ↔ y ∈ A := fun y => by
    change y ∈ zsh 1 ⁻¹' A ↔ _; rw [h.2]
  have hz : ∀ (n : ℕ) y, zsh n y ∈ A ↔ y ∈ A := fun n => by
    induction n with
    | zero => intro y; simp
    | succ n ih => intro y; rw [Nat.cast_succ, ← zsh_zsh, ih, h1]
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · exact hz n _
  · rw [← hz n (zsh (-(n : ℤ)) x), zsh_zsh]; simp

lemma Inv.mk' (hA : MeasurableSet A) (h : ∀ x, zsh 1 x ∈ A ↔ x ∈ A) : Inv A := ⟨hA, ext h⟩

lemma Inv.cpl (h : Inv A) : Inv (OM.cpl ⁻¹' A) :=
  .mk' (measurable_cpl' h.1) fun x => by
    simp only [mem_preimage, OM.cpl_zsh]; exact h.iff 1 _

lemma Inv.compl (h : Inv A) : Inv Aᶜ := .mk' h.1.compl fun x => by
  simp only [mem_compl_iff, h.iff]

lemma Inv.inter {B : Set (ℤ → Bool)} (h : Inv A) (h' : Inv B) : Inv (A ∩ B) :=
  .mk' (h.1.inter h'.1) fun x => by simp only [mem_inter_iff, h.iff, h'.iff]

lemma Inv.union {B : Set (ℤ → Bool)} (h : Inv A) (h' : Inv B) : Inv (A ∪ B) :=
  .mk' (h.1.union h'.1) fun x => by simp only [mem_union, h.iff, h'.iff]

lemma Inv.diff {B : Set (ℤ → Bool)} (h : Inv A) (h' : Inv B) : Inv (A \ B) := h.inter h'.compl

lemma inv_Xs : Inv Xs := .mk' measurableSet_Xs fun x =>
  ⟨fun h => by simpa [zsh_zsh] using zsh_mem_Xs h (-1), fun h => zsh_mem_Xs h 1⟩

/-- Pull-back of an invariant set through the derivative. -/
def pull (A : Set (ℤ → Bool)) : Set (ℤ → Bool) := Xs ∩ DD ⁻¹' A

lemma Inv.pull (h : Inv A) : Inv (pull A) := by
  refine .mk' (measurableSet_Xs.inter (measurable_DD h.1)) fun x => ?_
  simp only [FG.pull, mem_inter_iff, mem_preimage, inv_Xs.iff]
  refine and_congr_right fun hx => ?_
  have hN := noTri_of_mem_Xs hx
  obtain ⟨k, hk⟩ := exists_inRun hN 1
  rw [hk.DD_eq hN, h.iff]

/-- One-sided invariant sets. -/
structure OneSided (A : Set (ℤ → Bool)) : Prop where
  inv : Inv A
  disj : ∀ x ∈ A, cpl x ∉ A

lemma OneSided.cpl (h : OneSided A) : OneSided (OM.cpl ⁻¹' A) :=
  ⟨h.inv.cpl, fun x hx => by simp only [mem_preimage, cpl_cpl]; exact fun h' => h.disj x h' hx⟩

lemma OneSided.inter (h : OneSided A) {B : Set (ℤ → Bool)} (hB : Inv B) : OneSided (A ∩ B) :=
  ⟨h.inv.inter hB, fun x hx h' => h.disj x hx.1 h'.1⟩

/-- A law is symmetric if one-sided invariant sets are null. -/
def Sym (μ : Measure (ℤ → Bool)) : Prop := ∀ A, OneSided A → μ A = 0

lemma Sym.ac {ν : Measure (ℤ → Bool)} (h : Sym μ) (hν : ν ≪ μ) : Sym ν := fun A hA => hν (h A hA)

/-- Under a symmetric law every invariant set is complement-invariant, almost surely. -/
lemma Sym.ae_iff (h : Sym μ) (hA : Inv A) : ∀ᵐ x ∂μ, (cpl x ∈ A ↔ x ∈ A) := by
  have h1 : OneSided (A \ OM.cpl ⁻¹' A) := ⟨hA.diff hA.cpl, fun x hx h' => hx.2 h'.1⟩
  have h2 := h _ h1
  have h3 := h _ h1.cpl
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h2, measure_eq_zero_iff_ae_notMem.mp h3]
    with x a1 a2
  simp only [Set.mem_sdiff, mem_preimage, cpl_cpl] at a1 a2
  tauto

lemma mp_cpl (hμ : MeasurePreserving (zsh 1) μ μ) :
    MeasurePreserving (zsh 1) (μ.map cpl) (μ.map cpl) := by
  refine ⟨measurable_zsh 1, ?_⟩
  conv_rhs => rw [← hμ.map_eq]
  rw [Measure.map_map (measurable_zsh 1) measurable_cpl',
    Measure.map_map measurable_cpl' (measurable_zsh 1)]
  rfl

/-- **A symmetric law is complement-invariant.** -/
theorem Sym.map_cpl [IsProbabilityMeasure μ] (hμ : MeasurePreserving (zsh 1) μ μ) (h : Sym μ) :
    μ.map cpl = μ := by
  set ν := μ.map cpl with hνd
  have hpν : IsProbabilityMeasure ν := ⟨by
    rw [hνd, Measure.map_apply measurable_cpl' MeasurableSet.univ]; simp⟩
  have hν : MeasurePreserving (zsh 1) ν ν := mp_cpl hμ
  have hs : MeasurePreserving (zsh 1) (μ + ν) (μ + ν) :=
    ⟨measurable_zsh 1, by rw [Measure.map_add _ _ (measurable_zsh 1), hμ.map_eq, hν.map_eq]⟩
  have hac : μ ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right ν
  set φ := μ.rnDeriv (μ + ν)
  have hφ : Measurable φ := Measure.measurable_rnDeriv _ _
  have hinv := hμ.rnDeriv_comp_aeEq hs
  -- the set `φ > 1/2`, made strictly invariant
  have hB0 : MeasurableSet {x | 1 / 2 < φ x} := measurableSet_lt measurable_const hφ
  obtain ⟨B, hB, hBe, hBi⟩ := hs.quasiMeasurePreserving.exists_preimage_eq_of_preimage_ae
    (measurable_zsh 1) hB0.nullMeasurableSet (by
      filter_upwards [hinv] with x hx
      change 1 / 2 < φ (zsh 1 x) ↔ 1 / 2 < φ x
      rw [show φ (zsh 1 x) = φ x from hx])
  have hIB : Inv B := ⟨hB, hBi⟩
  have e1 : ν B = μ B := by
    rw [hνd, Measure.map_apply measurable_cpl' hB]
    exact measure_congr (by filter_upwards [h.ae_iff hIB] with x hx; exact hx)
  have := Measure.haveLebesgueDecomposition_of_sigmaFinite μ (μ + ν)
  have hd : ∀ S, MeasurableSet S → μ S = ∫⁻ x in S, φ x ∂(μ + ν) := fun S hS => by
    rw [← withDensity_apply _ hS, Measure.withDensity_rnDeriv_eq _ _ hac]
  have h0 : (μ + ν) B = 0 := by
    by_contra hne
    have hlt : ∫⁻ x in B, 1 / 2 ∂(μ + ν) < ∫⁻ x in B, φ x ∂(μ + ν) := by
      refine lintegral_strict_mono (fun h' => hne (Measure.restrict_eq_zero.mp h')) hφ.aemeasurable ?_ ?_
      · rw [lintegral_const]; exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
      · rw [ae_restrict_iff' hB]
        filter_upwards [hBe.mem_iff] with x hx hxB
        exact hx.mp hxB
    rw [← hd B hB, lintegral_const, Measure.restrict_apply_univ, add_apply, e1, ← two_mul,
      ← mul_assoc, one_div, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul] at hlt
    exact lt_irrefl _ hlt
  have hle : ∀ S, MeasurableSet S → μ S ≤ ν S := fun S hS => by
    have : μ S ≤ 1 / 2 * (μ S + ν S) := by
      rw [hd S hS]
      refine (setLIntegral_mono_ae measurable_const.aemeasurable
        (g := fun _ => 1 / 2) ?_).trans ?_
      · have hB' : (μ + ν) {x | 1 / 2 < φ x} = 0 := by rw [← measure_congr hBe]; exact h0
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hB'] with x hx _
        exact not_lt.mp hx
      · rw [lintegral_const, Measure.restrict_apply_univ, add_apply, ← hd S hS]
    have h2 : 2 * μ S ≤ μ S + ν S := by
      calc 2 * μ S ≤ 2 * (1 / 2 * (μ S + ν S)) := by gcongr
        _ = _ := by rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    rw [two_mul] at h2
    exact (ENNReal.add_le_add_iff_left (measure_ne_top _ _)).mp h2
  exact (Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff.mpr hle)).symm

/-! ### Lifts through the derivative -/

/-- Smooth words with a run of letter `c` starting at the origin. -/
def Q (c : Bool) : Set (ℤ → Bool) := {x | x ∈ Xs ∧ IsRS x 0 ∧ x 0 = c}

lemma measurableSet_Q (c : Bool) : MeasurableSet (Q c) := by
  have : Q c = Xs ∩ (Bs ∩ {x | x 0 = c}) := by
    ext x; simp only [Q, mem_inter_iff, mem_Bs_iff, Set.mem_ofPred_eq]
  rw [this]
  exact measurableSet_Xs.inter (measurableSet_Bs.inter (measurableSet_letter c))

lemma rs_congr {x y : ℤ → Bool} (hx : NoTri x) (hy : NoTri y) (h0 : IsRS x 0) (h0' : IsRS y 0)
    (h : Dz x = Dz y) (k : ℤ) : rs x k = rs y k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [rs_succ_eq hx h0, rs_succ_eq hy h0', ih, h]
  | pred k ih =>
    have e1 := rs_succ_eq hx h0 (-(k : ℤ) - 1)
    have e2 := rs_succ_eq hy h0' (-(k : ℤ) - 1)
    rw [sub_add_cancel] at e1 e2
    rw [h] at e1; omega

/-- A smooth lift is determined by its first letter. -/
lemma lift_unique {x y : ℤ → Bool} {c : Bool} (hx : x ∈ Q c) (hy : y ∈ Q c) (h : Dz x = Dz y) :
    x = y := by
  have hNx := noTri_of_mem_Xs hx.1
  have hNy := noTri_of_mem_Xs hy.1
  have hr := rs_congr hNx hNy hx.2.1 hy.2.1 h
  funext z
  obtain ⟨k, hk⟩ := exists_inRun hNx z
  have hdx := hd_of_isRS hx.2.1
  have hdy := hd_of_isRS hy.2.1
  have hk' : InRun y z k := by
    rw [InRun, hdy, st_of_isRS hy.2.1, ← hr, ← hr]
    rwa [InRun, hdx, st_of_isRS hx.2.1] at hk
  rw [hk.letter hNx, hk'.letter hNy, hx.2.2, hy.2.2]

lemma cpl_mem_Q {x : ℤ → Bool} {c : Bool} (hx : x ∈ Q c) : cpl x ∈ Q (!c) :=
  ⟨cpl_mem_Xs hx.1, isRS_cpl.mpr hx.2.1, by simp [cpl, hx.2.2]⟩

/-- Next run of a lift. -/
lemma next_mem_Q {x : ℤ → Bool} {c : Bool} (hx : x ∈ Q c) :
    zsh (val (Dz x 0)) x ∈ Q (!c) ∧ Dz (zsh (val (Dz x 0)) x) = zsh 1 (Dz x) := by
  have hN := noTri_of_mem_Xs hx.1
  have e : rs x 1 = val (Dz x 0) := by
    have := rs_succ_eq hN hx.2.1 0; simpa using this
  have hl := letter_rs_succ hN hx.2.1 0
  rw [zero_add, rs_zero, hx.2.2] at hl
  rw [← e]
  exact ⟨⟨zsh_mem_Xs hx.1 _, isRS_zsh.mpr (by simpa using isRS_rs hN hx.2.1 1), by simpa using hl⟩,
    Dz_shift hN hx.2.1 1⟩

/-- Points whose lift with first letter `c` lies in `A`. -/
def Im (A : Set (ℤ → Bool)) (c : Bool) : Set (ℤ → Bool) := Dz '' (A ∩ Q c)

lemma measurableSet_Im (hA : MeasurableSet A) (c : Bool) : MeasurableSet (Im A c) :=
  (hA.inter (measurableSet_Q c)).image_of_measurable_injOn measurable_Dz
    fun _ hx _ hy h => lift_unique hx.2 hy.2 h

lemma mem_Im {x : ℤ → Bool} {c : Bool} (hx : x ∈ Q c) : Dz x ∈ Im A c ↔ x ∈ A :=
  ⟨fun ⟨_, hy, h⟩ => lift_unique hy.2 hx h ▸ hy.1, fun h => ⟨x, ⟨h, hx⟩, rfl⟩⟩

lemma Im_subset (c : Bool) : Im A c ⊆ Xs := by
  rintro _ ⟨x, hx, rfl⟩; exact Dz_mem_Xs hx.2.1 hx.2.2.1

lemma exists_lift_Q {y : ℤ → Bool} (hy : y ∈ Xs) (c : Bool) : ∃ x ∈ Q c, Dz x = y := by
  obtain ⟨x, h1, h2, h3, h4⟩ := LZ.exists_smooth_lift c hy
  exact ⟨x, ⟨h1, h2, h3⟩, h4⟩

/-- **The step of the lifts.** -/
lemma Im_step {y : ℤ → Bool} (c : Bool) :
    zsh 1 y ∈ Im A (!c) ↔ y ∈ Im (zsh (val (y 0)) ⁻¹' A) c := by
  by_cases hy : y ∈ Xs
  · obtain ⟨x, hx, rfl⟩ := exists_lift_Q hy c
    obtain ⟨h1, h2⟩ := next_mem_Q hx
    rw [← h2, mem_Im h1, mem_Im hx]; rfl
  · refine iff_of_false (fun h => hy ?_) fun h => hy (Im_subset _ h)
    exact (inv_Xs.iff 1 y).mp (Im_subset _ h)

/-! ### Lock sets -/

/-- Lock sets. -/
structure Lk (E : Set (ℤ → Bool)) : Prop where
  meas : MeasurableSet E
  two : ∀ x, zsh 1 (zsh 1 x) ∈ E ↔ x ∈ E
  disj : ∀ x ∈ E, zsh 1 x ∉ E

lemma Lk.zsh_iff (h : Lk E) (k : ℤ) (x : ℤ → Bool) :
    zsh k x ∈ E ↔ if k.bodd then zsh 1 x ∈ E else x ∈ E := by
  have h2 : ∀ (n : ℕ) y, zsh (2 * n) y ∈ E ↔ y ∈ E := fun n => by
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [← h.two y, ← ih (zsh 1 (zsh 1 y)), zsh_zsh, zsh_zsh,
        show 2 * (n : ℤ) + 1 + 1 = 2 * ((n + 1 : ℕ) : ℤ) by push_cast; ring]
  have h3 : ∀ (n : ℤ) y, zsh (2 * n) y ∈ E ↔ y ∈ E := fun n y => by
    rcases Int.eq_nat_or_neg n with ⟨n, rfl | rfl⟩
    · exact h2 n y
    · rw [← h2 n (zsh (2 * -(n : ℤ)) y), zsh_zsh]; simp
  have hk := Int.bodd_add_div2 k
  cases hb : k.bodd
  · rw [hb] at hk; simp only [Bool.cond_false, zero_add] at hk
    rw [← hk, h3]; simp
  · rw [hb] at hk; simp only [Bool.cond_true] at hk
    rw [← hk, add_comm, ← zsh_zsh, h3]; simp

lemma Lk.shift (h : Lk E) : Lk (zsh 1 ⁻¹' E) :=
  ⟨measurable_zsh 1 h.meas, fun _ => h.two _, fun _ hx h' => h.disj _ hx h'⟩

/-- **Lemma 1.3(b), set form.** The points whose lift with letter `c` lies in a one-sided set form
a lock set. -/
lemma OneSided.lock (h : OneSided A) (c : Bool) : Lk (Im A c) := by
  have hs : ∀ y c, zsh 1 y ∈ Im A (!c) ↔ y ∈ Im A c := fun y c => by
    rw [Im_step]
    have : zsh (val (y 0)) ⁻¹' A = A := by ext x; exact h.inv.iff _ x
    rw [this]
  have hs' : ∀ y c, zsh 1 y ∈ Im A c ↔ y ∈ Im A (!c) := fun y c => by
    have := hs y (!c); rwa [Bool.not_not] at this
  refine ⟨measurableSet_Im h.inv.meas c, fun x => by rw [hs', hs], fun y hy h' => ?_⟩
  rw [hs'] at h'
  obtain ⟨x, hx, rfl⟩ := hy
  rw [← Dz_cpl, mem_Im (cpl_mem_Q hx.2)] at h'
  exact h.disj x hx.1 h'

lemma OneSided.lock_shift (h : OneSided A) (c : Bool) : zsh 1 ⁻¹' Im A c = Im A (!c) := by
  ext y
  have := Im_step (A := A) (y := y) (!c)
  rw [Bool.not_not] at this
  rw [mem_preimage, this]
  have : zsh (val (y 0)) ⁻¹' A = A := by ext x; exact h.inv.iff _ x
  rw [this]

/-- The one-sided set above a lock set. -/
def up (E : Set (ℤ → Bool)) : Set (ℤ → Bool) :=
  Xs ∩ ({x | x 0 = true} ∩ DD ⁻¹' E ∪ {x | x 0 = false} ∩ DD ⁻¹' (zsh 1 ⁻¹' E))

lemma Lk.up (h : Lk E) : OneSided (up E) := by
  refine ⟨.mk' ?_ fun x => ?_, fun x hx h' => ?_⟩
  · exact measurableSet_Xs.inter (((measurableSet_letter true).inter (measurable_DD h.meas)).union
      ((measurableSet_letter false).inter (measurable_DD (measurable_zsh 1 h.meas))))
  · simp only [FG.up, mem_inter_iff, inv_Xs.iff]
    refine and_congr_right fun hx => ?_
    have hN := noTri_of_mem_Xs hx
    obtain ⟨k, hk⟩ := exists_inRun hN 1
    simp only [mem_union, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage, hk.DD_eq hN]
    have hl : zsh 1 x 0 = (x 0 ^^ k.bodd) := by rw [← hk.letter hN]; simp
    rw [hl, zsh_zsh, h.zsh_iff k, h.zsh_iff (1 + k), Int.bodd_add]
    cases x 0 <;> cases k.bodd <;> simp
  · simp only [FG.up, mem_inter_iff, mem_union, Set.mem_ofPred_eq, mem_preimage, DD_cpl] at hx h'
    have e : cpl x 0 = !x 0 := rfl
    rw [e] at h'
    have := h.disj (DD x)
    cases hx0 : x 0 <;> simp [hx0] at hx h' <;> tauto

/-- Null sets of the derivative. -/
lemma palm_null (hμ : μ ∈ MX) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    Palm μ S = 0 ↔ μ (Bs ∩ Dz ⁻¹' S) = 0 := by
  have := MX.prob hμ
  rw [Palm_apply μ hS, mul_eq_zero, ENNReal.inv_eq_zero]
  simp [measure_ne_top]

/-- **Lemma 1.3(a), set form.** The derivative of a symmetric law has no lock. -/
theorem Sym.palm_lock (hμ : μ ∈ MX) (h : Sym μ) (hE : Lk E) : Palm μ E = 0 := by
  rw [palm_null hμ hE.meas]
  have h1 := h _ hE.up
  have h2 := h _ hE.up.cpl
  refine measure_mono_null (t := up E ∪ (cpl ⁻¹' up E ∪ Xsᶜ)) ?_
    (measure_union_null h1 (measure_union_null h2 hμ.2.2))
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

/-! ### Positive invariant sets and the derivative -/

/-- A positive invariant set meets the run starts in positive mass. -/
lemma Inv.inter_Bs (hμ : μ ∈ MX) (h : Inv A) (hA : μ A ≠ 0) : μ (A ∩ Bs) ≠ 0 := by
  intro h0
  refine hA (measure_mono_null (t := Xsᶜ ∪ ((A ∩ Bs) ∪ zsh (-1) ⁻¹' (A ∩ Bs))) ?_ ?_)
  · intro x hx
    by_cases hX : x ∈ Xs
    · right
      by_cases hB : IsRS x 0
      · exact Or.inl ⟨hx, mem_Bs_iff.mpr hB⟩
      · refine Or.inr ⟨(h.iff _ _).mpr hx, mem_Bs_iff.mpr (isRS_zsh.mpr ?_)⟩
        intro h'
        rw [IsRS, not_not] at hB
        refine noTri_of_mem_Xs hX (-2) ⟨?_, ?_⟩
        · simpa using h'
        · simpa using hB
    · exact Or.inl hX
  · refine measure_union_null hμ.2.2 (measure_union_null h0 ?_)
    rw [(mp_zsh hμ (-1)).measure_preimage (h.meas.inter measurableSet_Bs).nullMeasurableSet]
    exact h0

/-- The derivative charges a set iff the law charges its pull-back. -/
lemma palm_pull (hμ : μ ∈ MX) (h : Inv A) : Palm μ A = 0 ↔ μ (pull A) = 0 := by
  rw [palm_null hμ h.meas]
  have e : pull A ∩ Bs = Xs ∩ (Bs ∩ Dz ⁻¹' A) := by
    ext x
    simp only [pull, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [DD, hd_of_isRS (mem_Bs_iff.mp h3)] at h2; exact ⟨h1, h3, h2⟩
    · rintro ⟨h1, h3, h2⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      rw [DD, hd_of_isRS (mem_Bs_iff.mp h3)]; exact h2
  constructor
  · intro h0
    by_contra hne
    refine h.pull.inter_Bs hμ hne ?_
    rw [e]; exact measure_mono_null inter_subset_right h0
  · intro h0
    refine measure_mono_null (t := (pull A ∩ Bs) ∪ Xsᶜ) ?_
      (measure_union_null (measure_mono_null inter_subset_left h0) hμ.2.2)
    intro x hx
    by_cases hX : x ∈ Xs
    · left; rw [e]; exact ⟨hX, hx⟩
    · exact Or.inr hX

/-! ### No locked-free-free -/

/-- Sign of the lift with letter `c` relative to a lock set: `1`, `-1`, or `0` off the support. -/
noncomputable def sg (E : Set (ℤ → Bool)) (c : Bool) (y : ℤ → Bool) : ℤ :=
  (Im E c).indicator 1 y - (Im (zsh 1 ⁻¹' E) c).indicator 1 y

lemma measurable_sg (hE : Lk E) (c : Bool) : Measurable (sg E c) :=
  (measurable_one.indicator (measurableSet_Im hE.meas c)).sub
    (measurable_one.indicator (measurableSet_Im hE.shift.meas c))

lemma sg_eq (hE : Lk E) {x : ℤ → Bool} {c : Bool} (hx : x ∈ Q c) :
    (x ∈ E ∧ zsh 1 x ∉ E ∧ sg E c (Dz x) = 1) ∨ (x ∉ E ∧ zsh 1 x ∈ E ∧ sg E c (Dz x) = -1) ∨
      (x ∉ E ∧ zsh 1 x ∉ E ∧ sg E c (Dz x) = 0) := by
  classical
  have h1 : (Dz x ∈ Im E c) ↔ x ∈ E := mem_Im hx
  have h2 : (Dz x ∈ Im (zsh 1 ⁻¹' E) c) ↔ zsh 1 x ∈ E := mem_Im hx
  have h3 := hE.disj x
  simp only [sg, indicator_apply, h1, h2]
  by_cases a : x ∈ E <;> by_cases b : zsh 1 x ∈ E <;> simp [a, b] at h3 ⊢

lemma sg_cases (E : Set (ℤ → Bool)) (c : Bool) (y : ℤ → Bool) :
    sg E c y = 0 ∨ sg E c y = 1 ∨ sg E c y = -1 := by
  classical
  simp only [sg, indicator_apply]; split_ifs <;> simp

lemma sg_step (hE : Lk E) (c : Bool) (y : ℤ → Bool) :
    sg E (!c) (zsh 1 y) = (if y 0 then 1 else -1) * sg E c y := by
  classical
  have a1 := Im_step (A := E) (y := y) c
  have a2 := Im_step (A := zsh 1 ⁻¹' E) (y := y) c
  have e2 : zsh 1 ⁻¹' (zsh 1 ⁻¹' E) = E := by ext x; exact hE.two x
  have e3 : zsh 2 ⁻¹' E = E := by
    ext x; have := hE.two x; rw [zsh_zsh] at this; exact this
  have e4 : zsh 2 ⁻¹' (zsh 1 ⁻¹' E) = zsh 1 ⁻¹' E := by
    ext x; have := hE.two (zsh 1 x); rw [zsh_zsh, zsh_zsh] at this
    simp only [mem_preimage, zsh_zsh]; exact this
  simp only [sg, indicator_apply, a1, a2]
  cases y 0
  · simp only [val]; simp [e2]
  · simp only [val]; simp [e3, e4]

/-- **Lemma 1.4 (no locked-free-free).** If a law is carried by a one-sided set, then its first and
second derivatives are not both symmetric. -/
theorem no_LFF (hμ : μ ∈ MX) (hA : OneSided A) (h1 : μ Aᶜ = 0) (hs1 : Sym (Palm μ))
    (hs2 : Sym (Palm (Palm μ))) : False := by
  have := MX.prob hμ
  have hM1 := MX.palm_mem hμ
  have hM2 := MX.palm_mem hM1
  have := MX.prob hM1
  have := MX.prob hM2
  have c1 := hs1.map_cpl hM1.2.1
  have c2 := hs2.map_cpl hM2.2.1
  set E := Im A true
  have hE : Lk E := hA.lock true
  have hE' : zsh 1 ⁻¹' E = Im A false := hA.lock_shift true
  -- the lock set and its shift carry `Palm μ`
  have f1 : Palm μ (E ∪ zsh 1 ⁻¹' E)ᶜ = 0 := by
    rw [palm_null hμ (hE.meas.union hE.shift.meas).compl]
    refine measure_mono_null (t := Aᶜ ∪ Xsᶜ) ?_ (measure_union_null h1 hμ.2.2)
    rintro x ⟨hB, hx⟩
    by_contra hc
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hc
    refine hx ?_
    have hQ : x ∈ Q (x 0) := ⟨hc.2, mem_Bs_iff.mp hB, rfl⟩
    have := (mem_Im (A := A) hQ).mpr hc.1
    cases h : x 0
    · rw [h] at this; right; rw [hE']; exact this
    · rw [h] at this; left; exact this
  have f1c : Palm μ (cpl ⁻¹' (E ∪ zsh 1 ⁻¹' E)ᶜ) = 0 := by
    rw [← Measure.map_apply measurable_cpl' (hE.meas.union hE.shift.meas).compl, c1]; exact f1
  -- both signs are defined, almost surely
  have f2 : ∀ c, Palm (Palm μ) {y | sg E c y = 0} = 0 := fun c => by
    have hm : MeasurableSet {y | sg E c y = 0} := measurable_sg hE c (measurableSet_singleton 0)
    rw [palm_null hM1 hm]
    refine measure_mono_null (t := ((E ∪ zsh 1 ⁻¹' E)ᶜ ∪ cpl ⁻¹' (E ∪ zsh 1 ⁻¹' E)ᶜ) ∪ Xsᶜ) ?_
      (measure_union_null (measure_union_null f1 f1c) hM1.2.2)
    rintro x ⟨hB, hx⟩
    by_contra hc
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_preimage] at hc
    obtain ⟨⟨h2, h3⟩, h4⟩ := hc
    have hQ : x ∈ Q (x 0) := ⟨h4, mem_Bs_iff.mp hB, rfl⟩
    have hx : sg E c (Dz x) = 0 := hx
    by_cases h : x 0 = c
    · rw [h] at hQ
      rcases sg_eq hE hQ with ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩
      · omega
      · omega
      · tauto
    · have hQ' := cpl_mem_Q hQ
      rw [show (!x 0) = c by revert h; cases x 0 <;> cases c <;> simp] at hQ'
      rw [← Dz_cpl] at hx
      rcases sg_eq hE hQ' with ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩
      · omega
      · omega
      · tauto
  -- the invariant sign
  set ε : (ℤ → Bool) → ℤ := fun y => sg E true y * sg E false y with hε
  have hεm : Measurable ε := (measurable_sg hE true).mul (measurable_sg hE false)
  have hst : ∀ y, sg E true (zsh 1 y) = (if y 0 then 1 else -1) * sg E false y :=
    fun y => sg_step hE false y
  have hsf : ∀ y, sg E false (zsh 1 y) = (if y 0 then 1 else -1) * sg E true y :=
    fun y => sg_step hE true y
  have hεi : ∀ y, ε (zsh 1 y) = ε y := fun y => by
    simp only [hε, hst, hsf]; split_ifs <;> ring
  have hZ : Inv {y | ε y = 1} := .mk' (hεm (measurableSet_singleton 1)) fun y => by
    simp only [Set.mem_ofPred_eq, hεi]
  have f3 := hs2.ae_iff hZ
  -- the lock of the second derivative
  set H : Set (ℤ → Bool) := {y | ε y ≠ 0 ∧ ε (cpl y) ≠ 0 ∧ ε (cpl y) = ε y ∧
    sg E true y * sg E true (cpl y) = 1}
  have hmc : ∀ {f : (ℤ → Bool) → ℤ}, Measurable f → Measurable fun y => f (cpl y) :=
    fun h => h.comp measurable_cpl'
  have key : ∀ y, zsh 1 y ∈ H ↔ ε y ≠ 0 ∧ ε (cpl y) ≠ 0 ∧ ε (cpl y) = ε y ∧
      sg E true y * sg E true (cpl y) = -1 := fun y => by
    simp only [H, Set.mem_ofPred_eq, OM.cpl_zsh, hεi, hst]
    refine and_congr_right fun a1 => and_congr_right fun a2 => and_congr_right fun a3 => ?_
    have e : cpl y 0 = !y 0 := rfl
    simp only [hε] at a1 a2 a3
    rw [e]
    rcases sg_cases E true y with h | h | h <;> rcases sg_cases E false y with h' | h' | h' <;>
      rcases sg_cases E true (cpl y) with g | g | g <;>
      rcases sg_cases E false (cpl y) with g' | g' | g' <;>
      simp only [h, h', g, g'] at a1 a2 a3 ⊢ <;> cases y 0 <;> simp at a1 a2 a3 ⊢
  have hH : Lk H := by
    refine ⟨?_, fun y => ?_, fun y hy h' => ?_⟩
    · exact ((hεm (measurableSet_singleton 0)).compl).inter
        (((hmc hεm) (measurableSet_singleton 0)).compl.inter
          ((measurableSet_eq_fun (hmc hεm) hεm).inter
            (((measurable_sg hE true).mul (hmc (measurable_sg hE true)))
              (measurableSet_singleton 1))))
    · rw [key]
      simp only [OM.cpl_zsh, hεi, hst, H, Set.mem_ofPred_eq]
      refine and_congr_right fun a1 => and_congr_right fun a2 => and_congr_right fun a3 => ?_
      have e : cpl y 0 = !y 0 := rfl
      simp only [hε] at a1 a2 a3
      rw [e]
      rcases sg_cases E true y with h | h | h <;> rcases sg_cases E false y with h' | h' | h' <;>
        rcases sg_cases E true (cpl y) with g | g | g <;>
        rcases sg_cases E false (cpl y) with g' | g' | g' <;>
        simp only [h, h', g, g'] at a1 a2 a3 ⊢ <;> cases y 0 <;> simp at a1 a2 a3 ⊢
    · have := ((key y).mp h').2.2.2
      have := hy.2.2.2
      omega
  have g1 := hs1.palm_lock hM1 hH
  have g2 := hs1.palm_lock hM1 hH.shift
  have f2c : ∀ c, Palm (Palm μ) (cpl ⁻¹' {y | sg E c y = 0}) = 0 := fun c => by
    have hm : MeasurableSet {y | sg E c y = 0} := measurable_sg hE c (measurableSet_singleton 0)
    rw [← Measure.map_apply measurable_cpl' hm, c2]
    exact f2 c
  have : ∀ᵐ y ∂(Palm (Palm μ)), False := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp g1, measure_eq_zero_iff_ae_notMem.mp g2,
      measure_eq_zero_iff_ae_notMem.mp (f2 true), measure_eq_zero_iff_ae_notMem.mp (f2 false),
      measure_eq_zero_iff_ae_notMem.mp (f2c true), measure_eq_zero_iff_ae_notMem.mp (f2c false), f3]
      with y a1 a2 a3 a4 a5 a6 a7
    rw [mem_preimage, key] at a2
    simp only [H, Set.mem_ofPred_eq, mem_preimage, hε] at a1 a2 a3 a4 a5 a6 a7
    rcases sg_cases E true y with h | h | h <;> rcases sg_cases E false y with h' | h' | h' <;>
      rcases sg_cases E true (cpl y) with g | g | g <;>
      rcases sg_cases E false (cpl y) with g' | g' | g' <;>
      simp [h, h', g, g'] at a1 a2 a3 a4 a5 a6 a7
  rw [ae_iff] at this
  simp at this

/-! ### The two-level split -/

/-- The normalised restriction of a law to an invariant set. -/
noncomputable def cnd (μ : Measure (ℤ → Bool)) (A : Set (ℤ → Bool)) : Measure (ℤ → Bool) :=
  (μ A)⁻¹ • μ.restrict A

lemma cnd_apply (hA : MeasurableSet A) (S : Set (ℤ → Bool)) :
    cnd μ A S = (μ A)⁻¹ * μ (S ∩ A) := by
  rw [cnd, smul_apply, Measure.restrict_apply' hA, smul_eq_mul]

lemma cnd_ac (A : Set (ℤ → Bool)) : cnd μ A ≪ μ :=
  (Measure.smul_absolutelyContinuous).trans Measure.restrict_le_self.absolutelyContinuous

lemma cnd_mem (hμ : μ ∈ MX) (hA : Inv A) (h0 : μ A ≠ 0) : cnd μ A ∈ MX := by
  have := MX.prob hμ
  refine ⟨⟨?_⟩, ⟨measurable_zsh 1, Measure.ext fun S hS => ?_⟩, cnd_ac A hμ.2.2⟩
  · rw [cnd_apply hA.meas, univ_inter, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]
  · rw [Measure.map_apply (measurable_zsh 1) hS, cnd_apply hA.meas, cnd_apply hA.meas]
    congr 1
    conv_lhs => rw [← hA.2, ← preimage_inter]
    exact hμ.2.1.measure_preimage (hS.inter hA.meas).nullMeasurableSet

lemma cnd_compl (hA : MeasurableSet A) : cnd μ A Aᶜ = 0 := by
  rw [cnd_apply hA, compl_inter_self, measure_empty, mul_zero]

/-- The derivative is monotone for absolute continuity. -/
lemma palm_ac {ν : Measure (ℤ → Bool)} (hν : ν ≪ μ) (hμ : μ ∈ MX) (hν' : ν ∈ MX) :
    Palm ν ≪ Palm μ := by
  refine Measure.AbsolutelyContinuous.mk fun S hS h => ?_
  rw [palm_null hν' hS]; exact hν ((palm_null hμ hS).mp h)

/-- **Consequence of Lemma 1.4.** If a law is not symmetric, some one-sided set of positive mass
lies over a one-sided set one or two derivatives up. -/
theorem exists_two_sided_split (hμ : μ ∈ MX) (h : ¬ Sym μ) :
    ∃ A B, OneSided A ∧ OneSided B ∧ μ A ≠ 0 ∧ (A ⊆ pull B ∨ A ⊆ pull (pull B)) := by
  simp only [Sym, not_forall] at h
  obtain ⟨A, hA, h0⟩ := h
  have hη := cnd_mem hμ hA.inv h0
  have hη1 := MX.palm_mem hη
  have hn := no_LFF hη hA (cnd_compl hA.inv.meas)
  have fin : ∀ B, Inv B → cnd μ A B ≠ 0 → μ (A ∩ B) ≠ 0 := fun B _ h1 h2 => h1 (by
    rw [cnd_apply hA.inv.meas, inter_comm, h2, mul_zero])
  by_cases h1 : Sym (Palm (cnd μ A))
  · have h2 : ¬ Sym (Palm (Palm (cnd μ A))) := hn h1
    simp only [Sym, not_forall] at h2
    obtain ⟨B, hB, hB0⟩ := h2
    rw [palm_pull hη1 hB.inv, palm_pull hη hB.inv.pull] at hB0
    exact ⟨A ∩ pull (pull B), B, hA.inter hB.inv.pull.pull, hB, fin _ hB.inv.pull.pull hB0,
      Or.inr inter_subset_right⟩
  · simp only [Sym, not_forall] at h1
    obtain ⟨B, hB, hB0⟩ := h1
    rw [palm_pull hη hB.inv] at hB0
    exact ⟨A ∩ pull B, B, hA.inter hB.inv.pull, hB, fin _ hB.inv.pull hB0,
      Or.inl inter_subset_right⟩

end FG
end Kol
