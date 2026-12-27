/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.OMHull

/-!
# Omission markers: Theorem C and Corollary 4.1 (omission-markers NOTE.md §4)

`Misses h y`: the typed key `y` of depth `h` does not occur in K.

* `thmC_a`, `thmC_b`, `thmC_c`: **Theorem C**.
* `cor41`: **Corollary 4.1**.
* `contrapositive`: the contrapositive after Corollary 4.1.
* `depth_le_two`: every typed key of depth at most `2` occurs in K (§6).
-/

namespace Kol
namespace OM

open List TT Set MeasureTheory
open FC (Yh)

lemma no_high_rank {h : ℕ} {y : List Bool} (hy : Misses h y) {Y : Set (ℤ → Bool)} (hY : Y ⊆ Yh) :
    ∀ V ∈ Lg Y, ¬ InB (2 ^ h - 1) V := by
  intro V hV
  obtain ⟨p, hp⟩ := Lg_Yh (Lg_mono hY hV)
  rw [← hp]; exact rank_le hy p _

lemma mixed {Y : Set (ℤ → Bool)} (hY : Y ⊆ Yh) (hne : Y.Nonempty) : ∃ v ∈ Lg Y, InB 0 v := by
  obtain ⟨x, hx⟩ := hne
  have hT := noTri_of_mem_Yh (hY hx) 0
  refine ⟨wd x 0 3, wd_mem_Lg hx 0 3, ?_⟩
  simp only [zero_add] at hT
  have e : wd x 0 3 = [x 0, x 1, x 2] := by simp [wd, List.ofFn_succ]
  rw [e, InB]
  norm_num at hT
  revert hT
  cases x 0 <;> cases x 1 <;> cases x 2 <;> simp

/-- Steps 1 and 2 for a shift-invariant `Y ⊆ X_K` whose derivative has a directed language. -/
lemma marker_core {h : ℕ} {y : List Bool} (hy : Misses h y) {Y : Set (ℤ → Bool)} (hY : Y ⊆ Yh)
    (hS : ∀ x ∈ Y, ∀ k, zsh k x ∈ Y) (hne : (DA Y).Nonempty) (hZ : Directed (DA Y)) :
    (∃ w, Marker Y w) ∨ ∃ w, Marker (DA Y) w :=
  marker_of_rank (fun _ hx => noTri_of_mem_Yh (hY hx)) hS hZ (mixed (DA_sub_Yh hY) hne)
    (no_high_rank hy (DA_sub_Yh hY))

/-- **Theorem C(a).** If K misses a typed key, then for every ergodic invariant law `ξ` on `X_K`,
`supp ξ` or `supp Dξ` has a parity marker. -/
theorem thmC_a {h : ℕ} {y : List Bool} (hy : Misses h y) {ξ : Measure (ℤ → Bool)}
    (hξ : ErgLaw ξ) : (∃ w, Marker ξ.support w) ∨ ∃ w, Marker (Palm ξ).support w := by
  have h2 := hξ.palm
  have := h2.prob
  have hd := h2.directed
  have hne : (Palm ξ).support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)
  rw [support_palm hξ] at hd hne ⊢
  exact marker_core hy hξ.support_sub (fun x hx k => hξ.support_inv hx k) hne hd

/-- The sign read off the positions of `w`: `1` if `w` occurs at an even position, else `-1`. -/
noncomputable def sgn (w : List Bool) (x : ℤ → Bool) : ℤ := by
  classical exact if ∃ a : ℤ, Even a ∧ wd x a w.length = w then 1 else -1

lemma sgn_values (w : List Bool) (x : ℤ → Bool) : sgn w x = 1 ∨ sgn w x = -1 := by
  unfold sgn; split_ifs <;> simp

lemma sgn_eq {Y : Set (ℤ → Bool)} {w : List Bool} (hw : Marker Y w) {x : ℤ → Bool} (hx : x ∈ Y)
    {a : ℤ} (ha : wd x a w.length = w) : sgn w x = if Even a then 1 else -1 := by
  classical
  have : (∃ a : ℤ, Even a ∧ wd x a w.length = w) ↔ Even a :=
    ⟨fun ⟨b, hb, h⟩ => by simpa using (hw.2 x hx b a h ha).add hb, fun h => ⟨a, h, ha⟩⟩
  unfold sgn; simp only [this]

lemma sgn_shift {Y : Set (ℤ → Bool)} {w : List Bool} (hw : Marker Y w) {x : ℤ → Bool} (hx : x ∈ Y)
    (hx' : zsh 1 x ∈ Y) {a : ℤ} (ha : wd x a w.length = w) : sgn w (zsh 1 x) = -sgn w x := by
  rw [sgn_eq hw hx ha, sgn_eq hw hx' (a := a - 1) (by rw [wd_zsh, sub_add_cancel]; exact ha)]
  by_cases h : Even a <;> simp [h]

lemma measurable_sgn (w : List Bool) : Measurable (sgn w) := by
  classical
  have : MeasurableSet {x : ℤ → Bool | ∃ a : ℤ, Even a ∧ wd x a w.length = w} := by
    have e : {x : ℤ → Bool | ∃ a : ℤ, Even a ∧ wd x a w.length = w} =
        ⋃ a : ℤ, ⋃ _ : Even a, {x | wd x a w.length = w} := by ext; simp
    rw [e]
    exact .iUnion fun a => .iUnion fun _ => measurableSet_wd a _ (· = w)
  exact Measurable.ite this measurable_const measurable_const

/-- The law `η` has a measurable lock, read from the parity of the position of any occurrence of a
marker `w`, and `w` occurs almost surely. -/
def MarkerLock (η : Measure (ℤ → Bool)) : Prop :=
  ∃ w, Marker η.support w ∧ (∀ᵐ x ∂η, ∃ a : ℤ, wd x a w.length = w) ∧
    ∃ f : (ℤ → Bool) → ℤ, Measurable f ∧ (∀ x, f x = 1 ∨ f x = -1) ∧
      (∀ᵐ x ∂η, f (zsh 1 x) = -f x) ∧
      ∀ᵐ x ∂η, ∀ a : ℤ, wd x a w.length = w → f x = if Even a then 1 else -1

/-- **Step 3.** A marker of the support of an ergodic law gives a measurable lock. -/
lemma ErgLaw.markerLock {η : Measure (ℤ → Bool)} (h : ErgLaw η) {w : List Bool}
    (hw : Marker η.support w) : MarkerLock η := by
  have := h.prob
  have hs : ∀ᵐ x ∂η, x ∈ η.support := Measure.support_mem_ae
  refine ⟨w, hw, h.ae_occurs hw.1, sgn w, measurable_sgn w, sgn_values w, ?_, ?_⟩
  · filter_upwards [hs, h.ae_occurs hw.1] with x hx ⟨a, ha⟩
    exact sgn_shift hw hx (h.support_inv hx 1) ha
  · filter_upwards [hs] with x hx a ha
    exact sgn_eq hw hx ha

lemma ErgLaw.iterate {ξ : Measure (ℤ → Bool)} (h : ErgLaw ξ) (j : ℕ) : ErgLaw (Palm^[j] ξ) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.palm

/-- **Theorem C(b).** For every `j`, one of `D^jξ`, `D^{j+1}ξ` has a measurable lock, given by the
parity of the position of any occurrence of a marker. -/
theorem thmC_b {h : ℕ} {y : List Bool} (hy : Misses h y) {ξ : Measure (ℤ → Bool)}
    (hξ : ErgLaw ξ) (j : ℕ) : MarkerLock (Palm^[j] ξ) ∨ MarkerLock (Palm^[j + 1] ξ) := by
  have hj := hξ.iterate j
  rw [Function.iterate_succ_apply']
  exact (thmC_a hy hj).imp (fun ⟨_, hw⟩ => hj.markerLock hw) fun ⟨_, hw⟩ => hj.palm.markerLock hw

/-- `A` has a continuous lock: a continuous `±1`-valued `f` on `A` with `f ∘ S = −f`. -/
def ContLock (A : Set (ℤ → Bool)) : Prop :=
  ∃ f : (ℤ → Bool) → ℤ, ContinuousOn f A ∧ (∀ x, f x = 1 ∨ f x = -1) ∧
    ∀ x ∈ A, f (zsh 1 x) = -f x

/-- **Step 4.** A marker of a minimal subsystem gives a continuous lock. -/
lemma MinSub.contLock {A : Set (ℤ → Bool)} (hA : MinSub A) {w : List Bool} (hw : Marker A w) :
    ContLock A := by
  refine ⟨sgn w, fun x hx => ?_, sgn_values w, fun x hx => ?_⟩
  · obtain ⟨a, ha⟩ := hA.occurs hw.1 hx
    refine (continuousWithinAt_const (b := sgn w x)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isClosed_wd a _ (· = w)).2.mem_nhds ha),
      self_mem_nhdsWithin] with z hz hzA
    rw [sgn_eq hw hx ha, sgn_eq hw hzA hz]
  · obtain ⟨a, ha⟩ := hA.occurs hw.1 hx
    exact sgn_shift hw hx ((hA.inv x).2 hx) ha

/-- **Theorem C(c).** For every minimal subsystem `A` of `X_K`, `A` or `DA` has a continuous
lock. -/
theorem thmC_c {h : ℕ} {y : List Bool} (hy : Misses h y) {A : Set (ℤ → Bool)} (hAY : A ⊆ Yh)
    (hA : MinSub A) : ContLock A ∨ ContLock (DA A) := by
  have hD := hA.deriv fun x hx => noTri_of_mem_Yh (hAY hx)
  exact (marker_core hy hAY (fun x hx k => (inv_all hA.inv k x).2 hx) hD.ne hD.directed).imp
    (fun ⟨_, hw⟩ => hA.contLock hw) fun ⟨_, hw⟩ => hD.contLock hw

lemma Dz_cpl (x : ℤ → Bool) : Dz (cpl x) = Dz x := by
  have hn : nxt (cpl x) = nxt x := by funext p; simp [nxt, cpl]
  have hp : prv (cpl x) = prv x := by funext p; simp [prv, cpl]
  have hr : rs (cpl x) = rs x := by funext k; simp only [rs, hn, hp]
  funext k; refine decide_eq_decide.2 ?_; rw [hr]; simp [cpl]

/-- **Corollary 4.1.** If K misses a typed key and `X_K` has a unique minimal subsystem, then (II)
holds: K has a parity lock. -/
theorem cor41 {h : ℕ} {y : List Bool} (hy : Misses h y) {A : Set (ℤ → Bool)} (hAY : A ⊆ Yh)
    (hA : MinSub A) (hU : ∀ A' ⊆ Yh, MinSub A' → A' = A) : CondII := by
  by_contra hII
  have hN : ∀ x ∈ A, NoTri x := fun x hx => noTri_of_mem_Yh (hAY hx)
  have hC : cpl ⁻¹' A = A := lemma32_unique (condI_iff.2 hII) hU
  have hD : DA A = A := hU _ (DA_sub_Yh hAY) (hA.deriv hN)
  obtain ⟨f, hf, hv, hs⟩ : ContLock A := by
    rcases thmC_c hy hAY hA with h | h
    · exact h
    · rwa [hD] at h
  have hDz : ∀ x ∈ A ∩ Bs, Dz x ∈ A := fun x hx => hD ▸ ⟨x, hx, rfl⟩
  let s : Bool → ℤ := fun b => if b then -1 else 1
  have hsn : ∀ b, s (!b) = -s b := by decide
  have hs0 : ∀ b, s b = 1 ∨ s b = -1 := by decide
  set g : (ℤ → Bool) → ℤ := fun x => f (Dz x) * s (x 0)
  have hg : ContinuousOn g (A ∩ Bs) :=
    (hf.comp continuous_Dz.continuousOn hDz).mul
      ((continuous_of_discreteTopology (f := s)).comp (continuous_apply (0 : ℤ))).continuousOn
  have hcl : IsClosed (A ∩ Bs) := hA.closed.inter isClopen_Bs.1
  -- `x` and its complement lie on different sides
  obtain ⟨_, x, hx, rfl⟩ := (hA.deriv hN).ne
  have hcx : cpl x ∈ A ∩ Bs :=
    ⟨by rw [← hC]; simpa [cpl_cpl] using hx.1, by simpa [Bs, cpl] using hx.2⟩
  have hgc : g (cpl x) = -g x := by simp only [g, Dz_cpl, cpl, hsn, mul_neg]
  have key : ∀ z ∈ A ∩ Bs, g z = 1 → False := by
    intro z hz hz1
    have := hA.ret_minimal hN (C := (A ∩ Bs) ∩ g ⁻¹' {1}) inter_subset_left ⟨z, hz, hz1⟩
      (hg.preimage_isClosed_of_isClosed hcl isClosed_singleton) fun u hu => by
        have h0 := mem_Bs_iff.1 hu.2
        have hT := hN u hu.1
        have e : g (ret u) = g u := by
          simp only [g, Dz_ret hT h0, ret_zero hT h0, hs _ (hDz u hu), hsn, neg_mul_neg]
        have hr : ret u ∈ A ∩ Bs := ⟨(inv_all hA.inv _ u).2 hu.1, ret_mem_Bs hT h0⟩
        simp only [Set.mem_inter_iff, Set.mem_preimage, e, hr.1, hr.2, hu.1, hu.2, true_and]
    have h1 : g x = 1 := (this.symm.subset hx).2
    have h2 : g (cpl x) = 1 := (this.symm.subset hcx).2
    omega
  have hgx : g x = 1 ∨ g x = -1 := by
    rcases hv (Dz x) with h | h <;> rcases hs0 (x 0) with h' | h' <;> simp [g, h, h']
  rcases hgx with h | h
  · exact key x hx h
  · exact key _ hcx (by rw [hgc, h]; norm_num)

/-- **Contrapositive.** If for a single ergodic law `ξ` on `X_K` neither `supp ξ` nor `supp Dξ` has
a parity marker, then K contains every typed key of every depth. -/
theorem contrapositive {ξ : Measure (ℤ → Bool)} (hξ : ErgLaw ξ)
    (h1 : ¬ ∃ w, Marker ξ.support w) (h2 : ¬ ∃ w, Marker (Palm ξ).support w) (h : ℕ)
    (y : List Bool) (hy : y.length = h + 1) : ∃ i, keyK h i = y := by
  by_contra hno
  push Not at hno
  exact (thmC_a ⟨hy, hno⟩ hξ).elim h1 h2

/-- §6: every typed key of depth at most `2` occurs in K. -/
theorem depth_le_two : ∀ h ≤ 2, ∀ y : List Bool, ¬ Misses h y := by
  have key : ∀ h ≤ 2, ∀ v : List.Vector Bool (h + 1), ∃ i < 60, keyK h i = v.1 := by
    decide +kernel
  intro h hh y ⟨hl, hy⟩
  obtain ⟨i, -, hi⟩ := key h hh ⟨y, hl⟩
  exact hy i hi

end OM
end Kol
