/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KcLen
import KolakoskiCore.TargetsBridge
import KolakoskiCore.DZHull
import KolakoskiCore.DekkingOmission

/-!
# Laws with full smooth support, and the anchor

`results/measures/keane-criteria`, Appendix B.1: `Full μ` says that every smooth word has positive
mass. It is the same to ask that every typed key has positive mass (`full_iff_keys`), and then
every open set that meets `X` has positive mass (`open_ne`). `lemmaB1` is Lemma B.1.
-/

namespace Kol
namespace Kc

open Finset Filter Topology MeasureTheory Kol.Keane
open Kol.FG
open Kol.TZ (tl th)
open Kol.TT (zsh MX Xs wd)
open Kol.OM (cpl)

variable {μ : Measure (ℤ → Bool)}

/-- Every smooth word has positive mass. -/
def Full (μ : Measure (ℤ → Bool)) : Prop :=
  ∀ w : List Bool, DB.Smooth w → 0 < μ {x | wd x 0 w.length = w}

lemma cyl {C : Set (ℤ → Bool)} (hC : IsOpen C) {x : ℤ → Bool} (hx : x ∈ C) :
    ∃ R : ℕ, ∀ y : ℤ → Bool, (∀ z : ℤ, |z| ≤ R → x z = y z) → y ∈ C := by
  obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.mp hC x hx
  refine ⟨I.sup Int.natAbs, fun y hy => hI fun i hi => ?_⟩
  have h1 : i.natAbs ≤ I.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hi
  rw [← hy i (by rw [Int.abs_eq_natAbs]; exact_mod_cast h1)]
  exact (hu i hi).2

lemma wd_get {x y : ℤ → Bool} {a b : ℤ} {n : ℕ} (h : wd x a n = wd y b n) {i : ℕ} (hi : i < n) :
    x (a + i) = y (b + i) := by
  have := congrFun (List.ofFn_injective h) ⟨i, hi⟩
  exact this

/-- With full support every open set that meets `X` has positive mass. -/
lemma open_ne (hμ : μ ∈ MX) (hF : Full μ) {C : Set (ℤ → Bool)} (hC : IsOpen C) {x : ℤ → Bool}
    (hx : x ∈ Xs) (hxC : x ∈ C) : 0 < μ C := by
  obtain ⟨R, hR⟩ := cyl hC hxC
  have h1 := hF (wd x (-R) (2 * R + 1)) (hx _ _)
  rw [TT.length_wd] at h1
  have h2 : {y | wd y 0 (2 * R + 1) = wd x (-R) (2 * R + 1)} ⊆ zsh R ⁻¹' C := fun y hy => by
    refine hR _ fun z hz => ?_
    rw [abs_le] at hz
    have := wd_get hy (i := (z + R).toNat) (by omega)
    rw [Int.toNat_of_nonneg (by omega), zero_add] at this
    rw [show (-(R : ℤ) + (z + R)) = z by ring] at this
    rw [← this]; rfl
  exact (h1.trans_le (measure_mono h2)).trans_eq
    ((TZ.mp_zsh hμ R).measure_preimage hC.measurableSet.nullMeasurableSet)

/-- A key of positive mass gives positive mass to every word inside its tile. -/
lemma tile_pos (hμ : μ ∈ MX) {n : ℕ} {y w : List Bool} (h : 0 < μ {x | kz n x = y})
    (hw : w <:+: Wty y) : 0 < μ {x | wd x 0 w.length = w} := by
  obtain ⟨A, B, e⟩ := hw
  by_contra hc
  have h0 : μ {x | wd x 0 w.length = w} = 0 := by simpa using hc
  have hm : MeasurableSet {x : ℤ → Bool | wd x 0 w.length = w} :=
    (isClopen_wd 0 w.length (· = w)).isOpen.measurableSet
  have h1 : μ (⋃ z : ℤ, zsh z ⁻¹' {x | wd x 0 w.length = w}) = 0 :=
    measure_iUnion_null fun z => by
      rw [(TZ.mp_zsh hμ z).measure_preimage hm.nullMeasurableSet, h0]
  refine h.ne' (measure_mono_null_ae ?_ h1)
  filter_upwards [TZ.ae_Xs hμ] with x hx hk
  refine Set.mem_iUnion.2 ⟨tl n x + A.length, ?_⟩
  have h2 := wd_tile n hx
  rw [show kz n x = y from hk, ← e] at h2
  have h3 : (th n x - tl n x).toNat = A.length + w.length + B.length := by
    have := congrArg List.length h2
    simpa [Nat.add_assoc] using this
  rw [h3, TT.wd_add, TT.wd_add] at h2
  have h4 := (List.append_inj h2 (by simp)).1
  have h5 := (List.append_inj h4 (by simp)).2
  change wd (zsh _ x) 0 _ = w
  rw [TT.wd_zsh, zero_add]; exact h5

/-- Every typed key is the key of a point of `X`. -/
lemma key_point {n : ℕ} {y : List Bool} (hy : y ∈ KS n) : ∃ x ∈ Xs, kz n x = y := by
  have h1 : 0 < nu.real {x | kz n x = y} := by
    rw [nu_kz hy, HH]
    have : 0 < Lty y := Lty_pos y (List.ne_nil_of_length_pos (by rw [mem_KS.1 hy]; omega))
    positivity
  by_contra hc
  push Not at hc
  refine h1.ne' ?_
  rw [measureReal_def, measure_mono_null (t := Xsᶜ) (fun x hx hX => hc x hX hx) nu_mem.2.2]
  rfl

/-- The input (I5), for laws: full support means that every typed key has positive mass. -/
theorem full_iff_keys (hμ : μ ∈ MX) :
    Full μ ↔ ∀ n, ∀ y ∈ KS n, 0 < μ {x | kz n x = y} := by
  constructor
  · intro h n y hy
    obtain ⟨x, hx, e⟩ := key_point hy
    exact open_ne hμ h (isClopen_kz n y).isOpen hx e
  · intro h w hw
    obtain ⟨n, hn⟩ := DZ.in_tile_two hw
    obtain ⟨ts, hl, hi⟩ := hn n le_rfl
    exact tile_pos hμ (h n (true :: ts) (mem_KS.2 (by simp [hl]))) hi

/-- A clopen set of positive mass under a row limit is met by the shifts of `K`. -/
lemma occurs (hμ : μ ∈ LL) {S : Set (ℤ → Bool)} (hS : IsClopen S) (h : 0 < μ S) :
    ∃ s : ℕ, zsh s Kz ∈ S := by
  have := MX.prob (LL_subset_MX hμ)
  obtain ⟨U, -, hT⟩ := LL_tables hμ
  have h1 : 0 < μ.real S := ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
  obtain ⟨r, hr⟩ := ((hT S hS).eventually (lt_mem_nhds h1)).exists
  by_contra hc
  classical
  push Not at hc
  rw [rho_real r hS.isOpen.measurableSet, Finset.filter_false_of_mem fun s _ => hc s] at hr
  simp at hr

lemma wd_nat (s n : ℕ) : wd Kz s n = seg s (s + n) := by
  rw [← ofFn_seg, wd]
  congr 1

/-- Full support of one row limit gives (Dek). -/
theorem dek_of_full (hμ : μ ∈ LL) (h : Full μ) : Tgt.Dekking := fun w hw => by
  obtain ⟨s, hs⟩ := occurs hμ (isClopen_wd 0 w.length (· = w)) (h w hw)
  refine ⟨s, ?_⟩
  change wd (zsh s Kz) 0 w.length = w at hs
  rwa [TT.wd_zsh, zero_add, wd_nat] at hs

/-- Under (Dek) every typed key occurs in `K`. -/
lemma key_of_dek (h : Tgt.Dekking) {n : ℕ} {y : List Bool} (hy : y ∈ KS n) : ∃ a, keyK n a = y := by
  obtain ⟨x, hx, e⟩ := key_point hy
  obtain ⟨R, hR⟩ := cyl (isClopen_kz n y).isOpen e
  obtain ⟨s, hs⟩ := h (wd x (-R) (2 * R + 1)) (hx _ _)
  rw [TT.length_wd, ← wd_nat] at hs
  have h1 : zsh ((s + R : ℕ) : ℤ) Kz ∈ {x | kz n x = y} := by
    refine hR _ fun z hz => ?_
    rw [abs_le] at hz
    have := wd_get hs (i := (z + R).toNat) (by omega)
    rw [Int.toNat_of_nonneg (by omega), show (-(R : ℤ) + (z + R)) = z by ring] at this
    rw [← this]
    change Kz _ = Kz _
    congr 1; push_cast; ring
  obtain ⟨a, ha⟩ := FG.exists_anc n (s + R)
  exact ⟨a, by rw [← (kz_Kz n ha).1]; exact h1⟩

/-- **Lemma B.1 (anchor).** (Dek) holds iff the key `(2; 1, …, 1, 0)` occurs in `K` for unboundedly
many numbers of ones. -/
theorem lemmaB1 : Tgt.Dekking ↔ Dek.AnchorUnbounded := by
  refine ⟨fun h H => ⟨H, le_rfl, key_of_dek h (mem_KS.2 ?_)⟩, Tgt.dekking_of_anchorUnbounded⟩
  simp [anchorKey]

/-- Both letters have positive mass under every invariant law on `X`. -/
lemma letter_pos (hμ : μ ∈ MX) {y : List Bool} (hy : y ∈ KS 0) : 0 < μ {x | kz 0 x = y} := by
  have := MX.prob hμ
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 (mem_KS.1 hy)
  by_contra hc
  have h0 : μ {x | kz 0 x = [c]} = 0 := by simpa using hc
  have h1 : μ (⋃ z : ℤ, zsh z ⁻¹' {x | kz 0 x = [c]}) = 0 := measure_iUnion_null fun z => by
    rw [(TZ.mp_zsh hμ z).measure_preimage (measurableSet_kz_eq 0 _).nullMeasurableSet, h0]
  have h2 : ∀ᵐ x ∂μ, False := by
    filter_upwards [TZ.ae_Xs hμ, measure_eq_zero_iff_ae_notMem.1 h1] with x hx hn
    have h3 : ∀ z, x z = !c := fun z => by
      by_contra h
      refine hn (Set.mem_iUnion.2 ⟨z, ?_⟩)
      change kz 0 (zsh z x) = [c]
      rw [kz_zero]
      change [x (0 + z)] = [c]
      rw [zero_add]
      revert h; cases x z <;> cases c <;> simp
    exact TT.noTri_of_mem_Xs hx 0 ⟨by rw [h3, h3], by rw [h3, h3]⟩
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h2
  exact IsProbabilityMeasure.ne_zero μ h2

end Kc
end Kol
