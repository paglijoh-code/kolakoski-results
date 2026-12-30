import TowSix
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Probability.Independence.InfinitePi

/-! # One ray of the Kolakoski recursion: rays from independent double descents

`results/measures/one-ray`, Section 5. A ray is written as a sequence of double descents, each with a coin that
decides whether the reflection is applied. Independent descents and coins give the length law. -/

namespace Kol.Tow
open Kol.DZ hiding lp
open Kol.DZ.Ray Kol.OM Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- One double descent with its coin. -/
abbrev De := ℕ × Bool
/-- Sequences of double descents. -/
abbrev Om := ℕ → De

/-- The law of one double descent. -/
noncomputable def dl : Measure De :=
  Measure.sum fun j => pL j • (Measure.dirac (j, false) + Measure.dirac (j, true))

lemma lint_dl (F : De → ℝ≥0∞) : ∫⁻ a, F a ∂dl = ∑' j, pL j * (F (j, false) + F (j, true)) := by
  rw [dl, lintegral_sum_measure]
  refine tsum_congr fun j => ?_
  rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul]

instance : IsProbabilityMeasure dl := ⟨by
  rw [← lintegral_one, lint_dl]
  simp only [one_add_one_eq_two]
  rw [ENNReal.tsum_mul_right, pL_sum, ENNReal.inv_mul_cancel (by simp) (by simp)]⟩

/-- Independent double descents. -/
noncomputable def om : Measure Om := Measure.infinitePi fun _ => dl
instance : IsProbabilityMeasure om := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

/-- Forget the first double descent. -/
def sh1 (w : Om) : Om := fun i => w (i + 1)
/-- Put a double descent in front. -/
def cn (a : De) (w : Om) : Om
  | 0 => a
  | i + 1 => w i

lemma measurable_sh1 : Measurable sh1 := Measurable.of_eval fun i => measurable_pi_apply (i + 1)
lemma measurable_cn : Measurable fun z : De × Om => cn z.1 z.2 := by
  refine Measurable.of_eval fun i => ?_
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

lemma om_cn : (dl.prod om).map (fun z => cn z.1 z.2) = om := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  classical
  let t' (i : ℕ) : Set De := if i ∈ s then t i else Set.univ
  have mt (i : ℕ) : MeasurableSet (t' i) := .of_discrete
  let n := s.sup id
  have hs : s ⊆ Finset.range (n + 1) := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have e : (s : Set ℕ).pi t = (Finset.range (n + 1) : Set ℕ).pi t' := by
    ext x
    simp only [Set.mem_pi, Finset.mem_coe]
    constructor
    · intro h i _
      by_cases g : i ∈ s
      · simpa [t', g] using h i g
      · simp [t', g]
    · intro h i g
      simpa [t', g] using h i (hs g)
  have e2 : ∏ i ∈ s, dl (t i) = ∏ i ∈ Finset.range (n + 1), dl (t' i) := by
    rw [← Finset.prod_subset hs (f := fun i => dl (t' i)) (fun i _ g => by simp [t', g])]
    exact Finset.prod_congr rfl fun i g => by simp [t', g]
  have e3 : (fun z : De × Om => cn z.1 z.2) ⁻¹' (Finset.range (n + 1) : Set ℕ).pi t' =
      t' 0 ×ˢ (Finset.range n : Set ℕ).pi fun i => t' (i + 1) := by
    ext ⟨d, w⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range, Set.mem_prod]
    constructor
    · exact fun h => ⟨h 0 (by omega), fun i hi => h (i + 1) (by omega)⟩
    · rintro ⟨h1, h2⟩ (_ | i) hi
      · exact h1
      · exact h2 i (by omega)
  rw [e, e2, Measure.map_apply measurable_cn (.pi (Finset.countable_toSet _) fun i _ => mt i), e3,
    Measure.prod_prod, om, Measure.infinitePi_pi _ fun i _ => mt _, Finset.prod_range_succ', mul_comm]

lemma mp_sh1 : MeasurePreserving sh1 om om := by
  refine ⟨measurable_sh1, ?_⟩
  conv_lhs => rw [← om_cn]
  rw [Measure.map_map measurable_sh1 measurable_cn]
  exact Measure.map_snd_prod.trans (by rw [measure_univ, one_smul])

lemma sh1_iter (n : ℕ) (w : Om) (i : ℕ) : sh1^[n] w i = w (i + n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', sh1, ih]; congr 1; omega

/-- The shift on independent double descents is ergodic. -/
theorem erg_sh1 : Ergodic sh1 om := by
  refine ⟨mp_sh1, .of_preimage_eq_of_measurable measurable_sh1 mp_sh1.quasiMeasurePreserving fun s hs h => ?_⟩
  let m (i : ℕ) : MeasurableSpace Om := MeasurableSpace.comap (fun w : Om => w i) inferInstance
  have hi : iIndep m om := (iIndepFun_iff_iIndep _ _ _).1
    (iIndepFun_infinitePi (P := fun _ : ℕ => dl) (X := fun _ x => x) fun _ => measurable_id)
  have hle (i : ℕ) : m i ≤ MeasurableSpace.pi := (measurable_pi_apply i).comap_le
  have ht : MeasurableSet[limsup m atTop] s := by
    rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
    intro n
    have h1 : @Measurable Om Om (⨆ i, ⨆ (_ : i ≥ n), m i) inferInstance sh1^[n] := by
      refine @Measurable.of_eval _ _ _ (⨆ i, ⨆ (_ : i ≥ n), m i) _ _ fun i => ?_
      have : (fun w : Om => sh1^[n] w i) = fun w => w (i + n) := funext fun w => sh1_iter n w i
      rw [this]
      exact (comap_measurable (fun w : Om => w (i + n))).mono
        (le_iSup₂_of_le (f := fun i (_ : i ≥ n) => m i) (i + n) (Nat.le_add_left n i) le_rfl) le_rfl
    have h2 : sh1^[n] ⁻¹' s = s := by
      clear h1
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ, Set.preimage_comp, ih, h]
    rw [← h2]; exact h1 hs
  rw [eventuallyEmptyOrUniv_iff]
  rcases measure_zero_or_one_of_measurableSet_limsup_atTop hle hi ht with h0 | h1
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h0)
  · exact Or.inl ((prob_compl_eq_zero_iff hs).2 h1)

/-- The ray over y given by a double descent and its coin. -/
def Td (a : De) (y : R) : R := if a.2 then rho (put a.1 y) else put a.1 y

lemma Td_congr {n : ℕ} (a : De) {y z : R} (h : Agr n y z) : Agr (n + 1) (Td a y) (Td a z) := by
  have h1 : Agr (n + 1) (put a.1 y) (put a.1 z) := (put_congr a.1 h).mono (by omega)
  unfold Td; split_ifs
  · exact rho_congr h1
  · exact h1

lemma measurable_Td (a : De) : Measurable (Td a) := by
  unfold Td; split_ifs
  · exact measurable_rho.comp (measurable_put _)
  · exact measurable_put _

/-- The first n double descents, over the ray of zeros. -/
def Ph' : ℕ → Om → R
  | 0, _ => fun _ => false
  | n + 1, w => Td (w 0) (Ph' n (sh1 w))
/-- The ray of a sequence of double descents. -/
def Fi (w : Om) : R := fun i => Ph' (i + 1) w i

lemma Ph_agr (n : ℕ) : ∀ (k : ℕ) (w : Om), Agr n (Ph' (n + k) w) (Ph' n w) := by
  induction n with
  | zero => exact fun k w i hi => absurd hi (by omega)
  | succ n ih =>
    intro k w
    rw [Nat.add_right_comm]
    exact Td_congr _ (ih k _)

lemma Fi_agr (n : ℕ) (w : Om) : Agr n (Fi w) (Ph' n w) := fun i hi => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
  exact (Ph_agr (i + 1) k w i (by omega)).symm.trans (by rw [show i + 1 + k = i + k + 1 by omega])

lemma Fi_eq (w : Om) : Fi w = Td (w 0) (Fi (sh1 w)) := eq_of_agr fun n =>
  (((Fi_agr (n + 1) w).trans (Td_congr _ (Fi_agr n (sh1 w)).symm))).mono n.le_succ

lemma measurable_Ph (n : ℕ) : Measurable (Ph' n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h : Measurable fun p : R × De => Td p.2 p.1 :=
      measurable_from_prod_countable_left fun a => measurable_Td a
    exact h.comp ((ih.comp measurable_sh1).prodMk (measurable_pi_apply 0))

lemma measurable_Fi : Measurable Fi :=
  Measurable.of_eval fun i => (measurable_pi_apply i).comp (measurable_Ph (i + 1))

/-- **The ray of independent double descents has the length law.** -/
theorem Fi_law : om.map Fi = nm := by
  have hp : IsProbabilityMeasure (om.map Fi) := Measure.isProbabilityMeasure_map_iff measurable_Fi.aemeasurable |>.2 inferInstance
  refine Sys_unique (p := pL) (Measure.ext fun S hS => ?_) nm_stat
  have m1 (a : De) : MeasurableSet (Td a ⁻¹' S) := measurable_Td a hS
  have h : om.map Fi S = ∫⁻ a, om.map Fi (Td a ⁻¹' S) ∂dl := by
    rw [Measure.map_apply measurable_Fi hS]
    conv_lhs => rw [← om_cn]
    rw [Measure.map_apply measurable_cn (measurable_Fi hS),
      Measure.prod_apply (measurable_cn (measurable_Fi hS))]
    refine lintegral_congr fun a => ?_
    rw [Measure.map_apply measurable_Fi (m1 a)]
    congr 1; ext w
    simp only [Set.mem_preimage]
    rw [Fi_eq (cn a w)]; rfl
  rw [h, lint_dl, Sys_apply _ _ hS]
  simp only [mul_add]
  rw [tsum_add]; rfl

lemma ae_Fi {P : R → Prop} (h : ∀ᵐ v ∂nm, P v) : ∀ᵐ w ∂om, P (Fi w) := by
  rw [← Fi_law] at h; exact ae_of_ae_map measurable_Fi.aemeasurable h

lemma LL_Td (n : ℕ) (a : De) (y : R) : LL n (Td a y) = LL n (put a.1 y) := by
  unfold Td; split_ifs
  · exact LL_rho n _
  · rfl

end Kol.Tow
