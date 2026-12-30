import UqLaw

/-!
# structure/unique-or-repeated, §1: moving up one row is ergodic
-/

namespace Kol.Uq
open MeasureTheory Set TT Dk FG
open TZ hiding lt
open Filter Topology
open scoped ENNReal

/-- Sets that depend on the row and on finitely many digits below. -/
def Al : Set (Set Om) := {S | MeasurableSet S ∧ ∃ m, ∀ w w' : Om, w.1 = w'.1 →
  (∀ i < m, w.2 i = w'.2 i) → (w ∈ S ↔ w' ∈ S)}

lemma Al_alg : IsSetAlgebra Al where
  empty_mem := ⟨.empty,0,fun _ _ _ _ => Iff.rfl⟩
  compl_mem := fun _ ⟨h,m,k⟩ => ⟨h.compl,m,fun w w' a b => not_congr (k w w' a b)⟩
  union_mem := fun _ _ ⟨h,m,k⟩ ⟨h',m',k'⟩ => ⟨h.union h',max m m',fun w w' a b =>
    or_congr (k w w' a fun i hi => b i (lt_max_of_lt_left hi))
      (k' w w' a fun i hi => b i (lt_max_of_lt_right hi))⟩

lemma Al_gen : (inferInstance : MeasurableSpace Om) = MeasurableSpace.generateFrom Al := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun S h => h.1)
  refine sup_le ?_ ?_
  · rintro S ⟨E,hE,rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨measurable_fst hE,0,fun w w' a _ => by rw [mem_preimage,mem_preimage,a]⟩
  · show MeasurableSpace.comap Prod.snd (⨆ i, MeasurableSpace.comap (fun e : De => e i) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun i => ?_
    rintro S ⟨E,⟨F,hF,rfl⟩,rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨measurable_snd (measurable_pi_apply i hF),i+1,fun w w' _ b => by
        simp only [mem_preimage]; rw [b i (Nat.lt_succ_self i)]⟩

lemma T_fst (m : ℕ) (w : Om) : (T^[m] w).1 = DD^[m] w.1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]; rfl

/-- The first m digits after m steps depend on the row alone. -/
lemma T_dig (m : ℕ) (w w' : Om) (h : w.1 = w'.1) : ∀ i < m, (T^[m] w).2 i = (T^[m] w').2 i := by
  induction m with
  | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
    intro i hi
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    cases i with
    | zero =>
      show dig (T^[m] w).1 = dig (T^[m] w').1
      rw [T_fst,T_fst,h]
    | succ i => exact ih i (by omega)

/-- An invariant set is a set of rows, up to mass 0. -/
lemma inv_row {A : Set Om} (hA : MeasurableSet A) (inv : T ⁻¹' A = A) :
    ∃ F : Set (ℤ → Bool), MeasurableSet F ∧ (Prod.fst ⁻¹' F : Set Om) =ᵐ[Q] A := by
  have ap (j : ℕ) : ∃ F : Set (ℤ → Bool), MeasurableSet F ∧
      Q (symmDiff A (Prod.fst ⁻¹' F)) ≤ ENNReal.ofReal ((1/2)^j) := by
    obtain ⟨S,⟨mS,m,hS⟩,le⟩ := (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (μ := Q)
      Al_alg Al_gen).approx A hA (measure_ne_top _ _) ((1/2)^j) (by positivity)
    refine ⟨{x | T^[m] (x,fun _ => 0) ∈ S},?_,?_⟩
    · exact ((measurable_T.iterate m).comp (measurable_id.prodMk measurable_const)) mS
    · have e : symmDiff A (Prod.fst ⁻¹' {x | T^[m] (x,fun _ => 0) ∈ S}) = T^[m] ⁻¹' (symmDiff A S) := by
        have i : T^[m] ⁻¹' A = A := by
          rw [preimage_iterate_eq]; exact Function.iterate_fixed inv m
        have k : (Prod.fst ⁻¹' {x | T^[m] (x,fun _ => 0) ∈ S} : Set Om) = T^[m] ⁻¹' S := by
          ext w
          exact hS _ _ (by rw [T_fst,T_fst]) (T_dig m _ _ rfl)
        rw [k]
        show A \ (T^[m] ⁻¹' S) ∪ (T^[m] ⁻¹' S) \ A = (T^[m] ⁻¹' A \ T^[m] ⁻¹' S) ∪ (T^[m] ⁻¹' S \ T^[m] ⁻¹' A)
        rw [i]
      rw [e,(T_mp.iterate m).measure_preimage (hA.symmDiff mS).nullMeasurableSet]
      exact le.le
  choose F mF hF using ap
  refine ⟨limsup F atTop,MeasurableSet.measurableSet_limsup mF,?_⟩
  have z : Q (limsup (fun j => symmDiff A (Prod.fst ⁻¹' F j)) atTop) = 0 := by
    refine measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top ?_ (tsum_le_tsum hF))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 z] with w hw
  rw [mem_limsup_iff_frequently_mem,not_frequently] at hw
  show w.1 ∈ limsup F atTop ↔ w ∈ A
  rw [mem_limsup_iff_frequently_mem]
  have k : ∀ᶠ j in atTop, (w.1 ∈ F j ↔ w ∈ A) := hw.mono fun j h => by
    by_contra g
    refine h ?_
    by_cases a : w ∈ A
    · exact Or.inl ⟨a,fun b => g ⟨fun _ => a,fun _ => b⟩⟩
    · exact Or.inr ⟨by_contra fun b => g ⟨fun c => absurd c b,fun c => absurd c a⟩,a⟩
  rw [frequently_congr k]
  exact frequently_const

/-- Moving up one row is ergodic. -/
theorem T_ergodic : Ergodic T Q := by
  refine .of_preimage_eq T_mp fun A hA inv => ?_
  obtain ⟨F,mF,hF⟩ := inv_row hA inv
  have p : MeasurePreserving (Prod.fst : Om → _) Q np := ⟨measurable_fst,Q_fst⟩
  have i : DD ⁻¹' F =ᵐ[np] F := by
    have : (Prod.fst ⁻¹' (DD ⁻¹' F) : Set Om) =ᵐ[Q] Prod.fst ⁻¹' F :=
      ((T_mp.quasiMeasurePreserving.preimage_ae_eq hF).trans (by rw [inv])).trans hF.symm
    rw [ae_eq_set] at this ⊢
    rw [← p.measure_preimage ((measurable_DD mF).diff mF).nullMeasurableSet,
      ← p.measure_preimage (mF.diff (measurable_DD mF)).nullMeasurableSet]
    exact this
  rw [eventuallyEmptyOrUniv_iff']
  rcases np_ergodic.toPreErgodic.ae_empty_or_univ mF.nullMeasurableSet i with h | h
  · exact Or.inl (hF.symm.trans (p.quasiMeasurePreserving.preimage_ae_eq h))
  · exact Or.inr (hF.symm.trans (p.quasiMeasurePreserving.preimage_ae_eq h))

end Kol.Uq
