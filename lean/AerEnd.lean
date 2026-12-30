import AerFour
import AerOne

/-! The remarks after Theorems 3 and 4 of `results/measures/almost-every-row`. -/
namespace Kol.Aer
open Kol.DZ Kol.DZ.Ray Kol.FG Kol.TT Kol.TZ List MeasureTheory Filter Topology
open scoped ENNReal

lemma Hrest_zero (Λ : Measure (R × R)) [IsProbabilityMeasure Λ] (h : Λ T1 = 0) : Hrest Λ = 0 := by
  have a : T1.indicator (fun _ => (1 : ℝ)) =ᵐ[Λ] 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with p hp using Set.indicator_of_notMem hp _
  have b := condExp_congr_ae (m := Sr) a
  rw [condExp_zero] at b
  have c : (∫ p, Real.binEntropy ((Λ[T1.indicator (fun _ => (1 : ℝ)) | Sr]) p) ∂Λ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [b] with p hp
    rw [hp]; exact Real.binEntropy_zero
  rw [Hrest, Hb, c, zero_div]

lemma Jn_T1 (n : ℕ) : (Jn (n + 1) : Measure (R × R)).real T1 =
    fm.real {β | (Uw n β).length.bodd = true} := by
  rw [Jn_real _ meas_T1]
  refine congrArg ENNReal.toReal (fm_tl (A := {β | (Uw n β).length.bodd = true})
    (meas_of_agr n fun {β γ} t => ?_) 1)
  change _ = true ↔ _ = true
  rw [Uw, Ew_congr _ _ t]

/-- If almost every `x` is full for Dekking's law, two smooth words occur one after the other in some
smooth word. -/
theorem transitive_of_nu (h : ∀ᵐ x ∂nu, Full x) {u w : List Bool} (hu : DB.Smooth u)
    (hw : DB.Smooth w) : ∃ a b c, DB.Smooth (a ++ u ++ b ++ w ++ c) := by
  have hX : ∀ᵐ x ∂nu, x ∈ Xs := ae_Xs nu_mem
  obtain ⟨x, h1, h2, h3⟩ := (h.and (ae_row.and hX)).exists
  obtain ⟨a, ha⟩ := h1 u hu
  obtain ⟨b, hb, e⟩ := h2 w (h1 w hw) (a + u.length)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hb)
  obtain rfl : b = a + u.length + m := by omega
  refine ⟨[], wd x (a + u.length) m, [], ?_⟩
  have := h3 a (u.length + (m + w.length))
  rw [wd_add, wd_add, ha, e] at this
  simpa using this

/-- The first gap cannot be avoided: if `Pr(|W_n(1; v)| odd)` tends to 0, then `τ₁ = 0` under every
limit law, and the entropy in Theorem 3 is 0. -/
theorem gap_one (h : Tendsto (fun n => fm.real {β | (Uw n β).length.bodd = true}) atTop (𝓝 0))
    {Λ : ProbabilityMeasure (R × R)} (hl : IsLim Λ ∨ IsAvg Λ) :
    (∀ᵐ p ∂(Λ : Measure (R × R)), p.2 0 = false) ∧ Hrest (Λ : Measure (R × R)) = 0 := by
  have t : Tendsto (fun n => (Jn n : Measure (R × R)).real T1) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 (h.congr fun n => (Jn_T1 n).symm)
  have z : (Λ : Measure (R × R)).real T1 = 0 := by
    rcases hl with ⟨φ, h1, h2⟩ | ⟨φ, h1, h2⟩
    · exact tendsto_nhds_unique (tendsto_clopen h2 clopen_T1) (t.comp h1.tendsto_atTop)
    · exact tendsto_nhds_unique (tendsto_clopen h2 clopen_T1) ((avg_tendsto t).comp h1.tendsto_atTop)
  have z := (measureReal_eq_zero_iff (by finiteness)).1 z
  refine ⟨?_, Hrest_zero _ z⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 z] with p hp using Bool.eq_false_iff.2 hp

end Kol.Aer
