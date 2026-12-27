/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Dynamics.Ergodic.Extreme
public import Mathlib.Dynamics.Ergodic.RadonNikodym
public import Mathlib.MeasureTheory.Measure.MutuallySingular

/-!
# Distinct ergodic measures are mutually singular

If `μ` and `ν` are probability measures preserved by `f`, `μ` is ergodic and so is `ν`, then
`μ = ν` or `μ ⟂ₘ ν` (`Ergodic.mutuallySingular_of_ne`).
-/

open MeasureTheory
open scoped ENNReal

public section

namespace Ergodic

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] {f : X → X}

/-- Two distinct ergodic probability measures of the same map are mutually singular. -/
theorem mutuallySingular_of_ne (hμ : Ergodic f μ) (hν : Ergodic f ν) (hne : μ ≠ ν) :
    μ ⟂ₘ ν := by
  have hs := hμ.toMeasurePreserving.singularPart hν.toMeasurePreserving
  obtain ⟨c, hc⟩ := hμ.eq_smul_of_absolutelyContinuous hs
    (Measure.absolutelyContinuous_of_le (Measure.singularPart_le μ ν))
  have h1 := Measure.mutuallySingular_singularPart μ ν
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [zero_smul, Measure.singularPart_eq_zero] at hc
    exact absurd (hν.eq_of_absolutelyContinuous hμ.toMeasurePreserving hc) hne
  · rw [hc] at h1
    exact h1.mono_ac (Measure.absolutelyContinuous_smul hc0) .rfl

end Ergodic
