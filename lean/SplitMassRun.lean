import SplitMass
import DensityRun.Main

/-! split-measures, section 2: the mass 0.2222 from the density bound of the repository. -/
namespace Kol.Split
open MeasureTheory Filter

theorem mass_density (hD : ¬ Tgt.Dekking) (s : Splits) : ∃ μ ∈ Ll.PL, 0.2222 < μ.real Gh := by
  obtain ⟨μ,h,l⟩ := mass (c := 0.22221) hD s (by
    filter_upwards [DS.density_bound (ε := 1/10^7) (by norm_num),
      (FG.P_strictMono.tendsto_atTop).eventually (DS.density_bound (ε := 1/10^7) (by norm_num)),
      eventually_ge_atTop 10000000] with b v w hb
    have h4 : (10000000 : ℝ) ≤ b := by exact_mod_cast hb
    have h3 : (b : ℝ) ≤ P b := by exact_mod_cast le_P b
    have hx : 0 < 2*(b : ℝ) := by linarith
    have hy : 0 < 2*(P b : ℝ) := by linarith
    unfold DB.q at v w
    have p := BDK.P_h b
    have q := BDK.P_h (P b)
    unfold BDK.h at p q
    have v1 := (le_div_iff₀ hx).mp v.1
    have w2 := (div_le_iff₀ hy).mp w.2
    linarith)
  exact ⟨μ,h,lt_of_lt_of_le (by norm_num) l⟩

/-- **The claim**: for some prefix limit, the class G has more than the mass 0.2222 in every
ergodic decomposition. -/
theorem claim (hD : ¬ Tgt.Dekking) (s : Splits) : ∃ μ ∈ Ll.PL,
    ∀ {α : Type} [MeasurableSpace α] (π : Measure α)
      (κ : ProbabilityTheory.Kernel α (ℤ → Bool)) [ProbabilityTheory.IsMarkovKernel κ],
      π.bind κ = μ → (∀ᵐ a ∂π, Ergodic (TT.zsh 1) (κ a)) → 0.2222 < π.real {a | G (κ a)} := by
  obtain ⟨μ,h,l⟩ := mass_density hD s
  exact ⟨μ,h,fun π κ _ e he => by rwa [mass_all h e he]⟩

#print axioms mass_density
#print axioms claim
end Kol.Split
