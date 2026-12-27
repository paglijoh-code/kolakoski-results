import KolakoskiCore.DekkingOmission
import KolakoskiCore.DekkingAbstract

/-!
# The trace chain, assembled over abstract row sequences

This is the logical skeleton of `TraceTest → Dekking`. It is written over arbitrary sequences indexed by row `g` and age `m`:

* `R g m`, the raw row score `R_{g,m}`;
* `h g m = tr(T^{2n})/N`;
* `X g m = n(K_m + L)`.

The three inputs are hypotheses:

1. the trace estimate (9) at every `(g, m)`. It is proved abstractly in `DekkingTrace.trace_estimate`;
2. the scale-free test (10′);
3. the raw threshold (3) under omission, in the finite-harmonic-mass form.

The walk `T` on blocks (`TargetsWalk.lean`) instantiates (1) in `DekkingTraceK.lean`. Here (2) and
(3) are stated locally as `TraceTest'` and `RawThreshold`.
-/

open Filter

namespace Kol.Dek

/-- A set of ages of divergent harmonic mass: `Σ_{m ∈ E} 1/(m+1) = ∞`. -/
def HarmDiv (E : Set ℕ) : Prop := ¬ Summable (E.indicator fun m : ℕ => 1 / ((m : ℝ) + 1))

/-- **The trace test (10′)**, eventual form. On a set of ages of
divergent harmonic mass, eventually in `g`, `n(K_{g,m}+L)·h_{g,m} ≤ 0.004`. This follows from
`limsup_g … < 0.004` at each such age. -/
def TraceTest' (X h : ℕ → ℕ → ℝ) : Prop :=
  ∃ E, HarmDiv E ∧ ∀ m ∈ E, ∀ᶠ g in atTop, X g m * h g m ≤ 0.004

/-- **The raw threshold (3)**, with the band `[4/3, 5/3]`.
Off a set of finite harmonic mass, `R_{g,m} ≤ θ + 0.02` for infinitely many `g`, where
`θ = √5/(2+√5)`. -/
def RawThreshold (R : ℕ → ℕ → ℝ) : Prop :=
  ∃ S : Set ℕ, Summable (S.indicator fun m : ℕ => 1 / ((m : ℝ) + 1)) ∧
    ∀ m ∉ S, ∃ᶠ g in atTop, R g m ≤ √5 / (2 + √5) + 0.02

/-- **The trace chain.** Suppose (9) holds at every row and age, the test (10′) holds, and every
omitted anchor height forces the raw threshold (3). Then every smooth word is a factor of K. -/
theorem dekking_of_trace_chain (R h X : ℕ → ℕ → ℝ) (L : ℝ)
    (hh : ∀ g m, 0 ≤ h g m) (hX : ∀ g m, 0 < X g m) (hLX : ∀ g m, L ≤ X g m)
    (h9 : ∀ g m, ∀ w > 0, 1 - R g m ≤ √((2 * w + L) * h g m) + X g m / w)
    (hT : TraceTest' X h) (h3 : ∀ h₀, Omitted h₀ → RawThreshold R) : DekkingB := by
  by_contra hD
  obtain ⟨h₀, hom⟩ := omitted_of_not_dekking hD
  obtain ⟨S, hS, hSR⟩ := h3 h₀ hom
  obtain ⟨E, hE, hEX⟩ := hT
  have hsub : E ⊆ S := by
    intro m hm
    by_contra hmS
    obtain ⟨g, hR, hXh⟩ := ((hSR m hmS).and_eventually (hEX m hm)).exists
    have h1 := corollary_10' (1 - R g m) (h g m) (X g m) L (hh g m) (hX g m) (hLX g m)
      (h9 g m) hXh
    have := margin_10'
    linarith
  apply hE
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hS
  · exact Set.indicator_nonneg (fun m _ => by positivity) m
  · exact Set.indicator_le_indicator_of_subset hsub (fun m => by positivity) m

end Kol.Dek
