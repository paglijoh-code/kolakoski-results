import Foundations

/-!
# measures/history-density: counting along an increasing sequence

If p 0 = 0, c N counts the i with p i < N, and p i/i → m > 0, then c N/N → 1/m.
-/

namespace Kol.Hd
open Filter Topology

theorem density_of_range {p : ℕ → ℕ} (p0 : p 0 = 0) {m : ℝ} (m0 : 0 < m)
    (h : Tendsto (fun i : ℕ => (p i : ℝ)/i) atTop (𝓝 m)) {c : ℕ → ℕ} (hc : ∀ N i, i < c N ↔ p i < N) :
    Tendsto (fun N : ℕ => (c N : ℝ)/N) atTop (𝓝 m⁻¹) := by
  have cT : Tendsto c atTop atTop := by
    refine tendsto_atTop.2 fun i => ?_
    filter_upwards [eventually_gt_atTop (p i)] with N hN
    exact ((hc N i).2 hN).le
  have u : ∀ N, N ≤ p (c N) := fun N => not_lt.1 fun q => lt_irrefl _ ((hc N _).2 q)
  have l : ∀ᶠ N in atTop, p (c N-1) < N ∧ 1 ≤ c N := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : 0 < c N := (hc N 0).2 (by rwa [p0])
    exact ⟨(hc N _).1 (by omega),this⟩
  have a : Tendsto (fun N => (p (c N) : ℝ)/c N) atTop (𝓝 m) := h.comp cT
  have b : Tendsto (fun N => (p (c N-1) : ℝ)/c N) atTop (𝓝 m) := by
    have t : Tendsto (fun N => c N-1) atTop atTop := (tendsto_sub_atTop_nat 1).comp cT
    have r : Tendsto (fun N => ((c N-1 : ℕ):ℝ)/c N) atTop (𝓝 1) := by
      have : Tendsto (fun N => 1-((c N : ℕ):ℝ)⁻¹) atTop (𝓝 (1-0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp cT))
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [l] with N hN
      have : (0:ℝ) < c N := by exact_mod_cast hN.2
      rw [Nat.cast_sub hN.2]; field_simp; push_cast; ring
    have := (h.comp t).mul r
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [cT.eventually_ge_atTop 2] with N hN
    have : ((c N-1 : ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : c N-1 ≠ 0)
    show (p (c N-1) : ℝ)/((c N-1 : ℕ):ℝ)*(((c N-1 : ℕ):ℝ)/c N) = _
    field_simp
  have k : Tendsto (fun N : ℕ => (N:ℝ)/c N) atTop (𝓝 m) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' b a ?_ ?_
    · filter_upwards [l] with N hN
      have := hN.1.le
      gcongr
    · refine .of_forall fun N => ?_
      have := u N
      show (N:ℝ)/c N ≤ (p (c N) : ℝ)/c N
      gcongr
  refine (k.inv₀ m0.ne').congr fun N => ?_
  rw [inv_div]

end Kol.Hd
