import KolakoskiCore.DZRate

/-!
# dekking-zero-one §10.6: (10.2)

* `Aset_iff`: the `n`-starts of `DZKeys` are the block starts of `TileThmPalm`.
* `eq102`: `ℓ₋(n)/3 ≤ ∏_{j=1}^n b(Δ̂ʲμ) ≤ ℓ₊(n)`.
* `fixed_mem`: `λ₋ ≤ b(μ) ≤ λ₊` for a Palm-fixed `μ`.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

lemma Aset_iff : ∀ {n : ℕ} {x : ℤ → Bool}, x ∈ Aset n ↔ St n x
  | 0, _ => Iff.rfl
  | n + 1, x => by
    change (x ∈ Bs ∧ Dz x ∈ Aset n) ↔ _
    rw [mem_Bs_iff, Aset_iff (n := n)]; rfl

lemma cu_len {h : ℕ} {y : ℤ → Bool} (hy : y ∈ Xs) (hS : St h y) (m : ℕ) :
    cu h y m = (Wf (wd (Dz^[h] y) 0 m) (kp h y)).length := by
  have h0 : 0 ≤ cu h y m := by
    have := (strictMono_cu hy hS).monotone (show (0 : ℤ) ≤ m by omega); rwa [cu_zero] at this
  have := congrArg List.length (tile_cu hy hS m)
  rw [length_wd] at this; omega

/-- Some of the sites `0, …, ℓ₊(n)-1` is an `n`-start. -/
lemma exists_start {x : ℤ → Bool} (hx : x ∈ Xs) (n : ℕ) : ∃ j < lp n, St n (zsh (j : ℤ) x) := by
  classical
  have hex : ∃ j : ℕ, St n (zsh (j : ℤ) x) := by
    obtain ⟨j, hj⟩ := exists_zsh_mem_Aset n hx; exact ⟨j, Aset_iff.1 hj⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_contra hc
  -- the previous start is at distance at most `ℓ₊(n)`
  set j := Nat.find hex with hj
  have hy := zsh_mem_Xs hx (j : ℤ)
  have hS : St n (zsh (j : ℤ) x) := Nat.find_spec hex
  have h1 := St_cu hy hS (-1)
  set a := cu n (zsh (j : ℤ) x) (-1) with ha
  have ha0 : a < 0 := by
    have := strictMono_cu hy hS (show (-1 : ℤ) < 0 by norm_num); rwa [cu_zero] at this
  have h2 := cu_shift hy hS (-1) 1
  rw [show (-1 : ℤ) + 1 = 0 by norm_num, cu_zero, ← ha, zero_sub] at h2
  have h3 := cu_len (zsh_mem_Xs hy a) h1.1 1
  rw [Nat.cast_one, h2] at h3
  have h4 := (Wf_bounds (wd (Dz^[n] (zsh a (zsh (j : ℤ) x))) 0 1) (kp n (zsh a (zsh (j : ℤ) x)))).2
  rw [length_wd, length_kp, one_mul] at h4
  have h5 := h1.1
  rw [zsh_zsh] at h5
  have h6 : a + j = ((a + j).toNat : ℕ) := by omega
  rw [h6] at h5
  exact Nat.find_min hex (show (a + j).toNat < Nat.find hex by omega) h5

/-- At most three of the sites `0, …, ℓ₋(n)-1` are `n`-starts. -/
lemma card_starts {x : ℤ → Bool} (hx : x ∈ Xs) (n : ℕ) [DecidablePred fun j : ℕ => St n (zsh (j : ℤ) x)] :
    ((Finset.range (lm n)).filter fun j : ℕ => St n (zsh (j : ℤ) x)).card ≤ 3 := by
  set S := (Finset.range (lm n)).filter fun j : ℕ => St n (zsh (j : ℤ) x) with hSdef
  have hmem : ∀ j, j ∈ S ↔ j < lm n ∧ St n (zsh (j : ℤ) x) := fun j => by simp [hSdef]
  rcases S.eq_empty_or_nonempty with h | hne
  · rw [h]; simp
  set a := S.min' hne with ha
  have haS := (hmem _).1 (S.min'_mem hne)
  have hy := zsh_mem_Xs hx (a : ℤ)
  have hm := strictMono_cu hy haS.2
  -- the fourth start is out of range
  have h3 : (lm n : ℤ) ≤ cu n (zsh (a : ℤ) x) 3 := by
    have h1 := cu_len hy haS.2 3
    have h2 := (Wf_bounds (wd (Dz^[n] (zsh (a : ℤ) x)) 0 3) (kp n (zsh (a : ℤ) x))).1
    have h4 := three_mem (noTri_of_mem_Xs (St.iter hy haS.2)) 0 (le_refl 3)
    have h5 : 1 ≤ (wd (Dz^[n] (zsh (a : ℤ) x)) 0 3).count true := count_pos_iff.2 h4
    rw [length_kp] at h2
    have := Nat.le_mul_of_pos_left (lm n) h5
    rw [Nat.cast_ofNat] at h1
    omega
  have hsub : (S : Set ℕ) ⊆ (fun m : ℕ => (cu n (zsh (a : ℤ) x) m + a).toNat) '' (Finset.range 3 : Set ℕ) := by
    intro j hj
    have hj' := (hmem j).1 hj
    have h1 : a ≤ j := S.min'_le j hj
    obtain ⟨m, h2⟩ := exists_cu hy haS.2 (j - a) (by rw [zsh_zsh, sub_add_cancel]; exact hj'.2)
    have h4 : 0 ≤ m := by
      by_contra hc
      have := hm (show m < 0 by omega); rw [cu_zero] at this; omega
    have h5 : m < 3 := by
      by_contra hc
      have := hm.monotone (show 3 ≤ m by omega); omega
    refine ⟨m.toNat, by simp; omega, ?_⟩
    dsimp only
    rw [show ((m.toNat : ℕ) : ℤ) = m by omega, ← h2]; omega
  have := ncard_le_ncard hsub ((Finset.finite_toSet _).image _)
  rw [Set.ncard_coe_finset] at this
  refine this.trans ((ncard_image_le (Finset.finite_toSet _)).trans ?_)
  rw [Set.ncard_coe_finset]; simp

variable {μ : Measure (ℤ → Bool)}

/-- The mean number of `n`-starts in `[0, N)`. -/
lemma int_starts (hμ : μ ∈ MX) (n N : ℕ) :
    ∫ x, ∑ j ∈ Finset.range N, (Aset n).indicator (1 : (ℤ → Bool) → ℝ) (zsh (j : ℤ) x) ∂μ =
      N * μ.real (Aset n) := by
  have := MX.prob hμ
  have h1 : ∀ j : ℕ, MeasurableSet (zsh (j : ℤ) ⁻¹' Aset n) := fun j =>
    measurable_zsh _ (measurableSet_Aset n)
  rw [integral_finsetSum (Finset.range N) (f := fun (j : ℕ) x =>
    (Aset n).indicator (1 : (ℤ → Bool) → ℝ) (zsh (j : ℤ) x))
    fun j _ => (integrable_const (1 : ℝ)).indicator (h1 j)]
  rw [Finset.sum_congr rfl fun j _ => ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change ∫ x, (zsh (j : ℤ) ⁻¹' Aset n).indicator (1 : (ℤ → Bool) → ℝ) x ∂μ = _
  rw [integral_indicator_one (h1 j), measureReal_def,
    (mp_zsh hμ j).measure_preimage (measurableSet_Aset n).nullMeasurableSet]; rfl

lemma Aset_prod (hμ : μ ∈ MX) (n : ℕ) :
    μ.real (Aset n) = (∏ j ∈ Finset.range n, mb (Palm^[j + 1] μ))⁻¹ := by
  rw [MX.Aset_real hμ, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Bs_real (MX.iterate_palm hμ j), Function.iterate_succ_apply']

/-- **(10.2).** -/
theorem eq102 (hμ : μ ∈ MX) (n : ℕ) :
    (lm n : ℝ) / 3 ≤ ∏ j ∈ Finset.range n, mb (Palm^[j + 1] μ) ∧
      ∏ j ∈ Finset.range n, mb (Palm^[j + 1] μ) ≤ lp n := by
  classical
  have := MX.prob hμ
  have hpos : 0 < ∏ j ∈ Finset.range n, mb (Palm^[j + 1] μ) := Finset.prod_pos fun j _ => by
    have := (mb_bounds (MX.iterate_palm hμ (j + 1))).1; linarith
  have e := Aset_prod hμ n
  set Q := ∏ j ∈ Finset.range n, mb (Palm^[j + 1] μ)
  have hint : ∀ N : ℕ, Integrable (fun x => ∑ j ∈ Finset.range N,
      (Aset n).indicator (1 : (ℤ → Bool) → ℝ) (zsh (j : ℤ) x)) μ := fun N =>
    integrable_finsetSum _ fun j _ => (integrable_const (1 : ℝ)).indicator
      (measurable_zsh _ (measurableSet_Aset n))
  have hs : ∀ N x, ∑ j ∈ Finset.range N, (Aset n).indicator (1 : (ℤ → Bool) → ℝ) (zsh (j : ℤ) x) =
      ((Finset.range N).filter fun j : ℕ => St n (zsh (j : ℤ) x)).card := fun N x => by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : St n (zsh (j : ℤ) x)
    · rw [Set.indicator_of_mem (Aset_iff.2 h)]; simp [h]
    · rw [Set.indicator_of_notMem (fun h' => h (Aset_iff.1 h'))]; simp [h]
  constructor
  · have h1 : ∫ x, ∑ j ∈ Finset.range (lm n), (Aset n).indicator (1 : (ℤ → Bool) → ℝ)
        (zsh (j : ℤ) x) ∂μ ≤ ∫ _, (3 : ℝ) ∂μ := by
      refine integral_mono_ae (hint _) (integrable_const _) ?_
      filter_upwards [ae_Xs hμ] with x hx
      rw [hs]; exact_mod_cast card_starts hx n
    rw [int_starts hμ, e, integral_const, probReal_univ, one_smul, ← div_eq_mul_inv,
      div_le_iff₀ hpos] at h1
    linarith
  · have h1 : ∫ _, (1 : ℝ) ∂μ ≤ ∫ x, ∑ j ∈ Finset.range (lp n),
        (Aset n).indicator (1 : (ℤ → Bool) → ℝ) (zsh (j : ℤ) x) ∂μ := by
      refine integral_mono_ae (integrable_const _) (hint _) ?_
      filter_upwards [ae_Xs hμ] with x hx
      rw [hs]
      obtain ⟨j, h1, h2⟩ := exists_start hx n
      exact_mod_cast Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h2⟩⟩
    rw [int_starts hμ, e, integral_const, probReal_univ, one_smul, ← div_eq_mul_inv,
      le_div_iff₀ hpos] at h1
    linarith

/-- If `ℓ₋(kp)/3 ≤ aᵏ ≤ ℓ₊(kp)` for all `k`, then `λ₋ᵖ ≤ a ≤ λ₊ᵖ`. -/
lemma rate_of_pow {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 1 ≤ p)
    (H : ∀ k, (lm (k * p) : ℝ) / 3 ≤ a ^ k ∧ a ^ k ≤ lp (k * p)) :
    lamM ^ p ≤ a ∧ a ≤ lamP ^ p := by
  have hk : Tendsto (fun k : ℕ => k * p) atTop atTop := tendsto_id.atTop_mul_const' (by omega)
  have e : ∀ u : ℕ → ℝ, (∀ n, 0 ≤ u n) → ∀ k : ℕ, (u (k * p) ^ (((k * p : ℕ) : ℝ))⁻¹) ^ p =
      u (k * p) ^ (k : ℝ)⁻¹ := fun u hu k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hu _)]
    congr 1; push_cast
    have : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ this, mul_one]
  have e2 : ∀ k : ℕ, 1 ≤ k → (a ^ k) ^ (k : ℝ)⁻¹ = a := fun k hk =>
    Real.pow_rpow_inv_natCast ha.le (by omega)
  constructor
  · have h1 := ((tendsto_lm.comp hk).pow p)
    have h2 := (root_const (show (0 : ℝ) < 3 by norm_num)).mul_const a
    rw [one_mul] at h2
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Function.comp_apply, e (fun n => (lm n : ℝ)) (fun _ => Nat.cast_nonneg _)]
    nth_rw 1 [← e2 k hk]
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith [(H k).1]) (by positivity)
  · refine ge_of_tendsto ((tendsto_lp.comp hk).pow p) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Function.comp_apply, e (fun n => (lp n : ℝ)) (fun _ => Nat.cast_nonneg _)]
    refine (e2 k hk).symm.le.trans ?_
    exact Real.rpow_le_rpow (by positivity) (H k).2 (by positivity)

/-- `λ₋ ≤ b(μ) ≤ λ₊` for a Palm-fixed law. -/
theorem fixed_mem (hμ : μ ∈ MX) (hf : Palm μ = μ) : lamM ≤ mb μ ∧ mb μ ≤ lamP := by
  have h := rate_of_pow (a := mb μ) (by have := (mb_bounds hμ).1; linarith) le_rfl fun k => by
    have := eq102 hμ k
    rw [Finset.prod_congr rfl fun j _ => by rw [Function.iterate_fixed hf], Finset.prod_const,
      Finset.card_range] at this
    rwa [mul_one]
  simpa using h

end Ray
end DZ
end Kol
