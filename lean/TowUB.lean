import TowBal
import TowComp
import KcCor

/-! # One ray of the Kolakoski recursion: uniform balance

`results/measures/one-ray`, Section 1.2: (UB) holds if and only if every invariant law has mean letter 3/2, if and
only if every ergodic law has, if and only if max_b |d_n(2;b)| → 0. -/

namespace Kol.Tow
open Kol.TT Kol.TZ Kol.FG Kol.FL Filter Topology MeasureTheory
open Kol.DZ (mem_Lg_Xs Wt_eq_W)
open Kol.DZ.Ray (R LL lp_mono exists_ray balE balE_nonneg le_balE balE_anti)

/-- A tile of a single letter is one letter or a row of a double. -/
lemma one_row : ∀ ts : List Bool, (W false ts).length = 1 ∨ ∃ us : List Bool, us.length ≤ ts.length ∧ W false ts = W true us
  | [] => .inl rfl
  | t :: ts => by
    have e : W false (t :: ts) = W t ts := by cases t <;> rfl
    rw [e]
    cases t with
    | true => exact .inr ⟨ts, by simp, rfl⟩
    | false =>
      rcases one_row ts with h | ⟨us, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨us, h1.trans (by simp), h2⟩

/-- A long tile is a high row of a double. -/
lemma tile_row {y : List Bool} {H : ℕ} (h : DZ.Ray.lp H < Lty y) : ∃ n ≥ H, ∃ v : R, Wty y = DZ.Wt v n := by
  have hp := DZ.Ray.one_le_lp H
  have key (us : List Bool) (g : DZ.Ray.lp H < (W true us).length) : ∃ n ≥ H, ∃ v : R, W true us = DZ.Wt v n := by
    obtain ⟨v, hv⟩ := exists_ray us
    refine ⟨us.length, ?_, v, by rw [Wt_eq_W]; exact congrArg (W true) hv.symm⟩
    by_contra hc
    exact g.not_ge ((DZ.Ray.le_lp us).trans (lp_mono (not_le.1 hc).le))
  match y, h with
  | [], h => simp [Lty, Wty] at h
  | true :: ts, h => exact key ts h
  | false :: ts, h =>
    rcases one_row ts with g | ⟨us, -, g⟩
    · have : Lty (false :: ts) = 1 := g
      omega
    · rw [Lty, show Wty (false :: ts) = W true us from g] at h
      obtain ⟨n, hn, v, hv⟩ := key us h
      exact ⟨n, hn, v, g.trans hv⟩

/-- Small row biases give mean letter 3/2 for every ergodic law. -/
lemma erg_of_max (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v, |db n v| ≤ ε) {ξ : Law} (g : Gd ξ) : freq ξ = 1 / 2 := by
  have := MX.prob g.1
  have k : ∀ ε : ℝ, 0 < ε → |2 * freq ξ - 1| ≤ ε := fun ε he => by
    obtain ⟨H, hH⟩ := eventually_atTop.1 (h ε he)
    set r := DZ.Ray.lp H
    have l1 : Tendsto (fun m : ℕ => 2 * (r : ℝ) * (3 / 4) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)).const_mul (2 * (r : ℝ))
    have l2 := ((bias_comp g).add_const ε).add l1
    rw [zero_add, add_zero] at l2
    refine ge_of_tendsto' l2 fun m => ?_
    have i1 : Integrable (fun x => |eK (kz m x) - (2 * freq ξ - 1)|) ξ :=
      Integrable.of_bound ((measurable_eK m).sub_const _).abs.aestronglyMeasurable 2 (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_abs]
        have := abs_sub (eK (kz m x)) (2 * freq ξ - 1)
        linarith [abs_eK (kz m x), freq_bd g])
    have i2 : Integrable ((Mh.Bad m r).indicator fun _ => (1 : ℝ)) ξ := (integrable_const 1).indicator (Mh.measurableSet_Bad m r)
    have p : ∀ᵐ x ∂ξ, |2 * freq ξ - 1| ≤ |eK (kz m x) - (2 * freq ξ - 1)| + ε + (Mh.Bad m r).indicator (fun _ => (1 : ℝ)) x := by
      filter_upwards [ae_Xs g.1] with x hx
      have t : |2 * freq ξ - 1| ≤ |eK (kz m x) - (2 * freq ξ - 1)| + |eK (kz m x)| := by
        have := abs_sub (eK (kz m x)) (eK (kz m x) - (2 * freq ξ - 1))
        rw [sub_sub_cancel] at this; linarith
      by_cases hb : x ∈ Mh.Bad m r
      · rw [Set.indicator_of_mem hb]; linarith [abs_eK (kz m x)]
      · rw [Set.indicator_of_notMem hb]
        have hb' : ¬ (-(r : ℤ) < tl m x ∨ th m x ≤ r) := hb
        push Not at hb'
        have e := ln_eq m hx
        rw [ln] at e
        have e3 : th m x - tl m x = (Lty (kz m x) : ℤ) := by exact_mod_cast e
        obtain ⟨n, hn, v, hv⟩ := tile_row (H := H) (y := kz m x) (by omega)
        have : eK (kz m x) = db n v := by rw [eK, Lty, hv]; rfl
        rw [this] at t ⊢
        linarith [hH n hn v]
    have q := integral_mono_ae (integrable_const _) ((i1.add (integrable_const ε)).add i2) p
    have e1 : ∫ x, (|eK (kz m x) - (2 * freq ξ - 1)| + ε + (Mh.Bad m r).indicator (fun _ => (1 : ℝ)) x) ∂ξ = _ :=
      integral_add (i1.add (integrable_const ε)) i2
    have e2 : ∫ x, (|eK (kz m x) - (2 * freq ξ - 1)| + ε) ∂ξ = _ := integral_add i1 (integrable_const ε)
    rw [integral_const, probReal_univ, one_smul] at q e2
    rw [integral_indicator_const _ (Mh.measurableSet_Bad m r), smul_eq_mul, mul_one] at e1
    refine q.trans ?_
    change ∫ x, (|eK (kz m x) - (2 * freq ξ - 1)| + ε + (Mh.Bad m r).indicator (fun _ => (1 : ℝ)) x) ∂ξ ≤ _
    rw [e1]
    change ∫ x, (|eK (kz m x) - (2 * freq ξ - 1)| + ε) ∂ξ + _ ≤ _
    rw [e2]
    exact add_le_add_right (Mh.bad_le g.1 m r) _
  have : 2 * freq ξ - 1 = 0 := abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε he => (k ε he).trans_eq (zero_add ε).symm) (abs_nonneg _))
  linarith

/-- Mean letter 3/2 for the ergodic laws gives it for all invariant laws. -/
lemma laws_of_erg (h : ∀ ξ, Gd ξ → freq ξ = 1 / 2) {μ : Law} (hμ : μ ∈ MX) : freq μ = 1 / 2 := by
  have := MX.prob hμ
  have hE : MeasurableSet {x : ℤ → Bool | x 0 = true} := measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  have e : μ {x : ℤ → Bool | x 0 = true} = ENNReal.ofReal (1 / 2) := by
    conv_lhs => rw [← bind_cK (μ := μ), Measure.bind_apply hE (cK μ).aemeasurable]
    have : ∀ᵐ ω ∂μ, cK μ ω {x : ℤ → Bool | x 0 = true} = ENNReal.ofReal (1 / 2) := by
      filter_upwards [cK_mem hμ, cK_ergodic hμ] with ω a b
      have := MX.prob a
      rw [← h _ ⟨a, b⟩, freq, ofReal_measureReal]
    rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
  rw [freq, measureReal_def, e, ENNReal.toReal_ofReal (by norm_num)]

/-- An unbalanced sequence of long smooth words has an unbalanced limit law. -/
lemma ub_of_laws (h : ∀ μ ∈ MX, freq μ = 1 / 2) : UB := by
  by_contra hc
  have h1 : ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, c < balE (j + 1) := by
    by_contra hn
    push Not at hn
    refine hc (tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun x => ha.trans_le (balE_nonneg x), fun a ha => ?_⟩)
    obtain ⟨j, hj⟩ := hn (a / 2) (by positivity)
    filter_upwards [eventually_ge_atTop ((j : ℝ) + 1)] with x hx
    exact (balE_anti hx).trans_lt (hj.trans_lt (half_lt_self ha))
  obtain ⟨c, hc0, h1⟩ := h1
  have h2 (j : ℕ) : ∃ u : List Bool, DB.Smooth u ∧ j + 1 ≤ u.length ∧ c < |(d u : ℝ)| / u.length := by
    have hne : {r | ∃ u : List Bool, DB.Smooth u ∧ ((j : ℝ) + 1) ≤ u.length ∧ |(d u : ℝ)| / u.length = r}.Nonempty := by
      by_contra hn
      have := h1 j
      rw [balE, Set.not_nonempty_iff_eq_empty.1 hn, Real.sSup_empty] at this
      linarith
    obtain ⟨_, ⟨u, a1, a2, rfl⟩, a3⟩ := exists_lt_of_lt_csSup hne (h1 j)
    exact ⟨u, a1, by exact_mod_cast a2, a3⟩
  choose u u1 u2 u3 using h2
  have h3 (j : ℕ) : ∃ x ∈ Xs, wd x 0 (u j).length = u j := by
    obtain ⟨x, hx, a, ha⟩ := mem_Lg_Xs.2 (u1 j)
    exact ⟨zsh a x, zsh_mem_Xs hx a, by rw [wd_zsh, zero_add, ha]⟩
  choose x x1 x2 using h3
  obtain ⟨μ, hμ, φ, hφ, H⟩ := Kc.empirical_clopen x x1 (fun j => (u j).length) (fun j => by have := u2 j; omega)
    (tendsto_atTop_mono (fun j => (Nat.le_succ j).trans (u2 j)) tendsto_id)
  have hC : IsClopen {x : ℤ → Bool | x 0 = true} := (isClopen_discrete {true}).preimage (continuous_apply 0)
  have H1 := H _ hC
  have e (j : ℕ) : (d (u j) : ℝ) / (u j).length = 2 * ((∑ i ∈ Finset.range (u j).length,
      {x : ℤ → Bool | x 0 = true}.indicator (fun _ => (1 : ℝ)) (zsh (i : ℤ) (x j))) / (u j).length) - 1 := by
    have p : (0 : ℝ) < (u j).length := by exact_mod_cast (Nat.succ_pos j).trans_le (u2 j)
    have q := d_wd (x j) 0 (u j).length
    rw [x2 j] at q
    rw [q, ← mul_div_assoc, div_sub_one p.ne', Finset.mul_sum]
    congr 1
    rw [eq_sub_iff_add_eq, show ((u j).length : ℝ) = ∑ i ∈ Finset.range (u j).length, 1 by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zero_add, sl]
    by_cases hb : zsh (i : ℤ) (x j) 0 = true
    · rw [Set.indicator_of_mem (show zsh (i : ℤ) (x j) ∈ {x : ℤ → Bool | x 0 = true} from hb), hb, ite_eq_left rfl]; norm_num
    · rw [Set.indicator_of_notMem (show zsh (i : ℤ) (x j) ∉ {x : ℤ → Bool | x 0 = true} from hb), ite_eq_right hb]; norm_num
  have H2 := ((H1.const_mul 2).sub_const 1).abs
  have e2 : μ.real {x : ℤ → Bool | x 0 = true} = 1 / 2 := h μ hμ
  rw [e2] at H2
  norm_num at H2
  have := ge_of_tendsto' H2 fun j => by
    have := (u3 (φ j)).le
    rw [← Nat.abs_cast (u (φ j)).length, ← abs_div, e] at this
    exact this
  linarith

/-- **Section 1.2**: the forms of uniform balance. -/
theorem ub_tfae : [UB, ∀ μ ∈ MX, freq μ = 1 / 2, ∀ ξ, Gd ξ → freq ξ = 1 / 2,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v, |db n v| ≤ ε].TFAE := by
  tfae_have 1 → 4 := fun h _ he => max_of_ub h he
  tfae_have 4 → 3 := fun h _ g => erg_of_max h g
  tfae_have 3 → 2 := fun h _ hμ => laws_of_erg h hμ
  tfae_have 2 → 1 := ub_of_laws
  tfae_finish

end Kol.Tow
