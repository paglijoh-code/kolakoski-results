import KolakoskiCore.DZRatio

/-!
# dekking-zero-one, Proposition 10.2: uniform balance

* `balE x`: the supremum of `|ω(u)|/|u|` over smooth words `u` with `|u| ≥ x`.
* `prop102a`: `balE → 0` implies `λ₋ = λ₊ = 3/2`.
* `prop102b`: summability of `balE (c (71/50)^n)` implies a bounded ratio; `balE_summable_iff`:
  the summability does not depend on `c`.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-- `ε(x) = sup {|ω(u)|/|u| : u smooth, |u| ≥ x}`. -/
noncomputable def balE (x : ℝ) : ℝ :=
  sSup {r | ∃ u : List Bool, DB.Smooth u ∧ x ≤ u.length ∧ |(d u : ℝ)| / u.length = r}

lemma abs_dR (u : List Bool) : |(d u : ℝ)| ≤ u.length := by
  have h : |d u| ≤ (u.length : ℤ) := by
    have := count_add u
    rw [d, abs_le]; constructor <;> omega
  exact_mod_cast h

lemma balE_bdd (x : ℝ) :
    BddAbove {r | ∃ u : List Bool, DB.Smooth u ∧ x ≤ u.length ∧ |(d u : ℝ)| / u.length = r} :=
  ⟨1, by rintro _ ⟨u, _, _, rfl⟩; exact div_le_one_of_le₀ (abs_dR u) (Nat.cast_nonneg _)⟩

lemma balE_nonneg (x : ℝ) : 0 ≤ balE x :=
  Real.sSup_nonneg (by rintro _ ⟨u, _, _, rfl⟩; positivity)

lemma le_balE {u : List Bool} (hu : DB.Smooth u) {x : ℝ} (hx : x ≤ u.length) :
    |(d u : ℝ)| / u.length ≤ balE x := le_csSup (balE_bdd x) ⟨u, hu, hx, rfl⟩

lemma balE_anti {x y : ℝ} (h : x ≤ y) : balE y ≤ balE x :=
  Real.sSup_le (by rintro _ ⟨u, hu, hy, rfl⟩; exact le_balE hu (h.trans hy)) (balE_nonneg x)

/-- One expansion. -/
lemma log_step {w : List Bool} (hw : DB.Smooth w) (h0 : w ≠ []) (b : Bool) {x : ℝ}
    (hx : x ≤ w.length) :
    |Real.log (E b w).length - (Real.log w.length + Real.log (3 / 2))| ≤ balE x / 2 := by
  have hl : (0 : ℝ) < w.length := by exact_mod_cast List.length_pos_iff.2 h0
  have h1 := le_balE hw hx
  have h2 := abs_dR w
  set s : ℝ := d w / (3 * w.length) with hs
  have hs1 : |s| = |(d w : ℝ)| / w.length / 3 := by
    rw [hs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * w.length)]; field_simp
  have hs2 : |s| ≤ 1 / 3 := by
    rw [hs1]; have := div_le_one_of_le₀ h2 hl.le; linarith
  have e : ((E b w).length : ℝ) = w.length * (3 / 2) * (1 + s) := by
    rw [lenE_real, hs]; field_simp
  have hs3 := abs_le.1 hs2
  rw [e, Real.log_mul (by positivity) (by linarith), Real.log_mul hl.ne' (by norm_num),
    add_sub_cancel_left]
  have h3 := log_sub_le (c := 2 / 3) (a := 1 + s) (b := 1) (by norm_num) (by linarith) (by norm_num)
  rw [Real.log_one, sub_zero, add_sub_cancel_left] at h3
  refine h3.trans ?_
  rw [hs1]; linarith

lemma log_W (ts : List Bool) :
    |Real.log (W true ts).length - ts.length * Real.log (3 / 2)| ≤
      (∑ j ∈ Finset.range ts.length, balE (lm j)) / 2 := by
  induction ts using List.reverseRecOn with
  | nil => simp [W, Wf]
  | append_singleton ts t ih =>
    have e : W true (ts ++ [t]) = E t (W true ts) := Wf_snoc _ _ _
    have h2 := lm_le ts
    have h0 : W true ts ≠ [] := by
      have h1 := one_le_lm ts.length
      intro h; rw [h] at h2; simp at h2; omega
    have h3 := log_step (smooth_W true ts) h0 t (x := lm ts.length) (by exact_mod_cast h2)
    rw [e, length_append, length_singleton, Finset.sum_range_succ]
    rw [abs_le] at *
    push_cast
    constructor <;> linarith [h3.1, h3.2, ih.1, ih.2]

/-- The logarithmic spread of the lengths. -/
lemma log_spread (n : ℕ) :
    |Real.log ((lp n : ℝ) / lm n) / n| ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, balE (lm j) ∧
    Real.log ((lp n : ℝ) / lm n) ≤ ∑ j ∈ Finset.range n, balE (lm j) := by
  have h1 : (0 : ℝ) < lm n := lm_pos n
  have h2 : (0 : ℝ) < lp n := lp_pos n
  obtain ⟨a, ha, ea⟩ := lp_mem n
  obtain ⟨b, hb, eb⟩ := lm_mem n
  have h3 := log_W a
  have h4 := log_W b
  rw [ha, ea] at h3
  rw [hb, eb] at h4
  rw [abs_le] at h3 h4
  have h5 : Real.log ((lp n : ℝ) / lm n) ≤ ∑ j ∈ Finset.range n, balE (lm j) := by
    rw [Real.log_div h2.ne' h1.ne']; linarith [h3.2, h4.1]
  have h6 : 0 ≤ Real.log ((lp n : ℝ) / lm n) :=
    Real.log_nonneg ((one_le_div h1).2 (by exact_mod_cast lm_le_lp n))
  refine ⟨?_, h5⟩
  rw [abs_of_nonneg (by positivity), div_eq_inv_mul]; gcongr

/-- A lower bound for `ℓ₋` of order `(71/50)^n`. -/
lemma lm_geo : ∃ c : ℝ, 0 < c ∧ ∀ n, c * (71 / 50) ^ n ≤ lm n := by
  obtain ⟨⟨c, hc, H⟩, -⟩ := bnd_lims fr_29 (by norm_num) (by norm_num)
  norm_num at H; exact ⟨c, hc, H⟩

/-- **Proposition 10.2(a).** -/
theorem prop102a (h : Tendsto balE atTop (𝓝 0)) : lamM = 3 / 2 ∧ lamP = 3 / 2 := by
  obtain ⟨c, hc, H⟩ := lm_geo
  have h1 : Tendsto (fun n => (lm n : ℝ)) atTop atTop :=
    tendsto_atTop_mono H ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop hc)
  have h2 : lamM = lamP :=
    rates_eq_iff.2 (squeeze_zero_norm (fun n => (log_spread n).1) (h.comp h1).cesaro)
  have := rate_bounds
  constructor <;> linarith [this.2.1, this.2.2.1]

/-- The summability in (b) does not depend on `c`. -/
theorem balE_summable_iff {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    (Summable fun n : ℕ => balE (c * (71 / 50) ^ n)) ↔
      Summable fun n : ℕ => balE (c' * (71 / 50) ^ n) := by
  have key : ∀ {c c' : ℝ}, 0 < c → 0 < c' → (Summable fun n : ℕ => balE (c * (71 / 50) ^ n)) →
      Summable fun n : ℕ => balE (c' * (71 / 50) ^ n) := by
    intro c c' hc hc' h
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (c / c') (show (1 : ℝ) < 71 / 50 by norm_num)
    rw [div_lt_iff₀ hc'] at hk
    refine (summable_nat_add_iff (f := fun n : ℕ => balE (c' * (71 / 50) ^ n)) k).1
      (h.of_nonneg_of_le (fun n => balE_nonneg _) fun n => balE_anti ?_)
    calc c * (71 / 50) ^ n ≤ (71 / 50) ^ k * c' * (71 / 50) ^ n := by gcongr
      _ = _ := by rw [pow_add]; ring
  exact ⟨key hc hc', key hc' hc⟩

/-- **Proposition 10.2(b).** -/
theorem prop102b {c : ℝ} (hc : 0 < c) (h : Summable fun n : ℕ => balE (c * (71 / 50) ^ n)) : BR := by
  obtain ⟨c', hc', H⟩ := lm_geo
  have h1 : Summable fun n : ℕ => balE (lm n) :=
    ((balE_summable_iff hc hc').1 h).of_nonneg_of_le (fun n => balE_nonneg _) fun n => balE_anti (H n)
  refine ⟨Real.exp (∑' n : ℕ, balE (lm n)), fun n => ?_⟩
  have h2 := (log_spread n).2.trans (h1.sum_le_tsum (Finset.range n) fun i _ => balE_nonneg _)
  rwa [Real.log_le_iff_le_exp (div_pos (lp_pos n) (lm_pos n)), div_le_iff₀ (lm_pos n)] at h2

end Ray
end DZ
end Kol
