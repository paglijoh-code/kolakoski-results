import KolakoskiCore.DZTestFin

/-!
# dekking-zero-one, Theorem 13: bounded ratio

* `theorem13`: the three equivalent conditions.
* `sigma_of_tables`: condition (10.6) implies (Σ).
* `osc_bound`, `osc_not_o`, `no_tab_fixed`: a solution of `𝒜f = f` is not locally constant.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

lemma ratio_of_ef {f : R → ℝ} (h0 : ∀ v, 0 < f v) (hA : ∀ v, 0 < A1 f v) {δ : ℝ} {v : R}
    (h : |ef f v| ≤ δ) : A1 f v ≤ Real.exp δ * f v ∧ Real.exp (-δ) * f v ≤ A1 f v := by
  have hq := div_pos (hA v) (h0 v)
  have h1 := (Real.log_le_iff_le_exp hq).1 (abs_le.1 h).2
  have h2 := (Real.le_log_iff_exp_le hq).1 (abs_le.1 h).1
  rw [div_le_iff₀ (h0 v)] at h1
  rw [le_div_iff₀ (h0 v)] at h2
  exact ⟨h1, h2⟩

lemma A1_pos {c : ℝ} (hc : 0 < c) {f : R → ℝ} (hf : ∀ v, c ≤ f v) (v : R) : 0 < A1 f v :=
  (by positivity : 0 < c / (3 / 2 : ℝ) ^ 2).trans_le (le_Ac (by norm_num) hc.le hf v)

/-- The counting bounds at a finite depth. -/
lemma lengths_of_ef {f : R → ℝ} {c C δ : ℝ} (hc : 0 < c) (hb : ∀ v, c ≤ f v ∧ f v ≤ C)
    (hδ : 0 ≤ δ) (h1 : 1 ≤ 3 / 2 * Real.exp (-δ)) (h : ∀ v, |ef f v| ≤ δ) (n : ℕ) :
    c * (3 / 2 * Real.exp (-δ)) ^ n ≤ C * lm n ∧
      (lp n : ℝ) ≤ 3 * (C / c) * (3 / 2 * Real.exp δ) ^ n + 2 := by
  have h0 : ∀ v, 0 < f v := fun v => hc.trans_le (hb v).1
  have hr := fun v => ratio_of_ef h0 (A1_pos hc fun v => (hb v).1) (h v)
  have e1 : 1 ≤ Real.exp δ := Real.one_le_exp hδ
  have e2 : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have e3 : Real.exp δ * Real.exp (-δ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  constructor
  · refine le_lm_of h1 hc (fun v => (hb v).1) (fun v => (hb v).2) (fun v => ?_) n
    have k := Ac_le_Ac (t := 3 / 2 * Real.exp (-δ)) (s := 3 / 2) (by positivity) (by linarith)
      (fun v => (h0 v).le) v
    rw [show 3 / 2 * Real.exp (-δ) / (3 / 2) = Real.exp (-δ) by ring] at k
    have k2 := (hr v).2.trans k
    exact le_of_mul_le_mul_left k2 (Real.exp_pos _)
  · refine lp_le_of (by positivity) hc (fun v => (hb v).1) (fun v => (hb v).2) (fun v => ?_) n
    have k := Ac_le_Ac (t := 3 / 2) (s := 3 / 2 * Real.exp δ) (by norm_num) (by linarith)
      (fun v => (h0 v).le) v
    rw [show 3 / 2 / (3 / 2 * Real.exp δ) = Real.exp (-δ) by rw [Real.exp_neg]; field_simp] at k
    refine k.trans ?_
    calc _ ≤ Real.exp (-δ) * (Real.exp δ * f v) := by gcongr; exact (hr v).1
      _ = _ := by rw [← mul_assoc, mul_comm (Real.exp _), e3, one_mul]

/-- (i): bounded ratio. -/
def BR : Prop := ∃ C : ℝ, ∀ n, (lp n : ℝ) ≤ C * lm n

/-- (ii): a bounded solution of `𝒜f = f`. -/
def SolA : Prop := ∃ f : R → ℝ, IsSt f ∧ (∃ c C : ℝ, 0 < c ∧ ∀ v, c ≤ f v ∧ f v ≤ C) ∧
  ∀ v, A1 f v = f v

/-- (iii): tables of bounded distortion with `‖e_f‖ → 0`. -/
def TabA : Prop := ∃ f : ℕ → R → ℝ, (∀ j, ∃ d, IsTab d (f j)) ∧
  (∃ B : ℝ, ∀ j v w, f j v ≤ B * f j w) ∧ ∀ ε > 0, ∀ᶠ j in atTop, ∀ v, |ef (f j) v| ≤ ε

lemma BR_of_fixed {f : R → ℝ} {c C : ℝ} (hc : 0 < c) (hb : ∀ v, c ≤ f v ∧ f v ≤ C)
    (h : ∀ v, |ef f v| ≤ 0) : BR := by
  have hC : 0 < C := hc.trans_le ((hb fun _ => true).1.trans (hb _).2)
  refine ⟨(3 * (C / c) + 2) * (C / c), fun n => ?_⟩
  obtain ⟨h1, h2⟩ := lengths_of_ef hc hb le_rfl (by norm_num) h n
  rw [neg_zero, Real.exp_zero, mul_one] at h1
  rw [Real.exp_zero, mul_one] at h2
  have h3 : (1 : ℝ) ≤ (3 / 2) ^ n := one_le_pow₀ (by norm_num)
  have h4 : (3 / 2 : ℝ) ^ n ≤ C / c * lm n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  calc (lp n : ℝ) ≤ (3 * (C / c) + 2) * (3 / 2) ^ n := by linarith
    _ ≤ (3 * (C / c) + 2) * (C / c * lm n) := by gcongr
    _ = _ := by ring

theorem BR_of_SolA (h : SolA) : BR := by
  obtain ⟨f, _, ⟨c, C, hc, hb⟩, hA⟩ := h
  refine BR_of_fixed hc hb fun v => ?_
  rw [ef, hA v, div_self (hc.trans_le (hb v).1).ne', Real.log_one, abs_zero]

theorem SolA_of_TabA (h : TabA) : SolA := by
  obtain ⟨f, hT, ⟨B, hB⟩, hε⟩ := h
  have h0 : ∀ j v, 0 < f j v := fun j v => (hT j).choose_spec.1 v
  let o : R := fun _ => true
  have hB0 : 0 < B := by
    have := hB 0 o o; have h1 := h0 0 o; by_contra hlt; push Not at hlt; nlinarith
  set g : ℕ → R → ℝ := fun j v => (f j o)⁻¹ * f j v with hg
  have hgb : ∀ j v, g j v ∈ Icc B⁻¹ B := fun j v => by
    have a := h0 j o
    constructor
    · rw [hg]; change _ ≤ (f j o)⁻¹ * f j v
      rw [← div_eq_inv_mul, le_div_iff₀ a, ← div_eq_inv_mul, div_le_iff₀ hB0, mul_comm]
      exact hB j o v
    · change (f j o)⁻¹ * f j v ≤ _
      rw [← div_eq_inv_mul, div_le_iff₀ a]; exact hB j v o
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hlim : ∀ v, ∃ a ∈ Icc B⁻¹ B, Tendsto (fun j => g j v) U (𝓝 a) := fun v => by
    have : (Ultrafilter.map (fun j => g j v) U : Filter ℝ) ≤ 𝓟 (Icc B⁻¹ B) :=
      le_principal_iff.2 (Filter.mem_map.2 (univ_mem' fun j => hgb j v))
    exact isCompact_Icc.ultrafilter_le_nhds _ this
  choose F hF hFl using hlim
  have hst : ∀ j, IsSt (g j) := fun j v => by
    change (f j o)⁻¹ * f j (rho v) = _; rw [(hT j).choose_spec.st v]
  have hU : (U : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  refine ⟨F, fun v => tendsto_nhds_unique (hFl (rho v)) (by simpa only [hst _ v] using hFl v),
    ⟨B⁻¹, B, by positivity, hF⟩, fun v => ?_⟩
  have hTm : ∀ w, Tendsto (fun j => Tm (3 / 2) (g j) w) U (𝓝 (Tm (3 / 2) F w)) := fun w => by
    rcases beg_cases w with ⟨i, hi⟩ | hi
    · simp only [Tm_beg hi]; exact (hFl _).div_const _
    · simp only [Tm_none hi]; exact tendsto_const_nhds
  have hAl : Tendsto (fun j => A1 (g j) v) U (𝓝 (A1 F v)) := (hTm v).add (hTm (rho v))
  have hz : Tendsto (fun j => ef (g j) v) U (𝓝 0) := by
    refine Tendsto.mono_left ?_ hU
    rw [Metric.tendsto_atTop']
    intro ε he
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hε (ε / 2) (by positivity))
    refine ⟨N, fun j hj => ?_⟩
    rw [Real.dist_eq, sub_zero, show ef (g j) = ef (f j) from ef_smul (inv_pos.2 (h0 j o)) _]
    linarith [hN j hj.le v]
  have he : ∀ j, A1 (g j) v = Real.exp (ef (g j) v) * g j v := fun j => by
    have hp : ∀ v, 0 < g j v := fun v => (inv_pos.2 hB0).trans_le (hgb j v).1
    rw [ef, Real.exp_log (div_pos (A1_pos (inv_pos.2 hB0) (fun v => (hgb j v).1) v) (hp v)),
      div_mul_cancel₀ _ (hp v).ne']
  have h2 := ((Real.continuous_exp.tendsto 0).comp hz).mul (hFl v)
  rw [Real.exp_zero, one_mul] at h2
  exact tendsto_nhds_unique hAl (h2.congr fun j => (he j).symm)

/-- The sum over one member, with all lengths of order `(3/2)^n`. -/
lemma Tm_FN_le {K : ℝ} (hK : ∀ n v, (LL n v : ℝ) ≤ K * (3 / 2) ^ n) (N : ℕ) (w : R) :
    Tm (3 / 2) (FN (3 / 2) N) w ≤
      ∑ n ∈ Finset.range N, (SS (n + 1) w : ℝ) / (3 / 2) ^ (n + 1) + 2 * K := by
  have hK0 : 0 ≤ K := by
    have := hK 0 fun _ => true
    rw [LL_zero, pow_zero, mul_one, Nat.cast_one] at this; linarith
  have hS : 0 ≤ ∑ n ∈ Finset.range N, (SS (n + 1) w : ℝ) / (3 / 2) ^ (n + 1) :=
    Finset.sum_nonneg fun _ _ => by positivity
  rcases beg_cases w with ⟨j, h⟩ | h
  swap
  · rw [Tm_none h]; linarith
  have hterm : ∀ m, (LL m (tl^[j + 1] w) : ℝ) / (3 / 2) ^ m / (3 / 2) ^ (j + 1) =
      (SS (j + m + 1) w : ℝ) / (3 / 2) ^ (j + m + 1) := fun m => by
    rw [SS_beg h (by omega), show j + m + 1 - (j + 1) = m by omega, div_div, ← pow_add]
    congr 2; omega
  have hbd : ∀ m, (LL m (tl^[j + 1] w) : ℝ) / (3 / 2) ^ m / (3 / 2) ^ (j + 1) ≤
      K / (3 / 2) ^ (j + 1) := fun m => by
    gcongr; rw [div_le_iff₀ (by positivity)]; exact hK _ _
  have hjk : ((j + 1 : ℕ) : ℝ) * (K / (3 / 2) ^ (j + 1)) ≤ 2 * K := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h1 := one_add_mul_le_pow (a := (1 / 2 : ℝ)) (by norm_num) (j + 1)
    norm_num at h1
    push_cast; nlinarith
  rw [Tm_beg h, FN, Finset.sum_div]
  rcases le_or_gt (N + 1) (j + 1) with hN | hN
  · have h1 : ∑ m ∈ Finset.range (N + 1), (LL m (tl^[j + 1] w) : ℝ) / (3 / 2) ^ m / (3 / 2) ^ (j + 1) ≤
        ((N + 1 : ℕ) : ℝ) * (K / (3 / 2) ^ (j + 1)) := by
      refine (Finset.sum_le_sum fun m _ => hbd m).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ((N + 1 : ℕ) : ℝ) * (K / (3 / 2) ^ (j + 1)) ≤
        ((j + 1 : ℕ) : ℝ) * (K / (3 / 2) ^ (j + 1)) := by gcongr
    linarith
  · obtain ⟨M, rfl⟩ : ∃ M, N = j + M := ⟨N - j, by omega⟩
    rw [show j + M + 1 = M + (j + 1) by ring, Finset.sum_range_add _ M (j + 1)]
    have h1 : ∑ x ∈ Finset.range (j + 1), (LL (M + x) (tl^[j + 1] w) : ℝ) / (3 / 2) ^ (M + x) /
        (3 / 2) ^ (j + 1) ≤ ((j + 1 : ℕ) : ℝ) * (K / (3 / 2) ^ (j + 1)) := by
      refine (Finset.sum_le_sum fun m _ => hbd (M + m)).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ∑ m ∈ Finset.range M, (LL m (tl^[j + 1] w) : ℝ) / (3 / 2) ^ m / (3 / 2) ^ (j + 1) ≤
        ∑ n ∈ Finset.range (j + M), (SS (n + 1) w : ℝ) / (3 / 2) ^ (n + 1) := by
      rw [Finset.sum_range_add _ j M]
      refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => by positivity)
        (Finset.sum_le_sum fun m _ => (hterm m).le)
    linarith

theorem TabA_of_BR (h : BR) : TabA := by
  obtain ⟨C, hC⟩ := h
  have hb := rate_bounds
  have hCpos : 0 < C := by
    have := hC 0; rw [lp_zero, lm_zero] at this; norm_num at this; linarith
  have low : ∀ n v, C⁻¹ * (3 / 2) ^ n ≤ (LL n v : ℝ) := fun n v => by
    have h1 : (3 / 2 : ℝ) ^ n ≤ lp n :=
      (pow_le_pow_left₀ (by norm_num) hb.2.2.1 n).trans (lamP_pow_le n)
    have h2 : (lm n : ℝ) ≤ LL n v := by exact_mod_cast lm_le_LL n v
    rw [← div_eq_inv_mul, div_le_iff₀ hCpos]
    have := hC n
    nlinarith
  have up : ∀ n v, (LL n v : ℝ) ≤ 5 * C * (3 / 2) ^ n := fun n v => by
    have h1 : (LL n v : ℝ) ≤ lp n := by exact_mod_cast LL_le_lp n v
    have h2 : lamM ^ n ≤ (3 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by linarith [hb.1]) hb.2.1 n
    have h3 := le_lamM_pow n
    calc _ ≤ C * lm n := h1.trans (hC n)
      _ ≤ C * (5 * (3 / 2) ^ n) := by gcongr; linarith
      _ = _ := by ring
  have Flow : ∀ N v, C⁻¹ * (N + 1) ≤ FN (3 / 2) N v := fun N v => by
    have : ∑ _n ∈ Finset.range (N + 1), C⁻¹ ≤ FN (3 / 2) N v :=
      Finset.sum_le_sum fun n _ => by rw [le_div_iff₀ (by positivity)]; exact low n v
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    push_cast at this; linarith
  have Fup : ∀ N v, FN (3 / 2) N v ≤ 5 * C * (N + 1) := fun N v => by
    have : FN (3 / 2) N v ≤ ∑ _n ∈ Finset.range (N + 1), 5 * C :=
      Finset.sum_le_sum fun n _ => by rw [div_le_iff₀ (by positivity)]; exact up n v
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    push_cast at this; linarith
  refine ⟨FN (3 / 2), fun N => ⟨N, isTab_FN (by norm_num) N⟩, ⟨5 * C * C, fun N v w => ?_⟩, ?_⟩
  · refine (Fup N v).trans ?_
    have := Flow N w
    rw [← div_eq_inv_mul, div_le_iff₀ hCpos] at this
    have h5 : 0 < 5 * C := by positivity
    calc 5 * C * (N + 1) ≤ 5 * C * (FN (3 / 2) N w * C) := by gcongr
      _ = _ := by ring
  · intro ε hε
    set M : ℝ := 5 + 4 * (5 * C) with hM
    have hM0 : 0 < M := by positivity
    have hd : ∀ N v, |A1 (FN (3 / 2) N) v - FN (3 / 2) N v| ≤ M := fun N v => by
      have a1 := FN_le (by norm_num : (1 : ℝ) < 3 / 2) N v
      norm_num at a1
      have a2 := Tm_FN_le up N v
      have a3 := Tm_FN_le up N (rho v)
      have a4 := FN_eq (3 / 2) N v
      rw [abs_le]; constructor
      · linarith
      · rw [A1, Ac]; linarith
    have hinf : Tendsto (fun N : ℕ => C⁻¹ * ((N : ℝ) + 1)) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
    filter_upwards [hinf.eventually_ge_atTop (M + M / ε)] with N hN v
    have p1 : M / ε ≤ FN (3 / 2) N v := by have := Flow N v; linarith
    have p2 : M / ε ≤ A1 (FN (3 / 2) N) v := by
      have := Flow N v; have := (abs_le.1 (hd N v)).1; linarith
    have hq : 0 < M / ε := by positivity
    rw [ef, Real.log_div (hq.trans_le p2).ne' (hq.trans_le p1).ne']
    refine (log_sub_le hq p2 p1).trans ?_
    rw [div_le_iff₀ hq, mul_div_cancel₀ _ hε.ne']
    exact hd N v

/-- **Theorem 13.** -/
theorem theorem13 : List.TFAE [BR, SolA, TabA] := by
  tfae_have 1 → 3 := TabA_of_BR
  tfae_have 3 → 2 := SolA_of_TabA
  tfae_have 2 → 1 := BR_of_SolA
  tfae_finish

/-- **Theorem 13, (10.6) ⟹ (Σ).** -/
theorem sigma_of_tables {f : ℕ → R → ℝ} {δ B : ℕ → ℝ} {S : ℝ} (hT : ∀ j, ∃ d, IsTab d (f j))
    (hδ : Tendsto δ atTop (𝓝 0)) (he : ∀ j v, |ef (f j) v| ≤ δ j)
    (hB : ∀ j v w, f j v ≤ B j * f j w) (hS : ∀ j, δ j * B j ^ 2 ≤ S) : Sig := by
  have hδ0 : ∀ j, 0 ≤ δ j := fun j => (abs_nonneg _).trans (he j fun _ => true)
  have hmin : ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ v, c ≤ f j v ∧ f j v ≤ B j * c := fun j => by
    obtain ⟨d, hd⟩ := hT j
    obtain ⟨_, ⟨v, rfl⟩, hc⟩ := hd.finite.exists_minimal ⟨_, fun _ => true, rfl⟩
    exact ⟨f j v, hd.1 v, fun w => ⟨(le_total (f j v) (f j w)).elim id fun h' => hc ⟨w, rfl⟩ h',
      hB j w v⟩⟩
  by_cases hz : ∃ j, δ j = 0
  · obtain ⟨j, hj⟩ := hz
    obtain ⟨c, hc, hb⟩ := hmin j
    obtain ⟨C, hC⟩ := BR_of_fixed hc hb fun v => by rw [← hj]; exact he j v
    exact sigma_of_bounded hC
  push Not at hz
  have hpos : ∀ j, 0 < δ j := fun j => lt_of_le_of_ne (hδ0 j) (hz j).symm
  have hB1 : ∀ j, 1 ≤ B j := fun j => by
    obtain ⟨c, hc, hb⟩ := hmin j
    have := (hb fun _ => true).1.trans (hb _).2
    exact le_of_mul_le_mul_right (by rwa [one_mul]) hc
  have hS0 : 0 < S := (mul_pos (hpos 0) (by have := hB1 0; positivity)).trans_le (hS 0)
  set e := Real.exp 1 with hedef
  have he1 : 1 ≤ e := Real.one_le_exp (by norm_num)
  -- the terms up to `1/δ`
  have key : ∀ᶠ j in atTop, ∀ n : ℕ, (n : ℝ) * δ j ≤ 1 →
      δ j / (5 * e ^ 2 * S) ≤ (lm n : ℝ) / lp n := by
    filter_upwards [hδ.eventually_lt_const (show (0 : ℝ) < 1 / 3 by norm_num)] with j hj n hn
    obtain ⟨c, hc, hb⟩ := hmin j
    have hb1 := hB1 j
    have h1 : 1 ≤ 3 / 2 * Real.exp (-δ j) := by
      have := Real.add_one_le_exp (-δ j); linarith
    obtain ⟨a1, a2⟩ := lengths_of_ef hc hb (hδ0 j) h1 (he j) n
    have q0 : (0 : ℝ) < (3 / 2) ^ n := by positivity
    have q1 : (1 : ℝ) ≤ (3 / 2) ^ n := one_le_pow₀ (by norm_num)
    rw [mul_pow, ← Real.exp_nat_mul] at a1 a2
    have b1 : e⁻¹ ≤ Real.exp (n * -δ j) := by
      rw [hedef, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)
    have b2 : Real.exp (n * δ j) ≤ e := Real.exp_le_exp.2 hn
    have c1 : (3 / 2 : ℝ) ^ n * e⁻¹ ≤ B j * lm n := by
      have : c * ((3 / 2 : ℝ) ^ n * e⁻¹) ≤ c * (B j * lm n) := by
        calc _ ≤ c * ((3 / 2) ^ n * Real.exp (n * -δ j)) := by gcongr
          _ ≤ _ := a1
          _ = _ := by ring
      exact le_of_mul_le_mul_left this hc
    have c2 : (lp n : ℝ) ≤ 5 * B j * e * (3 / 2) ^ n := by
      rw [mul_div_assoc, div_self hc.ne', mul_one] at a2
      have d1 : 3 * B j * ((3 / 2 : ℝ) ^ n * Real.exp (n * δ j)) ≤ 3 * B j * ((3 / 2) ^ n * e) := by
        gcongr
      have d2 : 1 ≤ B j * e * (3 / 2) ^ n :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb1 he1) q1
      linarith
    have hlp := lp_pos n
    rw [div_le_div_iff₀ (by positivity) hlp]
    have hlm := lm_pos n
    have c3 : (3 / 2 : ℝ) ^ n ≤ e * (B j * lm n) := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at c1; linarith
    calc δ j * lp n ≤ δ j * (5 * B j * e * (e * (B j * lm n))) := by
          refine mul_le_mul_of_nonneg_left (c2.trans ?_) (hδ0 j)
          gcongr
      _ = lm n * (5 * e ^ 2 * (δ j * B j ^ 2)) := by ring
      _ ≤ _ := by gcongr; exact hS j
  intro hsum
  have hκ : 0 < 1 / (20 * e ^ 2 * S) := by positivity
  obtain ⟨M, hM⟩ := ((tendsto_sum_nat_add fun n : ℕ => (lm n : ℝ) / lp n).eventually_lt_const hκ).exists
  have hsM : Summable fun n => (lm (n + M) : ℝ) / lp (n + M) :=
    (summable_nat_add_iff (f := fun n : ℕ => (lm n : ℝ) / lp n) M).2 hsum
  obtain ⟨j, hj1, hj2⟩ := (key.and (hδ.eventually_lt_const
    (show (0 : ℝ) < 1 / (4 * (M + 1)) by positivity))).exists
  have hd := hpos j
  set N := ⌊1 / δ j⌋₊ with hN
  have hN1 : (N : ℝ) ≤ 1 / δ j := Nat.floor_le (by positivity)
  have hN2 : 1 / δ j < N + 1 := Nat.lt_floor_add_one _
  rw [lt_div_iff₀ (by positivity)] at hj2
  have hdN : 1 < (N + 1) * δ j := by rwa [div_lt_iff₀ hd] at hN2
  have hMN : M ≤ N := by
    have : (M : ℝ) < N + 1 := by
      by_contra hlt; push Not at hlt
      have : (N + 1 : ℝ) * δ j ≤ M * δ j := by gcongr
      nlinarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have h1 : ((N - M : ℕ) : ℝ) * (δ j / (5 * e ^ 2 * S)) ≤
      ∑ n ∈ Finset.range (N - M), (lm (n + M) : ℝ) / lp (n + M) := by
    rw [← nsmul_eq_mul, ← Finset.card_range (N - M), ← Finset.sum_const, Finset.card_range]
    refine Finset.sum_le_sum fun n hn => hj1 _ ?_
    have h2 : n + M ≤ N := by have := Finset.mem_range.1 hn; omega
    calc ((n + M : ℕ) : ℝ) * δ j ≤ N * δ j := by gcongr
      _ ≤ 1 / δ j * δ j := by gcongr
      _ = 1 := by field_simp
  have h2 := h1.trans ((hsM.sum_le_tsum _ fun n _ => by positivity).trans hM.le)
  rw [Nat.cast_sub hMN, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)] at h2
  have h3 : (1 : ℝ) / 2 ≤ (N - M) * δ j := by nlinarith
  have h4 : 0 < e ^ 2 * S := by positivity
  nlinarith

/-! ### Oscillation -/

/-- `osc_l`. -/
noncomputable def osc (f : R → ℝ) (l : ℕ) : ℝ :=
  sSup {s | ∃ x x', Agr l (can x) (can x') ∧ |f x - f x'| = s}

lemma le_osc {f : R → ℝ} {C : ℝ} (h1 : ∀ v, 1 ≤ f v ∧ f v ≤ C) {l : ℕ} {x x' : R}
    (h : Agr l (can x) (can x')) : |f x - f x'| ≤ osc f l := by
  refine le_csSup ⟨C, ?_⟩ ⟨x, x', h, rfl⟩
  rintro _ ⟨x, x', _, rfl⟩
  exact abs_sub_le_of_nonneg_of_le (zero_le_one.trans (h1 _).1) (h1 _).2
    (zero_le_one.trans (h1 _).1) (h1 _).2

/-- **Theorem 13, the oscillation bound.** -/
theorem osc_bound {f : R → ℝ} {C : ℝ} (h1 : ∀ v, 1 ≤ f v ∧ f v ≤ C) (hA : ∀ v, A1 f v = f v)
    {l : ℕ} (hl : 2 ≤ l) :
    ((3 / 2 : ℝ) ^ (l + 3))⁻¹ ≤ osc f (l + 2) + ((3 / 2 : ℝ) ^ 2)⁻¹ * osc f l := by
  obtain ⟨p, -, -, hp, hpc⟩ := fx_const (j := l + 2) (m := 1) (by omega) one_ne_zero
  let z : R := fun _ => false
  have hz : can z = z := can_of_one rfl
  have hag : Agr (l + 2) p z := fun k hk => by rw [← hp, put_false _ _ hk]
  have hb : Beg (l + 2) p := by rw [← hp]; exact beg_put _ p
  have ht : tl^[l + 2 + 1] p = p := by conv_lhs => rw [← hp]
                                       exact tl_put _ p
  have b1 : ∀ q : R, q 0 = false → q 1 = false → Beg 1 (rho q) := fun q h0 h1 =>
    ⟨fun i hi => by obtain rfl : i = 0 := by omega
                    rw [rho_zero, h0], by rw [rho_one, h1]; rfl⟩
  have e1 := hA p
  have e2 := hA z
  rw [A1, Ac, Tm_beg hb, ht, Tm_beg (b1 p (hb.1 0 (by omega)) (hb.1 1 (by omega)))] at e1
  rw [A1, Ac, Tm_none (fun _ => rfl), zero_add, Tm_beg (b1 z rfl rfl)] at e2
  have o1 := le_osc h1 (l := l + 2) (x := p) (x' := z) (by rw [hpc, hz]; exact hag)
  have o2 : |f (tl^[1 + 1] (rho p)) - f (tl^[1 + 1] (rho z))| ≤ osc f l := le_osc h1 (by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
    exact can_congr (tl_agr 2 (rho_congr hag)))
  have o3 : ((3 / 2 : ℝ) ^ (l + 3))⁻¹ ≤ f p / (3 / 2) ^ (l + 2 + 1) := by
    rw [← one_div]; gcongr; exact (h1 p).1
  have o4 : (f (tl^[1 + 1] (rho z)) - f (tl^[1 + 1] (rho p))) / (3 / 2 : ℝ) ^ 2 ≤
      ((3 / 2 : ℝ) ^ 2)⁻¹ * osc f l := by
    rw [div_eq_inv_mul]; gcongr
    exact (le_abs_self _).trans (by rwa [abs_sub_comm])
  have o5 := (le_abs_self _).trans o1
  rw [sub_div] at o4
  norm_num at e1 e2 o3 o4 ⊢
  linarith

/-- `osc_l` is not `o((3/2)^{-l})`. -/
theorem osc_not_o {f : R → ℝ} {C : ℝ} (h1 : ∀ v, 1 ≤ f v ∧ f v ≤ C) (hA : ∀ v, A1 f v = f v) :
    ¬ Tendsto (fun l => osc f l * (3 / 2 : ℝ) ^ l) atTop (𝓝 0) := by
  intro h
  have h2 := h.eventually_lt_const (show (0 : ℝ) < 1 / 6 by norm_num)
  obtain ⟨l, a1, a2, a3⟩ := (h2.and (((tendsto_add_atTop_nat 2).eventually h2).and
    (eventually_ge_atTop 2))).exists
  have h3 := mul_le_mul_of_nonneg_right (osc_bound h1 hA a3) (by positivity : (0 : ℝ) ≤ (3 / 2) ^ l)
  have e1 : ((3 / 2 : ℝ) ^ (l + 3))⁻¹ * (3 / 2) ^ l = 8 / 27 := by
    rw [pow_add, mul_inv, mul_right_comm, inv_mul_cancel₀ (by positivity)]; norm_num
  have e2 : (3 / 2 : ℝ) ^ (l + 2) = 9 / 4 * (3 / 2) ^ l := by rw [pow_add]; ring
  rw [e1, add_mul] at h3
  rw [e2] at a2
  norm_num at h3
  linarith

/-- No table solves `𝒜f = f`. -/
theorem no_tab_fixed {d : ℕ} {f : R → ℝ} (hf : IsTab d f) : ∃ v, A1 f v ≠ f v := by
  by_contra hA
  push Not at hA
  obtain ⟨c, C, hc, hb⟩ := hf.bdd
  have hg : ∀ v, A1 (fun v => c⁻¹ * f v) v = c⁻¹ * f v := fun v => by rw [A1, Ac_smul, ← hA v]
  have h1 : ∀ v, 1 ≤ c⁻¹ * f v ∧ c⁻¹ * f v ≤ c⁻¹ * C := fun v =>
    ⟨by rw [← div_eq_inv_mul, one_le_div hc]; exact (hb v).1, by gcongr; exact (hb v).2⟩
  refine osc_not_o h1 hg (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop d] with l hl
  have : {s | ∃ x x', Agr l (can x) (can x') ∧ |c⁻¹ * f x - c⁻¹ * f x'| = s} = {0} := by
    ext s; constructor
    · rintro ⟨x, x', h, rfl⟩
      rw [hf.2 x x' (h.mono hl), sub_self, abs_zero]; rfl
    · rintro rfl; exact ⟨fun _ => true, fun _ => true, Agr.rfl', by simp⟩
  rw [osc, this, csSup_singleton, zero_mul]

end Ray
end DZ
end Kol
