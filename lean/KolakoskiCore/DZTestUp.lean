import KolakoskiCore.DZTest

/-!
# dekking-zero-one, Theorem 12(a): the upper bound `Θ ≤ 2G`

* `aj j = 𝒜^j 1`; `aj_le`, `LL_le_aj`: comparison with the extreme lengths; `aj_bounds`: for
  `γ > 2 log (λ₊/λ₋)`, `c e^{-γj} ≤ aj j ≤ C e^{γj}`.
* `gN α N = ∑_{j ≤ 2N} e^{-α|j-N|} aj j`; `gN_ratio`.
* `Rgl.approx`: approximation by tables.
* `theorem12a`, `rates_eq_iff_Th`.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

lemma Tm_mono {t : ℝ} (ht : 0 ≤ t) {f g : R → ℝ} (h : ∀ v, f v ≤ g v) (w : R) :
    Tm t f w ≤ Tm t g w := by
  rcases beg_cases w with ⟨j, hj⟩ | hj
  · rw [Tm_beg hj, Tm_beg hj]; gcongr; exact h _
  · rw [Tm_none hj, Tm_none hj]

lemma Ac_mono {t : ℝ} (ht : 0 ≤ t) {f g : R → ℝ} (h : ∀ v, f v ≤ g v) (v : R) :
    Ac t f v ≤ Ac t g v := add_le_add (Tm_mono ht h _) (Tm_mono ht h _)

lemma Tm_smul (t a : ℝ) (f : R → ℝ) (w : R) : Tm t (fun v => a * f v) w = a * Tm t f w := by
  rcases beg_cases w with ⟨j, hj⟩ | hj
  · rw [Tm_beg hj, Tm_beg hj, mul_div_assoc]
  · rw [Tm_none hj, Tm_none hj, mul_zero]

lemma Ac_smul (t a : ℝ) (f : R → ℝ) (v : R) : Ac t (fun v => a * f v) v = a * Ac t f v := by
  rw [Ac, Tm_smul, Tm_smul, Ac, mul_add]

lemma Tm_sum {ι : Type*} (t : ℝ) (s : Finset ι) (f : ι → R → ℝ) (w : R) :
    Tm t (fun v => ∑ i ∈ s, f i v) w = ∑ i ∈ s, Tm t (f i) w := by
  rcases beg_cases w with ⟨j, hj⟩ | hj
  · rw [Tm_beg hj, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => (Tm_beg hj).symm
  · rw [Tm_none hj]; exact (Finset.sum_eq_zero fun i _ => Tm_none hj).symm

lemma Ac_sum {ι : Type*} (t : ℝ) (s : Finset ι) (f : ι → R → ℝ) (v : R) :
    Ac t (fun v => ∑ i ∈ s, f i v) v = ∑ i ∈ s, Ac t (f i) v := by
  rw [Ac, Tm_sum, Tm_sum, ← Finset.sum_add_distrib]; rfl

/-! ### The functions `a_j` -/

/-- `a_j = 𝒜^j 1`. -/
noncomputable def aj (j : ℕ) : R → ℝ := A1^[j] fun _ => 1

@[simp] lemma aj_zero (v : R) : aj 0 v = 1 := rfl
lemma aj_succ (j : ℕ) : aj (j + 1) = A1 (aj j) := Function.iterate_succ_apply' _ _ _

lemma rgl_aj (j : ℕ) : Rgl (aj j) := by
  induction j with
  | zero => exact isTab_one.rg
  | succ j ih => rw [aj_succ]; exact ih.A1

lemma iter_le {f : R → ℝ} {M : ℝ} (h : ∀ v, f v ≤ M) (j : ℕ) (v : R) :
    A1^[j] f v ≤ M * aj j v := by
  induction j generalizing v with
  | zero => simpa using h v
  | succ j ih =>
    rw [Function.iterate_succ_apply', aj_succ]
    exact (Ac_mono (by norm_num) ih v).trans (Ac_smul _ _ _ _).le

lemma aj_add (i j : ℕ) (v : R) : aj (i + j) v = A1^[i] (aj j) v := by
  rw [aj, Function.iterate_add_apply]; rfl

lemma aj_le {t c : ℝ} (ht : 3 / 2 ≤ t) (hc : 0 < c) {F : R → ℝ} (hF : ∀ v, c ≤ F v)
    (hA : ∀ v, Ac t F v ≤ F v) (j : ℕ) : ∀ (m : ℤ) (v : R),
    aj j v ≤ (t / (3 / 2)) ^ m * (F v / c) + 2 ^ j * ((3 / 2 : ℝ) ^ m)⁻¹ := by
  have ht0 : 0 < t := by linarith
  induction j with
  | zero =>
    intro m v
    have h1 : 1 ≤ F v / c := (one_le_div hc).2 (hF v)
    rw [aj_zero, pow_zero, one_mul]
    rcases le_total 0 m with hm | hm
    · have : 1 ≤ (t / (3 / 2)) ^ m := one_le_zpow₀ (by rw [one_le_div (by norm_num)]; exact ht) hm
      have h2 : (0 : ℝ) ≤ ((3 / 2 : ℝ) ^ m)⁻¹ := by positivity
      nlinarith
    · have : (3 / 2 : ℝ) ^ m ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hm
      have h2 : 1 ≤ ((3 / 2 : ℝ) ^ m)⁻¹ := (one_le_inv₀ (by positivity)).2 this
      have h3 : 0 ≤ (t / (3 / 2)) ^ m * (F v / c) := by positivity
      linarith
  | succ j ih =>
    intro m v
    have key : ∀ w, Tm (3 / 2) (aj j) w ≤
        (t / (3 / 2)) ^ m / c * Tm t F w + 2 ^ j * ((3 / 2 : ℝ) ^ m)⁻¹ := fun w => by
      have h0 := Tm_nonneg ht0.le (fun v => hc.le.trans (hF v)) w
      rcases beg_cases w with ⟨i, h⟩ | h
      · rw [Tm_beg h, Tm_beg h, div_le_iff₀ (by positivity)]
        refine (ih (m - ((i + 1 : ℕ) : ℤ)) _).trans (le_of_eq ?_)
        rw [zpow_sub₀ (by positivity), zpow_sub₀ (by positivity), zpow_natCast, zpow_natCast,
          div_pow t]
        field_simp
      · rw [Tm_none h]; positivity
    rw [aj_succ, A1, Ac]
    have h1 := key v
    have h2 := key (rho v)
    have h3 : (t / (3 / 2)) ^ m / c * Ac t F v ≤ (t / (3 / 2)) ^ m / c * F v := by
      gcongr; exact hA v
    rw [Ac, mul_add] at h3
    have e : (t / (3 / 2)) ^ m * (F v / c) = (t / (3 / 2)) ^ m / c * F v := by ring
    rw [e, pow_succ]; linarith

lemma LL_le_aj {t C : ℝ} (ht : 3 / 2 ≤ t) (hC : 0 ≤ C) (hL : ∀ n, (lp n : ℝ) ≤ C * t ^ n) (j : ℕ) :
    ∀ n v, (LL n v : ℝ) ≤ C * t ^ n * aj j v + 2 ^ j := by
  have ht0 : 0 < t := by linarith
  induction j with
  | zero =>
    intro n v
    have : (LL n v : ℝ) ≤ lp n := by exact_mod_cast LL_le_lp n v
    simp only [aj_zero, mul_one, pow_zero]; linarith [hL n]
  | succ j ih =>
    intro n v
    have ha0 : ∀ i v, 0 ≤ aj i v := fun i v => ((rgl_aj i).pos v).le
    cases n with
    | zero =>
      have := ha0 (j + 1) v
      have h2 : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
      rw [LL_zero, Nat.cast_one]
      have : 0 ≤ C * t ^ 0 * aj (j + 1) v := by positivity
      linarith
    | succ n =>
      have key : ∀ w, (SS (n + 1) w : ℝ) ≤ C * t ^ (n + 1) * Tm (3 / 2) (aj j) w + 2 ^ j := fun w => by
        have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        have h3 : 0 ≤ C * t ^ (n + 1) * Tm (3 / 2) (aj j) w :=
          mul_nonneg (by positivity) (Tm_nonneg (by norm_num) (ha0 j) w)
        rcases beg_cases w with ⟨i, h⟩ | h
        · by_cases hi : i + 1 ≤ n + 1
          · rw [SS_beg h hi, Tm_beg h]
            refine (ih _ _).trans ?_
            gcongr ?_ + _
            rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
            have e : t ^ (n + 1) = t ^ (n + 1 - (i + 1)) * t ^ (i + 1) := by
              rw [← pow_add]; congr 1; omega
            have : (3 / 2 : ℝ) ^ (i + 1) ≤ t ^ (i + 1) := pow_le_pow_left₀ (by norm_num) ht _
            have h5 := ha0 j (tl^[i + 1] w)
            rw [e]
            calc _ = C * t ^ (n + 1 - (i + 1)) * aj j (tl^[i + 1] w) * (3 / 2) ^ (i + 1) := by ring
              _ ≤ C * t ^ (n + 1 - (i + 1)) * aj j (tl^[i + 1] w) * t ^ (i + 1) := by gcongr
              _ = _ := by ring
          · rw [SS_none fun k hk => h.1 k (by omega), Nat.cast_one]; linarith
        · rw [SS_none fun k _ => h k, Nat.cast_one]; linarith
      have h1 := key v
      have h2 := key (rho v)
      rw [LL_succ, Nat.cast_add, aj_succ, A1, Ac, mul_add, pow_succ 2 j]; linarith

set_option maxHeartbeats 1000000 in
/-- Growth of `a_j`. -/
theorem aj_bounds {γ : ℝ} (hγ : 2 * Real.log (lamP / lamM) < γ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (j : ℕ) (v : R), c * Real.exp (-(γ * j)) ≤ aj j v ∧
      aj j v ≤ C * Real.exp (γ * j) := by
  have hb := rate_bounds
  have hM : 0 < lamM := by linarith [hb.1]
  have hP : 0 < lamP := by linarith [hb.2.2.1]
  have h1 : lamP * Real.exp (-(γ / 2)) < lamM := by
    have : lamP / lamM < Real.exp (γ / 2) := (Real.log_lt_iff_lt_exp (by positivity)).1 (by linarith)
    rw [div_lt_iff₀ hM] at this
    calc _ < Real.exp (γ / 2) * lamM * Real.exp (-(γ / 2)) :=
          mul_lt_mul_of_pos_right this (Real.exp_pos _)
      _ = _ := by rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  obtain ⟨s, hs, hsM⟩ := exists_between (max_lt h1 (show (1.415 : ℝ) < lamM by linarith [hb.1]))
  have hs1 := (le_max_left _ _).trans_lt hs
  have hs2 := (le_max_right _ _).trans_lt hs
  have hs0 : 0 < s := by linarith
  have h2 : lamP < s * Real.exp (γ / 2) := by
    calc lamP = lamP * Real.exp (-(γ / 2)) * Real.exp (γ / 2) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ < _ := mul_lt_mul_of_pos_right hs1 (Real.exp_pos _)
  obtain ⟨t, ht, hts⟩ := exists_between h2
  have htq : 3 / 2 ≤ t := by linarith [hb.2.2.1]
  have ht0 : 0 < t := by linarith
  have hE : ∀ j : ℕ, (Real.exp (γ / 2)) ^ (2 * j) = Real.exp (γ * j) := fun j => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨_, F, hF, hFA⟩ := exists_tab_plus ht
  obtain ⟨c1, C1, hc1, hF1⟩ := hF.bdd
  obtain ⟨_, F', hF', hFA'⟩ := exists_tab_minus (by linarith) hsM
  obtain ⟨c2, C2, hc2, hF2⟩ := hF'.bdd
  have hC1 : 0 < C1 := hc1.trans_le ((hF1 fun _ => true).1.trans (hF1 _).2)
  have hC2 : 0 < C2 := hc2.trans_le ((hF2 fun _ => true).1.trans (hF2 _).2)
  -- upper bound
  have hup : ∀ (j : ℕ) (v : R), aj j v ≤ (C1 / c1 + 1) * Real.exp (γ * j) := fun j v => by
    have h := aj_le htq hc1 (fun v => (hF1 v).1) hFA j ((2 * j : ℕ) : ℤ) v
    rw [zpow_natCast, zpow_natCast] at h
    have a1 : (t / (3 / 2)) ^ (2 * j) ≤ Real.exp (γ * j) := by
      rw [← hE]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [div_le_iff₀ (by norm_num)]
      have := Real.exp_pos (γ / 2)
      nlinarith [hb.2.1]
    have a2 : F v / c1 ≤ C1 / c1 := by gcongr; exact (hF1 v).2
    have a3 : (2 : ℝ) ^ j * ((3 / 2 : ℝ) ^ (2 * j))⁻¹ ≤ 1 := by
      rw [pow_mul, ← inv_pow, ← mul_pow]; exact pow_le_one₀ (by norm_num) (by norm_num)
    have a4 : 1 ≤ Real.exp (γ * j) := by
      refine Real.one_le_exp (mul_nonneg ?_ (Nat.cast_nonneg _))
      have : 0 ≤ Real.log (lamP / lamM) :=
        Real.log_nonneg ((one_le_div hM).2 (by linarith [hb.2.1, hb.2.2.1]))
      linarith
    have a5 : (t / (3 / 2)) ^ (2 * j) * (F v / c1) ≤ Real.exp (γ * j) * (C1 / c1) :=
      mul_le_mul a1 a2 (div_nonneg (hc1.le.trans (hF1 v).1) hc1.le) (Real.exp_pos _).le
    linarith
  -- lower bound
  set K : ℝ := 3 * (C1 / c1) + 2 with hK
  have hK0 : 0 < K := by positivity
  have hL : ∀ n, (lp n : ℝ) ≤ K * t ^ n := fun n => by
    have := lp_le_of ht0 hc1 (fun v => (hF1 v).1) (fun v => (hF1 v).2) hFA n
    have h1 : 1 ≤ t ^ n := one_le_pow₀ (by linarith)
    rw [hK, add_mul]; linarith
  have hlow : ∀ j v, c2 / C2 * s ^ (2 * j) ≤ K * t ^ (2 * j) * aj j v + 2 ^ j := fun j v => by
    have h1 := le_lm_of (by linarith) hc2 (fun v => (hF2 v).1) (fun v => (hF2 v).2) hFA' (2 * j)
    have h2 := LL_le_aj htq hK0.le hL j (2 * j) v
    have h3 : (lm (2 * j) : ℝ) ≤ LL (2 * j) v := by exact_mod_cast lm_le_LL _ v
    refine le_trans ?_ (h3.trans h2)
    rw [div_mul_eq_mul_div, div_le_iff₀ hC2]; linarith
  have hr : Tendsto (fun j : ℕ => (2 / s ^ 2) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).2 (by nlinarith))
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    (hr.eventually_lt_const (show 0 < c2 / C2 / 2 by positivity))
  have hbig : ∀ j, J ≤ j → ∀ v, c2 / C2 / 2 / K * Real.exp (-(γ * j)) ≤ aj j v := fun j hj v => by
    have h1 := hlow j v
    have h2 := hJ j hj
    rw [div_pow, ← pow_mul, div_lt_iff₀ (by positivity)] at h2
    have h3 : c2 / C2 / 2 * s ^ (2 * j) ≤ K * t ^ (2 * j) * aj j v := by linarith
    have h4 : t ^ (2 * j) ≤ s ^ (2 * j) * Real.exp (γ * j) := by
      rw [← hE, ← mul_pow]; exact pow_le_pow_left₀ ht0.le hts.le _
    have h5 := (rgl_aj j).pos v
    have h6 : c2 / C2 / 2 * s ^ (2 * j) ≤ (K * Real.exp (γ * j) * aj j v) * s ^ (2 * j) :=
      h3.trans (by calc _ ≤ K * (s ^ (2 * j) * Real.exp (γ * j)) * aj j v := by gcongr
                      _ = _ := by ring)
    have h7 := le_of_mul_le_mul_right h6 (by positivity)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), div_le_iff₀ hK0]
    linarith
  have hsmall : ∀ J : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ j < J, ∀ v, c ≤ aj j v := fun J => by
    induction J with
    | zero => exact ⟨1, one_pos, fun j hj => absurd hj (by omega)⟩
    | succ J ih =>
      obtain ⟨c, hc, h⟩ := ih
      obtain ⟨c', _, hc', h'⟩ := (rgl_aj J).bdd
      refine ⟨min c c', lt_min hc hc', fun j hj v => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact (min_le_left _ _).trans (h j hj v)
      · exact (min_le_right _ _).trans (h' v).1
  obtain ⟨c3, hc3, h3⟩ := hsmall J
  have hγ0 : 0 ≤ γ := by
    have : 0 ≤ Real.log (lamP / lamM) :=
      Real.log_nonneg ((one_le_div hM).2 (by linarith [hb.2.1, hb.2.2.1]))
    linarith
  refine ⟨min c3 (c2 / C2 / 2 / K), C1 / c1 + 1, lt_min hc3 (by positivity), by positivity,
    fun j v => ⟨?_, hup j v⟩⟩
  rcases lt_or_ge j J with hj | hj
  · have : Real.exp (-(γ * j)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ γ * j := by positivity
      linarith)
    calc _ ≤ c3 * 1 := by gcongr; exact min_le_left _ _
      _ ≤ _ := by rw [mul_one]; exact h3 j hj v
  · refine le_trans ?_ (hbig j hj v)
    gcongr; exact min_le_right _ _

/-! ### The averaged functions -/

/-- The weight `e^{-α|j-N|}`. -/
noncomputable def wt (α : ℝ) (N j : ℕ) : ℝ := Real.exp (-(α * |(j : ℝ) - N|))

/-- `f_N = ∑_{j ≤ 2N} e^{-α|j-N|} a_j`. -/
noncomputable def gN (α : ℝ) (N : ℕ) (v : R) : ℝ := ∑ j ∈ Finset.range (2 * N + 1), wt α N j * aj j v

lemma wt_pos (α : ℝ) (N j : ℕ) : 0 < wt α N j := Real.exp_pos _

lemma wt_step {α : ℝ} (hα : 0 ≤ α) (N j : ℕ) :
    Real.exp (-α) * wt α N (j + 1) ≤ wt α N j ∧ wt α N j ≤ Real.exp α * wt α N (j + 1) := by
  have h1 : |((j + 1 : ℕ) : ℝ) - N| ≤ |(j : ℝ) - N| + 1 := by
    have := abs_add_le ((j : ℝ) - N) 1
    rw [abs_one] at this
    push_cast; rwa [add_sub_right_comm]
  have h2 : |(j : ℝ) - N| ≤ |((j + 1 : ℕ) : ℝ) - N| + 1 := by
    have := abs_add_le (((j + 1 : ℕ) : ℝ) - N) (-1)
    rw [abs_neg, abs_one] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; push_cast; ring
  rw [wt, wt, ← Real.exp_add, ← Real.exp_add]
  constructor <;> apply Real.exp_le_exp.2 <;> nlinarith

lemma wt_mid (α : ℝ) (N : ℕ) : wt α N N = 1 := by simp [wt]
lemma wt_zero (α : ℝ) (N : ℕ) : wt α N 0 = Real.exp (-(α * N)) := by simp [wt]
lemma wt_end (α : ℝ) (N : ℕ) : wt α N (2 * N) = Real.exp (-(α * N)) := by
  rw [wt]; congr 3; push_cast; rw [two_mul, add_sub_cancel_right, Nat.abs_cast]

lemma aj_le_gN (α : ℝ) (N : ℕ) (v : R) : aj N v ≤ gN α N v := by
  have := Finset.single_le_sum (f := fun j => wt α N j * aj j v) (s := Finset.range (2 * N + 1))
    (fun j _ => mul_nonneg (wt_pos _ _ _).le ((rgl_aj j).pos v).le)
    (Finset.mem_range.2 (by omega : N < 2 * N + 1))
  simp only [wt_mid, one_mul] at this
  exact this

lemma A1_gN (α : ℝ) (N : ℕ) (v : R) :
    A1 (gN α N) v = ∑ j ∈ Finset.range (2 * N + 1), wt α N j * aj (j + 1) v := by
  change Ac _ (fun v => ∑ j ∈ Finset.range (2 * N + 1), wt α N j * aj j v) v = _
  rw [Ac_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Ac_smul, aj_succ]

lemma gN_upper {α : ℝ} (hα : 0 ≤ α) (N : ℕ) (v : R) :
    A1 (gN α N) v ≤ Real.exp α * gN α N v + Real.exp (-(α * N)) * aj (2 * N + 1) v := by
  rw [A1_gN, Finset.sum_range_succ, wt_end]
  gcongr ?_ + _
  have h1 : ∑ j ∈ Finset.range (2 * N), wt α N j * aj (j + 1) v ≤
      ∑ j ∈ Finset.range (2 * N), Real.exp α * (wt α N (j + 1) * aj (j + 1) v) :=
    Finset.sum_le_sum fun j _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (wt_step hα N j).2 ((rgl_aj _).pos v).le
  refine h1.trans ?_
  rw [← Finset.mul_sum, gN, Finset.sum_range_succ']
  have := mul_pos (wt_pos α N 0) ((rgl_aj 0).pos v)
  gcongr; linarith

lemma gN_lower {α : ℝ} (hα : 0 ≤ α) (N : ℕ) (v : R) :
    Real.exp (-α) * (gN α N v - Real.exp (-(α * N))) ≤ A1 (gN α N) v := by
  rw [A1_gN, Finset.sum_range_succ, gN, Finset.sum_range_succ', wt_zero, aj_zero, mul_one,
    add_sub_cancel_right, Finset.mul_sum]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun j _ => ?_)
    (mul_nonneg (wt_pos _ _ _).le ((rgl_aj _).pos v).le)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (wt_step hα N j).1 ((rgl_aj _).pos v).le

lemma rgl_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (f : ι → R → ℝ) (hf : ∀ i, Rgl (f i)) : Rgl fun v => ∑ i ∈ s, w i * f i v := by
  choose c C hc hb using fun i => (hf i).bdd
  choose K hK H using fun i => (hf i).mod
  refine ⟨fun v => Finset.sum_congr rfl fun i _ => by rw [(hf i).st v],
    ⟨∑ i ∈ s, w i * c i, ∑ i ∈ s, w i * C i,
      Finset.sum_pos (fun i _ => mul_pos (hw i) (hc i)) hs, fun v =>
      ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i v).1 (hw i).le,
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i v).2 (hw i).le⟩⟩,
    ∑ i ∈ s, w i * K i, Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (hK i),
    fun n x x' hx => ?_⟩
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_pos (hw i), mul_assoc]
  exact mul_le_mul_of_nonneg_left (H i n x x' hx) (hw i).le

lemma rgl_gN (α : ℝ) (N : ℕ) : Rgl (gN α N) :=
  rgl_sum _ ⟨0, by simp⟩ _ (wt_pos α N) _ rgl_aj

set_option maxHeartbeats 1000000 in
/-- `f_N` is an almost-eigenfunction. -/
lemma gN_ratio {α : ℝ} (hα : 2 * Real.log (lamP / lamM) < α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, ∀ v, A1 (gN α N) v ≤ (Real.exp α + δ) * gN α N v ∧
      (Real.exp (-α) - δ) * gN α N v ≤ A1 (gN α N) v := by
  have hb := rate_bounds
  have hG : 0 ≤ Real.log (lamP / lamM) :=
    Real.log_nonneg ((one_le_div (by linarith [hb.1])).2 (by linarith [hb.2.1, hb.2.2.1]))
  obtain ⟨γ, h1, h2⟩ := exists_between hα
  have hα0 : 0 ≤ α := by linarith
  obtain ⟨c, C, hc, hC, H⟩ := aj_bounds h1
  have hr : Tendsto (fun N : ℕ => (C * Real.exp γ + 1 / c) * Real.exp (-(α - γ)) ^ N) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-(α - γ))).le
      (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))).const_mul (C * Real.exp γ + 1 / c)
    rwa [mul_zero] at this
  obtain ⟨N, hN⟩ := (hr.eventually_lt_const hδ).exists
  rw [← Real.exp_nat_mul] at hN
  set E := Real.exp ((N : ℝ) * -(α - γ)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  refine ⟨N, fun v => ?_⟩
  have hg := aj_le_gN α N v
  have hp := (rgl_aj N).pos v
  have hg0 := hp.trans_le hg
  have b1 : Real.exp (-(α * N)) * aj (2 * N + 1) v ≤ C * Real.exp γ * E * gN α N v := by
    have h3 : aj (2 * N + 1) v ≤ C * Real.exp (γ * ((N + 1 : ℕ) : ℝ)) * aj N v := by
      rw [show 2 * N + 1 = N + (N + 1) by ring, aj_add]
      exact iter_le (f := aj (N + 1)) (M := C * Real.exp (γ * ((N + 1 : ℕ) : ℝ)))
        (fun v => (H (N + 1) v).2) N v
    have e : Real.exp (-(α * N)) * (C * Real.exp (γ * ((N + 1 : ℕ) : ℝ))) = C * Real.exp γ * E := by
      rw [mul_left_comm, ← Real.exp_add, mul_assoc, hE, ← Real.exp_add]
      congr 2; push_cast; ring
    calc _ ≤ Real.exp (-(α * N)) * (C * Real.exp (γ * ((N + 1 : ℕ) : ℝ)) * aj N v) := by gcongr
      _ = C * Real.exp γ * E * aj N v := by rw [← mul_assoc, e]
      _ ≤ _ := by gcongr
  have b2 : Real.exp (-(α * N)) ≤ 1 / c * E * gN α N v := by
    have h3 := (H N v).1.trans hg
    have e : Real.exp (-(α * N)) = E * Real.exp (-(γ * N)) := by
      rw [hE, ← Real.exp_add]; congr 1; ring
    rw [e, show 1 / c * E * gN α N v = E * (gN α N v / c) by ring]
    gcongr
    rw [le_div_iff₀ hc]; linarith
  have b3 : C * Real.exp γ * E ≤ δ := by
    have : 0 ≤ 1 / c * E := by positivity
    linarith
  have b4 : 1 / c * E ≤ δ := by
    have : 0 ≤ C * Real.exp γ * E := by positivity
    linarith
  constructor
  · refine (gN_upper hα0 N v).trans ?_
    rw [add_mul]
    have := mul_le_mul_of_nonneg_right b3 hg0.le
    linarith
  · refine le_trans ?_ (gN_lower hα0 N v)
    have h5 := mul_le_mul_of_nonneg_right b4 hg0.le
    have h6 : Real.exp (-α) * Real.exp (-(α * N)) ≤ δ * gN α N v :=
      (mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))).trans
        (b2.trans h5)
    rw [mul_sub, sub_mul]; linarith

/-! ### Approximation by tables -/

/-- Keep the first `d` letters. -/
def trunc (d : ℕ) (v : R) : R := fun n => if n < d then v n else false

lemma agr_trunc (d : ℕ) (v : R) : Agr d (trunc d v) v := fun k hk => by simp [trunc, hk]

lemma trunc_congr {d : ℕ} {v w : R} (h : Agr d v w) : trunc d v = trunc d w := funext fun n => by
  rw [trunc, trunc]; split_ifs with hn
  · exact h n hn
  · rfl

lemma can_trunc {d : ℕ} (v : R) : can (trunc d (can v)) = trunc d (can v) :=
  can_of_one (by rw [trunc, can_one]; simp)

lemma Rgl.approx {g : R → ℝ} (hg : Rgl g) {η : ℝ} (hη : 0 < η) :
    ∃ d f, IsTab d f ∧ ∀ v, (1 - η) * g v ≤ f v ∧ f v ≤ (1 + η) * g v := by
  obtain ⟨c, C, hc, hb⟩ := hg.bdd
  obtain ⟨K, hK, H⟩ := hg.mod
  have hr : Tendsto (fun d : ℕ => K * (2 / 3 : ℝ) ^ d) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
      (by norm_num)).const_mul K
    rwa [mul_zero] at this
  obtain ⟨d, hd⟩ := (hr.eventually_lt_const (show 0 < η * c by positivity)).exists
  refine ⟨d, fun v => g (trunc d (can v)), ⟨fun v => hg.pos _, fun v w h => by
    simp only [trunc_congr h]⟩, fun v => ?_⟩
  have h1 := H d (trunc d (can v)) v (by rw [can_trunc]; exact agr_trunc d _)
  have h2 := abs_le.1 (h1.trans hd.le)
  have h3 : η * c ≤ η * g v := by gcongr; exact (hb v).1
  constructor <;> linarith [h2.1, h2.2]

lemma ef_abs_le {f : R → ℝ} (hf : Rgl f) {β : ℝ} (v : R)
    (h1 : A1 f v ≤ Real.exp β * f v) (h2 : Real.exp (-β) * f v ≤ A1 f v) : |ef f v| ≤ β := by
  have hp := hf.pos v
  have hq := hf.A1.pos v
  rw [ef, abs_le]
  constructor
  · rw [Real.le_log_iff_exp_le (div_pos hq hp), le_div_iff₀ hp]; exact h2
  · rw [Real.log_le_iff_le_exp (div_pos hq hp), div_le_iff₀ hp]; exact h1

/-- Tables with uniformly small local ratios. -/
theorem exists_tab_ef {β : ℝ} (hβ : 2 * Real.log (lamP / lamM) < β) :
    ∃ d f, IsTab d f ∧ ∀ v, |ef f v| ≤ β := by
  obtain ⟨α, h1, h2⟩ := exists_between hβ
  obtain ⟨μ, h3, h4⟩ := exists_between h2
  set δ := min (Real.exp μ - Real.exp α) (Real.exp (-α) - Real.exp (-μ)) with hδ
  have hδ0 : 0 < δ := lt_min (sub_pos.2 (Real.exp_lt_exp.2 h3))
    (sub_pos.2 (Real.exp_lt_exp.2 (by linarith)))
  obtain ⟨N, hN⟩ := gN_ratio h1 hδ0
  have hg := rgl_gN α N
  set g := gN α N
  set κ := Real.exp (β - μ) with hκ
  have hκ1 : 1 < κ := Real.one_lt_exp_iff.2 (by linarith)
  set η := (κ - 1) / (κ + 1) with hη
  have hη0 : 0 < η := div_pos (by linarith) (by linarith)
  have hη1 : 1 + η = κ * (1 - η) := by
    have : κ + 1 ≠ 0 := by linarith
    rw [hη]; field_simp; ring
  obtain ⟨d, f, hf, hfg⟩ := hg.approx hη0
  have k1 : κ * Real.exp μ = Real.exp β := by rw [hκ, ← Real.exp_add]; congr 1; ring
  have k2 : κ * Real.exp (-β) = Real.exp (-μ) := by rw [hκ, ← Real.exp_add]; congr 1; ring
  refine ⟨d, f, hf, fun v => ef_abs_le hf.rg v ?_ ?_⟩
  · have a1 : A1 f v ≤ (1 + η) * A1 g v :=
      (Ac_mono (by norm_num) (fun v => (hfg v).2) v).trans (Ac_smul _ _ _ _).le
    have a2 : A1 g v ≤ Real.exp μ * g v := (hN v).1.trans (by
      have := hg.pos v
      gcongr; have := min_le_left (Real.exp μ - Real.exp α) (Real.exp (-α) - Real.exp (-μ))
      linarith)
    calc _ ≤ (1 + η) * (Real.exp μ * g v) := a1.trans (by gcongr)
      _ = Real.exp β * ((1 - η) * g v) := by rw [hη1, ← k1]; ring
      _ ≤ _ := by gcongr; exact (hfg v).1
  · have a1 : (1 - η) * A1 g v ≤ A1 f v :=
      (Ac_smul _ _ _ _).ge.trans (Ac_mono (by norm_num) (fun v => (hfg v).1) v)
    have a2 : Real.exp (-μ) * g v ≤ A1 g v := le_trans (by
      have := hg.pos v
      gcongr; have := min_le_right (Real.exp μ - Real.exp α) (Real.exp (-α) - Real.exp (-μ))
      linarith) (hN v).2
    have h0 : 0 ≤ 1 - η := by
      have : 0 < κ * (1 - η) := by rw [← hη1]; linarith
      exact ((pos_iff_pos_of_mul_pos this).1 (by linarith)).le
    calc _ ≤ Real.exp (-β) * ((1 + η) * g v) := by gcongr; exact (hfg v).2
      _ = (1 - η) * (Real.exp (-μ) * g v) := by rw [hη1, ← k2]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left a2 h0).trans a1

theorem Th_le : Th ≤ 2 * Real.log (lamP / lamM) := by
  refine le_of_forall_gt_imp_ge_of_dense fun β hβ => ?_
  obtain ⟨d, f, hf, h⟩ := exists_tab_ef hβ
  exact (csInf_le Th_bdd ⟨d, f, hf, rfl⟩).trans (ThF_le h)

/-- **Theorem 12(a).** -/
theorem theorem12a :
    max (Real.log (2 * lamP / 3)) (Real.log (3 / (2 * lamM))) ≤ Th ∧
      Th ≤ 2 * Real.log (lamP / lamM) := ⟨le_Th, Th_le⟩

theorem half_le_Th : Real.log (lamP / lamM) / 2 ≤ Th := by
  have hb := rate_bounds
  have hM : 0 < lamM := by linarith [hb.1]
  have hP : 0 < lamP := by linarith [hb.2.2.1]
  have h1 := (le_max_left _ _).trans le_Th
  have h2 := (le_max_right _ _).trans le_Th
  have : Real.log (lamP / lamM) = Real.log (2 * lamP / 3) + Real.log (3 / (2 * lamM)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  linarith

/-- **Theorem 12(a), consequence.** `λ₋ = λ₊ ⟺ Θ = 0`. -/
theorem rates_eq_iff_Th : lamM = lamP ↔ Th = 0 := by
  have hb := rate_bounds
  have hM : 0 < lamM := by linarith [hb.1]
  have hP : 0 < lamP := by linarith [hb.2.2.1]
  have hG : 0 ≤ Real.log (lamP / lamM) :=
    Real.log_nonneg ((one_le_div hM).2 (by linarith [hb.2.1, hb.2.2.1]))
  have h1 := half_le_Th
  have h2 := Th_le
  constructor
  · intro h
    rw [h, div_self hP.ne', Real.log_one] at h1 h2; linarith
  · intro h
    have h3 : Real.log (lamP / lamM) = 0 := by linarith
    have h4 := Real.eq_one_of_pos_of_log_eq_zero (div_pos hP hM) h3
    exact ((div_eq_one_iff_eq hM.ne').1 h4).symm

end Ray
end DZ
end Kol
