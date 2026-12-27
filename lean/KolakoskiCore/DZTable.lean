import KolakoskiCore.DZCode

/-!
# dekking-zero-one, Theorem 12(c): one-sided certificates by tables

* `IsTab d f`: `f` is a strictly positive table of memory `d`.
* `FN t N`: the table `F_N = ∑_{n ≤ N} t^{-n} L_n`.
* `theorem12c_plus`, `theorem12c_minus`: `λ₊ = inf {t > 1 : 𝒜_t f ≤ f for some table f}` and
  `λ₋ = sup {t > 1 : 𝒜_t f ≥ f for some table f}`.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-- A strictly positive table of memory `d`: a function of the first `d` letters of `c₀(x)`. -/
def IsTab (d : ℕ) (f : R → ℝ) : Prop :=
  (∀ v, 0 < f v) ∧ ∀ v w, Agr d (can v) (can w) → f v = f w

lemma IsTab.st {d : ℕ} {f : R → ℝ} (h : IsTab d f) : IsSt f := fun v => h.2 _ _ (by
  rw [can_rho]; exact Agr.rfl')

lemma IsTab.mono {d e : ℕ} (hde : d ≤ e) {f : R → ℝ} (h : IsTab d f) : IsTab e f :=
  ⟨h.1, fun v w hv => h.2 v w (hv.mono hde)⟩

lemma IsTab.finite {d : ℕ} {f : R → ℝ} (h : IsTab d f) : (Set.range f).Finite := by
  have : Set.range f ⊆ (fun p : Fin d → Bool => sSup (f '' {v | ∀ i : Fin d, can v i = p i})) '' univ := by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun i => can v i, mem_univ _, ?_⟩
    have : f '' {w | ∀ i : Fin d, can w i = can v i} = {f v} := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        exact h.2 _ _ fun k hk => hw ⟨k, hk⟩
      · rintro rfl; exact ⟨v, fun i => rfl, rfl⟩
    simp only [this, csSup_singleton]
  exact (Set.toFinite _).subset this

lemma IsTab.bdd {d : ℕ} {f : R → ℝ} (h : IsTab d f) :
    ∃ c C : ℝ, 0 < c ∧ ∀ v, c ≤ f v ∧ f v ≤ C := by
  have hne : (Set.range f).Nonempty := ⟨_, fun _ => true, rfl⟩
  obtain ⟨c, ⟨v, rfl⟩, hc⟩ := h.finite.exists_minimal hne
  obtain ⟨C, hC⟩ := h.finite.bddAbove
  exact ⟨f v, C, h.1 v, fun w => ⟨(le_total (f v) (f w)).elim id fun h' => hc ⟨w, rfl⟩ h',
    hC ⟨w, rfl⟩⟩⟩

/-! ### Lengths are tables -/

lemma LL_rho (n : ℕ) (v : R) : LL n (rho v) = LL n v := by
  cases n with
  | zero => rfl
  | succ n => rw [LL_succ, LL_succ, rho_rho, add_comm]

lemma LL_congr {n : ℕ} {v w : R} (h : Agr n v w) : LL n v = LL n w := by
  have : (List.ofFn fun i : Fin n => v i) = List.ofFn fun i : Fin n => w i :=
    congrArg List.ofFn (funext fun i => h i i.2)
  rw [LL, LL, Wt_eq_W, Wt_eq_W, this]

lemma LL_can (n : ℕ) (v : R) : LL n (can v) = LL n v :=
  IsSt.can (f := fun v => LL n v) (LL_rho n) v

lemma one_le_LL (n : ℕ) (v : R) : 1 ≤ LL n v := (one_le_lm n).trans (lm_le_LL n v)
lemma SS_le_LL (n : ℕ) (w : R) : SS n w ≤ LL n w := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [LL_succ]; omega

/-- `F_N = ∑_{n ≤ N} t^{-n} L_n`. -/
noncomputable def FN (t : ℝ) (N : ℕ) (v : R) : ℝ := ∑ n ∈ Finset.range (N + 1), (LL n v : ℝ) / t ^ n

lemma one_le_FN {t : ℝ} (ht : 0 < t) (N : ℕ) (v : R) : 1 ≤ FN t N v := by
  rw [FN, Finset.sum_range_succ']
  have : 0 ≤ ∑ n ∈ Finset.range N, (LL (n + 1) v : ℝ) / t ^ (n + 1) :=
    Finset.sum_nonneg fun n _ => by positivity
  simp only [LL_zero, pow_zero, Nat.cast_one, div_one]; linarith

lemma isTab_FN {t : ℝ} (ht : 0 < t) (N : ℕ) : IsTab N (FN t N) := by
  refine ⟨fun v => one_pos.trans_le (one_le_FN ht N v), fun v w h => ?_⟩
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← LL_can n v, ← LL_can n w, LL_congr (h.mono (by simpa [Nat.lt_succ_iff] using hn))]

lemma FN_eq (t : ℝ) (N : ℕ) (v : R) : FN t N v =
    1 + (∑ n ∈ Finset.range N, (SS (n + 1) v : ℝ) / t ^ (n + 1)
      + ∑ n ∈ Finset.range N, (SS (n + 1) (rho v) : ℝ) / t ^ (n + 1)) := by
  rw [FN, Finset.sum_range_succ', ← Finset.sum_add_distrib, add_comm]
  congr 1
  · simp [LL_zero]
  · exact Finset.sum_congr rfl fun n _ => by rw [LL_succ, Nat.cast_add, add_div]

lemma geo_le {t : ℝ} (ht : 1 < t) (N : ℕ) : ∑ n ∈ Finset.range N, 1 / t ^ (n + 1) ≤ 1 / (t - 1) := by
  have h1 : ∀ N : ℕ, ∑ n ∈ Finset.range N, 1 / t ^ (n + 1) = (1 - 1 / t ^ N) / (t - 1) := fun N => by
    have : t - 1 ≠ 0 := by linarith
    have ht0 : t ≠ 0 := by linarith
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; field_simp; ring
  rw [h1]
  have : 0 < t - 1 := by linarith
  gcongr
  have : 0 < 1 / t ^ N := by positivity
  linarith

/-- The tail of the series of one member, lower side. -/
lemma SS_sum_le {t : ℝ} (ht : 1 < t) (N : ℕ) (w : R) :
    ∑ n ∈ Finset.range N, (SS (n + 1) w : ℝ) / t ^ (n + 1) ≤ 1 / (t - 1) + Tm t (FN t N) w := by
  have ht0 : 0 < t := by linarith
  have hT := Tm_nonneg ht0.le (fun v => zero_le_one.trans (one_le_FN ht0 N v)) w
  rcases beg_cases w with ⟨j, h⟩ | h
  · rcases le_or_gt N j with hj | hj
    · refine le_trans (le_of_eq ?_) ((geo_le ht N).trans (by linarith))
      refine Finset.sum_congr rfl fun n hn => ?_
      have := Finset.mem_range.1 hn
      rw [SS_none fun i hi => h.1 i (by omega), Nat.cast_one]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj.le
      rw [Finset.sum_range_add]
      refine add_le_add ?_ ?_
      · refine le_trans (le_of_eq ?_) (geo_le ht j)
        refine Finset.sum_congr rfl fun n hn => ?_
        have := Finset.mem_range.1 hn
        rw [SS_none fun i hi => h.1 i (by omega), Nat.cast_one]
      · rw [Tm_beg h, FN, Finset.sum_div]
        refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (show m ≤ j + m + 1 by omega)) fun i _ _ => by positivity)
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [SS_beg h (by omega), show j + n + 1 - (j + 1) = n by omega, div_div, ← pow_add]
        congr 2; omega
  · refine le_trans (le_of_eq ?_) ((geo_le ht N).trans (by linarith))
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [SS_none fun i _ => h i, Nat.cast_one]

lemma FN_le {t : ℝ} (ht : 1 < t) (N : ℕ) (v : R) :
    FN t N v ≤ 1 + 2 / (t - 1) + Ac t (FN t N) v := by
  rw [FN_eq, Ac]
  have h1 := SS_sum_le ht N v
  have h2 := SS_sum_le ht N (rho v)
  have : 2 / (t - 1) = 1 / (t - 1) + 1 / (t - 1) := by ring
  linarith

/-- The upper side. -/
lemma le_SS_sum {t : ℝ} (ht : 1 < t) (hs : Summable fun n => (lp n : ℝ) / t ^ n) (N : ℕ) (w : R) :
    Tm t (FN t N) w ≤ ∑ n ∈ Finset.range N, (SS (n + 1) w : ℝ) / t ^ (n + 1)
      + ∑' n, (lp (n + (N + 1)) : ℝ) / t ^ (n + (N + 1)) := by
  have ht0 : 0 < t := by linarith
  have hs' : Summable fun n => (lp (n + (N + 1)) : ℝ) / t ^ (n + (N + 1)) :=
    (summable_nat_add_iff (f := fun n => (lp n : ℝ) / t ^ n) (N + 1)).2 hs
  rcases beg_cases w with ⟨j, h⟩ | h
  · have e : Tm t (FN t N) w = ∑ m ∈ Finset.range (N + 1), (SS (j + m + 1) w : ℝ) / t ^ (j + m + 1) := by
      rw [Tm_beg h, FN, Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [SS_beg h (by omega), show j + n + 1 - (j + 1) = n by omega, div_div, ← pow_add]
      congr 2; omega
    have e2 : Tm t (FN t N) w ≤ ∑ n ∈ Finset.range (N + (j + 1)), (SS (n + 1) w : ℝ) / t ^ (n + 1) := by
      rw [e, show N + (j + 1) = j + (N + 1) by ring, Finset.sum_range_add _ j (N + 1)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => by positivity)
    refine e2.trans ?_
    rw [Finset.sum_range_add]
    gcongr
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (hs'.sum_le_tsum (Finset.range (j + 1))
      fun n _ => by positivity)
    rw [show N + n + 1 = n + (N + 1) by ring]
    gcongr
    exact (SS_le_LL _ _).trans (LL_le_lp _ _)
  · rw [Tm_none h]
    exact add_nonneg (Finset.sum_nonneg fun i _ => by positivity) (tsum_nonneg fun i => by positivity)

lemma Ac_FN_le {t : ℝ} (ht : 1 < t) (hs : Summable fun n => (lp n : ℝ) / t ^ n) (N : ℕ) (v : R) :
    Ac t (FN t N) v ≤ (1 + 2 * ∑' n, (lp (n + (N + 1)) : ℝ) / t ^ (n + (N + 1))) * FN t N v := by
  have h1 := le_SS_sum ht hs N v
  have h2 := le_SS_sum ht hs N (rho v)
  have h3 := one_le_FN (by linarith : 0 < t) N v
  have h4 : 0 ≤ ∑' n, (lp (n + (N + 1)) : ℝ) / t ^ (n + (N + 1)) :=
    tsum_nonneg fun i => by positivity
  have h5 := FN_eq t N v
  rw [Ac]
  nlinarith

/-- Costs are at least one. -/
lemma Ac_le_Ac {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) {f : R → ℝ} (h0 : ∀ v, 0 ≤ f v) (v : R) :
    Ac s f v ≤ t / s * Ac t f v := by
  have hs : 0 < s := ht.trans_le hts
  have key : ∀ w, Tm s f w ≤ t / s * Tm t f w := fun w => by
    rcases beg_cases w with ⟨j, h⟩ | h
    · rw [Tm_beg h, Tm_beg h, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity),
        pow_succ t, pow_succ s]
      have := pow_le_pow_left₀ ht.le hts j
      calc f (tl^[j + 1] w) * (s * (t ^ j * t)) = (f (tl^[j + 1] w) * s * t) * t ^ j := by ring
        _ ≤ (f (tl^[j + 1] w) * s * t) * s ^ j :=
            mul_le_mul_of_nonneg_left this (by have := h0 (tl^[j + 1] w); positivity)
        _ = _ := by ring
    · rw [Tm_none h, Tm_none h, mul_zero]
  rw [Ac, Ac, mul_add]; exact add_le_add (key _) (key _)

lemma summable_lp {t : ℝ} (ht : lamP < t) : Summable fun n => (lp n : ℝ) / t ^ n := by
  have hb := rate_bounds
  obtain ⟨s, h1, h2⟩ := exists_between ht
  have hs : 0 < s := by linarith [hb.2.2.1]
  have hr : s / t < 1 := (div_lt_one (hs.trans h2)).2 h2
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by have := hs.trans h2; positivity) hr) ?_
  filter_upwards [ev_lp h1] with n hn
  have := hs.trans h2
  rw [Real.norm_of_nonneg (by positivity), div_pow]
  gcongr

/-- **Sharpness above.** -/
theorem exists_tab_plus {t : ℝ} (ht : lamP < t) : ∃ d f, IsTab d f ∧ ∀ v, Ac t f v ≤ f v := by
  have hb := rate_bounds
  obtain ⟨s, h1, h2⟩ := exists_between ht
  have hs1 : 1 < s := by linarith [hb.2.2.1]
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hS := summable_lp h1
  have hlim := tendsto_sum_nat_add fun n => (lp n : ℝ) / s ^ n
  have hev : ∀ᶠ N in atTop, ∑' n, (lp (n + N) : ℝ) / s ^ (n + N) < (t / s - 1) / 2 :=
    hlim.eventually_lt_const (by have := (one_lt_div hs0).2 h2; linarith)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  refine ⟨M, FN s M, isTab_FN hs0 M, fun v => ?_⟩
  have hF := one_le_FN hs0 M v
  have a1 := Ac_le_Ac hs0 h2.le (fun v => zero_le_one.trans (one_le_FN hs0 M v)) v
  have a2 := Ac_FN_le hs1 hS M v
  have a3 := hM (M + 1) (Nat.le_succ M)
  have a4 : (1 + 2 * ∑' n, (lp (n + (M + 1)) : ℝ) / s ^ (n + (M + 1))) * FN s M v
      ≤ t / s * FN s M v := by gcongr; linarith
  calc _ ≤ s / t * (t / s * FN s M v) :=
        a1.trans (mul_le_mul_of_nonneg_left (a2.trans a4) (by positivity))
    _ = _ := by field_simp

lemma FN_large {s : ℝ} (hs : 0 < s) (h : s < lamM) (M : ℝ) : ∃ N, ∀ v, M ≤ FN s N v := by
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (ev_lm hs.le h)
  obtain ⟨m, hm⟩ := exists_nat_ge M
  refine ⟨n0 + m, fun v => ?_⟩
  rw [FN, show n0 + m + 1 = n0 + (m + 1) by ring, Finset.sum_range_add _ n0 (m + 1)]
  have h1 : ∑ x ∈ Finset.range (m + 1), (1 : ℝ) ≤
      ∑ x ∈ Finset.range (m + 1), (LL (n0 + x) v : ℝ) / s ^ (n0 + x) :=
    Finset.sum_le_sum fun x _ => by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact (hn0 _ (by omega)).trans (by exact_mod_cast lm_le_LL _ v)
  have h2 : 0 ≤ ∑ x ∈ Finset.range n0, (LL x v : ℝ) / s ^ x :=
    Finset.sum_nonneg fun i _ => by positivity
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one] at h1
  linarith

/-- **Sharpness below.** -/
theorem exists_tab_minus {t : ℝ} (h1 : 1 < t) (ht : t < lamM) :
    ∃ d f, IsTab d f ∧ ∀ v, f v ≤ Ac t f v := by
  obtain ⟨s, h2, h3⟩ := exists_between ht
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have hst : 0 < s - t := by linarith
  obtain ⟨N, hN⟩ := FN_large hs0 h3 ((1 + 2 / (s - 1)) * s / (s - t))
  refine ⟨N, FN s N, isTab_FN hs0 N, fun v => ?_⟩
  have a1 := Ac_le_Ac ht0 h2.le (fun v => zero_le_one.trans (one_le_FN hs0 N v)) v
  have a2 := FN_le (by linarith : 1 < s) N v
  have a3 := (div_le_iff₀ hst).1 (hN v)
  have a4 : s * Ac s (FN s N) v ≤ t * Ac t (FN s N) v := by
    have := mul_le_mul_of_nonneg_left a1 hs0.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hs0.ne'] at this
  have a5 : s * FN s N v ≤ s * (1 + 2 / (s - 1) + Ac s (FN s N) v) := by gcongr
  have a6 : t * FN s N v ≤ t * Ac t (FN s N) v := by nlinarith
  exact le_of_mul_le_mul_left a6 ht0

/-- **Theorem 12(c)**, `λ₊`. -/
theorem theorem12c_plus :
    IsGLB {t : ℝ | 1 < t ∧ ∃ d f, IsTab d f ∧ ∀ v, Ac t f v ≤ f v} lamP := by
  constructor
  · rintro t ⟨ht, d, f, hf, hA⟩
    obtain ⟨c, C, hc, h⟩ := hf.bdd
    exact lamP_le_of ht.le hc (fun v => (h v).1) (fun v => (h v).2) hA
  · intro b hb
    refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    exact hb ⟨by linarith [rate_bounds.2.2.1], exists_tab_plus ht⟩

/-- **Theorem 12(c)**, `λ₋`. -/
theorem theorem12c_minus :
    IsLUB {t : ℝ | 1 < t ∧ ∃ d f, IsTab d f ∧ ∀ v, f v ≤ Ac t f v} lamM := by
  constructor
  · rintro t ⟨ht, d, f, hf, hA⟩
    obtain ⟨c, C, hc, h⟩ := hf.bdd
    exact le_lamM_of ht.le hc (fun v => (h v).1) (fun v => (h v).2) hA
  · intro b hb
    refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
    rcases le_or_gt t 1 with h1 | h1
    · obtain ⟨u, hu, hu'⟩ := exists_between (show (1 : ℝ) < lamM by linarith [rate_bounds.1])
      exact h1.trans (hu.le.trans (hb ⟨hu, exists_tab_minus hu hu'⟩))
    · exact hb ⟨h1, exists_tab_minus h1 ht⟩

end Ray
end DZ
end Kol
