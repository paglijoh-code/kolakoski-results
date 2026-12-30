import LimitShare

/-!
# The two cases

Under one of the two one-sided conditions the means converge if and only if the ratios along an orbit do, and otherwise
every value between their lower and upper limit is nearly the mean on arbitrarily long ranges.
-/

namespace Kol.Ls

open Filter Topology Steps

variable {P : ℕ → ℕ} {b s : ℕ}

/-- The ratios along the orbit of `s` converge. -/
def CV (P : ℕ → ℕ) (s : ℕ) : Prop :=
  ∃ β : ℝ, Tendsto (fun j => ((P^[j + 1] s : ℕ) : ℝ) / (P^[j] s : ℕ)) atTop (𝓝 β)

lemma ratio_eq (j : ℕ) : ((P^[j + 1] s : ℕ) : ℝ) / (P^[j] s : ℕ) = M P (P^[j] s) := by
  rw [M, Function.iterate_succ_apply']

lemma Steps.bdd_above (S : Steps P b) (f : ℕ → ℕ) : IsBoundedUnder (· ≤ ·) atTop fun n => M P (f n) :=
  isBoundedUnder_of ⟨b, fun _ => S.M_le _⟩

lemma Steps.bdd_below (f : ℕ → ℕ) : IsBoundedUnder (· ≥ ·) atTop fun n => M P (f n) :=
  isBoundedUnder_of ⟨0, fun _ => M_nonneg _⟩

lemma limsup_le_zero {a : ℕ → ℝ} {B : ℝ} (hB : ∀ n, |a n| ≤ B) :
    limsup a atTop ≤ 0 ↔ ∀ ε > 0, ∀ᶠ n in atTop, a n ≤ ε := by
  have h1 : IsBoundedUnder (· ≤ ·) atTop a := isBoundedUnder_of ⟨B, fun n => (abs_le.1 (hB n)).2⟩
  have h2 : IsBoundedUnder (· ≥ ·) atTop a := isBoundedUnder_of ⟨-B, fun n => (abs_le.1 (hB n)).1⟩
  constructor
  · intro h ε hε
    filter_upwards [eventually_lt_of_limsup_lt (h.trans_lt hε) h1] with n hn using hn.le
  · intro h
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    exact limsup_le_of_le h2.isCoboundedUnder_le (h ε hε)

lemma Steps.diff_le (S : Steps P b) (m n : ℕ) : |M P m - M P n| ≤ b := by
  have h1 := S.M_le m
  have h2 := S.M_le n
  have h3 := M_nonneg (P := P) m
  have h4 := M_nonneg (P := P) n
  rw [abs_le]; constructor <;> linarith

/-- The first condition in words: for each `ε > 0` there are only finitely many falls by more than `ε`. -/
theorem Steps.nd_iff (S : Steps P b) : ND P ↔ ∀ ε > 0, ∀ᶠ n in atTop, M P n - M P (P n) ≤ ε :=
  limsup_le_zero fun n => S.diff_le n (P n)

theorem Steps.nr_iff (S : Steps P b) : NR P ↔ ∀ ε > 0, ∀ᶠ n in atTop, M P (P n) - M P n ≤ ε :=
  limsup_le_zero fun n => S.diff_le (P n) n

/-- If the means converge, there are no fixed falls and no fixed rises, and the ratios converge. -/
theorem Steps.necessary (S : Steps P b) (hs : s < P s) {β : ℝ} (h : Tendsto (M P) atTop (𝓝 β)) :
    ND P ∧ NR P ∧ Tendsto (fun j => ((P^[j + 1] s : ℕ) : ℝ) / (P^[j] s : ℕ)) atTop (𝓝 β) := by
  have h1 := h.comp S.strictMono.tendsto_atTop
  have h2 := h.sub h1
  have h3 := h1.sub h
  rw [sub_self] at h2 h3
  refine ⟨h2.limsup_eq.le, h3.limsup_eq.le, ?_⟩
  simp only [ratio_eq]
  exact h.comp (S.orb_strictMono hs).tendsto_atTop

/-- The one-sided conditions, as the hypothesis of `window`. -/
lemma Steps.late (S : Steps P b) (hs : s < P s) (H : ND P ∨ NR P) {δ : ℝ} (hδ : 0 < δ) : ∃ J, ∀ i ≥ J,
    (∀ n ≥ P^[i] s, M P n - M P (P n) ≤ δ) ∨ (∀ n ≥ P^[i] s, M P (P n) - M P n ≤ δ) := by
  have om := S.orb_strictMono hs
  rcases H with H | H
  · obtain ⟨J, hJ⟩ := eventually_atTop.1 (S.nd_iff.1 H δ hδ)
    exact ⟨J, fun i hi => .inl fun n hn => hJ n (hi.trans (om.le_apply.trans hn))⟩
  · obtain ⟨J, hJ⟩ := eventually_atTop.1 (S.nr_iff.1 H δ hδ)
    exact ⟨J, fun i hi => .inr fun n hn => hJ n (hi.trans (om.le_apply.trans hn))⟩

lemma Steps.one_le_ratio (S : Steps P b) (hs : s < P s) {j : ℕ} (hj : 0 < j) : 1 ≤ M P (P^[j] s) :=
  S.one_le_M (hj.trans_le (S.orb_strictMono hs).le_apply)

/-- Case (a): without fixed falls, or without fixed rises, the limit of the ratios is the limit of all means. -/
theorem Steps.case_a (S : Steps P b) (hs : s < P s) (H : ND P ∨ NR P) {β : ℝ}
    (h : Tendsto (fun j => ((P^[j + 1] s : ℕ) : ℝ) / (P^[j] s : ℕ)) atTop (𝓝 β)) : Tendsto (M P) atTop (𝓝 β) := by
  simp only [ratio_eq] at h
  have om := S.orb_strictMono hs
  have hβ : 1 ≤ β := ge_of_tendsto h (eventually_atTop.2 ⟨1, fun j hj => S.one_le_ratio hs hj⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, δ, N₀, hδ, _, hw⟩ := window S hs (β := β) (ε := min (ε / 2) (1 / 2)) (by positivity)
    (by have := min_le_right (ε / 2) (1 / 2 : ℝ); linarith)
  obtain ⟨J, hJ⟩ := S.late hs H hδ
  obtain ⟨J', hJ'⟩ := Metric.tendsto_atTop.1 h δ hδ
  set i := N₀ + J + J' with hi
  refine ⟨P^[i + g] s, fun N hN => ?_⟩
  have := hw i (g + N + 1) ((show N₀ ≤ i by omega).trans om.le_apply) (hJ i (by omega))
    (fun j hj _ => (hJ' j (by omega)).le) N hN
    (lt_of_lt_of_le (show N < i + (g + N + 1) - g by omega) om.le_apply)
  have h2 := min_le_left (ε / 2) (1 / 2 : ℝ)
  rw [Real.dist_eq]
  linarith

/-- A sequence with small falls that is often above and often below stays near `β` for a long time. -/
lemma linger {a : ℕ → ℝ} (H : ∀ ε > 0, ∀ᶠ j in atTop, a j - a (j + 1) ≤ ε) {β β₁ : ℝ} (hβ : β₁ < β)
    (h1 : ∃ᶠ j in atTop, a j < β₁) (h2 : ∃ᶠ j in atTop, β ≤ a j) {δ : ℝ} (hδ : 0 < δ) (L J : ℕ) :
    ∃ i ≥ J, ∀ j, i ≤ j → j ≤ i + L → |a j - β| ≤ δ := by
  set η := min δ (β - β₁) / (L + 1) with hη
  have hm : 0 < min δ (β - β₁) := lt_min hδ (by linarith)
  have hη0 : 0 < η := by positivity
  have hηL : ((L + 1 : ℕ) : ℝ) * η = min δ (β - β₁) := by rw [hη]; push_cast; field_simp
  obtain ⟨J', hJ'⟩ := eventually_atTop.1 (H η hη0)
  obtain ⟨i₀, hi₀, hi₀'⟩ := (frequently_atTop.1 h2) (J + J')
  obtain ⟨e, he, he'⟩ := (frequently_atTop.1 h1) i₀
  have hlast : ∃ i, i₀ ≤ i ∧ i ≤ e ∧ β ≤ a i ∧ ∀ j, i < j → j ≤ e → a j < β := by
    classical
    set F := (Finset.Icc i₀ e).filter fun i => β ≤ a i with hF
    have hne : F.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, he⟩, hi₀'⟩⟩
    have hmem := Finset.mem_filter.1 (F.max'_mem hne)
    have hm1 := Finset.mem_Icc.1 hmem.1
    refine ⟨F.max' hne, hm1.1, hm1.2, hmem.2, fun j hj1 hj2 => ?_⟩
    by_contra hlt
    have := F.le_max' j (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hj2⟩, not_lt.1 hlt⟩)
    omega
  obtain ⟨i, hi1, hi2, hi3, hi4⟩ := hlast
  have fall : ∀ m, i ≤ m → m ≤ i + (L + 1) → a i - a m ≤ min δ (β - β₁) := by
    intro m hm1 hm2
    have := chain (a := fun t => a (i + t)) hη0.le (n := L + 1) (fun t _ => hJ' (i + t) (by omega))
      (Nat.zero_le (m - i)) (by omega)
    simp only [add_zero, show i + (m - i) = m by omega] at this
    rwa [hηL] at this
  have m1 := min_le_left δ (β - β₁)
  have m2 := min_le_right δ (β - β₁)
  have hie : i + L + 1 ≤ e := by
    by_contra hlt
    have := fall e hi2 (by omega)
    linarith
  refine ⟨i, by omega, fun j hj1 hj2 => ?_⟩
  have f1 := fall j hj1 (by omega)
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  rcases hj1.eq_or_lt with rfl | hj
  · have f2 := hJ' i (by omega)
    have f3 := hi4 (i + 1) (by omega) (by omega)
    have f4 : η ≤ min δ (β - β₁) := by
      rw [← hηL]; push_cast
      have : (0 : ℝ) ≤ L * η := by positivity
      linarith
    linarith
  · have f3 := hi4 j hj (by omega)
    linarith

/-- Case (b), at an inner value: long ranges on which all means are near `β`. -/
theorem Steps.long_range (S : Steps P b) (hs : s < P s) (H : ND P ∨ NR P) {β : ℝ}
    (h1 : liminf (fun j => M P (P^[j] s)) atTop < β) (h2 : β < limsup (fun j => M P (P^[j] s)) atTop)
    {ε : ℝ} (hε : 0 < ε) (R A : ℕ) :
    ∃ c ≥ A, ∀ n, c ≤ (R + 1) * n → n ≤ (R + 1) * c → |M P n - β| ≤ ε := by
  have om := S.orb_strictMono hs
  have b1 := S.bdd_above fun j => P^[j] s
  have b2 := Steps.bdd_below (P := P) fun j => P^[j] s
  have hβ : 1 < β := lt_of_le_of_lt (le_liminf_of_le b1.isCoboundedUnder_ge
    (eventually_atTop.2 ⟨1, fun j hj => S.one_le_ratio hs hj⟩)) h1
  set ε' := min ε ((β - 1) / 2) with hε'
  have e1 : ε' ≤ ε := min_le_left _ _
  have e2 : ε' ≤ (β - 1) / 2 := min_le_right _ _
  obtain ⟨g, δ, N₀, hδ, hδε, hw⟩ := window S hs (β := β) (ε := ε') (lt_min hε (by linarith)) (by linarith)
  obtain ⟨J, hJ⟩ := S.late hs H hδ
  obtain ⟨q, hq⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < (1 + β) / 2 by linarith)).eventually_ge_atTop
    ((R : ℝ) + 2)).exists
  obtain ⟨i, hi, hL⟩ : ∃ i ≥ N₀ + J + A, ∀ j, i ≤ j → j ≤ i + (2 * g + 2 * q) → |M P (P^[j] s) - β| ≤ δ := by
    obtain ⟨β₁, hβ₁, hβ₁'⟩ := exists_between h1
    obtain ⟨β₂, hβ₂, hβ₂'⟩ := exists_between h2
    rcases H with H | H
    · refine linger (fun η hη => ?_) hβ₁' (frequently_lt_of_liminf_lt b1.isCoboundedUnder_ge hβ₁)
        ((frequently_lt_of_lt_limsup b2.isCoboundedUnder_le h2).mono fun _ => le_of_lt) hδ _ _
      filter_upwards [om.tendsto_atTop.eventually (S.nd_iff.1 H η hη)] with j hj
      rwa [Function.iterate_succ_apply']
    · obtain ⟨i, hi, hL⟩ := linger (a := fun j => - M P (P^[j] s)) (β := -β) (β₁ := -β₂) (fun η hη => by
          filter_upwards [om.tendsto_atTop.eventually (S.nr_iff.1 H η hη)] with j hj
          rw [Function.iterate_succ_apply']; linarith) (by linarith)
        ((frequently_lt_of_lt_limsup b2.isCoboundedUnder_le hβ₂').mono fun _ h => neg_lt_neg h)
        ((frequently_lt_of_liminf_lt b1.isCoboundedUnder_ge h1).mono fun _ h => neg_le_neg h.le) hδ
        (2 * g + 2 * q) (N₀ + J + A)
      refine ⟨i, hi, fun j h3 h4 => ?_⟩
      rw [← abs_neg, neg_sub, sub_eq_neg_add, ← sub_neg_eq_add]
      simpa only [sub_neg_eq_add, neg_add_eq_sub, neg_sub_neg, abs_sub_comm] using hL j h3 h4
  have far : ∀ j, i ≤ j → j + q ≤ i + (2 * g + 2 * q) → (R + 2) * P^[j] s ≤ P^[j + q] s := by
    intro j hj1 hj2
    have hp : 0 < P^[j] s := lt_of_lt_of_le (show 0 < s by
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [h, S.zero] at hs; exact absurd hs (lt_irrefl _)
      · exact h) (om.monotone (Nat.zero_le j))
    have h3 := S.grow_ge (x := P^[j] s) (h := q) (c := (1 + β) / 2) (by linarith) hp fun t ht => by
      rw [← Function.iterate_add_apply]
      have := (abs_le.1 (hL (t + j) (by omega) (by omega))).1
      linarith
    rw [← Function.iterate_add_apply, add_comm q j] at h3
    have h4 : ((R : ℝ) + 2) * (P^[j] s : ℕ) ≤ (P^[j + q] s : ℕ) :=
      (mul_le_mul_of_nonneg_right hq (by positivity)).trans h3
    exact_mod_cast h4
  refine ⟨P^[i + g + q] s, (show A ≤ i + g + q by omega).trans om.le_apply, fun n hn1 hn2 => ?_⟩
  refine (hw i (2 * g + 2 * q) ((show N₀ ≤ i by omega).trans om.le_apply) (hJ i (by omega)) hL n ?_ ?_).trans e1
  · have h3 := far (i + g) (by omega) (by omega)
    have h4 : (R + 1) * P^[i + g] s ≤ (R + 1) * n := by
      refine le_trans ?_ hn1
      refine le_trans ?_ h3
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left h4 (Nat.succ_pos R)
  · have h3 := far (i + g + q) (by omega) (by omega)
    rw [show i + (2 * g + 2 * q) - g = i + g + q + q by omega]
    have hp : 0 < P^[i + g + q] s := lt_of_lt_of_le (Nat.succ_pos i) ((show i + 1 ≤ i + g + q by
      by_contra h
      have hq0 : q = 0 := by omega
      rw [hq0, pow_zero] at hq
      have : (0 : ℝ) ≤ R := by positivity
      linarith).trans om.le_apply)
    have h5 : (R + 2) * P^[i + g + q] s = (R + 1) * P^[i + g + q] s + P^[i + g + q] s := by ring
    omega

/-- **Case (b).** Every value between the lower and the upper limit of the ratios, ends included, is the limit of
`P ⌊t N_k⌋ / (t N_k)`, uniformly for `t` in every interval `[1/H, H]`. -/
theorem Steps.case_b (S : Steps P b) (hs : s < P s) (H : ND P ∨ NR P)
    (hlt : liminf (fun j => ((P^[j + 1] s : ℕ) : ℝ) / (P^[j] s : ℕ)) atTop <
      limsup (fun j => ((P^[j + 1] s : ℕ) : ℝ) / (P^[j] s : ℕ)) atTop) {β : ℝ}
    (h1 : liminf (fun j => ((P^[j + 1] s : ℕ) : ℝ) / (P^[j] s : ℕ)) atTop ≤ β)
    (h2 : β ≤ limsup (fun j => ((P^[j + 1] s : ℕ) : ℝ) / (P^[j] s : ℕ)) atTop) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧ ∀ H : ℝ, 1 < H →
      TendstoUniformlyOn (fun k (t : ℝ) => (P ⌊t * N k⌋₊ : ℝ) / (t * N k)) (fun _ => β) atTop (Set.Icc H⁻¹ H) := by
  simp only [ratio_eq] at hlt h1 h2
  have core : ∀ k : ℕ, ∃ c ≥ k + 1, ∀ n, c ≤ (k + 1) * n → n ≤ (k + 1) * c → |M P n - β| ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    set l := liminf (fun j => M P (P^[j] s)) atTop with hl
    set u := limsup (fun j => M P (P^[j] s)) atTop with hu
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨β', b1, b2, b3⟩ : ∃ β', l < β' ∧ β' < u ∧ |β' - β| ≤ 1 / ((k : ℝ) + 1) / 2 := by
      set r := min (1 / ((k : ℝ) + 1) / 2) ((u - l) / 4) with hr
      have r0 : 0 < r := lt_min (by positivity) (by linarith)
      have r1 : r ≤ 1 / ((k : ℝ) + 1) / 2 := min_le_left _ _
      have r2 : r ≤ (u - l) / 4 := min_le_right _ _
      rcases le_total β ((l + u) / 2) with h | h
      · exact ⟨β + r, by linarith, by linarith, by rw [add_sub_cancel_left, abs_of_pos r0]; exact r1⟩
      · exact ⟨β - r, by linarith, by linarith, by rw [sub_sub_cancel_left, abs_neg, abs_of_pos r0]; exact r1⟩
    obtain ⟨c, hc, hc'⟩ := S.long_range hs H b1 b2 (half_pos hk) k (k + 1)
    refine ⟨c, hc, fun n h3 h4 => ?_⟩
    have h5 := abs_le.1 (hc' n h3 h4)
    have h6 := abs_le.1 b3
    rw [abs_le]; constructor <;> linarith
  choose N hN1 hN2 using core
  refine ⟨N, tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (hN1 k)) tendsto_id, fun H hH => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (max (2 * H) ((1 + b * H) / ε))
  filter_upwards [eventually_ge_atTop K] with k hk t ht
  have hH0 : 0 < H := by linarith
  have k1 : max (2 * H) ((1 + b * H) / ε) < (k : ℝ) + 1 := by
    have : (K : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have k2 := (le_max_left _ _).trans_lt k1
  have k3 := (le_max_right _ _).trans_lt k1
  have hc : (k : ℝ) + 1 ≤ N k := by exact_mod_cast hN1 k
  have hcpos : (0 : ℝ) < N k := by linarith
  have ht0 : 0 < t := (inv_pos.2 hH0).trans_le ht.1
  have ht1 : 1 ≤ t * H := by have := mul_le_mul_of_nonneg_right ht.1 hH0.le; rwa [inv_mul_cancel₀ hH0.ne'] at this
  set y := t * N k with hy
  have hy0 : 0 < y := by positivity
  have hyH : (N k : ℝ) ≤ y * H := by
    have := mul_le_mul_of_nonneg_right ht1 hcpos.le
    rw [hy]; linarith
  set n := ⌊y⌋₊ with hn
  have n1 : (n : ℝ) ≤ y := Nat.floor_le hy0.le
  have n2 : y < n + 1 := Nat.lt_floor_add_one y
  have a1 : N k ≤ (k + 1) * n := by
    have h3 : (N k : ℝ) ≤ (k + 1) * n := by
      have h4 : 2 * H * y ≤ (k + 1) * y := mul_le_mul_of_nonneg_right k2.le hy0.le
      have h5 : ((k : ℝ) + 1) * (y - 1) ≤ (k + 1) * n := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    exact_mod_cast h3
  have a2 : n ≤ (k + 1) * N k := by
    have h3 : (n : ℝ) ≤ (k + 1) * N k :=
      n1.trans (mul_le_mul_of_nonneg_right (by linarith [ht.2]) hcpos.le)
    exact_mod_cast h3
  have a3 := abs_le.1 (hN2 k n a1 a2)
  have npos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, mul_zero] at a1; have := hN1 k; omega
    · exact h
  have npos' : (0 : ℝ) < n := by exact_mod_cast npos
  have p1 : (P n : ℝ) / y ≤ M P n := div_le_div_of_nonneg_left (by positivity) npos' n1
  have p2 : M P n - b * H / (k + 1) ≤ (P n : ℝ) / y := by
    have h3 : (b : ℝ) / y ≤ b * H / (k + 1) := by
      rw [div_le_div_iff₀ hy0 (by positivity)]
      have : (k : ℝ) + 1 ≤ H * y := by linarith
      calc (b : ℝ) * (k + 1) ≤ b * (H * y) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have h4 : M P n - (P n : ℝ) / y ≤ b / y := by
      have : M P n - (P n : ℝ) / y = M P n * (y - n) / y := by
        rw [M_mul npos]; field_simp
      rw [this]
      refine div_le_div_of_nonneg_right ?_ hy0.le
      calc M P n * (y - n) ≤ b * 1 := mul_le_mul (S.M_le n) (by linarith) (by linarith) (by positivity)
        _ = b := mul_one _
    linarith
  have k4 : 1 / ((k : ℝ) + 1) + b * H / (k + 1) < ε := by
    rw [← add_div, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at k3
    linarith
  have k5 : 0 ≤ b * H / ((k : ℝ) + 1) := by positivity
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Theorem 1**, the equivalence. -/
theorem Steps.converges_iff (S : Steps P b) (hs : s < P s) : (∃ β, Tendsto (M P) atTop (𝓝 β)) ↔ ND P ∧ CV P s :=
  ⟨fun ⟨β, h⟩ => ⟨(S.necessary hs h).1, β, (S.necessary hs h).2.2⟩, fun ⟨h1, β, h2⟩ => ⟨β, S.case_a hs (.inl h1) h2⟩⟩

/-- The equivalence with rises in place of falls. -/
theorem Steps.converges_iff' (S : Steps P b) (hs : s < P s) : (∃ β, Tendsto (M P) atTop (𝓝 β)) ↔ NR P ∧ CV P s :=
  ⟨fun ⟨β, h⟩ => ⟨(S.necessary hs h).2.1, β, (S.necessary hs h).2.2⟩, fun ⟨h1, β, h2⟩ => ⟨β, S.case_a hs (.inr h1) h2⟩⟩

/-- In case (b) the means do not converge, so the two cases exclude each other. -/
theorem Steps.not_converges (S : Steps P b) (hs : s < P s)
    (hlt : liminf (fun j => ((P^[j + 1] s : ℕ) : ℝ) / (P^[j] s : ℕ)) atTop <
      limsup (fun j => ((P^[j + 1] s : ℕ) : ℝ) / (P^[j] s : ℕ)) atTop) : ¬ ∃ β, Tendsto (M P) atTop (𝓝 β) := by
  rintro ⟨β, h⟩
  have := (S.necessary hs h).2.2
  rw [this.liminf_eq, this.limsup_eq] at hlt
  exact lt_irrefl _ hlt

/-- **Theorem 1**: exactly one of the two cases holds. -/
theorem Steps.two_cases (S : Steps P b) (hs : s < P s) (H : ND P ∨ NR P) :
    ((∃ β, Tendsto (M P) atTop (𝓝 β)) ∧ ¬ liminf (fun j => ((P^[j + 1] s : ℕ) : ℝ) / (P^[j] s : ℕ)) atTop <
        limsup (fun j => ((P^[j + 1] s : ℕ) : ℝ) / (P^[j] s : ℕ)) atTop) ∨
      (liminf (fun j => ((P^[j + 1] s : ℕ) : ℝ) / (P^[j] s : ℕ)) atTop <
        limsup (fun j => ((P^[j + 1] s : ℕ) : ℝ) / (P^[j] s : ℕ)) atTop ∧
        ¬ ∃ β, Tendsto (M P) atTop (𝓝 β)) := by
  rcases lt_or_ge (liminf (fun j => ((P^[j + 1] s : ℕ) : ℝ) / (P^[j] s : ℕ)) atTop)
    (limsup (fun j => ((P^[j + 1] s : ℕ) : ℝ) / (P^[j] s : ℕ)) atTop) with h | h
  · exact .inr ⟨h, S.not_converges hs h⟩
  · refine .inl ⟨⟨_, S.case_a hs H (tendsto_of_le_liminf_of_limsup_le le_rfl h ?_ ?_)⟩, not_lt.2 h⟩
    · simp only [ratio_eq]; exact S.bdd_above _
    · simp only [ratio_eq]; exact Steps.bdd_below _

/-- If the ratios converge but the means do not, there are fixed falls and fixed rises at arbitrarily late places. -/
theorem Steps.falls_and_rises (S : Steps P b) (hs : s < P s) (h : CV P s) (hn : ¬ ∃ β, Tendsto (M P) atTop (𝓝 β)) :
    (∃ ε > 0, ∃ᶠ n in atTop, ε < M P n - M P (P n)) ∧ ∃ ε > 0, ∃ᶠ n in atTop, ε < M P (P n) - M P n := by
  constructor
  · by_contra hc
    refine hn ((S.converges_iff hs).2 ⟨S.nd_iff.2 fun ε hε => ?_, h⟩)
    by_contra h1
    exact hc ⟨ε, hε, (not_eventually.1 h1).mono fun _ => not_le.1⟩
  · by_contra hc
    refine hn ((S.converges_iff' hs).2 ⟨S.nr_iff.2 fun ε hε => ?_, h⟩)
    by_contra h1
    exact hc ⟨ε, hε, (not_eventually.1 h1).mono fun _ => not_le.1⟩

/-- **Corollary 2.** No fixed falls, and falls with a finite sum along the orbit: the means converge. -/
theorem Steps.of_summable (S : Steps P b) (hs : s < P s) (H : ND P)
    (hf : Summable fun j => max 0 (M P (P^[j] s) - M P (P^[j + 1] s))) : ∃ β, Tendsto (M P) atTop (𝓝 β) := by
  refine (S.converges_iff hs).2 ⟨H, ?_⟩
  set f : ℕ → ℝ := fun j => max 0 (M P (P^[j] s) - M P (P^[j + 1] s)) with hfd
  have hm : Monotone fun j => M P (P^[j] s) + ∑ i ∈ Finset.range j, f i := by
    refine monotone_nat_of_le_succ fun j => ?_
    rw [Finset.sum_range_succ]
    have : M P (P^[j] s) - M P (P^[j + 1] s) ≤ f j := le_max_right _ _
    linarith
  have hb : BddAbove (Set.range fun j => M P (P^[j] s) + ∑ i ∈ Finset.range j, f i) := by
    refine ⟨b + ∑' i, f i, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact add_le_add (S.M_le _) (hf.sum_le_tsum _ fun i _ => le_max_left _ _)
  have h1 := (tendsto_atTop_ciSup hm hb).sub hf.hasSum.tendsto_sum_nat
  simp only [add_sub_cancel_right] at h1
  exact ⟨_, by simpa only [ratio_eq] using h1⟩

end Kol.Ls

#print axioms Kol.Ls.Steps.two_cases
#print axioms Kol.Ls.Steps.case_b
#print axioms Kol.Ls.Steps.of_summable
#print axioms Kol.Ls.Steps.falls_and_rises
