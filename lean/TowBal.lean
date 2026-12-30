import TowAvg
import KolakoskiCore.DZBalance
import KolakoskiCore.TargetsBridge
import KolakoskiCore.NoAffineTrendChain

/-! # One ray of the Kolakoski recursion: balance statements and the rows of K

`results/measures/one-ray`, Sections 1.2, 1.3, 4, 5 and 6: long prefixes, exceptional dates of density zero, and
Proposition 8. -/

namespace Kol.Tow
open Kol.DZ hiding lp
open Kol.DZ.Ray Kol.OM Filter Topology MeasureTheory

/-! ### Long prefixes -/

/-- The bias of the prefix of length y of row n. -/
noncomputable def pb (n y : ℕ) (v : R) : ℝ := bias ((Wt v n).take y)

/-- Along the filter l of heights, the prefixes of length at least αL_n are balanced in the limit, for every
α > 0. -/
def Bal (l : Filter ℕ) (v : R) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ y ≤ LL n v, α * LL n v ≤ y → |pb n y v| ≤ ε

/-- **(LP)**: long prefixes. -/
def LP : Prop := ∀ v, Bal atTop v

/-- **(UB)**: uniform balance. The number `balE x` is the largest bias of a smooth word of length at least x. -/
def UB : Prop := Tendsto balE atTop (𝓝 0)

lemma len_take {n y : ℕ} {v : R} (h : y ≤ LL n v) : ((Wt v n).take y).length = y := by
  rw [List.length_take]; exact min_eq_left h

lemma pb_eq {n y : ℕ} {v : R} (h : y ≤ LL n v) (h0 : 0 < y) : pb n y v = de n y v / y + db n v := by
  have : (0 : ℝ) < y := by exact_mod_cast h0
  rw [pb, bias, len_take h, de]; field_simp; ring

lemma de_le {n y : ℕ} {v : R} (h : y ≤ LL n v) : |de n y v| ≤ CC n v * LL n v := by
  rw [CC, div_mul_cancel₀ _ (LL_real_pos n v).ne']
  exact Finset.le_sup' (fun y => |de n y v|) (Finset.mem_range.2 (Nat.lt_succ_of_le h))

lemma CC_nonneg (n : ℕ) (v : R) : 0 ≤ CC n v :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (de_le (Nat.zero_le (LL n v)))) (LL_real_pos n v)

lemma pb_le {n y : ℕ} {v : R} {α : ℝ} (ha : 0 < α) (h : y ≤ LL n v) (hy : α * LL n v ≤ y) :
    |pb n y v| ≤ CC n v / α + |db n v| := by
  have h1 := LL_real_pos n v
  have h2 : (0 : ℝ) < y := (mul_pos ha h1).trans_le hy
  rw [pb_eq h (by exact_mod_cast h2)]
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  rw [abs_div, Nat.abs_cast, div_le_div_iff₀ h2 ha]
  calc _ ≤ CC n v * LL n v * α := by gcongr; exact de_le h
    _ = CC n v * (α * LL n v) := by ring
    _ ≤ _ := by gcongr; exact CC_nonneg n v

lemma pb_full (n : ℕ) (v : R) : pb n (LL n v) v = db n v := by
  have : (Wt v n).take (LL n v) = Wt v n := List.take_length
  rw [pb, this]; rfl

/-- Small prefix errors and small row biases give balanced long prefixes. -/
lemma bal_of {l : Filter ℕ} {v : R} (h1 : Tendsto (fun n => CC n v) l (𝓝 0)) (h2 : Tendsto (fun n => db n v) l (𝓝 0)) :
    Bal l v := fun α ha ε he => by
  have h := (h1.div_const α).add h2.abs
  rw [zero_div, abs_zero, add_zero] at h
  filter_upwards [h.eventually_le_const he] with n hn y hy hy' using (pb_le ha hy hy').trans hn

lemma Bal.db {l : Filter ℕ} {v : R} (h : Bal l v) : Tendsto (fun n => db n v) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h 1 one_pos (ε / 2) (by positivity)] with n hn
  have := hn (LL n v) le_rfl (by rw [one_mul])
  rw [pb_full] at this
  rw [Real.dist_eq, sub_zero]; linarith

theorem fr_of_lp (h : LP) : FR := fun v => (h v).db

lemma tendsto_lm_top : Tendsto (fun n => (lm n : ℝ)) atTop atTop := by
  obtain ⟨c, hc, H⟩ := lm_geo
  exact tendsto_atTop_mono H ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop hc)

lemma smooth_take (n y : ℕ) (v : R) : DB.Smooth ((Wt v n).take y) :=
  DB.smooth_infix (List.take_prefix _ _).isInfix (smooth_Wt v n)

/-- (UB) gives balance of long prefixes, uniformly over the rays. -/
theorem ub_prefix (h : UB) {α ε : ℝ} (ha : 0 < α) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v, ∀ y ≤ LL n v, α * LL n v ≤ y → |pb n y v| ≤ ε := by
  filter_upwards [(h.comp (tendsto_lm_top.const_mul_atTop ha)).eventually_le_const he] with n hn v y hy hy'
  have h1 : α * (lm n : ℝ) ≤ α * LL n v := by gcongr; exact_mod_cast lm_le_LL n v
  refine le_trans ?_ hn
  rw [pb, bias, abs_div, Nat.abs_cast]
  exact le_balE (smooth_take n y v) (by rw [len_take hy]; exact h1.trans hy')

theorem lp_of_ub (h : UB) : LP := fun v _ ha _ he => (ub_prefix h ha he).mono fun _ hn => hn v

/-- (UB) gives max_b |d_n(2;b)| → 0. -/
theorem max_of_ub (h : UB) {ε : ℝ} (he : 0 < ε) : ∀ᶠ n in atTop, ∀ v, |db n v| ≤ ε :=
  (ub_prefix h one_pos he).mono fun n hn v => by
    have := hn v (LL n v) le_rfl (by rw [one_mul]); rwa [pb_full] at this

/-- **Formula (2)**: m_n ≥ 3(6/5)^{n-3} for n ≥ 3. -/
theorem formula_two (n : ℕ) : 3 * (6 / 5 : ℝ) ^ n ≤ lm (n + 3) := by
  have key (v : R) : ∀ n : ℕ, 3 * (6 / 5 : ℝ) ^ n ≤ LL (n + 3) v := fun n => by
    induction n with
    | zero =>
      have : 3 ≤ LL 3 v := by
        change 3 ≤ (E (v 2) (E (v 1) (E (v 0) [true]))).length
        cases v 0 <;> cases v 1 <;> cases v 2 <;> decide
      simpa using (show (3 : ℝ) ≤ LL 3 v by exact_mod_cast this)
    | succ n ih =>
      have h1 : (3 : ℝ) ≤ LL (n + 3) v := le_trans (by nlinarith [one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 6 / 5 by norm_num)]) ih
      have h2 := fifth v (n := n + 3) (by exact_mod_cast h1)
      have h3 : LL (n + 3 + 1) v = LL (n + 3) v + (Wt v (n + 3)).count true := by
        have a := length_E_count (v (n + 3)) (Wt v (n + 3))
        have b := List.count_false_add_count_true (Wt v (n + 3))
        change (E (v (n + 3)) (Wt v (n + 3))).length = (Wt v (n + 3)).length + _
        rw [a]; omega
      have h4 : 6 * LL (n + 3) v ≤ 5 * LL (n + 3 + 1) v := by omega
      have h5 : (6 * LL (n + 3) v : ℝ) ≤ 5 * LL (n + 3 + 1) v := by exact_mod_cast h4
      rw [show n + 1 + 3 = n + 3 + 1 by omega, pow_succ]; linarith
  obtain ⟨v, hv⟩ := exists_LL_lm (n + 3)
  rw [← hv]; exact key v n

/-! ### Almost every ray -/

/-- **After Theorem 5**: a_* = 0 if and only if almost every ray satisfies the conclusion of (LP). -/
theorem as_zero_iff_lp : as = 0 ↔ ∀ᵐ v ∂nm, Bal atTop v := by
  rw [as_zero_iff]
  refine ⟨fun h => ?_, fun h => h.mono fun v hv => hv.db⟩
  filter_upwards [h, theorem_four] with v h1 h2 using bal_of h2 h1

/-- **After Theorem 5**: if a_* > 0, then almost every single ray violates (FR). -/
theorem not_fr_of_as (h : 0 < as) : ∀ᵐ v ∂nm, ¬ Tendsto (fun n => db n v) atTop (𝓝 0) := by
  filter_upwards [as_isA.2.2] with v hv h1
  rw [h1.limsup_eq] at hv
  exact h.ne hv.1

open Classical in
/-- A set of dates of density zero. -/
def Thin (Z : Set ℕ) : Prop := Tendsto (fun n : ℕ => ((Finset.range n).filter (· ∈ Z)).card / (n : ℝ)) atTop (𝓝 0)

open Classical in
/-- Averages tending to zero give convergence outside a set of dates of density zero. -/
lemma thin_of {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n)
    (h : Tendsto (fun n : ℕ => (∑ r ∈ Finset.range n, u r) / n) atTop (𝓝 0)) :
    ∃ Z : Set ℕ, Thin Z ∧ Tendsto u (atTop ⊓ 𝓟 Zᶜ) (𝓝 0) := by
  set a : ℕ → ℝ := fun n => (∑ r ∈ Finset.range n, u r) / n with ha
  have a0 (n : ℕ) : 0 ≤ a n := div_nonneg (Finset.sum_nonneg fun _ _ => h0 _) (Nat.cast_nonneg n)
  have hb : BddAbove (Set.range a) := h.bddAbove_range
  have hbn (n : ℕ) : BddAbove (Set.range fun m => a (n + m)) :=
    hb.mono (by rintro _ ⟨m, rfl⟩; exact ⟨n + m, rfl⟩)
  let s : ℕ → ℝ := fun n => ⨆ m, a (n + m)
  have as' (n : ℕ) : a n ≤ s n := le_ciSup (hbn n) 0
  have s0 (n : ℕ) : 0 ≤ s n := (a0 n).trans (as' n)
  have sa {n m : ℕ} (e : n ≤ m) : s m ≤ s n := ciSup_le fun j => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le e
    rw [Nat.add_assoc]; exact le_ciSup (hbn n) (i + j)
  have sl : Tendsto s atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun n => hc.trans_le (s0 n), fun c hc => ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_lt_const (half_pos hc))
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (ciSup_le fun m => (hN (n + m) (by omega)).le).trans_lt (half_lt_self hc)
  have ss : Tendsto (fun n => √(s n)) atTop (𝓝 0) := by simpa using sl.sqrt
  refine ⟨{r | √(s r) < u r}, ?_, ?_⟩
  · refine squeeze_zero (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun n => ?_) ss
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    set c : ℝ := (((Finset.range n).filter (· ∈ {r | √(s r) < u r})).card : ℝ) with hc
    have h1 : c * √(s n) ≤ n * s n := by
      calc c * √(s n) = ∑ r ∈ (Finset.range n).filter (· ∈ {r | √(s r) < u r}), √(s n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ (Finset.range n).filter (· ∈ {r | √(s r) < u r}), u r := Finset.sum_le_sum fun r hr => by
            rw [Finset.mem_filter, Finset.mem_range] at hr
            exact (Real.sqrt_le_sqrt (sa hr.1.le)).trans (le_of_lt hr.2)
        _ ≤ ∑ r ∈ Finset.range n, u r := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => h0 _
        _ = n * a n := by rw [ha]; field_simp
        _ ≤ _ := by gcongr; exact as' n
    rcases (s0 n).eq_or_lt with h2 | h2
    · have h3 : ∑ r ∈ Finset.range n, u r = 0 := by
        have h4 : a n = 0 := le_antisymm ((as' n).trans h2.ge) (a0 n)
        rwa [ha, div_eq_zero_iff, or_iff_left hn'.ne'] at h4
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => h0 _).1 h3
      have h6 : (Finset.range n).filter (· ∈ {r | √(s r) < u r}) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun r hr h7 => ?_
        have h8 : √(s r) < u r := h7
        rw [h5 r hr] at h8; exact (Real.sqrt_nonneg _).not_gt h8
      rw [hc, h6]; simp [← h2]
    · refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 h2)
      calc _ ≤ _ := h1
        _ = _ := by rw [mul_comm (√(s n)), mul_assoc, Real.mul_self_sqrt h2.le]
  · refine squeeze_zero' (Eventually.of_forall h0) ?_ (ss.mono_left inf_le_left)
    refine mem_inf_of_right ?_
    intro r hr
    exact not_lt.1 (show ¬ √(s r) < u r from hr)

/-- **Theorem 6, last statement.** If U_∞ = 0, almost every ray has a set of dates of density zero outside
which all long prefixes are balanced in the limit. -/
theorem six_dates (h : Ui = 0) : ∀ᵐ v ∂nm, ∃ Z : Set ℕ, Thin Z ∧ Bal (atTop ⊓ 𝓟 Zᶜ) v := by
  filter_upwards [six_c.1 h, theorem_four] with v h1 h2
  obtain ⟨Z, hZ, hu⟩ := thin_of (fun n => sq_nonneg (db n v)) h1
  refine ⟨Z, hZ, bal_of (h2.mono_left inf_le_left) ?_⟩
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have := hu.sqrt
  rw [Real.sqrt_zero] at this
  exact this.congr fun n => Real.sqrt_sq_eq_abs _

/-- The hypothesis λ₋ = λ₊ is enough. -/
theorem six_dates_rates (h : lamM = lamP) : ∀ᵐ v ∂nm, ∃ Z : Set ℕ, Thin Z ∧ Bal (atTop ⊓ 𝓟 Zᶜ) v :=
  six_dates (six_b (le_antisymm (h ▸ rate_bounds.2.1) rate_bounds.2.2.1))

/-! ### The rows of K -/

/-- The ray 111…. -/
def ones : R := fun _ => true

/-- **Formula (14)**: K₂K₃…K_{u_r} is row r of the tower of the double with ray 111…. -/
theorem fourteen (r : ℕ) : Wt ones r = seg 1 (u r) := by
  have p : ∀ r, P^[r] 1 = 1 := fun r => by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih]; decide
  have h := Wf_seg r (show 1 ≤ 2 by norm_num)
  rw [p] at h
  rw [show u r = P^[r] 2 from rfl, ← h, Wt_eq_W, show seg 1 2 = [true] by decide]
  change Wf _ _ = _
  congr 1
  refine List.ext_getElem (by simp [phs]) fun i h1 h2 => ?_
  simp [phs, p, ones]

lemma LL_ones (r : ℕ) : LL r ones + 1 = u r := by
  have h : LL r ones = (seg 1 (u r)).length := by rw [← fourteen]; rfl
  rw [length_seg] at h
  have : 1 ≤ u r := by
    have := LL_real_pos r ones
    have : 0 < LL r ones := by exact_mod_cast this
    omega
  omega

lemma take_ones {r N : ℕ} (h1 : 1 ≤ N) (h : N ≤ u r) : (Wt ones r).take (N - 1) = seg 1 N := by
  rw [fourteen, ← seg_append h1 h, ← length_seg 1 N, List.take_left']; rfl

lemma sdisc_ones {r N : ℕ} (h1 : 1 ≤ N) (h : N ≤ u r) : (Tgt.Sdisc N : ℝ) = d ((Wt ones r).take (N - 1)) - 1 := by
  rw [take_ones h1 h, Tgt.sdisc_eq, ← seg_append (Nat.zero_le 1) h1, d_append, show seg 0 1 = [false] by decide,
    show Kol.d [false] = -1 by decide]
  push_cast; ring

/-- Consecutive rows of K have close biases. -/
lemma ones_step (r : ℕ) : |db r ones - db (r + 1) ones| ≤ 2 * CC (r + 1) ones := by
  have h1 := LL_ones r
  have h2 := LL_ones (r + 1)
  have h3 := (ratio_bd r ones)
  have h4 : LL r ones ≤ LL (r + 1) ones := by exact_mod_cast h3.1
  have p := LL_real_pos r ones
  have e : pb (r + 1) (LL r ones) ones = db r ones := by
    rw [pb, db, show LL r ones = u r - 1 by omega, take_ones (by omega) (by omega), fourteen]
  rw [← e, pb_eq h4 (by exact_mod_cast p), add_sub_cancel_right, abs_div, Nat.abs_cast, div_le_iff₀ p]
  calc _ ≤ _ := de_le h4
    _ ≤ CC (r + 1) ones * (2 * LL r ones) := by gcongr; exacts [CC_nonneg _ _, h3.2]
    _ = _ := by ring

lemma ones_near (h : Tendsto (fun r => CC r ones) atTop (𝓝 0)) (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in atTop, ∀ j ≤ m, |db r ones - db (r + j) ones| ≤ ε := by
  have h1 : ∀ᶠ r in atTop, ∀ i ≥ r, CC i ones ≤ ε / (2 * (m + 1)) :=
    eventually_forall_ge_atTop.2 (h.eventually_le_const (by positivity))
  filter_upwards [h1] with r hr j hj
  have : |db r ones - db (r + j) ones| ≤ j * (ε / (m + 1)) := by
    clear hj
    induction j with
    | zero => simp
    | succ j ih =>
      have a := ones_step (r + j)
      have b := hr (r + j + 1) (by omega)
      have c := abs_sub_le (db r ones) (db (r + j) ones) (db (r + j + 1) ones)
      have e : 2 * (ε / (2 * ((m : ℝ) + 1))) = ε / (m + 1) := by field_simp
      rw [← Nat.add_assoc]; push_cast; linarith
  refine this.trans ?_
  have hj' : (j : ℝ) ≤ m + 1 := by exact_mod_cast hj.trans (Nat.le_succ m)
  calc _ ≤ ((m : ℝ) + 1) * (ε / (m + 1)) := by gcongr
    _ = ε := by field_simp

lemma grow_lo {v : R} {s : ℝ} (hs : 0 ≤ s) (r : ℕ) : ∀ m : ℕ, (∀ j < m, 2 * s - 3 ≤ db (r + j) v) →
    s ^ m * LL r v ≤ LL (r + m) v
  | 0, _ => by simp
  | m + 1, h => by
    have h1 := grow_lo hs r m fun j hj => h j (by omega)
    have h2 := ratio (r + m) v
    rw [div_eq_iff (LL_real_pos _ _).ne'] at h2
    have h3 := h m (by omega)
    rw [← Nat.add_assoc, h2, pow_succ]
    calc _ = s * (s ^ m * LL r v) := by ring
      _ ≤ (3 / 2 + db (r + m) v / 2) * LL (r + m) v :=
        mul_le_mul (by linarith) h1 (by positivity) (by linarith)

lemma grow_hi {v : R} {s : ℝ} (r : ℕ) : ∀ m : ℕ, (∀ j < m, db (r + j) v ≤ 2 * s - 3) →
    LL (r + m) v ≤ s ^ m * LL r v
  | 0, _ => by simp
  | m + 1, h => by
    have h1 := grow_hi r m fun j hj => h j (by omega)
    have h2 := ratio (r + m) v
    rw [div_eq_iff (LL_real_pos _ _).ne'] at h2
    have h3 := h m (by omega)
    have h4 := (abs_le.1 (db_abs (r + m) v)).1
    rw [← Nat.add_assoc, h2, pow_succ]
    calc _ ≤ s * (s ^ m * LL r v) := mul_le_mul (by linarith) h1 (LL_real_pos _ _).le (by linarith)
      _ = _ := by ring

/-- **Proposition 8(a).** If the prefix errors of the rows of K tend to zero, every limit point of the biases
lies in [2λ₋ - 3, 2λ₊ - 3]. -/
theorem eight_a (h : Tendsto (fun r => CC r ones) atTop (𝓝 0)) {a : ℝ}
    (ha : MapClusterPt a atTop fun r => db r ones) : 2 * lamM - 3 ≤ a ∧ a ≤ 2 * lamP - 3 := by
  have fr {ε : ℝ} (he : 0 < ε) : ∃ᶠ r in atTop, |db r ones - a| < ε := by
    have := ha.frequently (Metric.ball_mem_nhds a he)
    simpa [Real.dist_eq] using this
  have bd := rate_bounds
  constructor
  · by_contra hc
    push Not at hc
    -- s lies between (a+3)/2 and λ₋
    set s := (2 * lamM + (a + 3)) / 4 with hs
    have s1 : s < lamM := by linarith
    have s0 : 0 < s := by
      have : -1 ≤ a := by
        refine le_of_forall_pos_le_add fun ε he => ?_
        obtain ⟨r, hr⟩ := (fr he).exists
        have := (abs_lt.1 hr).1
        have := (abs_le.1 (db_abs r ones)).1
        have := (abs_lt.1 hr).2
        linarith
      linarith
    have e1 : ∀ᶠ m : ℕ in atTop, 5 * s ^ m < lm m := by
      obtain ⟨t, t1, t2⟩ := exists_between s1
      have q := tendsto_lm.eventually_const_lt t2
      have q2 := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < t / s from (one_lt_div s0).2 t1)).eventually_gt_atTop 5
      filter_upwards [q, q2, eventually_ge_atTop 1] with m g1 g2 g3
      rw [div_pow, lt_div_iff₀ (by positivity)] at g2
      refine g2.trans ?_
      have := pow_lt_pow_left₀ g1 (s0.trans t1).le (by omega : m ≠ 0)
      rwa [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)] at this
    obtain ⟨m, hm⟩ := e1.exists
    have g : 0 < (2 * lamM - 3 - a) / 8 := by linarith
    obtain ⟨r, r1, r2, r3⟩ := ((fr g).and_eventually ((ones_near h m g).and (eventually_ge_atTop 3))).exists
    have k1 := grow_hi (v := ones) (s := s) r m fun j hj => by
      have a1 := (abs_lt.1 r1).2
      have a2 := (abs_le.1 (r2 j hj.le)).1
      linarith
    have k2 := (Wt_split ones r m).1
    have k3 := formula_two (r - 3)
    rw [Nat.sub_add_cancel r3] at k3
    have k4 : (3 : ℝ) ≤ LL r ones :=
      (le_trans (by nlinarith [one_le_pow₀ (n := r - 3) (show (1 : ℝ) ≤ 6 / 5 by norm_num)]) k3).trans (by exact_mod_cast lm_le_LL r ones)
    have k5 := fifth ones (n := r) (by exact_mod_cast k4)
    have k6 : (LL r ones : ℝ) ≤ 5 * (Wt ones r).count true := by exact_mod_cast k5
    have k7 : ((Wt ones r).count true : ℝ) * lm m ≤ LL (r + m) ones := by exact_mod_cast k2
    have k8 : (0 : ℝ) ≤ lm m := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right k6 k8, LL_real_pos r ones]
  · by_contra hc
    push Not at hc
    set s := (2 * lamP + (a + 3)) / 4 with hs
    have s1 : lamP < s := by linarith
    have s0 : 0 < s := lamP_pos.trans s1
    have e1 : ∀ᶠ m : ℕ in atTop, (Ray.lp m : ℝ) < s ^ m := by
      filter_upwards [tendsto_lp.eventually_lt_const s1, eventually_ge_atTop 1] with m g1 g3
      have := pow_lt_pow_left₀ g1 (by positivity) (by omega : m ≠ 0)
      rwa [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)] at this
    obtain ⟨m, hm⟩ := e1.exists
    have g : 0 < (a - (2 * lamP - 3)) / 8 := by linarith
    obtain ⟨r, r1, r2⟩ := ((fr g).and_eventually (ones_near h m g)).exists
    have k1 := grow_lo (v := ones) s0.le r m fun j hj => by
      have a1 := (abs_lt.1 r1).1
      have a2 := (abs_le.1 (r2 j hj.le)).2
      linarith
    have k2 : (LL (r + m) ones : ℝ) ≤ LL r ones * Ray.lp m := by exact_mod_cast (Wt_split ones r m).2
    nlinarith [LL_real_pos r ones]

/-- Under equal rates the biases of the rows of K tend to zero if the prefix errors do. -/
lemma ones_db (hl : lamM = lamP) (h : Tendsto (fun r => CC r ones) atTop (𝓝 0)) :
    Tendsto (fun r => db r ones) atTop (𝓝 0) := by
  have bd := rate_bounds
  have c : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  refine c.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun r => abs_le.1 (db_abs r ones)) fun a _ ha => ?_
  have := eight_a h ha
  linarith

/-- Keane's conjecture gives small prefix errors. -/
theorem cc_of_keane (h : Tgt.Keane) : Tendsto (fun r => CC r ones) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun n => hc.trans_le (CC_nonneg n _), fun c hc => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 h) (c / 8) (by positivity))
  have b (n : ℕ) : |(Tgt.Sdisc n : ℝ)| ≤ c / 8 * n + N := by
    rcases lt_or_ge n N with g | g
    · have : |(Tgt.Sdisc n : ℝ)| ≤ n := by
        rw [Tgt.sdisc_eq]
        have := FG.abs_d_le (seg 0 n); rwa [length_seg] at this
      have : (n : ℝ) ≤ N := by exact_mod_cast g.le
      have : 0 ≤ c / 8 * n := by positivity
      linarith
    · have := hN n g
      rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast] at this
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [Tgt.Sdisc, pre]
      rw [div_lt_iff₀ (by exact_mod_cast hn)] at this
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      linarith
  have t : ∀ᶠ r in atTop, (4 / c) * (2 * (2 + c / 8 + N)) < lm r := tendsto_lm_top.eventually_gt_atTop _
  filter_upwards [t] with r hr
  have p := LL_real_pos r ones
  have hu := LL_ones r
  have hr' := hr.trans_le (show (lm r : ℝ) ≤ LL r ones by exact_mod_cast lm_le_LL r ones)
  rw [div_mul_eq_mul_div, div_lt_iff₀ hc] at hr'
  rw [CC, div_lt_iff₀ p, Finset.sup'_lt_iff ⟨0, by simp⟩]
  intro y hy
  have hy : y ≤ LL r ones := Nat.lt_succ_iff.1 (Finset.mem_range.1 hy)
  have w (y : ℕ) (hy : y ≤ LL r ones) : |(d ((Wt ones r).take y) : ℝ)| ≤ c / 8 * LL r ones + (1 + c / 8 + N) := by
    have e := sdisc_ones (r := r) (N := y + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at e
    have b1 := b (y + 1)
    have hy' : (y : ℝ) ≤ LL r ones := by exact_mod_cast hy
    have : c / 8 * ((y + 1 : ℕ) : ℝ) ≤ c / 8 * (LL r ones + 1) := by push_cast; gcongr
    rw [show (d ((Wt ones r).take y) : ℝ) = Tgt.Sdisc (y + 1) + 1 by rw [e]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]; linarith
  have w2 := w _ le_rfl
  rw [show (Wt ones r).take (LL r ones) = Wt ones r from List.take_length] at w2
  have w3 : |y * db r ones| ≤ |(d (Wt ones r) : ℝ)| := by
    rw [db, bias, abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast, mul_div_left_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) (div_le_one_of_le₀ (by exact_mod_cast hy) (Nat.cast_nonneg _))
  have w4 := abs_sub (d ((Wt ones r).take y) : ℝ) (y * db r ones)
  rw [de]
  have := w y hy
  nlinarith

/-- Balance of the long prefixes on the ray 111… gives Keane's conjecture. -/
theorem keane_of_bal (h : Bal atTop ones) : Tgt.Keane := by
  rw [Tgt.Keane, Metric.tendsto_atTop]
  intro ε he
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (1 / 2) (by norm_num) (ε / 4) (by positivity))
  refine ⟨u N + Nat.ceil (4 / ε) + 2, fun n hn => ?_⟩
  have ex : ∃ r, n ≤ u r := by
    obtain ⟨r, hr⟩ := (tendsto_lm_top.eventually_ge_atTop (n : ℝ)).exists
    have h1 : lm r ≤ LL r ones := lm_le_LL r ones
    have h2 : n ≤ lm r := by exact_mod_cast hr
    have := LL_ones r
    exact ⟨r, by omega⟩
  have h1 := Nat.find_spec ex
  have h2 : N < Nat.find ex := by
    by_contra hc
    push Not at hc
    have h3 : LL (Nat.find ex) ones ≤ LL N ones :=
      monotone_nat_of_le_succ (fun r => by exact_mod_cast (ratio_bd r ones).1) hc
    have := LL_ones (Nat.find ex)
    have := LL_ones N
    omega
  obtain ⟨r, hr⟩ : ∃ r, Nat.find ex = r + 1 := ⟨_, (Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)).symm⟩
  have h3 : ¬ n ≤ u r := Nat.find_min ex (by omega)
  rw [hr] at h1
  have u1 := LL_ones r
  have u2 := LL_ones (r + 1)
  have e := sdisc_ones (r := r + 1) (N := n) (by omega) h1
  have h4 := (ratio_bd r ones).2
  have h5 : (LL r ones : ℝ) + 1 ≤ (n - 1 : ℕ) := by exact_mod_cast (by omega : LL r ones + 1 ≤ n - 1)
  have h6 := hN (r + 1) (by omega) (n - 1) (by omega) (by linarith)
  have hp : (0 : ℝ) < (n - 1 : ℕ) := by linarith [LL_real_pos r ones]
  rw [pb, bias, len_take (by omega), abs_div, Nat.abs_cast, div_le_iff₀ hp] at h6
  have hn1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hn2 : 4 / ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 / ε) ≤ n))
  rw [div_le_iff₀ he] at hn2
  have h7 := abs_sub (d ((Wt ones (r + 1)).take (n - 1)) : ℝ) 1
  rw [abs_one] at h7
  rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast, div_lt_iff₀ (by linarith), e]
  nlinarith

/-- (LP) implies Keane's conjecture. -/
theorem keane_of_lp (h : LP) : Tgt.Keane := keane_of_bal (h ones)

/-- **Proposition 8(b).** Under equal rates Keane's conjecture says that the prefix errors on the ray 111…
tend to zero. -/
theorem eight_b (h : lamM = lamP) : Tgt.Keane ↔ Tendsto (fun r => CC r ones) atTop (𝓝 0) :=
  ⟨cc_of_keane, fun h1 => keane_of_bal (bal_of h1 (ones_db h h1))⟩

end Kol.Tow
