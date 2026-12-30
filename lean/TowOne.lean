import CrBase
import KolakoskiCore.DZFixed

/-! # One ray of the Kolakoski recursion: Theorem 1

See `results/measures/one-ray`. A ray is a bit string `v`; the row `n` of the tower with root `2` is
`Wt v n`, its length is `LL n v`. The rates are `lamM = λ₋` and `lamP = λ₊`. -/

namespace Kol.Tow
open Kol.DZ hiding lp
open Kol.DZ.Ray Kol.OM Filter Topology Finset

/-- The bias of a word: (number of 2s minus number of 1s) divided by the length. -/
noncomputable def bias (w : List Bool) : ℝ := (d w : ℝ) / w.length

/-- The bias of the full row `n` on the ray `v`. -/
noncomputable def db (n : ℕ) (v : R) : ℝ := bias (Wt v n)

/-- (FR): on every fixed ray the full rows are balanced in the limit. -/
def FR : Prop := ∀ v : R, Tendsto (fun n => db n v) atTop (𝓝 0)

lemma LL_real_pos (n : ℕ) (v : R) : 0 < (LL n v : ℝ) := by exact_mod_cast one_le_Wt v n

/-- (1): the ratio of consecutive row lengths. -/
theorem ratio (n : ℕ) (v : R) : (LL (n + 1) v : ℝ) / LL n v = 3 / 2 + db n v / 2 := by
  have h := lenE_real (v n) (Wt v n)
  have h0 := LL_real_pos n v
  have e : (LL (n + 1) v : ℝ) = (3 * LL n v + d (Wt v n)) / 2 := h
  rw [e, db, bias, show ((Wt v n).length : ℝ) = LL n v from rfl]
  field_simp

lemma ratio_bd (n : ℕ) (v : R) :
    (LL n v : ℝ) ≤ LL (n + 1) v ∧ (LL (n + 1) v : ℝ) ≤ 2 * LL n v := by
  have h := length_E_le (v n) (Wt v n)
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

lemma LL_congr {n : ℕ} {v w : R} (h : Agr n v w) : LL n v = LL n w := by
  rw [LL, LL, DZ.Wt_congr h]

lemma closed_LL (n : ℕ) (T : Set ℕ) : IsClosed {v : R | LL n v ∈ T} := by
  have h : DepN n (LL n) := fun v w h => LL_congr h
  have hc : Continuous (LL n) := by
    rw [h.eq_comp]
    exact continuous_of_discreteTopology.comp (continuous_pi fun i => continuous_apply _)
  exact (isClosed_discrete T).preimage hc

/-- Compactness: finite pieces with a common bound give one ray. -/
lemma compact_ray {T : ℕ → ℕ → Set ℕ} (hT : ∀ n k, T (n + 1) k ⊆ T n k)
    (h : ∀ n, ∃ v : R, ∀ k ≤ n, LL k v ∈ T n k) : ∃ v : R, ∀ n, ∀ k ≤ n, LL k v ∈ T n k := by
  have key := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => {v : R | ∀ k ≤ n, LL k v ∈ T n k})
    (fun n v hv k hk => hT n k (hv k (by omega))) h
    (by
      refine IsClosed.isCompact ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun _ => closed_LL k _)
    (fun n => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun _ => closed_LL k _)
  obtain ⟨v, hv⟩ := key
  exact ⟨v, fun n => Set.mem_iInter.1 hv n⟩

lemma lamP_pos : 0 < lamP := by linarith [rate_bounds.2.2.1]
lemma lamM_pos : 0 < lamM := by linarith [rate_bounds.1]

lemma piece_P {τ : ℝ} (h0 : 0 < τ) (h1 : τ < lamP) (n : ℕ) :
    ∃ v : R, ∀ k ≤ n, τ ^ k ≤ LL k v := by
  have ht : Tendsto (fun n : ℕ => (lp n : ℝ) / τ ^ n) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div h0).2 h1))
    rw [div_pow]
    exact div_le_div_of_nonneg_right (lamP_pow_le n) (by positivity)
  obtain ⟨N, hN, hs⟩ := (frequently_atTop.1 (frequently_high_scores ht)) n
  obtain ⟨v, hv⟩ := exists_LL_lp N
  refine ⟨v, fun k hk => ?_⟩
  have hkN : N - k + k = N := by omega
  have h2 := (Wt_split v k (N - k)).2
  rw [show k + (N - k) = N by omega] at h2
  have h3 : (lp N : ℝ) ≤ LL k v * lp (N - k) := by
    rw [← hv]; exact_mod_cast h2
  have h4 : (lp (N - k) : ℝ) / τ ^ (N - k) ≤ lp N / τ ^ N := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · exact (hs (N - k) (by omega)).le
  have h5 : (0 : ℝ) < lp (N - k) := by exact_mod_cast one_le_lp _
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h4
  have h6 : τ ^ N = τ ^ (N - k) * τ ^ k := by rw [← pow_add, hkN]
  have h7 : (0 : ℝ) < τ ^ (N - k) := by positivity
  rw [h6] at h4
  have h8 : (lp (N - k) : ℝ) * τ ^ k ≤ lp N := by
    refine le_of_mul_le_mul_right ?_ h7
    linarith
  refine le_of_mul_le_mul_left ?_ h5
  linarith

lemma smooth_Wt (v : R) (n : ℕ) : DB.Smooth (Wt v n) := by
  obtain ⟨ts, -, h⟩ : ∃ ts : List Bool, ts.length = n ∧ Wt v n = W true ts := by
    induction n with
    | zero => exact ⟨[], rfl, rfl⟩
    | succ n ih =>
      obtain ⟨ts, h1, h2⟩ := ih
      exact ⟨ts ++ [v n], by simp [h1], by rw [W_snoc, ← h2]; rfl⟩
  rw [h]; exact smooth_W true ts

/-- Rows of length at least 3 have at least a fifth of 2s. -/
lemma fifth (v : R) {n : ℕ} (h : 3 ≤ LL n v) : LL n v ≤ 5 * (Wt v n).count true := by
  have h1 := DZ.Ray.count_ge (smooth_Wt v n)
  have h2 : LL n v = (Wt v n).length := rfl
  omega

lemma piece_M {τ : ℝ} (h1 : lamM < τ) (n : ℕ) :
    ∃ v : R, ∀ k ≤ n, (LL k v : ℝ) ≤ 5 * τ ^ k := by
  have hM := lamM_pos
  have h0 : 0 < τ := hM.trans h1
  have h01 : 1 ≤ τ := by linarith [rate_bounds.1]
  have ht : Tendsto (fun n : ℕ => τ ^ n / (lm n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hM).2 h1)).atTop_mul_const
        (show (0 : ℝ) < 1 / 5 by norm_num))
    have hl : (0 : ℝ) < lm n := by exact_mod_cast one_le_lm n
    rw [div_pow, le_div_iff₀ hl, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    have := le_lamM_pow n
    have h3 : (0 : ℝ) < τ ^ n := by positivity
    nlinarith
  obtain ⟨N, hN, hs⟩ := (frequently_atTop.1 (frequently_high_scores ht)) n
  obtain ⟨v, hv⟩ := exists_LL_lm N
  refine ⟨v, fun k hk => ?_⟩
  by_cases hk3 : LL k v < 3
  · have h5 : (1 : ℝ) ≤ τ ^ k := one_le_pow₀ h01
    have h6 : (LL k v : ℝ) < 3 := by exact_mod_cast hk3
    linarith
  have hkN : N - k + k = N := by omega
  have h2 := (Wt_split v k (N - k)).1
  rw [show k + (N - k) = N by omega] at h2
  have h3 : (LL k v : ℝ) * lm (N - k) ≤ 5 * lm N := by
    rw [← hv]
    have := fifth v (not_lt.1 hk3)
    have h8 : LL k v * lm (N - k) ≤ 5 * LL N v := by
      calc LL k v * lm (N - k) ≤ (5 * (Wt v k).count true) * lm (N - k) :=
            Nat.mul_le_mul_right _ this
        _ = 5 * ((Wt v k).count true * lm (N - k)) := by ring
        _ ≤ 5 * LL N v := Nat.mul_le_mul_left _ h2
    exact_mod_cast h8
  have h5 : (0 : ℝ) < lm (N - k) := by exact_mod_cast one_le_lm _
  have h5' : (0 : ℝ) < lm N := by exact_mod_cast one_le_lm _
  have h4 : τ ^ (N - k) / (lm (N - k) : ℝ) ≤ τ ^ N / lm N := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · exact (hs (N - k) (by omega)).le
  rw [div_le_div_iff₀ h5 h5'] at h4
  have h6 : τ ^ N = τ ^ (N - k) * τ ^ k := by rw [← pow_add, hkN]
  have h7 : (0 : ℝ) < τ ^ (N - k) := by positivity
  rw [h6, mul_assoc] at h4
  have h8 := le_of_mul_le_mul_left h4 h7
  refine le_of_mul_le_mul_right ?_ h5
  linarith

/-- Theorem 1(a), the long ray. -/
theorem ray_P : ∃ v : R, ∀ k, lamP ^ k ≤ LL k v := by
  have hP := rate_bounds.2.2.1
  let τ : ℕ → ℝ := fun n => lamP - 1 / ((n : ℝ) + 1)
  have hτ0 : ∀ n, 0 < τ n := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    change 0 < lamP - 1 / ((n : ℝ) + 1); linarith
  have hτ1 : ∀ n, τ n < lamP := fun n => sub_lt_self _ (by positivity)
  have hmono : ∀ n, τ n ≤ τ (n + 1) := fun n =>
    sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)) _
  obtain ⟨v, hv⟩ := compact_ray (T := fun n k => {l | τ n ^ k ≤ (l : ℝ)})
    (fun n k l (hl : τ (n + 1) ^ k ≤ l) =>
      (pow_le_pow_left₀ (hτ0 n).le (hmono n) k).trans hl)
    fun n => piece_P (hτ0 n) (hτ1 n) n
  refine ⟨v, fun k => ?_⟩
  have hl : Tendsto (fun n => τ n ^ k) atTop (𝓝 (lamP ^ k)) := by
    have := (tendsto_const_nhds (x := lamP)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at this
    exact this.pow k
  exact le_of_tendsto hl (eventually_atTop.2 ⟨k, fun n hn => hv n k hn⟩)

/-- Theorem 1(a), the short ray. -/
theorem ray_M : ∃ v : R, ∀ k, (LL k v : ℝ) ≤ 5 * lamM ^ k := by
  have hP := lamM_pos
  let τ : ℕ → ℝ := fun n => lamM + 1 / ((n : ℝ) + 1)
  have hτ1 : ∀ n, lamM < τ n := fun n => lt_add_of_pos_right _ (by positivity)
  have hmono : ∀ n, τ (n + 1) ≤ τ n := fun n =>
    by
      change lamM + 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ lamM + 1 / ((n : ℝ) + 1)
      have : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
      linarith
  obtain ⟨v, hv⟩ := compact_ray (T := fun n k => {l | (l : ℝ) ≤ 5 * τ n ^ k})
    (fun n k l (hl : (l : ℝ) ≤ 5 * τ (n + 1) ^ k) => hl.trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hP.trans (hτ1 _)).le (hmono n) k) (by norm_num)))
    fun n => piece_M (hτ1 n) n
  refine ⟨v, fun k => ?_⟩
  have hl : Tendsto (fun n => 5 * τ n ^ k) atTop (𝓝 (5 * lamM ^ k)) := by
    have := (tendsto_const_nhds (x := lamM)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at this
    exact (this.pow k).const_mul 5
  exact ge_of_tendsto hl (eventually_atTop.2 ⟨k, fun n hn => hv n k hn⟩)

lemma rate_P {v : R} (hv : ∀ k, lamP ^ k ≤ LL k v) :
    Tendsto (fun n : ℕ => (LL n v : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 lamP) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_lp
    (eventually_atTop.2 ⟨1, fun n hn => ?_⟩) (Eventually.of_forall fun n => ?_)
  · have h := Real.rpow_le_rpow (by have := lamP_pos; positivity) (hv n)
      (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast lamP_pos.le (by omega)] at h
  · exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast LL_le_lp n v) (by positivity)

lemma rate_M {v : R} (hv : ∀ k, (LL k v : ℝ) ≤ 5 * lamM ^ k) :
    Tendsto (fun n : ℕ => (LL n v : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 lamM) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_lm
    (root_pow (a := 5) (by norm_num) lamM_pos) (fun n => ?_) (fun n => ?_)
  · exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast lm_le_LL n v) (by positivity)
  · exact Real.rpow_le_rpow (Nat.cast_nonneg _) (hv n) (by positivity)

lemma ratio_lim {v : R} (h : Tendsto (fun n => db n v) atTop (𝓝 0)) :
    Tendsto (fun n => (LL (n + 1) v : ℝ) / LL n v) atTop (𝓝 (3 / 2)) := by
  simp only [ratio]
  simpa using (h.div_const 2).const_add (3 / 2)

/-- Theorem 1(b): balance of the full rows on every fixed ray gives equal rates. -/
theorem one_b (h : FR) : lamM = 3 / 2 ∧ lamP = 3 / 2 := by
  have hb := rate_bounds
  constructor
  · obtain ⟨v, hv⟩ := ray_M
    refine le_antisymm hb.2.1 (le_of_forall_lt fun s hs => ?_)
    by_cases hs0 : s ≤ 1
    · linarith [hb.1]
    push Not at hs0
    obtain ⟨s', h1, h2⟩ := exists_between hs
    refine h1.trans_le ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((ratio_lim (h v)).eventually (lt_mem_nhds h2))
    have key : ∀ j, (LL N v : ℝ) * s' ^ j ≤ LL (N + j) v := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        have := hN (N + j) (by omega)
        rw [lt_div_iff₀ (LL_real_pos _ _)] at this
        rw [pow_succ, ← Nat.add_assoc]
        nlinarith [hs0, h1]
    refine le_of_pow_le (K := 5 * lamM ^ N) lamM_pos fun j => ?_
    have h3 : (1 : ℝ) ≤ LL N v := by exact_mod_cast one_le_Wt v N
    have h4 : 0 < s' ^ j := by have : 0 < s' := by linarith
                               positivity
    calc s' ^ j ≤ LL N v * s' ^ j := le_mul_of_one_le_left h4.le h3
      _ ≤ LL (N + j) v := key j
      _ ≤ 5 * lamM ^ (N + j) := hv _
      _ = 5 * lamM ^ N * lamM ^ j := by rw [pow_add]; ring
  · obtain ⟨v, hv⟩ := ray_P
    refine le_antisymm (le_of_forall_gt fun s hs => ?_) hb.2.2.1
    obtain ⟨s', h1, h2⟩ := exists_between hs
    refine lt_of_le_of_lt ?_ h2
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((ratio_lim (h v)).eventually (gt_mem_nhds h1))
    have key : ∀ j, (LL (N + j) v : ℝ) ≤ LL N v * s' ^ j := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        have := hN (N + j) (by omega)
        rw [div_lt_iff₀ (LL_real_pos _ _)] at this
        rw [pow_succ, ← Nat.add_assoc]
        nlinarith
    refine le_of_pow_le (K := LL N v) (by linarith) fun j => ?_
    have h3 : (1 : ℝ) ≤ lamP ^ N := one_le_pow₀ (by linarith [hb.2.2.1])
    have h4 : 0 < lamP ^ j := by have := lamP_pos; positivity
    calc lamP ^ j ≤ lamP ^ N * lamP ^ j := le_mul_of_one_le_left h4.le h3
      _ = lamP ^ (N + j) := (pow_add _ _ _).symm
      _ ≤ LL (N + j) v := hv _
      _ ≤ _ := key j

/-- The number of heights below `n` with a large bias. -/
noncomputable def hi (v : R) (c : ℝ) (n : ℕ) : ℕ := by
  classical exact ((range n).filter fun k => c < db k v).card

/-- The number of heights below `n` with a small bias. -/
noncomputable def lo (v : R) (c : ℝ) (n : ℕ) : ℕ := by
  classical exact ((range n).filter fun k => db k v < c).card

lemma hi_succ (v : R) (c : ℝ) (n : ℕ) :
    (c < db n v → hi v c (n + 1) = hi v c n + 1) ∧ (¬ c < db n v → hi v c (n + 1) = hi v c n) := by
  classical
  constructor <;> intro h <;> simp [hi, range_add_one, filter_insert, h]

lemma lo_succ (v : R) (c : ℝ) (n : ℕ) :
    (db n v < c → lo v c (n + 1) = lo v c n + 1) ∧ (¬ db n v < c → lo v c (n + 1) = lo v c n) := by
  classical
  constructor <;> intro h <;> simp [lo, range_add_one, filter_insert, h]

lemma log_up (v : R) {s : ℝ} (hs : 1 < s) (n : ℕ) :
    Real.log (LL n v) ≤ n * Real.log s + hi v (2 * s - 3) n * (Real.log 2 - Real.log s) := by
  induction n with
  | zero => simp [LL_zero, hi]
  | succ n ih =>
    have h0 := LL_real_pos n v
    have h1 := LL_real_pos (n + 1) v
    have hr := ratio n v
    by_cases h : 2 * s - 3 < db n v
    · rw [(hi_succ v _ n).1 h]
      have := Real.log_le_log h1 (ratio_bd n v).2
      rw [Real.log_mul (by norm_num) h0.ne'] at this
      push_cast
      linarith
    · rw [(hi_succ v _ n).2 h]
      have h2 : (LL (n + 1) v : ℝ) ≤ s * LL n v := by
        rw [← div_le_iff₀ h0, hr]; linarith
      have := Real.log_le_log h1 h2
      rw [Real.log_mul (by linarith) h0.ne'] at this
      push_cast
      linarith

lemma log_down (v : R) {s : ℝ} (hs : 1 < s) (n : ℕ) :
    n * Real.log s - lo v (2 * s - 3) n * Real.log s ≤ Real.log (LL n v) := by
  induction n with
  | zero => simp [LL_zero, lo]
  | succ n ih =>
    have h0 := LL_real_pos n v
    have h1 := LL_real_pos (n + 1) v
    have hr := ratio n v
    by_cases h : db n v < 2 * s - 3
    · rw [(lo_succ v _ n).1 h]
      have := Real.log_le_log h0 (ratio_bd n v).1
      push_cast
      linarith
    · rw [(lo_succ v _ n).2 h]
      have h2 : s * LL n v ≤ LL (n + 1) v := by
        rw [← le_div_iff₀ h0, hr]; linarith
      have := Real.log_le_log (by positivity) h2
      rw [Real.log_mul (by linarith) h0.ne'] at this
      push_cast
      linarith

/-- Theorem 1(c), first half, at every height. -/
theorem one_c_P {v : R} (hv : ∀ k, lamP ^ k ≤ LL k v) {s : ℝ} (h1 : 3 / 2 < s) (h2 : s < lamP)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.log (lamP / s) / Real.log (2 / s) ≤ hi v (2 * s - 3) n / n := by
  have hb := rate_bounds
  have h0 := log_up v (show 1 < s by linarith) n
  have h3 := Real.log_le_log (by have := lamP_pos; positivity) (hv n)
  rw [Real.log_pow] at h3
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.log_div (by linarith) (by linarith), Real.log_div (by norm_num) (by linarith)]
  have h4 : 0 < Real.log 2 - Real.log s := sub_pos.2 (Real.log_lt_log (by linarith) (by linarith))
  rw [div_le_div_iff₀ h4 hn']
  linarith

/-- Theorem 1(c), second half, at every height. -/
theorem one_c_M {v : R} (hv : ∀ k, (LL k v : ℝ) ≤ 5 * lamM ^ k) {s : ℝ} (h1 : lamM < s)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.log (s / lamM) / Real.log s - Real.log 5 / Real.log s / n ≤ lo v (2 * s - 3) n / n := by
  have hb := rate_bounds
  have hM := lamM_pos
  have h0 := log_down v (show 1 < s by linarith) n
  have h3 := Real.log_le_log (LL_real_pos n v) (hv n)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h3
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.log_div (by linarith) hM.ne']
  have h4 : 0 < Real.log s := Real.log_pos (by linarith)
  rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne', div_mul_eq_mul_div, ← sub_div,
    div_le_iff₀ h4]
  linarith

lemma hi_le (v : R) (c : ℝ) (n : ℕ) : (hi v c n : ℝ) / n ≤ 1 := by
  classical
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  have : hi v c n ≤ n := (card_filter_le _ _).trans_eq (card_range n)
  exact_mod_cast this

lemma lo_le (v : R) (c : ℝ) (n : ℕ) : (lo v c n : ℝ) / n ≤ 1 := by
  classical
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  have : lo v c n ≤ n := (card_filter_le _ _).trans_eq (card_range n)
  exact_mod_cast this

/-- **Theorem 1**, parts (a) and (c). -/
theorem theorem_one : ∃ p m : R,
    ((∀ k, lamP ^ k ≤ LL k p) ∧ ∀ k, (LL k m : ℝ) ≤ 5 * lamM ^ k) ∧
    (Tendsto (fun n : ℕ => (LL n p : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 lamP) ∧
      Tendsto (fun n : ℕ => (LL n m : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 lamM)) ∧
    (∀ s, 3 / 2 < s → s < lamP → Real.log (lamP / s) / Real.log (2 / s) ≤
      liminf (fun n : ℕ => (hi p (2 * s - 3) n : ℝ) / n) atTop) ∧
    ∀ s, lamM < s → s < 3 / 2 → Real.log (s / lamM) / Real.log s ≤
      liminf (fun n : ℕ => (lo m (2 * s - 3) n : ℝ) / n) atTop := by
  obtain ⟨p, hp⟩ := ray_P
  obtain ⟨m, hm⟩ := ray_M
  refine ⟨p, m, ⟨hp, hm⟩, ⟨rate_P hp, rate_M hm⟩, fun s h1 h2 => ?_, fun s h1 h2 => ?_⟩
  · exact le_liminf_of_le (isBoundedUnder_of ⟨1, fun n => hi_le p _ n⟩).isCoboundedUnder_ge
      (eventually_atTop.2 ⟨1, fun n hn => one_c_P hp h1 h2 hn⟩)
  · have hl : Tendsto (fun n : ℕ => Real.log (s / lamM) / Real.log s -
        Real.log 5 / Real.log s / n) atTop (𝓝 (Real.log (s / lamM) / Real.log s)) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat
        (Real.log 5 / Real.log s)).const_sub (Real.log (s / lamM) / Real.log s)
    rw [← hl.liminf_eq]
    exact liminf_le_liminf (eventually_atTop.2 ⟨1, fun n hn => one_c_M hm h1 hn⟩)
      hl.isBoundedUnder_ge (isBoundedUnder_of ⟨1, fun n => lo_le m _ n⟩).isCoboundedUnder_ge

end Kol.Tow
