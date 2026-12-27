import KolakoskiCore.BarrierBias

/-!
# barrier-theorem §3: `Z ⇒ U`, and the Theorem `U ⇔ Z`

Published note `results/structure/barrier-theorem/NOTE.md` (kolakoski-results).

If some `μ ∈ M(X)` has `μ[2] ≠ ½`, there is an infinite word that reads itself off a set of
density zero and whose prefix means do not tend to `3/2` (`exists_unbalanced`). As in the note:

* **Case A** (`caseA`): some infinite history from a seed of length 3 to 5 is unbalanced; it is
  run forever with buffers only.
* **Case B** (`caseB`): every such history is balanced, so cores grow as in (2)
  (`BG.uniform_growth`). In an epoch (`epoch`), a biased core outgrows the edited background,
  whose growth rate is at most `3/2 − 1/K`. Epochs with `K = 16, 17, …` are concatenated
  (`glue`). Each epoch starts with two steps without a core; they set the two parities that the
  note fixes with the end buffers of the previous epoch.

`barrier` is the Theorem.
-/

namespace Kol.BC

open Kol List Filter Topology Kol.BL Kol.BG Kol.TT Asymptotics
open scoped Classical

/-! ### Starting a run -/

/-- The start of a run: core `T` at the left edge, one-site separator and end buffer. -/
def st (U T : List Bool) : St :=
  ⟨U, T, (((E false U).drop U.length).drop (T.length + 1)).take
    (valsum U - U.length - T.length - 2), 1, 1⟩

lemma length_row (U : List Bool) :
    ((E false U).drop U.length).length = valsum U - U.length := by
  rw [length_drop, length_E]

lemma length_st_B {U T : List Bool} :
    (st U T).B.length = valsum U - U.length - T.length - 2 := by
  simp only [st, length_take, length_drop, length_E]; omega

lemma st_inv {U T : List Bool} (h : U.length + T.length + 2 ≤ valsum U) : (st U T).Inv where
  hs := le_rfl
  he := le_rfl
  hU := by
    rw [St.len, length_st_B]; simp only [st]; omega

lemma hd_st {K : ℕ} {U T : List Bool} (h : U.length + T.length + 2 ≤ valsum U) (a : Bool) :
    hd ((st U T).V K a) (st U T).row ≤ T.length + 2 + (st U T).B.length / K := by
  set R := (E false U).drop U.length with hR
  have hRl : R.length = valsum U - U.length := length_row U
  have e : (st U T).row = R.take T.length ++ ((R.drop T.length).take 1 ++
      ((st U T).B ++ (R.drop (T.length + 1)).drop (valsum U - U.length - T.length - 2))) := by
    change R = _
    have h1 : (st U T).B = (R.drop (T.length + 1)).take (valsum U - U.length - T.length - 2) := rfl
    rw [h1, take_append_drop, ← List.drop_drop, take_append_drop, take_append_drop]
  rw [e, St.V, hd_append, hd_append, hd_append]
  · have h1 := hd_le (st U T).T (R.take T.length)
    have h2 := hd_le (buf (st U T).s ((st U T).bx K)) ((R.drop T.length).take 1)
    have h3 := hd_le (buf (st U T).e ((st U T).by' K a))
      ((R.drop (T.length + 1)).drop (valsum U - U.length - T.length - 2))
    have h4 := hd_ed ((st U T).B.length / K) (st U T).B
    rw [length_buf (st_inv h).hs] at h2
    rw [length_buf (st_inv h).he] at h3
    simp only [St.edB]
    simp only [st] at h1 h2 h3 h4 ⊢
    omega
  · exact length_ed _ _
  · rw [length_buf (st_inv h).hs, length_take, length_drop, hRl]; simp only [st]; omega
  · rw [length_take, hRl]; simp only [st]; omega

/-! ### Rows of a run -/

/-- A step of the row process: `V` fills the current row of `W`, which has length at least `K`,
with at most `2|V|/K` mismatches. -/
def Rl (K : ℕ) (U U' : List Bool) : Prop :=
  ∃ V, U' = U ++ V ∧ U'.length = valsum U ∧ K ≤ V.length ∧
    K * hd V ((E false U).drop U.length) ≤ 2 * V.length

/-- The new row has mean at distance at least `δ` from `3/2`. -/
def Q (δ : ℝ) (U U' : List Bool) : Prop :=
  ∃ V, U' = U ++ V ∧ δ * V.length ≤ |(valsum V : ℝ) - 3 / 2 * V.length|

lemma row_len {S : St} (h : S.Inv) : S.row.length = S.len := by
  rw [St.row, length_row, h.hU]; omega

/-- Mismatches cost at most their number in the next row length. -/
lemma len_next_ge {K : ℕ} {S : St} (h : S.Inv) (a : Bool) :
    4 * S.len ≤ 3 * (S.next K a).len + 3 * hd (S.V K a) S.row + 2 := by
  have h1 := (valsum_sub_le_hd (u := S.V K a) (v := S.row)
    (by rw [St.length_V h, row_len h])).2
  have h2 := (Kol.AS.mean_letter_bounds S.row (noTriple_drop _ (BT.noTriple_E _ _).1)).1
  rw [row_len h] at h2
  rw [← St.valsum_V h]
  omega

lemma run_good {K : ℕ} (hK : 16 ≤ K) {c : ℕ → Bool} {S : St} (h : S.Inv) (hs : S.s = 1)
    (he : S.e = 1) (hL : 40 * K ≤ S.len)
    (h0 : ∀ a, hd (S.V K a) S.row ≤ 7 + S.B.length / K) (k : ℕ) :
    K * (2 * k + 40) ≤ (run K c S k).len ∧
      K * hd ((run K c S k).V K (c (k + 2))) (run K c S k).row ≤ 2 * (run K c S k).len := by
  have hhd : ∀ k, hd ((run K c S k).V K (c (k + 2))) (run K c S k).row ≤
      2 * k + 7 + (run K c S k).B.length / K := by
    intro k
    cases k with
    | zero => have := h0 (c 2); simp only [run]; omega
    | succ k =>
      have h1 := St.hd_row_next (K := K) (run_inv (K := K) (c := c) h k) (c (k + 2)) (c (k + 1 + 2))
      have h2 := run_se (K := K) (c := c) (S := S) (k + 1)
      simp only [run] at h1 h2 ⊢; omega
  have hB : ∀ k, K * ((run K c S k).B.length / K) ≤ (run K c S k).len := fun k =>
    (Nat.mul_div_le _ _).trans (by simp only [St.len]; omega)
  have himp : ∀ k, K * (2 * k + 40) ≤ (run K c S k).len →
      K * hd ((run K c S k).V K (c (k + 2))) (run K c S k).row ≤ 2 * (run K c S k).len := by
    intro k hk
    have h1 := Nat.mul_le_mul_left K (hhd k)
    have h2 := hB k
    nlinarith
  have hlen : ∀ k, K * (2 * k + 40) ≤ (run K c S k).len := by
    intro k
    induction k with
    | zero => simp only [run]; omega
    | succ k ih =>
      have h1 := len_next_ge (K := K) (run_inv (K := K) (c := c) h k) (c (k + 2))
      have h2 := himp k ih
      have h3 := Nat.mul_le_mul_right (hd ((run K c S k).V K (c (k + 2))) (run K c S k).row) hK
      change K * (2 * (k + 1) + 40) ≤ ((run K c S k).next K (c (k + 2))).len
      have h4 : 16 ≤ K * 1 := by omega
      nlinarith [Nat.zero_le (K * k)]
  exact ⟨hlen k, himp k (hlen k)⟩

lemma run_Rl {K : ℕ} (hK : 16 ≤ K) {c : ℕ → Bool} {S : St} (h : S.Inv) (hs : S.s = 1)
    (he : S.e = 1) (hL : 40 * K ≤ S.len)
    (h0 : ∀ a, hd (S.V K a) S.row ≤ 7 + S.B.length / K) (k : ℕ) :
    Rl K (run K c S k).U (run K c S (k + 1)).U := by
  obtain ⟨h1, h2⟩ := run_good hK (c := c) h hs he hL h0 k
  have hi := run_inv (K := K) (c := c) h k
  refine ⟨(run K c S k).V K (c (k + 2)), rfl, St.length_next hi _, ?_, ?_⟩
  · rw [St.length_V hi]; nlinarith
  · rw [St.length_V hi]; exact h2

/-- A dominating biased core biases the row. -/
lemma bias_transfer {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) {T J : List Bool}
    (hJ : (J.length : ℝ) ≤ δ / 2 * T.length)
    (hT : δ * T.length ≤ |(valsum T : ℝ) - 3 / 2 * T.length|) :
    δ / 2 * (T ++ J).length ≤ |(valsum (T ++ J) : ℝ) - 3 / 2 * (T ++ J).length| := by
  have a1 : (J.length : ℝ) ≤ valsum J := by exact_mod_cast length_le_valsum J
  have a2 : (valsum J : ℝ) ≤ 2 * J.length := by exact_mod_cast valsum_le J
  have h2 : |(valsum J : ℝ) - 3 / 2 * J.length| ≤ J.length / 2 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have h3 := abs_sub_abs_le_abs_sub ((valsum T : ℝ) - 3 / 2 * T.length)
    (-((valsum J : ℝ) - 3 / 2 * J.length))
  rw [abs_neg] at h3
  have e : (valsum (T ++ J) : ℝ) - 3 / 2 * (T ++ J).length =
      ((valsum T : ℝ) - 3 / 2 * T.length) - -((valsum J : ℝ) - 3 / 2 * J.length) := by
    rw [valsum_append, length_append]; push_cast; ring
  rw [e, length_append]; push_cast
  have hT0 : (0 : ℝ) ≤ T.length := by positivity
  have hJ0 : (0 : ℝ) ≤ J.length := by positivity
  have p1 := mul_nonneg h0.le hT0
  have p2 := mul_nonneg h0.le hJ0
  nlinarith

/-- The part of the row outside the core. -/
lemma V_eq {K : ℕ} {S : St} (h : S.Inv) (a : Bool) :
    ∃ J, S.V K a = S.T ++ J ∧ J.length = S.s + S.B.length + S.e := by
  refine ⟨_, rfl, ?_⟩
  simp only [length_append, length_buf h.hs, length_buf h.he, St.edB, length_ed]; omega

/-! ### Case A -/

lemma hist_length_growth (c : ℕ → Bool) (T : List Bool) (hT : 3 ≤ T.length) (k : ℕ) :
    3 * (6 / 5 : ℝ) ^ k ≤ (hist c T (k + 1)).length := by
  induction k with
  | zero =>
    have := length_hist_mono c T (Nat.zero_le 1)
    simp only [hist] at this ⊢
    rw [pow_zero, mul_one]; exact_mod_cast hT.trans this
  | succ k ih =>
    have h1 := BT.length_E_growth (c (k + 1)) (hist c T (k + 1)) (BT.noTriple_E _ _).1
    have h3 : 3 ≤ (hist c T (k + 1)).length :=
      hT.trans (length_hist_mono c T (Nat.zero_le (k + 1)))
    have h2 : 6 * (hist c T (k + 1)).length ≤ 5 * (hist c T (k + 1 + 1)).length := by
      simp only [hist] at h1 h3 ⊢; omega
    have : (6 : ℝ) * (hist c T (k + 1)).length ≤ 5 * (hist c T (k + 1 + 1)).length := by
      exact_mod_cast h2
    rw [pow_succ]; linarith

/-- The conclusion: an approximate self-reader without mean `3/2`. -/
def Unbalanced : Prop :=
  ∃ W Y : ℕ → Bool, (∀ m, win W 0 (BL.P Y m) = E false (win Y 0 m)) ∧
    (Dens0 fun i => Y i ≠ W i) ∧
    ¬ Tendsto (fun N : ℕ => (valsum (win W 0 N) : ℝ) / N) atTop (𝓝 (3 / 2))

lemma lin_little (T : ℕ → ℕ) (hT : ∀ k, 3 * (6 / 5 : ℝ) ^ k ≤ T (k + 1)) :
    (fun k : ℕ => (2 * k + 10 : ℝ)) =o[atTop] fun k => (T k : ℝ) := by
  have h1 : (fun k : ℕ => (2 * k + 10 : ℝ)) =o[atTop] fun k => (6 / 5 : ℝ) ^ k := by
    refine (isLittleO_iff_tendsto fun k hk => absurd hk (by positivity)).2 ?_
    have a := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 6 / 5 by norm_num)
    have b := tendsto_pow_const_div_const_pow_of_one_lt 0 (show (1 : ℝ) < 6 / 5 by norm_num)
    have := (a.const_mul 2).add (b.const_mul 10)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun k => ?_
    simp only [pow_one, pow_zero]; ring
  refine h1.trans_isBigO (IsBigO.of_bound 1 (eventually_atTop.2 ⟨1, fun k hk => ?_⟩))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  refine le_trans ?_ (hT j)
  have : (0 : ℝ) < (6 / 5) ^ j := by positivity
  rw [pow_succ]; linarith

/-- The conclusion of Case A: moreover, the number of mismatches up to `N` is `O(log² N)`. -/
def UnbalancedLog : Prop :=
  ∃ W Y : ℕ → Bool, (∀ m, win W 0 (BL.P Y m) = E false (win Y 0 m)) ∧
    (Dens0 fun i => Y i ≠ W i) ∧
    (¬ Tendsto (fun N : ℕ => (valsum (win W 0 N) : ℝ) / N) atTop (𝓝 (3 / 2))) ∧
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      (((Finset.range N).filter fun i => Y i ≠ W i).card : ℝ) ≤ C * Real.log N ^ 2

/-- Quadratically many mismatches in rows of exponential length are `O(log² N)`. -/
lemma log_sq_bound {D l : ℕ → ℕ} (hD : Monotone D) (hDl : ∀ N, D N ≤ N) {A : ℕ}
    (hl : ∀ k, k < l k) (hq : ∀ k, D (l k) ≤ A + k ^ 2 + 9 * k)
    (hg : ∀ k, 2 ≤ k → (6 / 5 : ℝ) ^ k ≤ l k) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → (D N : ℝ) ≤ C * Real.log N ^ 2 := by
  set a := Real.log (6 / 5) with ha
  have ha0 : 0 < a := Real.log_pos (by norm_num)
  set b := Real.log 2 with hb
  have hb0 : 0 < b := Real.log_pos (by norm_num)
  refine ⟨(A + l 0 + 10) / b ^ 2 + 12 / a ^ 2, fun N hN => ?_⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : b ≤ Real.log N := Real.log_le_log (by norm_num) hN'
  have hc : (A + l 0 + 10 : ℝ) ≤ (A + l 0 + 10) / b ^ 2 * Real.log N ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    gcongr
  have hk0 : ∃ k : ℕ, (k : ℝ) * a ≤ Real.log N ∧ (D N : ℝ) ≤ A + l 0 + 10 + 12 * (k : ℝ) ^ 2 := by
    have hex : ∃ j, N < l j := ⟨N, hl N⟩
    rcases hj : Nat.find hex with _ | k
    · have h1 : N < l 0 := hj ▸ Nat.find_spec hex
      have h2 : (D N : ℝ) ≤ l 0 := by exact_mod_cast (hDl N).trans h1.le
      exact ⟨0, by simpa using hb0.le.trans hL, by
        have : (0 : ℝ) ≤ A := by positivity
        push_cast; linarith⟩
    · have h1 : N < l (k + 1) := hj ▸ Nat.find_spec hex
      have h2 : l k ≤ N := not_lt.1 (Nat.find_min hex (by omega))
      refine ⟨k, ?_, ?_⟩
      · rw [ha, ← Real.log_pow]
        refine Real.log_le_log (by positivity) ?_
        rcases Nat.lt_or_ge k 2 with h | h
        · interval_cases k <;> norm_num <;> linarith
        · exact (hg k h).trans (by exact_mod_cast h2)
      · have h3 := (hD h1.le).trans (hq (k + 1))
        have h4 : D N ≤ A + l 0 + 10 + 12 * k ^ 2 := by nlinarith [Nat.le_self_pow two_ne_zero k]
        exact_mod_cast h4
  obtain ⟨k, h1, h2⟩ := hk0
  have h3 : (12 : ℝ) * k ^ 2 ≤ 12 / a ^ 2 * Real.log N ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  rw [add_mul]; linarith

/-- **Case A**, with the edit count `O(log² N)` of the note's §5. -/
theorem caseA {T : List Bool} (h3 : 3 ≤ T.length) {c : ℕ → Bool}
    (hT : ¬ Tendsto (fun j => mean (hist c T j)) atTop (𝓝 (3 / 2))) : UnbalancedLog := by
  obtain ⟨ε, hε, hfr⟩ : ∃ ε > 0, ∀ N, ∃ n ≥ N, ε ≤ |mean (hist c T n) - 3 / 2| := by
    rw [Metric.tendsto_atTop] at hT
    push Not at hT
    simpa only [Real.dist_eq] using hT
  set δ := min ε (1 / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  -- the start: parities `c 0`, `c 1`
  obtain ⟨e, he1, he2, hep⟩ : ∃ e : ℕ, 1 ≤ e ∧ e ≤ 2 ∧
      (T.length + 1 + e).bodd = (c 0 ^^ c 1) := by
    by_cases h : (T.length + 1 + 1).bodd = (c 0 ^^ c 1)
    · exact ⟨1, le_rfl, by omega, h⟩
    · refine ⟨2, by omega, le_rfl, ?_⟩
      rw [show T.length + 1 + 2 = (T.length + 1 + 1) + 1 by ring, Nat.bodd_succ]
      revert h; cases (T.length + 1 + 1).bodd <;> cases (c 0 ^^ c 1) <;> simp
  set S : St := ⟨replicate (c 1).toNat false ++ replicate (T.length + 1 + e) true, T, [], 1, e⟩
    with hS
  have hlen : S.len = T.length + 1 + e := by simp [hS, St.len]
  have hUl : S.U.length = (c 1).toNat + (T.length + 1 + e) := by simp [hS]
  have hInv : S.Inv := ⟨le_rfl, he1, by
    rw [hlen, valsum_eq, hUl]; simp [hS, count_replicate]⟩
  have hp : c 0 = S.p := by
    rw [St.p, hUl, Nat.bodd_add, hep]; cases c 0 <;> cases c 1 <;> rfl
  have hp' : c 1 = S.p' := by
    rw [St.p', ← hp, hlen, hep]; cases c 0 <;> cases c 1 <;> rfl
  set R := fun k => run 8 c S k with hR
  have hi : ∀ k, (R k).Inv := run_inv hInv
  have hTk : ∀ k, (R k).T = hist c T k := run_T hInv hp hp'
  have hB : ∀ k, (R k).B = [] := run_B_nil rfl
  have hse : ∀ k, (R k).s ≤ 1 + k ∧ (R k).e ≤ e + k := run_se
  have hlit := lin_little (fun k => (hist c T k).length) (hist_length_growth c T h3)
  have hVl : ∀ k, (hist c T k).length ≤ ((R k).V 8 (c (k + 2))).length := fun k => by
    rw [St.length_V (hi k), St.len, hTk]; omega
  have hTinf : Tendsto (fun k => (hist c T k).length) atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_
    refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_atTop_mono (hist_length_growth c T h3) ?_)
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by norm_num)
  have hrow : ∀ k, 1 ≤ k → hd ((R k).V 8 (c (k + 2)))
      ((E false (R k).U).drop (R k).U.length) ≤ 2 * k + 10 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h1 := St.hd_row_next (K := 8) (hi j) (c (j + 2)) (c (j + 1 + 2))
    have h2 := hse (j + 1)
    have h4 := hB (j + 1)
    simp only [hR, run] at h1 h2 h4 ⊢
    rw [h4] at h1
    simp only [length_nil, Nat.zero_div, add_zero] at h1
    exact h1.trans (by omega)
  have hmain := assemble (U := fun k => (R k).U) (V := fun k => (R k).V 8 (c (k + 2)))
    (fun k => rfl) (fun k => St.length_next (hi k) _)
    (fun k => by have := hVl k; have := length_hist_mono c T (Nat.zero_le k)
                 simp only [hist] at this; omega)
    (by change 1 ≤ S.U.length; omega) (tendsto_atTop_mono hVl hTinf) ?_ (half_pos hδ0) ?_
  · obtain ⟨W, Y, h1, h2, h4, h5⟩ := hmain
    refine ⟨W, Y, h1, h2, h4, ?_⟩
    have hVpos : ∀ k, 1 ≤ ((R k).V 8 (c (k + 2))).length := fun k => by
      have := hVl k; have := length_hist_mono c T (Nat.zero_le k)
      simp only [hist] at this; omega
    refine log_sq_bound (D := fun N => ((Finset.range N).filter fun i => Y i ≠ W i).card)
      (l := fun k => (R k).U.length) (A := (R 0).U.length + ((R 0).V 8 (c (0 + 2))).length)
      (fun a b h => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h)))
      (fun N => (Finset.card_filter_le _ _).trans (by simp))
      (lt_len (U := fun k => (R k).U) (V := fun k => (R k).V 8 (c (k + 2))) (fun k => rfl) hVpos
        (by change 1 ≤ S.U.length; omega)) (fun k => ?_) (fun k hk => ?_)
    · refine (h5 k).trans ?_
      have h6 : ∑ j ∈ Finset.range k, hd ((R j).V 8 (c (j + 2)))
          ((E false (R j).U).drop (R j).U.length) ≤
          ((R 0).V 8 (c (0 + 2))).length + k ^ 2 + 9 * k := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ]
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · have := hd_le ((R 0).V 8 (c (0 + 2))) ((E false (R 0).U).drop (R 0).U.length)
            simp only [Finset.range_zero, Finset.sum_empty]; omega
          · have := hrow k hk; nlinarith
      omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have h6 : (hist c T (j + 1)).length ≤ (R (j + 2)).U.length := by
        have : (R (j + 2)).U.length = (R (j + 1)).U.length + _ :=
          len_succ (U := fun k => (R k).U) (V := fun k => (R k).V 8 (c (k + 2)))
            (fun k => rfl) (j + 1)
        have := hVl (j + 1)
        omega
      have h7 := hist_length_growth c T h3 j
      have h8 : ((hist c T (j + 1)).length : ℝ) ≤ ((R (j + 2)).U.length : ℝ) := Nat.cast_le.2 h6
      have h9 : (0 : ℝ) < (6 / 5) ^ j := by positivity
      rw [pow_add]; linarith
  · refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (eventually_atTop.2 ⟨1, fun k hk => ?_⟩))
      (hlit.trans_isBigO (IsBigO.of_bound 1 (Eventually.of_forall fun k => ?_)))
    · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      exact_mod_cast hrow k hk
    · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      exact_mod_cast hVl k
  · have hev := hlit.bound (half_pos hδ0)
    rw [frequently_atTop]
    intro N
    obtain ⟨N', hN'⟩ := eventually_atTop.1 hev
    obtain ⟨k, hk, hbk⟩ := hfr (max N N')
    refine ⟨k, (le_max_left _ _).trans hk, ?_⟩
    have h1 := hN' k ((le_max_right _ _).trans hk)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h1
    obtain ⟨J, hJ, hJl⟩ := V_eq (K := 8) (hi k) (c (k + 2))
    rw [hJ, hTk]
    refine bias_transfer hδ0 (min_le_right _ _) (le_trans ?_ h1) ?_
    · have := hse k
      rw [hB k, length_nil] at hJl
      have : J.length ≤ 2 * k + 10 := by omega
      exact_mod_cast this
    · have hpos : (0 : ℝ) < (hist c T k).length := by
        have := length_hist_mono c T (Nat.zero_le k)
        simp only [hist] at this
        exact_mod_cast (show 0 < (hist c T k).length by omega)
      have e1 : (valsum (hist c T k) : ℝ) - 3 / 2 * (hist c T k).length =
          (mean (hist c T k) - 3 / 2) * (hist c T k).length := by
        rw [mean]; field_simp
      rw [e1, abs_mul, abs_of_pos hpos]
      gcongr
      exact (min_le_left _ _).trans hbk

/-! ### Case B: one epoch -/

lemma exists_horizon {K : ℕ} (hK : 16 ≤ K) (A C η : ℝ) (hC : 0 < C) (hη : 0 < η) (L1 : ℕ) :
    ∃ h, L1 ≤ h ∧ 2 ≤ h ∧ 2 + 2 * (h : ℝ) + A * (3 / 2 - 1 / K) ^ (h - 2) ≤
      η * (C * (3 / 2 - 1 / (2 * K)) ^ h) := by
  have hK0 : (0 : ℝ) < K := by positivity
  have hK1 : (1 : ℝ) / K ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hK)
  have hK2 : (1 : ℝ) / (2 * K) = 1 / K / 2 := by field_simp
  have hKp : (0 : ℝ) < 1 / K := by positivity
  set ρ : ℝ := 3 / 2 - 1 / K
  set a : ℝ := 3 / 2 - 1 / (2 * K)
  have hρ : 1 < ρ := by simp only [ρ]; linarith
  have hρa : ρ < a := by simp only [ρ, a]; linarith
  have ha : 1 < a := hρ.trans hρa
  have l1 := tendsto_pow_const_div_const_pow_of_one_lt 0 ha
  have l2 := tendsto_pow_const_div_const_pow_of_one_lt 1 ha
  have l3 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := ρ / a) (by positivity)
    ((div_lt_one (by linarith)).2 hρa)
  have l := ((l1.const_mul 2).add (l2.const_mul 2)).add (l3.const_mul (|A|))
  simp only [mul_zero, add_zero] at l
  obtain ⟨h, h1, h2⟩ := ((l.eventually_le_const (show 0 < η * C by positivity)).and
    (eventually_ge_atTop (L1 + 2))).exists
  refine ⟨h, by omega, by omega, ?_⟩
  have hah : (0 : ℝ) < a ^ h := by positivity
  have h3 : ρ ^ (h - 2) ≤ ρ ^ h := pow_le_pow_right₀ hρ.le (by omega)
  have h4 : A * ρ ^ (h - 2) ≤ |A| * ρ ^ h :=
    mul_le_mul (le_abs_self _) h3 (by positivity) (abs_nonneg _)
  have h5 : (2 * ((h : ℝ) ^ 0 / a ^ h) + 2 * ((h : ℝ) ^ 1 / a ^ h) + |A| * (ρ / a) ^ h) * a ^ h =
      2 + 2 * h + |A| * ρ ^ h := by
    rw [div_pow]; field_simp
  have h6 := mul_le_mul_of_nonneg_right h1 hah.le
  rw [h5] at h6
  linarith

/-- **One epoch** (Case B): from every long enough row, a finite chain of steps with at most
`2/K` mismatches per letter ends in a biased row, and the last row is as long as we like. -/
theorem epoch {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hbias : ∀ h, ∃ T c, 3 ≤ T.length ∧ T.length ≤ 5 ∧
      δ * (hist c T h).length ≤ |(valsum (hist c T h) : ℝ) - 3 / 2 * (hist c T h).length|)
    (hbal : ∀ T : List Bool, 3 ≤ T.length → T.length ≤ 5 → ∀ c : ℕ → Bool,
      Tendsto (fun j => mean (hist c T j)) atTop (𝓝 (3 / 2)))
    {K : ℕ} (hK : 16 ≤ K) (L1 : ℕ) {U : List Bool} (hU : U.length + 40 * K ≤ valsum U) :
    ∃ n, ∃ f : ℕ → List Bool, f 0 = U ∧ (∀ i ≤ n, Rl K (f i) (f (i + 1))) ∧
      Q (δ / 2) (f n) (f (n + 1)) ∧ (f (n + 1)).length + L1 ≤ valsum (f (n + 1)) := by
  have hK0 : (0 : ℝ) < K := by positivity
  have hK1 : (1 : ℝ) / K ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hK)
  have hK2 : (1 : ℝ) / (2 * K) = 1 / K / 2 := by field_simp
  have hKp : (0 : ℝ) < 1 / K := by positivity
  obtain ⟨C, hC, hgr⟩ := uniform_growth (a := 3 / 2 - 1 / (2 * K)) (by linarith) (by linarith) hbal
  set L := valsum U - U.length with hL
  obtain ⟨h, hL1, hh2, hh⟩ := exists_horizon hK (4 * (4 * L) + 3) C (δ / 2) hC (by linarith) L1
  obtain ⟨T, c, hT3, hT5, hTb⟩ := hbias h
  -- two steps without a core
  set c' : ℕ → Bool := fun i => c (i - 2) with hc'
  set S1 := st U [] with hS1
  have hi1 : S1.Inv := st_inv (by simp only [length_nil]; omega)
  have hl1 : S1.len = L := by
    have := hi1.hU; change valsum U = U.length + S1.len at this; omega
  have g1 := run_good hK (c := c') hi1 rfl rfl (by omega) (fun a => by
    have := hd_st (K := K) (U := U) (T := []) (by simp only [length_nil]; omega) a
    change hd (S1.V K a) S1.row ≤ 0 + 2 + S1.B.length / K at this; omega)
  have r1 := run_Rl hK (c := c') hi1 rfl rfl (by omega) (fun a => by
    have := hd_st (K := K) (U := U) (T := []) (by simp only [length_nil]; omega) a
    change hd (S1.V K a) S1.row ≤ 0 + 2 + S1.B.length / K at this; omega)
  have hi1k := run_inv (K := K) (c := c') hi1
  set Z := run K c' S1 2 with hZ
  have hZl : K * 44 ≤ Z.len := (g1 2).1
  have hZu : Z.len ≤ 4 * L := by
    have e : ∀ k, (run K c' S1 (k + 1)).len ≤ 2 * (run K c' S1 k).len := fun k => by
      change ((run K c' S1 k).next K (c' (k + 2))).len ≤ _
      rw [← St.valsum_V (hi1k k), ← St.length_V (K := K) (hi1k k) (c' (k + 2))]
      exact valsum_le _
    have h1 := e 0
    have h2 := e 1
    change (run K c' S1 1).len ≤ 2 * S1.len at h1
    change Z.len ≤ 2 * (run K c' S1 1).len at h2
    omega
  have hZU := (hi1k 2).hU
  -- the core starts
  set S2 := st Z.U T with hS2
  have hcond : Z.U.length + T.length + 2 ≤ valsum Z.U := by
    change valsum Z.U = Z.U.length + Z.len at hZU; omega
  have hi2 : S2.Inv := st_inv hcond
  have hl2 : S2.len = Z.len := by
    have h1 := hi2.hU
    change valsum Z.U = Z.U.length + S2.len at h1
    change valsum Z.U = Z.U.length + Z.len at hZU; omega
  have hp : c 0 = S2.p := by
    have h1 : Z.p = (run K c' S1 1).p' := St.p_next (hi1k 1) _
    have h2 : (run K c' S1 1).p' = c' 2 := St.p'_next (hi1k 0) _
    change c 0 = Z.p
    rw [h1, h2]
  have hp' : c 1 = S2.p' := by
    have h2 : Z.p' = c' 3 := St.p'_next (hi1k 1) _
    have h1 : S2.p' = Z.p' := by
      rw [St.p', St.p', hl2]; rfl
    rw [h1, h2]
  have hh0 : ∀ a, hd (S2.V K a) S2.row ≤ 7 + S2.B.length / K := fun a => by
    have := hd_st (K := K) hcond a
    change hd (S2.V K a) S2.row ≤ T.length + 2 + S2.B.length / K at this; omega
  have g2 := run_good hK (c := c) hi2 rfl rfl (by omega) hh0
  have r2 := run_Rl hK (c := c) hi2 rfl rfl (by omega) hh0
  have hi2k := run_inv (K := K) (c := c) hi2
  refine ⟨h + 2, fun i => if i < 2 then (run K c' S1 i).U else (run K c S2 (i - 2)).U,
    by simp [run, hS1, st], fun i _ => ?_, ?_, ?_⟩
  · rcases lt_or_ge i 2 with hi | hi
    · have hri := r1 i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simpa using hri
      · exact hri
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
      have := r2 j
      simpa [show j + 2 + 1 - 2 = j + 1 by omega] using this
  · simp only [show ¬ h + 2 < 2 by omega, show ¬ h + 2 + 1 < 2 by omega, ↓reduceIte,
      show h + 2 - 2 = h by omega, show h + 2 + 1 - 2 = h + 1 by omega]
    refine ⟨(run K c S2 h).V K (c (h + 2)), rfl, ?_⟩
    obtain ⟨J, hJ, hJl⟩ := V_eq (K := K) (hi2k h) (c (h + 2))
    rw [hJ, run_T hi2 hp hp']
    refine bias_transfer hδ hδ1 ?_ hTb
    have hse := run_se (K := K) (c := c) (S := S2) h
    have hB := run_B_bound (K := K) (c := c) (by omega) hi2 hh2
    have hBL : S2.B.length ≤ 4 * L := by
      have : S2.B.length ≤ S2.len := by simp only [St.len]; omega
      omega
    have hBL' : (S2.B.length : ℝ) ≤ 4 * L := by exact_mod_cast hBL
    have hρ : (0 : ℝ) ≤ (3 / 2 - 1 / K) ^ (h - 2) := pow_nonneg (by linarith) _
    have h1 : (J.length : ℝ) ≤ 2 + 2 * h + (run K c S2 h).B.length := by
      have e1 : S2.s = 1 := rfl
      have e2 : S2.e = 1 := rfl
      have : J.length ≤ 2 + 2 * h + (run K c S2 h).B.length := by omega
      exact_mod_cast this
    have h2 := hgr T hT3 c h
    have h3 : C * (3 / 2 - 1 / (2 * K)) ^ h ≤ (hist c T h).length := by
      refine le_trans ?_ h2
      have a0 : (0 : ℝ) ≤ C * (3 / 2 - 1 / (2 * K)) ^ h :=
        mul_nonneg hC.le (pow_nonneg (by linarith) _)
      have a1 : (1 : ℝ) ≤ T.length := by exact_mod_cast (show 1 ≤ T.length by omega)
      nlinarith
    have h4 : (4 * (S2.B.length : ℝ) + 3) * (3 / 2 - 1 / K) ^ (h - 2) ≤
        (4 * (4 * L) + 3) * (3 / 2 - 1 / K) ^ (h - 2) := by gcongr
    have h5 : δ / 2 * (C * (3 / 2 - 1 / (2 * K)) ^ h) ≤ δ / 2 * (hist c T h).length := by gcongr
    change (J.length : ℝ) ≤ δ / 2 * (hist c T h).length
    linarith
  · simp only [show ¬ h + 2 + 1 < 2 by omega, ↓reduceIte, show h + 2 + 1 - 2 = h + 1 by omega]
    have h1 := (hi2k (h + 1)).hU
    have h2 := (g2 (h + 1)).1
    have h3 : 16 * (2 * (h + 1) + 40) ≤ K * (2 * (h + 1) + 40) := Nat.mul_le_mul_right _ hK
    omega

/-! ### Concatenating epochs -/

section glue
variable {S : Type*} (A : ℕ → S → Prop) (R : ℕ → S → S → Prop) (Q : S → S → Prop)

/-- `n` more steps, then the last step of epoch `e`. -/
def Pth (e : ℕ) : ℕ → S → Prop
  | 0, s => ∃ b, R e s b ∧ Q s b ∧ A (e + 1) b
  | n + 1, s => ∃ s', R e s s' ∧ Pth e n s'

lemma pth_of_chain {e : ℕ} : ∀ (n : ℕ) (f : ℕ → S), (∀ i ≤ n, R e (f i) (f (i + 1))) →
    Q (f n) (f (n + 1)) → A (e + 1) (f (n + 1)) → Pth A R Q e n (f 0)
  | 0, f, h1, h2, h3 => ⟨f 1, h1 0 le_rfl, h2, h3⟩
  | n + 1, f, h1, h2, h3 => ⟨f 1, h1 0 (by omega),
      pth_of_chain n (fun i => f (i + 1)) (fun i hi => h1 (i + 1) (by omega)) h2 h3⟩

/-- **Concatenation of finite chains.** -/
theorem glue (h : ∀ e s, A e s → ∃ n, ∃ f : ℕ → S, f 0 = s ∧ (∀ i ≤ n, R e (f i) (f (i + 1))) ∧
    Q (f n) (f (n + 1)) ∧ A (e + 1) (f (n + 1))) {s0 : S} (h0 : A 0 s0) :
    ∃ (g : ℕ → S) (E : ℕ → ℕ), g 0 = s0 ∧ Tendsto E atTop atTop ∧
      (∀ i, R (E i) (g i) (g (i + 1))) ∧ ∃ᶠ i in atTop, Q (g i) (g (i + 1)) := by
  have hP : ∀ e s, A e s → ∃ n, Pth A R Q e n s := fun e s hs => by
    obtain ⟨n, f, rfl, h1, h2, h3⟩ := h e s hs
    exact ⟨n, pth_of_chain A R Q n f h1 h2 h3⟩
  let Sg := {x : ℕ × ℕ × S // Pth A R Q x.1 x.2.1 x.2.2}
  have step : ∀ σ : Sg, ∃ τ : Sg, R σ.1.1 σ.1.2.2 τ.1.2.2 ∧
      ((σ.1.2.1 = 0 ∧ Q σ.1.2.2 τ.1.2.2 ∧ τ.1.1 = σ.1.1 + 1) ∨
        (σ.1.2.1 = τ.1.2.1 + 1 ∧ τ.1.1 = σ.1.1)) := by
    rintro ⟨⟨e, n, s⟩, hs⟩
    cases n with
    | zero =>
      obtain ⟨b, h1, h2, h3⟩ := hs
      obtain ⟨m, hm⟩ := hP _ _ h3
      exact ⟨⟨⟨e + 1, m, b⟩, hm⟩, h1, Or.inl ⟨rfl, h2, rfl⟩⟩
    | succ n =>
      obtain ⟨b, h1, h2⟩ := hs
      exact ⟨⟨⟨e, n, b⟩, h2⟩, h1, Or.inr ⟨rfl, rfl⟩⟩
  choose F hF using step
  obtain ⟨n0, hn0⟩ := hP 0 s0 h0
  let G : ℕ → Sg := fun i => F^[i] ⟨⟨0, n0, s0⟩, hn0⟩
  have hG : ∀ i, G (i + 1) = F (G i) := fun i => Function.iterate_succ_apply' _ _ _
  have hmono : Monotone fun i => (G i).1.1 := monotone_nat_of_le_succ fun i => by
    rw [hG]; rcases (hF (G i)).2 with h | h <;> omega
  have key : ∀ n i, (G i).1.2.1 = n → ∃ j ≥ i, Q (G j).1.2.2 (G (j + 1)).1.2.2 ∧
      (G (j + 1)).1.1 = (G i).1.1 + 1 := by
    intro n
    induction n with
    | zero =>
      intro i hi
      rcases (hF (G i)).2 with h | h
      · exact ⟨i, le_rfl, by rw [hG]; exact h.2.1, by rw [hG]; exact h.2.2⟩
      · omega
    | succ n ih =>
      intro i hi
      rcases (hF (G i)).2 with h | h
      · omega
      · rw [← hG] at h
        obtain ⟨j, hj, h1, h2⟩ := ih (i + 1) (by omega)
        exact ⟨j, by omega, h1, by rw [h2, h.2]⟩
  refine ⟨fun i => (G i).1.2.2, fun i => (G i).1.1, rfl, ?_, fun i => ?_, ?_⟩
  · refine tendsto_atTop_atTop_of_monotone hmono fun m => ?_
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, -, -, h2⟩ := key _ i rfl
      exact ⟨j + 1, by omega⟩
  · dsimp only; rw [hG]; exact (hF (G i)).1
  · rw [frequently_atTop]
    intro N
    obtain ⟨j, hj, h1, -⟩ := key _ N rfl
    exact ⟨j, hj, h1⟩
end glue

/-- **Case B.** -/
theorem caseB {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hbias : ∀ h, ∃ T c, 3 ≤ T.length ∧ T.length ≤ 5 ∧
      δ * (hist c T h).length ≤ |(valsum (hist c T h) : ℝ) - 3 / 2 * (hist c T h).length|)
    (hbal : ∀ T : List Bool, 3 ≤ T.length → T.length ≤ 5 → ∀ c : ℕ → Bool,
      Tendsto (fun j => mean (hist c T j)) atTop (𝓝 (3 / 2))) : Unbalanced := by
  obtain ⟨g, ep, hg0, hE, hR, hQ⟩ := glue
    (fun e (U : List Bool) => U.length + 40 * (16 + e) ≤ valsum U)
    (fun e => Rl (16 + e)) (Q (δ / 2))
    (fun e U hU => epoch hδ hδ1 hbias hbal (by omega) (40 * (16 + (e + 1))) hU)
    (s0 := replicate 640 true) (by rw [valsum_eq, count_replicate_self, length_replicate])
  choose V hV1 hV2 hV3 hV4 using hR
  refine Exists.imp (fun W => Exists.imp fun Y h => ⟨h.1, h.2.1, h.2.2.1⟩) <|
    assemble hV1 (fun k => (hV2 k)) (fun k => by have := hV3 k; omega)
    (by rw [hg0, length_replicate]; norm_num) (tendsto_atTop_mono (fun k => by have := hV3 k; omega) hE) ?_
    (half_pos hδ) ?_
  · refine isLittleO_iff.2 fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_ge (2 / ε)
    filter_upwards [hE.eventually_ge_atTop m] with k hk
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h1 : ((16 + ep k : ℕ) : ℝ) * hd (V k) ((E false (g k)).drop (g k).length) ≤
        2 * (V k).length := by exact_mod_cast hV4 k
    have h2 : 2 / ε ≤ ((16 + ep k : ℕ) : ℝ) :=
      hm.trans (by exact_mod_cast (show m ≤ 16 + ep k by omega))
    rw [div_le_iff₀ hε] at h2
    have h3 : (0 : ℝ) ≤ hd (V k) ((E false (g k)).drop (g k).length) := by positivity
    have h4 : (0 : ℝ) ≤ (V k).length := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h2 h3, mul_le_mul_of_nonneg_left h1 hε.le]
  · refine hQ.mono fun k hk => ?_
    obtain ⟨V', h1, h2⟩ := hk
    rw [hV1 k] at h1
    rwa [append_cancel_left h1]

/-- **barrier-theorem, §3: if `U` fails, `Z` fails.** -/
theorem exists_unbalanced {μ : MeasureTheory.Measure (ℤ → Bool)} (hμ : μ ∈ MX)
    (hf : freq μ ≠ 1 / 2) : Unbalanced := by
  by_cases hbal : ∀ T : List Bool, 3 ≤ T.length → T.length ≤ 5 → ∀ c : ℕ → Bool,
      Tendsto (fun j => mean (hist c T j)) atTop (𝓝 (3 / 2))
  · obtain ⟨δ, h0, h1, h⟩ := biased_histories hμ hf
    exact caseB h0 h1 h hbal
  · push Not at hbal
    obtain ⟨T, h3, -, c, hT⟩ := hbal
    exact Exists.imp (fun W => Exists.imp fun Y h => ⟨h.1, h.2.1, h.2.2.1⟩) (caseA h3 hT)

/-- **barrier-theorem, the Theorem: `U ⇔ Z`.** `U`: every shift-invariant probability measure on
the two-sided smooth sequences gives the letter `2` frequency `½` (mean letter `3/2`). `Z`: every
infinite word `W` that is the alternating run expansion of a word `Y = ΔW` over `{1,2}` (that is,
`W` has runs of length at most `2`) and differs from `Y` on a set of density zero has prefix
means tending to `3/2`. -/
theorem barrier : (∀ μ ∈ MX, freq μ = 1 / 2) ↔
    ∀ (W Y : ℕ → Bool) (c : Bool), (∀ m, win W 0 (BL.P Y m) = E c (win Y 0 m)) →
      (Dens0 fun i => Y i ≠ W i) →
      Tendsto (fun N : ℕ => (valsum (win W 0 N) : ℝ) / N) atTop (𝓝 (3 / 2)) := by
  refine ⟨fun hU W Y c hE hd => Z_of_U hU hE hd, fun hZ μ hμ => ?_⟩
  by_contra hf
  obtain ⟨W, Y, h1, h2, h3⟩ := exists_unbalanced hμ hf
  exact h3 (hZ W Y false h1 h2)

end Kol.BC
