import TowHit
import TowUB
import EbWin

/-! # One ray of the Kolakoski recursion: a generic ray

`results/measures/one-ray`, Theorem 2, Corollary 3 and the remark after the proof. -/

namespace Kol.Tow
open Kol.TT Kol.TZ Kol.FG Kol.FL Filter Topology MeasureTheory
open Kol.DZ (Wt Wt_congr Wt_eq_W)
open Kol.DZ.Ray (R exists_ray)
open Kol.Kc (cy meas_cy zsh_cy)
variable {x : ℤ → Bool} {ξ : Law}

/-! ### Sums over intervals of ℤ -/

/-- The signed sum of `g` from 0 to `t`. -/
def Sz (g : ℤ → ℝ) : ℤ → ℝ
  | Int.ofNat n => ∑ i ∈ Finset.range n, g i
  | Int.negSucc n => -∑ i ∈ Finset.range (n + 1), g (-((i : ℤ) + 1))

lemma Sz_step (g : ℤ → ℝ) (t : ℤ) : Sz g (t + 1) = Sz g t + g t := by
  cases t with
  | ofNat n => exact Finset.sum_range_succ (fun i : ℕ => g i) n
  | negSucc n =>
    cases n with
    | zero => simp [Sz]
    | succ n =>
      have e : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      have e' : (Int.negSucc (n + 1) : ℤ) = -(((n + 1 : ℕ) : ℤ) + 1) := by omega
      rw [e, Sz, Sz, Finset.sum_range_succ _ (n + 1), ← e']; ring

lemma Sz_add (g : ℤ → ℝ) (a : ℤ) (m : ℕ) : ∑ i ∈ Finset.range m, g (a + i) = Sz g (a + m) - Sz g a := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ, ← add_assoc, Sz_step]; ring

lemma lin_bound {u : ℕ → ℝ} {c ε : ℝ} (he : 0 < ε) (h : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 c)) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, |u n - c * n| ≤ ε * n + C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h ε he
  refine ⟨∑ n ∈ Finset.range (N + 1), |u n - c * n|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun n => ?_⟩
  rcases Nat.lt_or_ge n (N + 1) with q | q
  · have := Finset.single_le_sum (f := fun n : ℕ => |u n - c * n|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 q)
    beta_reduce at this
    have : 0 ≤ ε * n := by positivity
    linarith
  · have p : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have a := hN n (by omega)
    rw [Real.dist_eq] at a
    have e : u n - c * n = (u n / n - c) * n := by field_simp
    rw [e, abs_mul, abs_of_pos p]
    have := mul_le_mul_of_nonneg_right a.le p.le
    have : 0 ≤ ∑ n ∈ Finset.range (N + 1), |u n - c * n| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith

/-- **Step 2** for one function: averages over intervals near the origin. -/
lemma windows {g : ℤ → ℝ} {c ε : ℝ} (he : 0 < ε)
    (hr : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, g i) / n) atTop (𝓝 c))
    (hl : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, g (-((i : ℤ) + 1))) / n) atTop (𝓝 c)) :
    ∃ C, 0 ≤ C ∧ ∀ (a : ℤ) (m : ℕ), |∑ i ∈ Finset.range m, g (a + i) - c * m| ≤ ε * (|(a : ℝ)| + |(a + m : ℝ)|) + C := by
  obtain ⟨C1, p1, h1⟩ := lin_bound he hr
  obtain ⟨C2, p2, h2⟩ := lin_bound he hl
  have key : ∀ t : ℤ, |Sz g t - c * t| ≤ ε * |(t : ℝ)| + (C1 + C2) := fun t => by
    cases t with
    | ofNat n =>
      have := h1 n
      rw [Sz, Int.ofNat_eq_natCast, Int.cast_natCast, abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n)]
      linarith
    | negSucc n =>
      have := h2 (n + 1)
      have e : ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by rw [Int.cast_negSucc]
      rw [Sz, e, abs_neg, abs_of_nonneg (a := ((n + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _), mul_neg, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
      linarith
  refine ⟨2 * (C1 + C2), by linarith, fun a m => ?_⟩
  have k1 := key a
  have k2 := key (a + m)
  push_cast at k2
  rw [Sz_add]
  have e : Sz g (a + m) - Sz g a - c * m = (Sz g (a + m) - c * (a + m)) - (Sz g a - c * a) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

/-! ### Occurrences of a word -/

/-- The number of occurrences of `w` in `J`. -/
def oc (w J : List Bool) : ℕ := ((Finset.range J.length).filter fun i => w <+: J.drop i).card

lemma infix_wd {a : ℤ} {L : ℕ} {J : List Bool} (h : J <:+: wd x a L) :
    ∃ s : ℕ, J = wd x (a + s) J.length ∧ s + J.length ≤ L := by
  obtain ⟨p, q, e⟩ := h
  have l := congrArg List.length e
  rw [length_wd, List.length_append, List.length_append] at l
  refine ⟨p.length, ?_, by omega⟩
  have e' : J = ((p ++ J ++ q).drop p.length).take J.length := by simp
  conv_lhs => rw [e', e, ← l, add_assoc, OM.wd_drop, OM.wd_take _ _ (Nat.le_add_right _ _)]

lemma oc_wd (w : List Bool) (x : ℤ → Bool) (a : ℤ) (m : ℕ) :
    |(oc w (wd x a m) : ℝ) - ∑ i ∈ Finset.range m, (cy w).indicator (fun _ => (1 : ℝ)) (zsh (a + i) x)| ≤ w.length := by
  rw [oc, length_wd, Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ Finset.range m, |((if w <+: (wd x a m).drop i then 1 else 0 : ℕ) : ℝ) -
      (cy w).indicator (fun _ => (1 : ℝ)) (zsh (a + i) x)| ≤ if m < i + w.length then 1 else 0 := fun i hi => by
    have hi := Finset.mem_range.1 hi
    split_ifs with h1 h2 h2
    · have := ind_bd (cy w) (zsh (a + i) x)
      rw [abs_le]; push_cast; constructor <;> linarith
    · rw [Set.indicator_of_mem, Nat.cast_one, sub_self, abs_zero]
      rw [zsh_cy]
      obtain ⟨r, rfl⟩ : ∃ r, m = i + r := ⟨m - i, by omega⟩
      rw [OM.wd_drop, List.prefix_iff_eq_take, OM.wd_take _ _ (by omega)] at h1
      exact h1.symm
    · have := ind_bd (cy w) (zsh (a + i) x)
      rw [abs_le]; push_cast; constructor <;> linarith
    · rw [Set.indicator_of_notMem, Nat.cast_zero, sub_self, abs_zero]
      rw [zsh_cy]
      intro h
      refine h1 ?_
      obtain ⟨r, rfl⟩ : ∃ r, m = i + r := ⟨m - i, by omega⟩
      rw [OM.wd_drop, List.prefix_iff_eq_take, OM.wd_take _ _ (by omega)]
      exact h.symm
  refine (Finset.sum_le_sum this).trans ?_
  have c : ∑ i ∈ Finset.range m, (if m < i + w.length then (1 : ℝ) else 0) =
      (((Finset.range m).filter fun i => m < i + w.length).card : ℝ) := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [c]
  have s : ((Finset.range m).filter fun i => m < i + w.length) ⊆ Finset.Ico (m + 1 - w.length) m := fun i hi => by
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_Ico]; omega
  have := Finset.card_le_card s
  rw [Nat.card_Ico] at this
  exact_mod_cast (show _ ≤ w.length by omega)

lemma oc_one (J : List Bool) : oc [true] J = J.count true := by
  induction J with
  | nil => rfl
  | cons a J ih =>
    rw [oc, Finset.card_filter, List.length_cons, Finset.sum_range_succ', List.count_cons, ← ih, oc, Finset.card_filter]
    congr 1
    cases a <;> simp

/-- `zsh 1` as an equivalence. -/
def zE : (ℤ → Bool) ≃ᵐ (ℤ → Bool) where
  toFun := zsh 1
  invFun := zsh (-1)
  left_inv x := by rw [zsh_zsh]; exact zsh_zero x
  right_inv x := by rw [zsh_zsh]; exact zsh_zero x
  measurable_toFun := measurable_zsh 1
  measurable_invFun := measurable_zsh (-1)

lemma zE_iter (n : ℕ) (x : ℤ → Bool) : zE^[n] x = zsh n x := congrFun (zsh_one_iterate n) x
lemma zE_symm (n : ℕ) (x : ℤ → Bool) : zE.symm^[n] x = zsh (-(n : ℤ)) x := by
  induction n with
  | zero => exact (zsh_zero x).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change zsh (-1) (zsh _ x) = _
    rw [zsh_zsh]; congr 1; push_cast; ring

/-- The tiles grow to the whole line. -/
lemma ln_top (h : ∀ r : ℕ, ∀ᶠ n in atTop, tl n x ≤ -(r : ℤ) ∧ (r : ℤ) < th n x) : Tendsto (fun n => ln n x) atTop atTop := by
  rw [tendsto_atTop]; intro b
  filter_upwards [h ⌈b⌉₊] with n hn
  have : (⌈b⌉₊ : ℤ) ≤ th n x - tl n x := by omega
  have : (⌈b⌉₊ : ℝ) ≤ ln n x := by rw [ln]; exact_mod_cast this
  exact (Nat.le_ceil b).trans this

/-- **Step 2**: in a typical point all long intervals inside its tiles have the frequencies of the law. -/
theorem good (g : Gd ξ) : ∀ᵐ x ∂ξ, ∀ w : List Bool, ∀ ε : ℝ, 0 < ε → ∀ᶠ h in atTop, ∀ (a : ℤ) (m : ℕ),
    tl h x ≤ a → a + m ≤ th h x →
    |∑ i ∈ Finset.range m, (cy w).indicator (fun _ => (1 : ℝ)) (zsh (a + i) x) - ξ.real (cy w) * m| ≤ ε * ln h x := by
  have := MX.prob g.1
  have b : ∀ᵐ x ∂ξ, ∀ w : List Bool, _ := ae_all_iff.2 fun w =>
    Eb.two_sided (T := zE) g.2 (f := (cy w).indicator fun _ => (1 : ℝ)) ((integrable_const 1).indicator (meas_cy w))
  filter_upwards [b, ae_deep g.1, ae_Xs g.1] with x hx deep X w ε he
  obtain ⟨r, l⟩ := hx w
  rw [integral_indicator_const _ (meas_cy w), smul_eq_mul, mul_one] at r l
  simp only [zE_iter] at r
  simp only [zE_symm] at l
  obtain ⟨C, hC, H⟩ := windows (g := fun t => (cy w).indicator (fun _ => (1 : ℝ)) (zsh t x)) (ε := ε / 4) (by positivity) r
    (l.congr fun n => by push_cast; rfl)
  filter_upwards [(ln_top deep).eventually_ge_atTop (2 * C / ε)] with h hh a m h1 h2
  have t := tl_nonpos_th_pos h X
  refine (H a m).trans ?_
  have e : ln h x = ((th h x - tl h x : ℤ) : ℝ) := rfl
  have a1 : |(a : ℝ)| ≤ ln h x := by rw [e]; exact_mod_cast (show |a| ≤ th h x - tl h x by rw [abs_le]; omega)
  have a2 : |(a + m : ℝ)| ≤ ln h x := by rw [e]; exact_mod_cast (show |a + m| ≤ th h x - tl h x by rw [abs_le]; omega)
  rw [div_le_iff₀ he] at hh
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add a1 a2) (show 0 ≤ ε / 4 by positivity)]

/-! ### Rows that show a law -/

/-- The words of length ≤ `i` have in all intervals of row `n` of length ≥ L_n/i frequencies within 1/i of `q`. -/
def Ok (q : List Bool → ℝ) (i n : ℕ) (v : R) : Prop :=
  ∀ w : List Bool, w.length ≤ i → ∀ J, J <:+: Wt v n → (DZ.Ray.LL n v : ℝ) ≤ i * J.length →
    |(oc w J : ℝ) / J.length - q w| < 1 / i

lemma good_ok (g : Gd ξ) : ∀ᵐ x ∂ξ, ∀ i : ℕ, 1 ≤ i → ∀ᶠ n in atTop, ∀ v : R, kz n x = true :: DZ.Ray.pre n v →
    Ok (fun w => ξ.real (cy w)) i n v := by
  filter_upwards [good g, ae_deep g.1, ae_Xs g.1] with x hx deep X i hi
  have i0 : (0 : ℝ) < i := by exact_mod_cast hi
  have f := (List.finite_length_le Bool i).eventually_all.2 fun w _ => hx w (1 / (2 * i ^ 2)) (by positivity)
  filter_upwards [f, (ln_top deep).eventually_gt_atTop (2 * (i : ℝ) ^ 3)] with n hn big v hv w hw J hJ hl
  have len := len_kz X hv
  have row : wd x (tl n x) (th n x - tl n x).toNat = Wt v n := by rw [wd_tile n X, hv, Wt_eq_W]; rfl
  rw [← row] at hJ
  obtain ⟨s, e, b⟩ := infix_wd hJ
  have t := tl_nonpos_th_pos n X
  have h1 := hn w hw (tl n x + s) J.length (by omega) (by omega)
  have h2 := oc_wd w x (tl n x + s) J.length
  rw [← e] at h2
  rw [← len] at hl
  have pl := ln_pos n X
  have pJ : (0 : ℝ) < J.length := pos_of_mul_pos_right (pl.trans_le hl) i0.le
  have wi : (w.length : ℝ) ≤ i := by exact_mod_cast hw
  have tot := abs_sub_le (oc w J : ℝ) (∑ j ∈ Finset.range J.length, (cy w).indicator (fun _ => (1 : ℝ)) (zsh (tl n x + s + j) x))
    (ξ.real (cy w) * J.length)
  have e1 : (oc w J : ℝ) / J.length - ξ.real (cy w) = (oc w J - ξ.real (cy w) * J.length) / J.length := by field_simp
  rw [e1, abs_div, abs_of_pos pJ, div_lt_div_iff₀ pJ i0, one_mul]
  have a1 : (i : ℝ) < 1 / (2 * i ^ 2) * ln n x := by
    rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]; nlinarith
  have a2 : 1 / (2 * i ^ 2) * ln n x * i * 2 * i = ln n x := by field_simp
  nlinarith

lemma Ok.congr {q : List Bool → ℝ} {i n : ℕ} {v v' : R} (h : Ok q i n v) (e : ∀ j < n, v j = v' j) : Ok q i n v' := by
  intro w hw J hJ hl
  have e' : Wt v n = Wt v' n := Wt_congr e
  rw [← e'] at hJ
  exact h w hw J hJ (by rw [DZ.Ray.LL, e']; exact hl)

/-- O_i(μ): some row `n ≥ i` shows the frequencies `q` up to 1/i. -/
def Oi (q : List Bool → ℝ) (i : ℕ) : Set R := {v | ∃ n ≥ i, Ok q i n v}

lemma Oi_open (q : List Bool → ℝ) (i : ℕ) : IsOpen (Oi q i) := by
  have : Oi q i = ⋃ n, ⋃ (_ : n ≥ i), {v | Ok q i n v} := by ext v; simp [Oi]
  rw [this]
  exact isOpen_iUnion fun n => isOpen_iUnion fun _ => open_dep fun v w e h => Ok.congr h e

lemma Oi_dense (hr : Reach) (g : Gd ξ) (rich : ∀ᵐ x ∂ξ, Rich x) {i : ℕ} (hi : 1 ≤ i) :
    Dense (Oi (fun w => ξ.real (cy w)) i) := by
  have := MX.prob g.1
  intro v0
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨N, hN⟩ : ∃ N, ∀ v : R, (∀ j < N, v j = v0 j) → v ∈ U := by
    rw [nhds_pi, Filter.mem_pi] at hU
    obtain ⟨I, hI, t, ht, sub⟩ := hU
    obtain ⟨N, hN⟩ := hI.bddAbove
    refine ⟨N + 1, fun v h => sub fun j hj => ?_⟩
    rw [h j (Nat.lt_succ_of_le (hN hj))]
    exact mem_of_mem_nhds (ht j)
  have a : ∀ᵐ x ∂ξ, ∃ n ≥ max i N, true :: DZ.Ray.pre N v0 <+: kz n x ∧ ∀ v : R, kz n x = true :: DZ.Ray.pre n v →
      Ok (fun w => ξ.real (cy w)) i n v := by
    filter_upwards [hits hr g.1 (DZ.Ray.pre N v0), rich, good_ok g] with x h1 h2 h3
    obtain ⟨n, hn, h4, h5⟩ := ((h1 h2).and_eventually ((h3 i hi).and (eventually_ge_atTop (max i N)))).exists
    exact ⟨n, h5, hn, h4⟩
  obtain ⟨x, n, hn, pr, ok⟩ := a.exists
  have root : DD^[n] x 0 = true := by
    obtain ⟨r, e⟩ := pr
    exact (List.cons.inj e).1.symm
  obtain ⟨v, hv⟩ := exists_kz root
  refine ⟨v, hN v fun j hj => ?_, n, (le_max_left _ _).trans hn, ok v hv⟩
  rw [hv, List.cons_prefix_cons] at pr
  have pr := pr.2
  have l1 : j < (DZ.Ray.pre N v0).length := by rw [DZ.Ray.length_pre]; exact hj
  have := pr.getElem l1
  simp only [DZ.Ray.pre, List.getElem_ofFn] at this
  exact this.symm

/-- Along some rows of (2;v) every word has in all long intervals the frequency that it has under `ξ`. -/
def Shows (v : R) (ξ : Law) : Prop :=
  ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ ∀ (w : List Bool) (α : ℝ), 0 < α → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ J,
    J <:+: Wt v (n i) → α * DZ.Ray.LL (n i) v ≤ J.length → |(oc w J : ℝ) / J.length - ξ.real (cy w)| < ε

/-- **Step 5**, for any set of ergodic laws whose typical sites have divergent weights. -/
theorem generic (hr : Reach) (A : Set Law) (hA : ∀ ξ ∈ A, Gd ξ ∧ ∀ᵐ x ∂ξ, Rich x) :
    ∃ Rs ∈ residual R, ∀ v ∈ Rs, ∀ ξ ∈ A, Shows v ξ := by
  set P : Set (List Bool → ℝ) := (fun ξ : Law => fun w => ξ.real (cy w)) '' A
  obtain ⟨D, cD, dD⟩ := TopologicalSpace.exists_countable_dense P
  refine ⟨⋂ q ∈ D, ⋂ i : ℕ, Oi q.1 (i + 1), ?_, fun v hv ξ hξ => ?_⟩
  · refine (countable_bInter_mem cD).2 fun q _ => countable_iInter_mem.2 fun i => ?_
    obtain ⟨ξ, hξ, e⟩ := q.2
    refine residual_of_dense_open (Oi_open _ _) ?_
    rw [← e]
    exact Oi_dense hr (hA ξ hξ).1 (hA ξ hξ).2 (by omega)
  have pick : ∀ i : ℕ, ∃ n ≥ i + 1, ∃ q : List Bool → ℝ, (∀ w : List Bool, w.length ≤ i → |q w - ξ.real (cy w)| < 1 / (i + 1 : ℝ)) ∧
      Ok q (i + 1) n v := fun i => by
    have op : IsOpen {q : P | ∀ w ∈ {w : List Bool | w.length ≤ i}, |q.1 w - ξ.real (cy w)| < 1 / (i + 1 : ℝ)} := by
      have : {q : P | ∀ w ∈ {w : List Bool | w.length ≤ i}, |q.1 w - ξ.real (cy w)| < 1 / (i + 1 : ℝ)} =
          ⋂ w ∈ {w : List Bool | w.length ≤ i}, {q : P | |q.1 w - ξ.real (cy w)| < 1 / (i + 1 : ℝ)} := by
        ext q; simp
      rw [this]
      exact (List.finite_length_le Bool i).isOpen_biInter fun w _ =>
        isOpen_lt (((continuous_apply w).comp continuous_subtype_val).sub continuous_const).abs continuous_const
    obtain ⟨q, hq, qD⟩ := dD.exists_mem_open op
      ⟨⟨_, ξ, hξ, rfl⟩, fun w _ => by rw [sub_self, abs_zero]; positivity⟩
    obtain ⟨n, hn, ok⟩ := Set.mem_iInter.1 (Set.mem_iInter₂.1 hv q hq) i
    exact ⟨n, hn, q.1, fun w hw => qD w hw, ok⟩
  choose n hn q hq ok using pick
  refine ⟨n, tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (hn i)) tendsto_id, fun w α ha ε he => ?_⟩
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [eventually_ge_atTop w.length, t.eventually (gt_mem_nhds (half_pos he)), t.eventually (gt_mem_nhds ha)]
    with i h1 h2 h3 J hJ hl
  have p : (0 : ℝ) < i + 1 := by positivity
  have b := ok i w (by omega) J hJ (by
    have l0 : (0 : ℝ) ≤ DZ.Ray.LL (n i) v := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right h3.le l0
    rw [one_div_mul_eq_div, div_le_iff₀ p] at this
    push_cast
    nlinarith)
  push_cast at b
  have := abs_sub_le ((oc w J : ℝ) / J.length) (q i w) (ξ.real (cy w))
  linarith [hq i w h1]

/-- **Theorem 2**, first part. -/
theorem theorem_two (hr : Reach) (hs : Sig) : ∃ Rs ∈ residual R, ∀ v ∈ Rs, ∀ ξ, Gd ξ → Shows v ξ :=
  generic hr {ξ | Gd ξ} fun _ g => ⟨g, ae_rich hs g.1⟩

/-- The full rows of a ray that shows `ξ`. -/
lemma Shows.freq {v : R} (h : Shows v ξ) (hf : FR) : freq ξ = 1 / 2 := by
  obtain ⟨n, hn, H⟩ := h
  have a : Tendsto (fun i => (oc [true] (Wt v (n i)) : ℝ) / (Wt v (n i)).length) atTop (𝓝 (ξ.real (cy [true]))) := by
    rw [Metric.tendsto_atTop']
    intro ε he
    obtain ⟨N, hN⟩ := eventually_atTop.1 (H [true] 1 one_pos ε he)
    exact ⟨N, fun i hi => hN i hi.le _ List.infix_rfl (by rw [one_mul]; exact le_rfl)⟩
  have b := (hf v).comp hn
  have e (i : ℕ) : db (n i) v = 2 * ((oc [true] (Wt v (n i)) : ℝ) / (Wt v (n i)).length) - 1 := by
    have p := LL_real_pos (n i) v
    have p : (0 : ℝ) < (Wt v (n i)).length := p
    have c := List.count_false_add_count_true (Wt v (n i))
    have c' : (((Wt v (n i)).count false : ℕ) : ℝ) + (Wt v (n i)).count true = (Wt v (n i)).length := by exact_mod_cast c
    rw [db, bias, Kol.d, oc_one]
    push_cast
    field_simp
    linarith
  have c := (a.const_mul 2).sub_const 1
  have u := tendsto_nhds_unique (b.congr e) c
  have f : cy [true] = {x : ℤ → Bool | x 0 = true} := by
    ext x; change wd x 0 1 = [true] ↔ _; simp [wd]
  rw [f] at u
  have q : TT.freq ξ = ξ.real {x : ℤ → Bool | x 0 = true} := rfl
  rw [q]
  linarith

/-- **Theorem 2**, the consequence. -/
theorem two_tfae (hr : Reach) (hs : Sig) : [FR, LP, UB].TFAE := by
  tfae_have 3 → 2 := lp_of_ub
  tfae_have 2 → 1 := fr_of_lp
  tfae_have 1 → 3 := fun h => by
    refine (ub_tfae.out 1 3).2 fun ξ g => ?_
    obtain ⟨Rs, m, H⟩ := theorem_two hr hs
    obtain ⟨v, hv⟩ := (dense_of_mem_residual m).nonempty
    exact (H v hv ξ g).freq h
  tfae_finish

/-- A nonincreasing summable sequence is o(1/n). -/
lemma small_terms {r : ℕ → ℝ} (ha : Antitone r) (h0 : ∀ n, 0 ≤ r n) (hs : Summable r) :
    Tendsto (fun n : ℕ => (n : ℝ) * r n) atTop (𝓝 0) := by
  have t := hs.hasSum.tendsto_sum_nat
  have d : Tendsto (fun n : ℕ => n / 2) atTop atTop := Nat.tendsto_div_const_atTop two_ne_zero
  have u := (t.sub (t.comp d)).const_mul 2
  rw [sub_self, mul_zero] at u
  refine squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg n) (h0 n)) (fun n => ?_) u
  change _ ≤ 2 * (∑ i ∈ Finset.range n, r i - ∑ i ∈ Finset.range (n / 2), r i)
  rw [← Finset.sum_Ico_eq_sub _ (Nat.div_le_self n 2)]
  have a := Finset.card_nsmul_le_sum (Finset.Ico (n / 2) n) r (r n) fun i hi => ha (Finset.mem_Ico.1 hi).2.le
  rw [Nat.card_Ico, nsmul_eq_mul] at a
  have b : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2 * (n - n / 2) by omega)
  nlinarith [mul_le_mul_of_nonneg_right b (h0 n)]

/-- **Corollary 3**: what a separation needs. -/
theorem corollary_three (hr : Reach) (hf : FR) (hu : ¬ UB) :
    (Summable fun h => (DZ.Ray.lm h : ℝ) / DZ.Ray.lp h) ∧
    Tendsto (fun h : ℕ => (DZ.Ray.lp h : ℝ) / DZ.Ray.lm h / h) atTop atTop := by
  have s : Summable fun h => (DZ.Ray.lm h : ℝ) / DZ.Ray.lp h := by
    by_contra hs
    exact hu (((two_tfae hr hs).out 1 3).1 hf)
  refine ⟨s, (tendsto_add_atTop_iff_nat 1).1 ?_⟩
  have s1 := (summable_nat_add_iff 1).2 s
  have p1 (n : ℕ) : (0 : ℝ) < DZ.Ray.lm (n + 1) := by exact_mod_cast DZ.Ray.one_le_lm (n + 1)
  have p2 (n : ℕ) : (0 : ℝ) < DZ.Ray.lp (n + 1) := by exact_mod_cast DZ.Ray.one_le_lp (n + 1)
  have a := (small_terms four_ratio (fun n => by positivity) s1).add s1.tendsto_atTop_zero
  rw [add_zero] at a
  have b : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ((DZ.Ray.lm (n + 1) : ℝ) / DZ.Ray.lp (n + 1))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨a.congr fun n => by ring, Eventually.of_forall fun n => by
      have := p1 n; have := p2 n
      exact Set.mem_Ioi.2 (by positivity)⟩
  refine b.inv_tendsto_nhdsGT_zero.congr fun n => ?_
  have := p1 n; have := p2 n
  change (((n : ℝ) + 1) * _)⁻¹ = _
  push_cast
  field_simp

/-! ### The remark on a single law -/

lemma Rich_shift (X : x ∈ Xs) (deep : ∀ r : ℕ, ∀ᶠ n in atTop, tl n x ≤ -(r : ℤ) ∧ (r : ℤ) < th n x) :
    Rich (zsh 1 x) ↔ Rich x := by
  refine not_congr (summable_congr_atTop ?_)
  filter_upwards [deep 1] with n hn
  have e := (List.cons.inj (Sr.kz_const n x X 1 (by omega) (by omega))).1
  rw [e, ln_zsh n X ⟨by omega, by omega⟩]

lemma null_Rich (hξ : ξ ∈ MX) : NullMeasurableSet {x | Rich x} ξ := by
  have m (h : ℕ) : Measurable fun x : ℤ → Bool => if DD^[h] x 0 = true then (DZ.Ray.lm h : ℝ) / ln h x else 0 :=
    Measurable.ite (measurableSet_kz h {y | y.headD false = true}) (measurable_const.div (measurable_ln h)) measurable_const
  have mm := (measurableSet_exists_tendsto (l := atTop) (f := fun n (x : ℤ → Bool) => ∑ h ∈ Finset.range n,
    if DD^[h] x 0 = true then (DZ.Ray.lm h : ℝ) / ln h x else 0) fun n => Finset.measurable_fun_sum _ fun h _ => m h).compl
  refine mm.nullMeasurableSet.congr ?_
  filter_upwards [ae_Xs hξ] with x X
  refine not_congr (Iff.intro ?_ fun h => ⟨_, h.hasSum.tendsto_sum_nat⟩)
  rintro ⟨c, h⟩
  refine ((hasSum_iff_tendsto_nat_of_nonneg (fun h => ?_) c).2 h).summable
  have := ln_pos h X
  split_ifs <;> positivity

/-- **Remark**: the divergence of the weights has probability 0 or 1. -/
theorem rich_zero_one (g : Gd ξ) : (∀ᵐ x ∂ξ, Rich x) ∨ ∀ᵐ x ∂ξ, ¬ Rich x := by
  refine g.2.toPreErgodic.ae_mem_or_ae_notMem (null_Rich g.1) ?_
  filter_upwards [ae_Xs g.1, ae_deep g.1] with x X d
  exact Rich_shift X d

/-- **Remark**: Theorem 2 for a single law, without (Σ). -/
theorem two_single (hr : Reach) (g : Gd ξ) (h : ∀ᵐ x ∂ξ, Rich x) : ∃ Rs ∈ residual R, ∀ v ∈ Rs, Shows v ξ := by
  obtain ⟨Rs, m, H⟩ := generic hr {ξ} fun η (e : η = ξ) => by rw [e]; exact ⟨g, h⟩
  exact ⟨Rs, m, fun v hv => H v hv ξ rfl⟩

/-- **Remark**: under (Reach) and (FR) every biased ergodic law has finite weights above almost every site. -/
theorem biased_finite (hr : Reach) (hf : FR) (g : Gd ξ) (hb : freq ξ ≠ 1 / 2) :
    ∀ᵐ x ∂ξ, Summable fun h => if DD^[h] x 0 = true then (DZ.Ray.lm h : ℝ) / ln h x else 0 := by
  rcases rich_zero_one g with h | h
  · obtain ⟨Rs, m, H⟩ := two_single hr g h
    obtain ⟨v, hv⟩ := (dense_of_mem_residual m).nonempty
    exact absurd ((H v hv).freq hf) hb
  · exact h.mono fun x hx => not_not.1 hx

/-! ### (Σ) between bounded ratios and equal rates -/

/-- (Σ) holds if M_h/m_h is bounded. -/
theorem sig_of_bounded (h : DZ.Ray.BR) : Sig := by
  obtain ⟨C, hC⟩ := h
  intro s
  have p1 (n : ℕ) : (0 : ℝ) < DZ.Ray.lm n := by exact_mod_cast DZ.Ray.one_le_lm n
  have p2 (n : ℕ) : (0 : ℝ) < DZ.Ray.lp n := by exact_mod_cast DZ.Ray.one_le_lp n
  have c : 0 < C := pos_of_mul_pos_left ((p2 0).trans_le (hC 0)) (p1 0).le
  have := ge_of_tendsto s.tendsto_atTop_zero (b := 1 / C) (Eventually.of_forall fun n => by
    rw [div_le_div_iff₀ c (p2 n), one_mul, mul_comm]; exact hC n)
  exact absurd this (not_le.2 (by positivity))

/-- (Σ) implies equal rates. -/
theorem rates_of_sig (h : Sig) : DZ.Ray.lamM = DZ.Ray.lamP := by
  by_contra ne
  have b := DZ.Ray.rate_bounds
  have lt : DZ.Ray.lamM < DZ.Ray.lamP := lt_of_le_of_ne (b.2.1.trans b.2.2.1) ne
  have p := lamP_pos
  have q := lamM_pos
  refine h (Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_geometric_of_lt_one (div_nonneg q.le p.le) ((div_lt_one p).2 lt)).mul_left 3))
  rw [div_pow, ← mul_div_assoc]
  exact div_le_div₀ (by positivity) (DZ.Ray.lm_le_pow n) (by positivity) (DZ.Ray.lamP_pow_le n)

/-- **Theorem 6**, the consequence for an ergodic Palm-fixed law. -/
theorem six_dates_ergodic (h : Ergodic (zsh 1) nu) :
    ∀ᵐ v ∂DZ.Ray.nm, ∃ Z : Set ℕ, Thin Z ∧ Bal (atTop ⊓ 𝓟 Zᶜ) v := six_dates (Ui_of_ergodic h)

end Kol.Tow
