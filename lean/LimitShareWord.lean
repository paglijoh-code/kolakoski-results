import LimitShareThm
import ImWord
import KolakoskiCore.Kseq

/-!
# Words that read themselves, and the Kolakoski word

The theorem on prefix means for every word over finitely many positive integers that equals its own run lengths, and
for the Kolakoski word in terms of the share of its 2s. Then Hammam's condition on the 2s at even places.
-/

namespace Kol.Ls

open Filter Topology Steps Finset

variable {w : ℕ → ℕ} {b : ℕ}

/-- The sums of a word with letters between 1 and `b`. -/
lemma steps_psum (h1 : ∀ i, 0 < w i) (h2 : ∀ i, w i ≤ b) : Steps (Im.psum w) b where
  zero := Im.psum_zero
  lo n := by have := h1 n; rw [Im.psum_succ]; omega
  hi n := by have := h2 n; rw [Im.psum_succ]; omega

/-- Any `b + 1` successive letters of a self-reader with letters at most `b` contain a letter that is at least 2. -/
lemma exists_two (hw : Im.SelfReader w) (hb : ∀ i, w i ≤ b) (i : ℕ) : ∃ j, i ≤ j ∧ j ≤ i + b ∧ 2 ≤ w j := by
  by_contra hn
  push Not at hn
  obtain ⟨x, h1, h2⟩ := Im.exists_run hw.1 i
  have h3 := Im.psum_succ (w := w) x
  have h4 := hb x
  have a1 := hn i le_rfl (by omega)
  have a2 := hn (Im.psum w (x + 1)) (by omega) (by omega)
  have a3 := hw.2.1 x i h1 h2
  have a4 := hw.1 i
  have a5 := hw.1 (Im.psum w (x + 1))
  exact hw.2.2 x (by omega)

/-- Growth of a self-reader with letters at most `b`. -/
theorem self_growth (hw : Im.SelfReader w) (hb : ∀ i, w i ≤ b) (N : ℕ) : N + N / (b + 1) ≤ Im.psum w N := by
  have S := steps_psum hw.1 hb
  have more : ∀ m d, Im.psum w m + d ≤ Im.psum w (m + d) := by
    intro m d
    induction d with
    | zero => simp
    | succ d ih => have := S.lo (m + d); rw [← add_assoc, ← add_assoc]; omega
  have key : ∀ q, q * (b + 1) + q ≤ Im.psum w (q * (b + 1)) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      obtain ⟨j, h1, h2, h3⟩ := exists_two hw hb (q * (b + 1))
      have h4 := more (q * (b + 1)) (j - q * (b + 1))
      have h5 := Im.psum_succ (w := w) j
      have h6 := more (j + 1) (q * (b + 1) + b - j)
      rw [show q * (b + 1) + (j - q * (b + 1)) = j by omega] at h4
      rw [show j + 1 + (q * (b + 1) + b - j) = (q + 1) * (b + 1) by rw [add_mul]; omega] at h6
      rw [add_mul] at h6 ⊢
      omega
  have h1 := key (N / (b + 1))
  have h2 := more (N / (b + 1) * (b + 1)) (N % (b + 1))
  have h3 := Nat.div_add_mod' N (b + 1)
  rw [h3] at h2
  omega

/-- A self-reader over a finite alphabet satisfies all hypotheses. -/
theorem self_reader (hw : Im.SelfReader w) (hf : (Set.range w).Finite) :
    ∃ b s, Steps (Im.psum w) b ∧ s < Im.psum w s ∧ ∀ N, N + N / (b + 1) ≤ Im.psum w N := by
  obtain ⟨b, hb⟩ := hf.bddAbove
  have hb' : ∀ i, w i ≤ b := fun i => hb (Set.mem_range_self i)
  refine ⟨b, b + 1, steps_psum hw.1 hb', ?_, self_growth hw hb'⟩
  have := self_growth hw hb' (b + 1)
  rw [Nat.div_self (Nat.succ_pos b)] at this
  omega

/-- **Theorem 1** for every self-reader over a finite alphabet, from any place `s` with `s < P s`. -/
theorem self_reader_iff (hw : Im.SelfReader w) (hf : (Set.range w).Finite) {s : ℕ} (hs : s < Im.psum w s) :
    (∃ β, Tendsto (M (Im.psum w)) atTop (𝓝 β)) ↔ ND (Im.psum w) ∧ CV (Im.psum w) s := by
  obtain ⟨b, _, S, _⟩ := self_reader hw hf
  exact S.converges_iff hs

/-! ### The Kolakoski word -/

/-- The Kolakoski word with letters 1 and 2. -/
def wK (i : ℕ) : ℕ := val (k i)

lemma psum_wK : Im.psum wK = P := by
  funext x
  induction x with
  | zero => rw [Im.psum_zero, P_zero]
  | succ x ih => rw [Im.psum_succ, P_succ, ih]; rfl

theorem selfReader_K : Im.SelfReader wK := by
  have bodd_ne : ∀ x : ℕ, val (x + 1).bodd ≠ val x.bodd := fun x => by
    rw [Nat.bodd_succ]; cases x.bodd <;> decide
  refine ⟨fun i => val_pos _, fun x i h1 h2 => ?_, fun x => ?_⟩
  · rw [psum_wK] at h1 h2 ⊢
    rw [P_succ] at h2
    unfold wK
    cases hk : k x with
    | false =>
      rw [hk] at h2
      have h3 : val false = 1 := rfl
      rw [show i = P x by omega]
    | true =>
      rw [hk] at h2
      have h3 : val true = 2 := rfl
      have : i = P x ∨ i = P x + 1 := by omega
      rcases this with rfl | rfl
      · rfl
      · rw [k_P_succ hk, k_P]
  · rw [psum_wK]; unfold wK; rw [k_P, k_P]; exact bodd_ne x

lemma val_le_two (x : Bool) : val x ≤ 2 := by cases x <;> decide

/-- (S): the steps of `P` are 1 and 2. -/
theorem steps_K : Steps P 2 := psum_wK ▸ steps_psum selfReader_K.1 fun _ => val_le_two _

/-- (G): `P N ≥ (4/3) N - 1`. -/
theorem growth_K (N : ℕ) : 4 / 3 * (N : ℝ) - 1 ≤ P N := by
  have h := self_growth selfReader_K (b := 2) (fun _ => val_le_two _) N
  rw [psum_wK] at h
  have h2 : 4 * N ≤ 3 * P N + 3 := by omega
  have h3 : 4 * (N : ℝ) ≤ 3 * P N + 3 := by exact_mod_cast h2
  linarith

theorem two_lt : 2 < P 2 := by decide +kernel

/-- `2, 3, 5, 7, 10`. -/
theorem first_values : P 2 = 3 ∧ P 3 = 5 ∧ P 5 = 7 ∧ P 7 = 10 := by decide +kernel

/-- The number of 2s among the first `N` letters. -/
def twos (N : ℕ) : ℕ := ((range N).filter fun i => k i = true).card

lemma twos_succ (N : ℕ) : twos (N + 1) = twos N + if k N = true then 1 else 0 := by
  rw [twos, twos, range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- There are `P N - N` letters 2 among the first `N`. -/
theorem P_eq (N : ℕ) : P N = N + twos N := by
  induction N with
  | zero => rw [P_zero]; rfl
  | succ N ih =>
    rw [P_succ, twos_succ, ih]
    cases k N <;> simp [val] <;> omega

lemma share_eq {N : ℕ} (hN : 0 < N) : (twos N : ℝ) / N = M P N - 1 := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [M, P_eq]; push_cast; field_simp; ring

/-- The 2s have the share `ρ` if and only if the means tend to `1 + ρ`. -/
theorem share_iff_mean (ρ : ℝ) : Tendsto (fun N => (twos N : ℝ) / N) atTop (𝓝 ρ) ↔ Tendsto (M P) atTop (𝓝 (1 + ρ)) := by
  constructor
  · intro h
    refine (h.const_add 1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [share_eq hN]; ring
  · intro h
    have h1 := h.sub_const 1
    rw [add_sub_cancel_left] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [share_eq hN]

/-- The value 1/2 of the share is the value 3/2 of the mean. -/
theorem half_iff : Tendsto (fun N => (twos N : ℝ) / N) atTop (𝓝 (1 / 2)) ↔ Tendsto (M P) atTop (𝓝 (3 / 2)) := by
  rw [share_iff_mean]; norm_num

lemma share_iff : (∃ ρ, Tendsto (fun N => (twos N : ℝ) / N) atTop (𝓝 ρ)) ↔ ∃ β, Tendsto (M P) atTop (𝓝 β) :=
  ⟨fun ⟨ρ, h⟩ => ⟨1 + ρ, (share_iff_mean ρ).1 h⟩, fun ⟨β, h⟩ => ⟨β - 1, (share_iff_mean _).2 (by rwa [add_sub_cancel])⟩⟩

/-- **Theorem 1**: the 2s of K have a limit share if and only if (ND) and (CV) hold. -/
theorem theorem_1 : (∃ ρ, Tendsto (fun N => (twos N : ℝ) / N) atTop (𝓝 ρ)) ↔ ND P ∧ CV P 2 :=
  share_iff.trans (steps_K.converges_iff two_lt)

/-- **Theorem 1 (a)**, with (ND) or (NR). -/
theorem theorem_1a (H : ND P ∨ NR P) {β : ℝ}
    (h : Tendsto (fun j => ((P^[j + 1] 2 : ℕ) : ℝ) / (P^[j] 2 : ℕ)) atTop (𝓝 β)) :
    Tendsto (M P) atTop (𝓝 β) ∧ Tendsto (fun N => (twos N : ℝ) / N) atTop (𝓝 (β - 1)) := by
  have := steps_K.case_a two_lt H h
  exact ⟨this, (share_iff_mean _).2 (by rwa [add_sub_cancel])⟩

/-- **Theorem 1 (b)**, with (ND) or (NR). -/
theorem theorem_1b (H : ND P ∨ NR P)
    (hlt : liminf (fun j => ((P^[j + 1] 2 : ℕ) : ℝ) / (P^[j] 2 : ℕ)) atTop <
      limsup (fun j => ((P^[j + 1] 2 : ℕ) : ℝ) / (P^[j] 2 : ℕ)) atTop) :
    (∀ β, liminf (fun j => ((P^[j + 1] 2 : ℕ) : ℝ) / (P^[j] 2 : ℕ)) atTop ≤ β →
      β ≤ limsup (fun j => ((P^[j + 1] 2 : ℕ) : ℝ) / (P^[j] 2 : ℕ)) atTop →
      ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧ ∀ H : ℝ, 1 < H →
        TendstoUniformlyOn (fun k (t : ℝ) => (P ⌊t * N k⌋₊ : ℝ) / (t * N k)) (fun _ => β) atTop (Set.Icc H⁻¹ H)) ∧
    ¬ ∃ ρ, Tendsto (fun N => (twos N : ℝ) / N) atTop (𝓝 ρ) :=
  ⟨fun _ h1 h2 => steps_K.case_b two_lt H hlt h1 h2, fun h => steps_K.not_converges two_lt hlt (share_iff.1 h)⟩

/-- **Corollary 2**. -/
theorem corollary_2 (H : ND P) (hf : Summable fun j => max 0 (M P (P^[j] 2) - M P (P^[j + 1] 2))) :
    ∃ ρ, Tendsto (fun N => (twos N : ℝ) / N) atTop (𝓝 ρ) :=
  share_iff.2 (steps_K.of_summable two_lt H hf)

/-! ### Hammam's condition -/

/-- The number of 2s at even places among the first `N` places. Place `i + 1` holds the letter `k i`. -/
def evenTwos (N : ℕ) : ℕ := ((range N).filter fun i => i.bodd = true ∧ k i = true).card

lemma evenTwos_succ (N : ℕ) : evenTwos (N + 1) = evenTwos N + if N.bodd = true ∧ k N = true then 1 else 0 := by
  rw [evenTwos, evenTwos, range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- The 2s in the first `n` runs. -/
theorem twos_P (n : ℕ) : twos (P n) = n / 2 + evenTwos n := by
  induction n with
  | zero => rw [P_zero]; rfl
  | succ n ih =>
    have h2 := Nat.mod_two_of_bodd n
    have h3 : (n + 1) / 2 = n / 2 + if n.bodd = true then 1 else 0 := by
      cases hb : n.bodd with
      | false =>
        rw [hb, Bool.toNat_false] at h2
        rw [ite_eq_right Bool.false_ne_true]; omega
      | true =>
        rw [hb, Bool.toNat_true] at h2
        rw [ite_eq_left rfl]; omega
    rw [P_succ, evenTwos_succ, h3]
    cases hk : k n with
    | false =>
      rw [show val false = 1 from rfl, twos_succ, k_P, ih]
      cases n.bodd <;> simp; omega
    | true =>
      rw [show val true = 2 from rfl, ← add_assoc, twos_succ, twos_succ, k_P, k_P_succ hk, ih]
      cases n.bodd <;> simp; omega

/-- **Hammam's Proposition 5**, both directions: the 2s have the density `ρ` if and only if the 2s at even places have
the density `ρ (ρ + 1) - 1/2`. -/
theorem hammam {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : Tendsto (fun N => (twos N : ℝ) / N) atTop (𝓝 ρ) ↔
    Tendsto (fun N => (evenTwos N : ℝ) / N) atTop (𝓝 (ρ * (ρ + 1) - 1 / 2)) := by
  have half : Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat 1)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have a1 : (n : ℝ) ≤ 2 * (n / 2 : ℕ) + 1 := by exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
    have a2 : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
    rw [show ((n / 2 : ℕ) : ℝ) / n - 1 / 2 = ((n / 2 : ℕ) - n / 2) / n by field_simp, Real.norm_eq_abs, abs_div,
      abs_of_pos hn']
    refine div_le_div_of_nonneg_right ?_ hn'.le
    rw [abs_le]; constructor <;> linarith
  have tP := steps_K.strictMono.tendsto_atTop
  have key : ∀ n > 0, (twos (P n) : ℝ) / P n * (1 + twos n / n) = (n / 2 : ℕ) / n + evenTwos n / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hp : (0 : ℝ) < P n := by exact_mod_cast hn.trans_le (le_P n)
    have e : (1 : ℝ) + twos n / n = P n / n := by rw [P_eq n]; push_cast; field_simp
    rw [e, twos_P]; push_cast; field_simp
  constructor
  · intro h
    have h2 := ((h.comp tP).mul (h.const_add 1)).sub half
    rw [show ρ * (1 + ρ) - 1 / 2 = ρ * (ρ + 1) - 1 / 2 by ring] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply]
    rw [key n hn]; ring
  · intro h
    have h2 := half.add h
    rw [show (1 : ℝ) / 2 + (ρ * (ρ + 1) - 1 / 2) = ρ * (1 + ρ) by ring] at h2
    set d : ℕ → ℝ := fun n => |(twos n : ℝ) / n - ρ| with hd
    have x0 : ∀ n, (0 : ℝ) ≤ (twos n : ℝ) / n := fun n => by positivity
    have x1 : ∀ n, (twos n : ℝ) / n ≤ 1 := fun n => by
      refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast (card_filter_le _ _).trans (card_range n).le
    have dB : ∀ n, d n ≤ 1 := fun n => by
      have := x0 n; have := x1 n
      rw [hd]; simp only; rw [abs_le]; constructor <;> linarith
    have b1 : IsBoundedUnder (· ≤ ·) atTop d := isBoundedUnder_of ⟨1, dB⟩
    have b2 : IsBoundedUnder (· ≥ ·) atTop d := isBoundedUnder_of ⟨0, fun _ => abs_nonneg _⟩
    set L := limsup d atTop with hL
    have L0 : 0 ≤ L := le_limsup_of_frequently_le (Eventually.of_forall fun _ => abs_nonneg _).frequently b1
    have main : ∀ ε > 0, L ≤ ρ * (L + ε) + 2 * ε := by
      intro ε hε
      have e1 := eventually_lt_of_limsup_lt (show limsup d atTop < L + ε by linarith) b1
      have e2 := h2.eventually (Metric.ball_mem_nhds _ hε)
      obtain ⟨A, hA⟩ := eventually_atTop.1 (e1.and (e2.and (eventually_gt_atTop 0)))
      obtain ⟨B, hB⟩ := exists_nat_gt (2 / ε)
      refine limsup_le_of_le b2.isCoboundedUnder_le (eventually_atTop.2 ⟨P A + B + 2, fun N hN => ?_⟩)
      obtain ⟨n, hn1, hn2⟩ := Im.exists_run selfReader_K.1 N
      rw [psum_wK] at hn1 hn2
      have hAn : A ≤ n := by
        by_contra hlt
        have := P_mono (show n + 1 ≤ A by omega)
        omega
      obtain ⟨c1, c2, c3⟩ := hA n hAn
      have hstep := steps_K.hi n
      have pn : B < P n := by omega
      have hp : (0 : ℝ) < P n := by exact_mod_cast (Nat.zero_le B).trans_lt pn
      -- one step
      have s1 : |(twos (P n) : ℝ) / P n - ρ| ≤ ρ * (L + ε) + ε := by
        have e := key n c3
        rw [Real.dist_eq, ← e] at c2
        set x := (twos n : ℝ) / n with hx
        set y := (twos (P n) : ℝ) / P n with hy
        have hx0 : 0 ≤ x := x0 n
        have e3 : (y - ρ) * (1 + x) = (y * (1 + x) - ρ * (1 + ρ)) + ρ * (ρ - x) := by ring
        have e4 : |y - ρ| * (1 + x) ≤ ε + ρ * (L + ε) := by
          rw [← abs_of_pos (show 0 < 1 + x by linarith), ← abs_mul, e3]
          refine (abs_add_le _ _).trans (add_le_add c2.le ?_)
          rw [abs_mul, abs_of_nonneg h0, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left c1.le h0
        have e5 : |y - ρ| * 1 ≤ |y - ρ| * (1 + x) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        linarith
      -- the place is within one of the run start
      have s2 : |(twos N : ℝ) / N - (twos (P n) : ℝ) / P n| ≤ ε := by
        have hN0 : 0 < N := by omega
        rw [share_eq hN0, share_eq (by omega), sub_sub_sub_cancel_right]
        refine (steps_K.M_near (c := 1) (by omega) hn1 (by omega)).trans ?_
        rw [div_le_iff₀ hp]
        rw [div_lt_iff₀ hε] at hB
        have : (B : ℝ) ≤ P n := by exact_mod_cast pn.le
        push_cast
        nlinarith
      have := abs_sub_le ((twos N : ℝ) / N) ((twos (P n) : ℝ) / P n) ρ
      simp only [hd]
      linarith
    have L1 : L ≤ ρ * L := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := main (ε / 3) (by positivity)
      have : ρ * (ε / 3) ≤ 1 * (ε / 3) := mul_le_mul_of_nonneg_right h1.le (by positivity)
      linarith
    have L2 : L = 0 := by nlinarith
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_abs_tendsto_zero]
    exact tendsto_of_le_liminf_of_limsup_le
      (le_liminf_of_le b1.isCoboundedUnder_ge (Eventually.of_forall fun _ => abs_nonneg _)) L2.le b1 b2

end Kol.Ls

#print axioms Kol.Ls.theorem_1
#print axioms Kol.Ls.theorem_1b
#print axioms Kol.Ls.hammam
#print axioms Kol.Ls.self_reader_iff
#print axioms Kol.Ls.growth_K
