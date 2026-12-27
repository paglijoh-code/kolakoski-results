/-
dekking-zero-one, §4.2: the variational formula (4.2), and growth of margins along paths.
-/
import KolakoskiCore.DZRow

/-!
* `bU U n = min_t #{j < n : U is a factor of W_j(t)}`, `dU U = lim bU U n / n`.
* `tendsto_bU`: the limit exists and is the supremum over `n ≥ 2`.
* `bU_le`: `bU U n ≤ n · ρ{U ∈ L(Y)}` for every stationary `ρ`.
* `exists_stat_dU`: some stationary law has `ρ{U ∈ L(Y)} = d(U)`.
* `variational`: (4.2).
* `margin`: a path through an interior site has margins growing uniformly.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology

variable {B : Base}

/-! ### Definitions and superadditivity -/

open Classical in
/-- `#{0 ≤ j < n : U is a factor of W_j(t)}`. -/
noncomputable def oc (U : List Bool) (t : ℕ → Bool) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun j => U <:+: Wt t j).card

/-- `b_U(n)`. -/
noncomputable def bU (U : List Bool) (n : ℕ) : ℕ := sInf (Set.range fun t => oc U t n)

/-- `d(U) = lim_n b_U(n)/n`. -/
noncomputable def dU (U : List Bool) : ℝ := limUnder atTop fun n : ℕ => (bU U n : ℝ) / n

lemma oc_le (U : List Bool) (t : ℕ → Bool) (n : ℕ) : oc U t n ≤ n := by
  classical
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma bU_le_oc (U : List Bool) (t : ℕ → Bool) (n : ℕ) : bU U n ≤ oc U t n :=
  Nat.sInf_le (Set.mem_range_self t)

lemma exists_bU (U : List Bool) (n : ℕ) : ∃ t, oc U t n = bU U n :=
  Nat.sInf_mem (Set.range_nonempty fun t => oc U t n)

lemma le_bU {U : List Bool} {n k : ℕ} (h : ∀ t, k ≤ oc U t n) : k ≤ bU U n := by
  obtain ⟨t, ht⟩ := exists_bU U n; exact ht ▸ h t

lemma bU_le_n (U : List Bool) (n : ℕ) : bU U n ≤ n := (bU_le_oc U (fun _ => true) n).trans (oc_le _ _ _)

lemma exists_two_row (t : ℕ → Bool) {n : ℕ} (hn : 2 ≤ n) : ∃ e : ℕ, (Wt t n)[e]? = some true := by
  obtain ⟨_, i, hi, -⟩ := Sc_ne t 0 n
  obtain ⟨y, hy, -⟩ := two_near t hn (hi.lt n le_rfl)
  exact ⟨y, hy⟩

lemma oc_add (U : List Bool) {t s : ℕ → Bool} {n : ℕ} (h : ∀ j, Wt s j <:+: Wt t (n + j)) (m : ℕ) :
    oc U t n + oc U s m ≤ oc U t (n + m) := by
  classical
  simp only [oc, Finset.card_filter]
  rw [Finset.sum_range_add]
  refine Nat.add_le_add_left (Finset.sum_le_sum fun j _ => ?_) _
  by_cases h' : U <:+: Wt s j
  · rw [ite_eq_left h', ite_eq_left (h'.trans (h j))]
  · rw [ite_eq_right h']; exact Nat.zero_le _

lemma bU_add (U : List Bool) {n : ℕ} (hn : 2 ≤ n) (m : ℕ) : bU U n + bU U m ≤ bU U (n + m) := by
  refine le_bU fun t => ?_
  obtain ⟨e, he⟩ := exists_two_row t hn
  obtain ⟨s, x, -, -, hW⟩ := restart t n he
  exact (Nat.add_le_add (bU_le_oc U t n) (bU_le_oc U s m)).trans
    (oc_add U (fun j => by obtain ⟨y, hy⟩ := hW j; exact ⟨_, _, hy.symm⟩) m)

lemma tendsto_bU' (U : List Bool) : Tendsto (fun n => (bU U n : ℝ) / n) atTop
    (𝓝 (⨆ H : {H : ℕ // 2 ≤ H}, (bU U H : ℝ) / H)) :=
  fekete (bU_le_n U) fun _ m hn _ => bU_add U hn m

/-- The limit defining `d(U)` exists, and is a supremum. -/
theorem tendsto_bU (U : List Bool) : Tendsto (fun n => (bU U n : ℝ) / n) atTop (𝓝 (dU U)) ∧
    dU U = ⨆ H : {H : ℕ // 2 ≤ H}, (bU U H : ℝ) / H := by
  have h : dU U = _ := (tendsto_bU' U).limUnder_eq
  exact ⟨h ▸ tendsto_bU' U, h⟩

lemma dU_nonneg (U : List Bool) : 0 ≤ dU U := ge_of_tendsto' (tendsto_bU U).1 fun _ => by positivity
lemma dU_le_one (U : List Bool) : dU U ≤ 1 := le_of_tendsto' (tendsto_bU U).1 fun n =>
  div_le_one_of_le₀ (by exact_mod_cast bU_le_n U n) (by positivity)

lemma dU_mono {U V : List Bool} (h : U <:+: V) : dU V ≤ dU U := by
  classical
  refine le_of_tendsto_of_tendsto' (tendsto_bU V).1 (tendsto_bU U).1 fun n => ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : bU V n ≤ bU U n := le_bU fun t => (bU_le_oc V t n).trans
    (Finset.card_le_card (Finset.monotone_filter_right _ fun j _ hj => h.trans hj))
  exact_mod_cast this

/-! ### The upper bound -/

lemma Wt_congr {t t' : ℕ → Bool} {n : ℕ} (h : ∀ j < n, t j = t' j) : Wt t n = Wt t' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Wt, Wt, h n (by omega), ih fun j hj => h j (by omega)]

/-- Every finite stationary segment of subshifts contains the rows of a string. -/
lemma rows_in (n : ℕ) (Y : Sh B) : ∃ t, ∀ j ≤ n, Wt t j ∈ Lg (T^[n - j] Y).1 := by
  induction n generalizing Y with
  | zero =>
    refine ⟨fun _ => true, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    obtain ⟨z, hz⟩ := Y.2.ne
    have hT := Y.2.noTri z hz 0
    obtain ⟨a, ha⟩ : ∃ a : ℤ, z a = true := by
      by_contra hc; push Not at hc; simp only [ne_eq, Bool.not_eq_true] at hc
      simp [hc] at hT
    exact ⟨z, hz, a, by simp [Wt, wd_one, ha]⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih (T Y)
    have h1 := ht n le_rfl
    rw [Nat.sub_self] at h1
    obtain ⟨c, hc⟩ := E_mem_of_T h1
    refine ⟨Function.update t n c, fun j hj => ?_⟩
    have e : ∀ j ≤ n, Wt (Function.update t n c) j = Wt t j := fun j hj =>
      Wt_congr fun i hi => Function.update_of_ne (by omega) _ _
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with h | rfl
    · rw [e j (by omega), show n + 1 - j = (n - j) + 1 by omega, Function.iterate_succ_apply]
      exact ht j (by omega)
    · rw [Nat.sub_self, Wt, e n le_rfl, Function.update_self]; exact hc

/-- `b_U(n) ≤ n ρ{U ∈ L(Y)}` for stationary `ρ`. -/
theorem bU_le (U : List Bool) (n : ℕ) {ρ : Measure (Sh B)} (hρ : Stat ρ) :
    (bU U n : ℝ) ≤ n * ρ.real {Y | U ∈ Lg Y.1} := by
  classical
  have := hρ.1
  let A : Set (Sh B) := {Y | U ∈ Lg Y.1}
  have hA : MeasurableSet A := (isClopen_occ U).isOpen.measurableSet
  have h1 : ∀ Y : Sh B, (bU U n : ℝ) ≤ ∑ k ∈ Finset.range n, (T^[k] ⁻¹' A).indicator 1 Y := by
    intro Y
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using bU_le_n U 0
    obtain ⟨t, ht⟩ := rows_in (n - 1) Y
    have h2 : (bU U n : ℝ) ≤ oc U t n := by exact_mod_cast bU_le_oc U t n
    refine h2.trans ?_
    rw [oc, Finset.card_filter, ← Finset.sum_range_reflect]
    push_cast
    refine Finset.sum_le_sum fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    split_ifs with h
    · rw [Set.indicator_of_mem]; · simp
      have := ht (n - 1 - j) (by omega)
      rw [show n - 1 - (n - 1 - j) = j by omega] at this
      exact Lg_infix h this
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hm : ∀ k, MeasurableSet (T^[k] ⁻¹' A) := fun k => (hρ.2.iterate k).measurable hA
  have hi : ∀ k, Integrable ((T^[k] ⁻¹' A).indicator (1 : Sh B → ℝ)) ρ := fun k =>
    (integrable_const (1 : ℝ)).indicator (hm k)
  have h2 := integral_mono (integrable_const (bU U n : ℝ)) (integrable_finsetSum _ fun k _ => hi k)
    (μ := ρ) h1
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ fun k _ => hi k] at h2
  refine h2.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun k _ => (integral_indicator_one (hm k)).trans
    (congrArg ENNReal.toReal ((hρ.2.iterate k).measure_preimage hA.nullMeasurableSet)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rfl

/-! ### Growth of margins -/

lemma Ps_add_three {w : List Bool} {a : ℕ} (h : a + 2 < w.length)
    (hw : w[a]? = some false → w[a + 1]? = some false → w[a + 2]? = some true) :
    Ps w a + 4 ≤ Ps w (a + 3) := by
  rw [Ps_succ (i := a + 2) (by omega), Ps_succ (i := a + 1) (by omega), Ps_succ (i := a) (by omega)]
  rw [getElem?_eq_getElem (by omega), getElem?_eq_getElem (by omega),
    getElem?_eq_getElem (by omega)] at hw
  revert hw
  cases w[a] <;> cases w[a + 1] <;> cases w[a + 2] <;> simp [val]

lemma Ps_grow (b : Bool) (w : List Bool) (m : ℕ) : ∀ a, a + m ≤ (E b w).length →
    Ps (E b w) a + (m + m / 3) ≤ Ps (E b w) (a + m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a ha
    rcases lt_or_ge m 3 with h | h
    · rw [Nat.div_eq_of_lt h]
      clear ih h
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 := ih (by omega)
        rw [← add_assoc a, Ps_succ (by omega)]
        have := val_pos ((E b w)[a + m]'(by omega)); omega
    · have h1 := ih (m - 3) (by omega) (a + 3) (by omega)
      have h2 := Ps_add_three (w := E b w) (a := a) (by omega) (noThree_E b w a (by omega))
      rw [show a + 3 + (m - 3) = a + m by omega] at h1
      omega

/-- The lower bound for the margins: `3, 4, 5, 6, 8, …`. -/
def mg : ℕ → ℕ
  | 0 => 3
  | k + 1 => mg k + mg k / 3

lemma mg_ge (k : ℕ) : k + 3 ≤ mg k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [mg]; omega

/-- A path through a site with margins `≥ 3` at level `d ≥ 1` has margins `≥ mg k` at level
`d + k`. -/
lemma margin {t : ℕ → Bool} {n d : ℕ} {i : ℕ → ℕ} (hi : IsPt t n i) (hd : 1 ≤ d)
    (h1 : 3 ≤ i d) (h2 : i d + 3 < (Wt t d).length) (k : ℕ) (hk : d + k ≤ n) :
    mg k ≤ i (d + k) ∧ i (d + k) + mg k < (Wt t (d + k)).length := by
  induction k with
  | zero => exact ⟨h1, h2⟩
  | succ k ih =>
    obtain ⟨a1, a2⟩ := ih (by omega)
    obtain ⟨b1, b2⟩ := hi.2 (d + k) (by omega)
    have hW : Wt t (d + k) = E (t (d + k - 1)) (Wt t (d + k - 1)) := by
      obtain ⟨m, hm⟩ : ∃ m, d + k = m + 1 := ⟨d + k - 1, by omega⟩
      rw [hm]; rfl
    have c1 := Ps_grow (t (d + k - 1)) (Wt t (d + k - 1)) (mg k) (i (d + k) - mg k)
      (by rw [← hW]; omega)
    have c2 := Ps_grow (t (d + k - 1)) (Wt t (d + k - 1)) (mg k) (i (d + k) + 1)
      (by rw [← hW]; omega)
    rw [← hW] at c1 c2
    rw [Nat.sub_add_cancel a1] at c1
    have c3 := Ps_mono (Wt t (d + k)) (show i (d + k) + 1 + mg k ≤ (Wt t (d + k)).length by omega)
    rw [← add_assoc d k 1, mg]
    refine ⟨by omega, ?_⟩
    rw [Wt, len_E]; omega

lemma seven : ∀ a b c d e f g : Bool, 7 ≤ (E g (E f (E e (E d (E c (E b (E a [true]))))))).length := by
  decide +kernel

/-- Site `3` of `W₇` has margins `≥ 3`. -/
lemma len7 (t : ℕ → Bool) : 3 + 3 < (Wt t 7).length := by
  have := seven (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  simp only [Wt]; omega

/-- A path can be continued for ever. -/
lemma IsPt.extend {t : ℕ → Bool} {n : ℕ} {i : ℕ → ℕ} (hi : IsPt t n i) :
    ∃ i', (∀ j ≤ n, i' j = i j) ∧ ∀ m, IsPt t m i' := by
  let g : ℕ → ℕ := fun k => Nat.rec (i n) (fun k x => Ps (Wt t (n + k)) x) k
  let i' : ℕ → ℕ := fun j => if j ≤ n then i j else g (j - n)
  have e1 : ∀ j ≤ n, i' j = i j := fun j hj => ite_eq_left hj
  have e2 : ∀ k, i' (n + k) = g k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact e1 n le_rfl
    · simp only [i']; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  refine ⟨i', e1, fun m => ?_⟩
  induction m with
  | zero => exact ⟨(e1 0 (by omega)).trans hi.1, by simp⟩
  | succ m ih =>
    refine ⟨ih.1, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · exact ih.2 j h
    rcases lt_or_ge j n with h | h
    · rw [e1 j h.le, e1 (j + 1) h]; exact hi.2 j h
    · have hl := ih.lt j le_rfl
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have : i' (n + k + 1) = Ps (Wt t (n + k)) (i' (n + k)) := by
        rw [add_assoc, e2, e2]
      rw [this, Ps_succ hl]
      have := val_pos ((Wt t (n + k))[i' (n + k)]); omega

/-- A path through site `3` of `W₇`. -/
lemma exists_central (t : ℕ → Bool) : ∃ i, i 7 = 3 ∧ ∀ n, IsPt t n i := by
  obtain ⟨i, hi, h3⟩ := exists_path_to t 7 (x := 3) (by have := len7 t; omega)
  obtain ⟨i', h1, h2⟩ := hi.extend
  exact ⟨i', by rw [h1 7 le_rfl, h3], h2⟩

/-! ### The lower bound -/

lemma infix_of_window {y : ℤ → Bool} {U W : List Bool} (hW : wd y 0 W.length = W) {c L : ℕ}
    (h1 : L ≤ c) (h2 : c + L < W.length) (h : U <:+: Bl L (zsh c y)) : U <:+: W := by
  refine h.trans ?_
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt h2
  refine ⟨wd y 0 a, wd y (a + (2 * L + 1) : ℕ) b, ?_⟩
  conv_rhs => rw [← hW, show W.length = a + (2 * L + 1) + b by omega, wd_add _ _ (a + (2 * L + 1)) b,
    wd_add _ _ a (2 * L + 1)]
  rw [Bl, wd_zsh]
  rw [show (0 : ℤ) + (a : ℕ) = -(L : ℤ) + ((L + a : ℕ) : ℤ) by push_cast; ring, zero_add]

/-- Some `Δ`-invariant law has `λ{U ∈ L(O(x))} ≤ d(U)`. -/
theorem exists_inv_le (U : List Bool) :
    ∃ lam : Measure BX.Z, IsProbabilityMeasure lam ∧ MeasurePreserving DZ1 lam lam ∧
      lam.real {x | U ∈ Lg (Ob x).1} ≤ dU U := by
  classical
  obtain ⟨z0, hz0, h00⟩ := exists_two (Y := full BX)
  choose t ht using fun n => exists_bU U n
  choose x hx0 hx using fun n => exists_em (t n) hz0 h00
  choose i hi3 hi using fun n => exists_central (t n)
  let z : ℕ → ℕ → BX.Z := fun n j => ⟨zsh (i n j) (x n j), zsh_mem_Xs ((hx n).mem_Xs j) _⟩
  have hd : ∀ n j, DZ1 (z n (j + 1)) = z n j := fun n j =>
    Subtype.ext ((hx n).DD (hi n (j + 1)) (Nat.lt_succ_self j))
  have hit : ∀ n k j, DZ1^[k] (z n (j + k)) = z n j := by
    intro n k
    induction k with
    | zero => intro j; rfl
    | succ k ih => intro j; rw [Function.iterate_succ_apply, ← add_assoc, hd, ih]
  have hc : Continuous (DZ1 : BX.Z → BX.Z) :=
    continuous_DZ1
  have : CompactSpace BX.Z := isCompact_iff_compactSpace.1 BX.closed.isCompact
  obtain ⟨lam, V, hV, hinv, hlim⟩ := exists_invariant_limit hc (fun n => z n (n - 1)) tendsto_id
  let A : ℕ → Set BX.Z := fun L => {y | U <:+: Bl L y.1}
  have hA : ∀ L, IsClopen (A L) := fun L =>
    (isClosed_wd (-L) (2 * L + 1) fun w => U <:+: w).preimage continuous_subtype_val
  -- the empirical averages count occurrences
  have h1 : ∀ L, (lam : Measure BX.Z).real (A L) ≤ dU U := by
    intro L
    have h2 := tendsto_birkhoffAverage_indicator hlim (hA L)
    have h3 : Tendsto (fun n : ℕ => (bU U n : ℝ) / n + (L + 8 : ℝ) / n) V (𝓝 (dU U)) := by
      have := ((tendsto_bU U).1.add (tendsto_const_div_atTop_nhds_zero_nat (L + 8 : ℝ))).mono_left hV
      rwa [add_zero] at this
    refine le_of_tendsto_of_tendsto' h2 h3 fun n => ?_
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, id_eq]
    rw [← add_div, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_range_reflect]
    have h4 : ∀ j ∈ Finset.range n, (A L).indicator (1 : BX.Z → ℝ)
        (DZ1^[n - 1 - j] (z n (n - 1))) ≤ (if U <:+: Wt (t n) j then 1 else 0) +
          if j < L + 8 then 1 else 0 := by
      intro j hj
      have hj := Finset.mem_range.1 hj
      have e := hit n (n - 1 - j) j
      rw [show j + (n - 1 - j) = n - 1 by omega] at e
      rw [e]
      by_cases hm : z n j ∈ A L
      · rw [Set.indicator_of_mem hm]
        by_cases hjL : j < L + 8
        · rw [ite_eq_left hjL]; split_ifs <;> simp
        · have hmg := margin (hi n j) (d := 7) (by norm_num) (hi3 n).ge
            (by rw [hi3]; exact len7 _) (j - 7) (by omega)
          rw [show 7 + (j - 7) = j by omega] at hmg
          have := mg_ge (j - 7)
          have hU : U <:+: Wt (t n) j :=
            infix_of_window ((hx n).wd j) (c := i n j) (L := L) (by omega) (by omega) hm
          rw [ite_eq_left hU]; simp [hjL]
      · rw [Set.indicator_of_notMem hm]; positivity
    refine (Finset.sum_le_sum h4).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have := ht n
      rw [oc, Finset.card_filter] at this
      rw [← this]; push_cast; exact le_rfl
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : ((Finset.range n).filter fun j => j < L + 8).card ≤ L + 8 :=
        (Finset.card_le_card fun j hj => Finset.mem_range.2 (Finset.mem_filter.1 hj).2).trans
          (Finset.card_range _).le
      exact_mod_cast this
  refine ⟨lam, inferInstance, hinv, ?_⟩
  · change (lam : Measure BX.Z).real (Ob ⁻¹' {Y : Sh BX | U ∈ Lg Y.1}) ≤ _
    have hmono : Monotone A := fun L L' h y hy => List.IsInfix.trans hy (Bl_infix h _)
    have hun : (Ob ⁻¹' {Y : Sh BX | U ∈ Lg Y.1}) ⊆ ⋃ L, A L := by
      intro y hy
      obtain ⟨a, ha⟩ := mem_Lg_Ob.1 hy
      refine Set.mem_iUnion.2 ⟨a.natAbs + U.length, ?_⟩
      change U <:+: Bl _ _
      have h1 : (a.natAbs : ℤ) ≥ a ∧ (a.natAbs : ℤ) ≥ -a := by omega
      obtain ⟨p, hp⟩ : ∃ p : ℕ, a = -((a.natAbs + U.length : ℕ) : ℤ) + p :=
        ⟨(a + (a.natAbs + U.length : ℕ)).toNat, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 * (a.natAbs + U.length) + 1 = p + U.length + q :=
        ⟨2 * (a.natAbs + U.length) + 1 - (p + U.length), by omega⟩
      rw [Bl, hq, wd_add _ _ (p + U.length) q, wd_add _ _ p U.length, ← hp, ha]
      exact ⟨_, _, rfl⟩
    have h5 := tendsto_measure_iUnion_atTop (μ := (lam : Measure BX.Z)) hmono
    have h6 : (lam : Measure BX.Z) (⋃ L, A L) ≤ ENNReal.ofReal (dU U) :=
      le_of_tendsto' h5 fun L => by
        change (lam : Measure BX.Z) (A L) ≤ _
        rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (h1 L)
    exact ENNReal.toReal_le_of_le_ofReal (dU_nonneg U) ((measure_mono hun).trans h6)

/-- The orbit-closure law of a `Δ`-invariant law is stationary. -/
lemma stat_map_Ob {lam : Measure B.Z} (h1 : IsProbabilityMeasure lam)
    (h2 : MeasurePreserving DZ1 lam lam) : Stat (lam.map Ob) := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_Ob.aemeasurable).2 inferInstance,
    continuous_T.measurable, ?_⟩
  rw [Measure.map_map continuous_T.measurable measurable_Ob]
  have : (T ∘ Ob : B.Z → Sh B) = Ob ∘ DZ1 := by funext p; exact (Ob_DZ1 p).symm
  rw [this, ← Measure.map_map measurable_Ob h2.measurable, h2.map_eq]

/-- Some stationary law has `ρ{U ∈ L(Y)} ≤ d(U)`. -/
theorem exists_stat_le (U : List Bool) :
    ∃ ρ : Measure (Sh BX), Stat ρ ∧ ρ.real {Y | U ∈ Lg Y.1} ≤ dU U := by
  obtain ⟨lam, h1, h2, h3⟩ := exists_inv_le U
  refine ⟨_, stat_map_Ob h1 h2, ?_⟩
  rwa [map_measureReal_apply measurable_Ob (isClopen_occ U).isOpen.measurableSet]

lemma dU_le {U : List Bool} {ρ : Measure (Sh B)} (hρ : Stat ρ) :
    dU U ≤ ρ.real {Y | U ∈ Lg Y.1} := by
  refine le_of_tendsto (tendsto_bU U).1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ this, mul_comm]; exact bU_le U n hρ

/-- **(4.2)**: `d(U) = lim b_U(n)/n = sup_{n ≥ 2} b_U(n)/n = min_ρ ρ{U ∈ L(Y)}`. -/
theorem variational (U : List Bool) :
    Tendsto (fun n => (bU U n : ℝ) / n) atTop (𝓝 (dU U)) ∧
    dU U = (⨆ H : {H : ℕ // 2 ≤ H}, (bU U H : ℝ) / H) ∧
    IsLeast {p | ∃ ρ : Measure (Sh BX), Stat ρ ∧ p = ρ.real {Y | U ∈ Lg Y.1}} (dU U) := by
  refine ⟨(tendsto_bU U).1, (tendsto_bU U).2, ?_, ?_⟩
  · obtain ⟨ρ, h1, h2⟩ := exists_stat_le U
    exact ⟨ρ, h1, le_antisymm (dU_le h1) h2⟩
  · rintro _ ⟨ρ, h, rfl⟩; exact dU_le h

end DZ
end Kol
