import KolakoskiCore.TileThmCor
import KolakoskiCore.BarrierTheorem

/-!
# barrier-theorem, Lemma 1(d) and §2: `U ⇒ Z`

Published note `results/structure/barrier-theorem/NOTE.md` (kolakoski-results).

`Z` concerns words `W ∈ {1,2}^ℕ` with runs of length at most `2` whose literal run-length word
`Y = ΔW` differs from `W` on a set of density zero. Such a `W` is exactly the alternating run
expansion of `Y` from the colour `c = W₀`; we state this as
`hE : ∀ m, W[0, P m) = E c (Y[0, m))`, where `P m = Y₀ + … + Y_{m−1}`.

* `dens0_bad`: (finite form of Lemma 1(d)) for every `n`, the windows `W[i, i+n)` that are not
  finite smooth have density zero. The proof is by induction on the derivative depth: a window
  whose `(k+1)`-st derivative has a triple lies under a run block `E (Y[j, j+n))`, so either
  `Y[j, j+n)` has a defect or `W[j, j+n)` already fails at depth `k`; the map `i ↦ j` is at most
  two-to-one.
* `natExt_mem_MX_of`: every weak limit point of the empirical measures of such a word has a
  natural extension in `M(X)` with the same frequency of `2`.
* `Z_of_U` (**§2, `U ⇒ Z`**): if every `μ ∈ M(X)` has `μ[2] = ½`, then the prefix means of `W`
  tend to `3/2`.

The route through Lemma 1 is the finite one above, not the operator `A`/`D` of the note; it
proves exactly the use the note makes of Lemma 1 in §2 (part (d)).
-/

namespace Kol.BL

open Kol List MeasureTheory Filter Topology Set SymbolicDynamics
open scoped Classical

/-! ### Windows and run blocks -/

/-- The window `f[a, a+n)`. -/
def win (f : ℕ → Bool) (a n : ℕ) : List Bool := (List.range n).map fun i => f (a + i)

lemma length_win (f : ℕ → Bool) (a n : ℕ) : (win f a n).length = n := by simp [win]

lemma win_add (f : ℕ → Bool) (a n m : ℕ) : win f a (n + m) = win f a n ++ win f (a + n) m := by
  simp [win, List.range_add, Function.comp_def, add_assoc]

lemma ofFn_eq_win (f : ℕ → Bool) (a n : ℕ) :
    List.ofFn (fun i : Fin n => f (a + i)) = win f a n := by
  induction n with
  | zero => simp [win]
  | succ n ih =>
      rw [List.ofFn_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, win_add]; simp [win]

lemma win_infix (f : ℕ → Bool) {a i n L : ℕ} (h1 : a ≤ i) (h2 : i + n ≤ a + L) :
    win f i n <:+: win f a L := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le h2
  obtain rfl : L = p + n + q := by omega
  refine ⟨win f a p, win f (a + (p + n)) q, ?_⟩
  rw [win_add f a (p + n) q, win_add f a p n]

/-- `P Y m = Y₀ + … + Y_{m−1}` (letters valued `1, 2`). -/
def P (Y : ℕ → Bool) (m : ℕ) : ℕ := valsum (win Y 0 m)

lemma P_add (Y : ℕ → Bool) (j n : ℕ) : P Y (j + n) = P Y j + valsum (win Y j n) := by
  rw [P, win_add, valsum_append, zero_add]; rfl

lemma le_valsum_win (Y : ℕ → Bool) (j n : ℕ) : n ≤ valsum (win Y j n) := by
  simpa [length_win] using length_le_valsum (win Y j n)

lemma valsum_win_one (Y : ℕ → Bool) (j : ℕ) : valsum (win Y j 1) ≤ 2 := by
  simp [win, valsum, val]; split_ifs <;> omega

lemma le_P (Y : ℕ → Bool) (m : ℕ) : m ≤ P Y m := le_valsum_win Y 0 m

/-- The run block: `W[P j, P (j+n)) = E (c ⊕ j) (Y[j, j+n))`. -/
lemma block {W Y : ℕ → Bool} {c : Bool} (hE : ∀ m, win W 0 (P Y m) = E c (win Y 0 m))
    (j n : ℕ) : win W (P Y j) (valsum (win Y j n)) = E (c ^^ j.bodd) (win Y j n) := by
  have h := hE (j + n)
  rw [P_add, win_add, win_add Y 0 j n, E_append, ← hE j, length_win] at h
  simp only [zero_add] at h
  exact List.append_cancel_left h

/-- The index of the run containing position `i`. -/
noncomputable def ridx (Y : ℕ → Bool) (i : ℕ) : ℕ := Nat.findGreatest (fun j => P Y j ≤ i) i

lemma P_ridx_le (Y : ℕ → Bool) (i : ℕ) : P Y (ridx Y i) ≤ i :=
  Nat.findGreatest_spec (P := fun j => P Y j ≤ i) (Nat.zero_le i)
    (by simp [P, win, valsum])

lemma ridx_le (Y : ℕ → Bool) (i : ℕ) : ridx Y i ≤ i := Nat.findGreatest_le i

lemma lt_P_ridx_succ (Y : ℕ → Bool) (i : ℕ) : i < P Y (ridx Y i + 1) := by
  by_contra hlt
  push Not at hlt
  rcases Nat.lt_or_ge (ridx Y i) i with h | h
  · exact Nat.findGreatest_is_greatest (P := fun j => P Y j ≤ i) (Nat.lt_succ_self _)
      (Nat.succ_le_of_lt h) hlt
  · have h' : ridx Y i = i := le_antisymm (ridx_le Y i) h
    rw [h'] at hlt; have := le_P Y (i + 1); omega

lemma ridx_fiber (Y : ℕ → Bool) (i : ℕ) :
    i = P Y (ridx Y i) ∨ i = P Y (ridx Y i) + 1 := by
  have h1 := P_ridx_le Y i
  have h2 := lt_P_ridx_succ Y i
  have h3 := P_add Y (ridx Y i) 1
  have h4 := valsum_win_one Y (ridx Y i)
  omega

/-- Every window of `W` lies under the run block of the run containing its first letter. -/
lemma cover {W Y : ℕ → Bool} {c : Bool} (hE : ∀ m, win W 0 (P Y m) = E c (win Y 0 m))
    (i n : ℕ) : win W i n <:+: E (c ^^ (ridx Y i).bodd) (win Y (ridx Y i) n) := by
  rw [← block hE]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [win]
  · refine win_infix W (P_ridx_le Y i) ?_
    have h1 := lt_P_ridx_succ Y i
    have h2 := P_add Y (ridx Y i + 1) (n - 1)
    have h3 := le_valsum_win Y (ridx Y i + 1) (n - 1)
    have h4 := P_add Y (ridx Y i) n
    rw [show ridx Y i + 1 + (n - 1) = ridx Y i + n by omega] at h2
    omega

/-! ### Smoothness up to depth `k` -/

/-- `w, D w, …, D^k w` have no run of length `≥ 3`. -/
def SS (k : ℕ) (w : List Bool) : Prop := ∀ k' ≤ k, ∀ m ∈ DB.rl (DB.Dw^[k'] w), m ≤ 2

lemma SS_suffix {k : ℕ} {u w : List Bool} (h : u <:+ w) (hw : SS k w) : SS k u := by
  have key : ∀ k' ≤ k, DB.Dw^[k'] u <:+ DB.Dw^[k'] w := by
    intro k' hk'
    induction k' with
    | zero => exact h
    | succ k' ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact DB.Dw_suffix (ih (by omega)) (hw k' (by omega))
  intro k' hk'
  exact DB.tf_suffix (key k' hk') (hw k' hk')

lemma SS_reverse {k : ℕ} {w : List Bool} (hw : SS k w) : SS k w.reverse := by
  intro k' hk' m hm
  rw [DB.iter_Dw_reverse, DB.rl_reverse, mem_reverse] at hm
  exact hw k' hk' m hm

lemma SS_prefix {k : ℕ} {u w : List Bool} (h : u <+: w) (hw : SS k w) : SS k u := by
  have := SS_suffix (reverse_suffix.mpr h) (SS_reverse hw)
  simpa using SS_reverse this

lemma SS_infix {k : ℕ} {u w : List Bool} (h : u <:+: w) (hw : SS k w) : SS k u := by
  obtain ⟨s, t, rfl⟩ := h
  exact SS_suffix (suffix_append s u) (SS_prefix (prefix_append _ t) hw)

lemma rl_E_le (b : Bool) (v : List Bool) : ∀ m ∈ DB.rl (E b v), m ≤ 2 := by
  intro m hm
  simp only [DB.rl_E, List.mem_map] at hm
  obtain ⟨x, -, rfl⟩ := hm; cases x <;> simp [val]

lemma SS0_E (b : Bool) (v : List Bool) : SS 0 (E b v) := by
  intro k' hk'
  obtain rfl : k' = 0 := by omega
  exact rl_E_le b v

lemma SS_E {k : ℕ} {v : List Bool} (hv : SS k v) (b : Bool) : SS (k + 1) (E b v) := by
  intro k' hk'
  cases k' with
  | zero => exact rl_E_le b v
  | succ k' =>
      rw [Function.iterate_succ_apply]
      exact SS_infix (DB.Dw_E_infix b v) hv k' (by omega)

lemma rl_len (w : List Bool) : (DB.rl w).length ≤ w.length ∧
    (w ≠ [] → (DB.rl w).head? = some 1 ∨ (DB.rl w).length < w.length) := by
  induction w with
  | nil => simp [DB.rl]
  | cons a w ih =>
      rw [DB.rl_cons]
      split_ifs with hw
      · cases w with
        | nil => simp at hw
        | cons b t =>
            obtain ⟨n, r, hr, -⟩ := DB.rl_head b t
            rw [hr] at ih ⊢
            simp only [DB.bump, length_cons] at ih ⊢
            refine ⟨by omega, fun _ => Or.inr (by omega)⟩
      · simp only [length_cons, head?_cons]
        exact ⟨by omega, fun _ => by simp⟩

lemma len_Dw_lt {w : List Bool} (hw : w ≠ []) : (DB.Dw w).length < w.length := by
  obtain ⟨h1, h2⟩ := rl_len w
  have h3 := (DB.dl_prefix (DB.d1 (DB.rl w))).length_le
  simp only [DB.Dw, length_map]
  rcases h2 hw with h | h
  · cases e : DB.rl w with
    | nil => simp [e] at h
    | cons x r =>
        rw [e] at h h1 h3
        simp only [head?_cons, Option.some.injEq] at h
        subst h
        simp [DB.d1] at h3 ⊢
        simp only [length_cons] at h1
        omega
  · have := (DB.d1_suffix (DB.rl w)).length_le; omega

lemma len_iter (k : ℕ) (w : List Bool) : (DB.Dw^[k] w).length ≤ w.length - k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : DB.Dw^[k] w = []
      · rw [h]; simp [DB.Dw, DB.rl, DB.d1, DB.dl]
      · have := len_Dw_lt h; omega

lemma smooth_of_SS {w : List Bool} (h : SS w.length w) : DB.Smooth w := by
  intro k m hm
  rcases le_or_gt k w.length with hk | hk
  · exact h k hk m hm
  · have : DB.Dw^[k] w = [] := List.length_eq_zero_iff.mp (by have := len_iter k w; omega)
    rw [this] at hm; simp [DB.rl] at hm

/-! ### Density zero -/

/-- `p` has density zero in `ℕ`. -/
def Dens0 (p : ℕ → Prop) [DecidablePred p] : Prop :=
  Tendsto (fun N : ℕ => (((Finset.range N).filter p).card : ℝ) / N) atTop (𝓝 0)

lemma dens0_of_le {p q r : ℕ → Prop} [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (a b e : ℝ) (hq : Dens0 q) (hr : Dens0 r)
    (h : ∀ N, (((Finset.range N).filter p).card : ℝ) ≤
      a * ((Finset.range N).filter q).card + b * ((Finset.range N).filter r).card + e) :
    Dens0 p := by
  have hlim : Tendsto (fun N : ℕ => a * ((((Finset.range N).filter q).card : ℝ) / N) +
      b * ((((Finset.range N).filter r).card : ℝ) / N) + e / N) atTop (𝓝 0) := by
    have := ((hq.const_mul a).add (hr.const_mul b)).add
      (tendsto_const_div_atTop_nhds_zero_nat e)
    simpa using this
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) hlim
  rw [mul_div_assoc', mul_div_assoc', ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (h N) (Nat.cast_nonneg N)

lemma card_shift_le (d : ℕ → Prop) [DecidablePred d] (N t : ℕ) :
    ((Finset.range N).filter fun j => d (j + t)).card ≤ ((Finset.range N).filter d).card + t := by
  calc ((Finset.range N).filter fun j => d (j + t)).card
      ≤ ((Finset.range (N + t)).filter d).card := by
        refine Finset.card_le_card_of_injOn (fun j => j + t) (fun j hj => ?_)
          (fun a _ b _ h => by simpa using h)
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact ⟨by omega, hj.2⟩
    _ ≤ ((Finset.range N).filter d ∪ Finset.Ico N (N + t)).card := by
        refine Finset.card_le_card fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hj ⊢
        by_cases hjN : j < N
        · exact Or.inl ⟨hjN, hj.2⟩
        · exact Or.inr ⟨by omega, by omega⟩
    _ ≤ _ := by
        refine (Finset.card_union_le _ _).trans ?_
        simp

lemma card_window_le (d : ℕ → Prop) [DecidablePred d] (N n : ℕ) :
    ((Finset.range N).filter fun j => ∃ t < n, d (j + t)).card ≤
      n * (((Finset.range N).filter d).card + n) := by
  calc _ ≤ ((Finset.range n).biUnion fun t => (Finset.range N).filter fun j => d (j + t)).card := by
        refine Finset.card_le_card fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion] at hj ⊢
        obtain ⟨hj, t, ht, hd⟩ := hj
        exact ⟨t, ht, hj, hd⟩
    _ ≤ ∑ t ∈ Finset.range n, ((Finset.range N).filter fun j => d (j + t)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ Finset.range n, (((Finset.range N).filter d).card + n) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have := card_shift_le d N t
        simp only [Finset.mem_range] at ht
        omega
    _ = _ := by simp

section Word

variable {W Y : ℕ → Bool} {c : Bool}

/-- Windows of `W` failing at derivative depth `≤ k`. -/
def Bad (W : ℕ → Bool) (k n i : ℕ) : Prop := ¬ SS k (win W i n)

lemma step (hE : ∀ m, win W 0 (P Y m) = E c (win Y 0 m)) {k n i : ℕ}
    (hk : SS k (win W (ridx Y i) n)) (hd : ∀ t < n, Y (ridx Y i + t) = W (ridx Y i + t)) :
    SS (k + 1) (win W i n) := by
  have hY : win Y (ridx Y i) n = win W (ridx Y i) n := by
    simp only [win]
    exact List.map_congr_left fun t ht => hd t (List.mem_range.mp ht)
  exact SS_infix (cover hE i n) (SS_E (hY ▸ hk) _)

lemma card_step (hE : ∀ m, win W 0 (P Y m) = E c (win Y 0 m)) (k n N : ℕ) :
    ((Finset.range N).filter (Bad W (k + 1) n)).card ≤
      2 * (((Finset.range N).filter (Bad W k n)).card +
        n * (((Finset.range N).filter fun i => Y i ≠ W i).card + n)) := by
  set S := (Finset.range N).filter (Bad W (k + 1) n)
  have h1 : S.card ≤ 2 * (S.image (ridx Y)).card := by
    refine Finset.card_le_mul_card_image S 2 fun j _ => ?_
    refine (Finset.card_le_card (t := {P Y j, P Y j + 1}) fun i hi => ?_).trans
      Finset.card_le_two
    simp only [Finset.mem_filter] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ridx_fiber Y i
  have h2 : S.image (ridx Y) ⊆ (Finset.range N).filter (Bad W k n) ∪
      (Finset.range N).filter fun j => ∃ t < n, Y (j + t) ≠ W (j + t) := by
    intro j hj
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨i, ⟨hiN, hi⟩, rfl⟩ := hj
    have hjN : ridx Y i < N := (ridx_le Y i).trans_lt hiN
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    by_contra hne
    push Not at hne
    exact hi (step hE (not_not.mp (hne.1 hjN)) fun t ht => hne.2 hjN t ht)
  have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  have h4 : ((Finset.range N).filter fun j => ∃ t < n, Y (j + t) ≠ W (j + t)).card ≤
      n * (((Finset.range N).filter fun i => Y i ≠ W i).card + n) :=
    card_window_le (fun d => Y d ≠ W d) N n
  omega

/-- **Lemma 1(d), finite form.** The non-smooth windows of `W` of each length have density
zero. -/
theorem dens0_bad (hE : ∀ m, win W 0 (P Y m) = E c (win Y 0 m))
    (hdef : Dens0 fun i => Y i ≠ W i) (n : ℕ) : Dens0 fun i => ¬ DB.Smooth (win W i n) := by
  have hk : ∀ k, Dens0 (Bad W k n) := by
    intro k
    induction k with
    | zero =>
        have e : ∀ N, (Finset.range N).filter (Bad W 0 n) = ∅ := fun N =>
          Finset.filter_false_of_mem fun i _ hb => hb (SS_infix (cover hE i n) (SS0_E _ _))
        simp only [Dens0, e, Finset.card_empty, Nat.cast_zero, zero_div]
        exact tendsto_const_nhds
    | succ k ih =>
        refine dens0_of_le 2 (2 * n) (2 * n * n) ih hdef fun N => ?_
        have := card_step hE k n N
        have : (((Finset.range N).filter (Bad W (k + 1) n)).card : ℝ) ≤
            ((2 * (((Finset.range N).filter (Bad W k n)).card +
              n * (((Finset.range N).filter fun i => Y i ≠ W i).card + n)) : ℕ) : ℝ) := by
          exact_mod_cast this
        push_cast at this
        exact this.trans (le_of_eq (by ring))
  refine dens0_of_le 1 0 0 (hk n) (hk n) fun N => ?_
  have : (Finset.range N).filter (fun i => ¬ DB.Smooth (win W i n)) ⊆
      (Finset.range N).filter (Bad W n n) := by
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, fun hs => hi.2 (smooth_of_SS ?_)⟩
    rwa [length_win]
  have := Finset.card_le_card this
  simp only [one_mul, zero_mul, add_zero]
  exact_mod_cast this

end Word

/-! ### Measures -/

/-- If the Birkhoff averages of `g` along the orbit of `x` converge to `c`, then every weak limit
point of the empirical measures integrates `g` to `c`. -/
lemma integral_eq_of_tendsto (x : ℕ → Bool) (g : BoundedContinuousFunction (ℕ → Bool) ℝ)
    (c : ℝ) (hg : Tendsto (fun N => birkhoffAverage ℝ OneSided.shift g N x) atTop (𝓝 c))
    {ν : ProbabilityMeasure (ℕ → Bool)}
    (hν : MapClusterPt ν atTop
      fun N => (empiricalMeasure OneSided.shift x N).toProbabilityMeasure) :
    ∫ y, g y ∂(ν : Measure (ℕ → Bool)) = c := by
  obtain ⟨U, hU, hUν⟩ := mapClusterPt_iff_ultrafilter.mp hν
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hUν g
  have h3 : Tendsto (fun N => birkhoffAverage ℝ OneSided.shift g (N + 1) x) atTop (𝓝 c) :=
    (tendsto_add_atTop_iff_nat 1).mpr hg
  have h2 : Tendsto (fun N => ∫ y, g y ∂((empiricalMeasure OneSided.shift x N
      ).toProbabilityMeasure : Measure (ℕ → Bool))) (U : Filter ℕ) (𝓝 c) := by
    refine (h3.mono_left hU).congr fun N => ?_
    simp only [Measure.coe_toProbabilityMeasure]
    rw [integral_empiricalMeasure_eq_birkhoffaverage,
      birkhoffAverage_apply_congr_ring (R := NNReal) (S := ℝ)]
  exact tendsto_nhds_unique h1 h2

/-- The indicator of the non-smooth initial words of length `n`. -/
noncomputable def gb (n : ℕ) : BoundedContinuousFunction (ℕ → Bool) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun y => if OneSided.initSeg n y ∈ TT.badW n then 1 else 0,
      (continuous_of_discreteTopology
        (f := fun w : Fin n → Bool => if w ∈ TT.badW n then (1 : ℝ) else 0)).comp
        (continuous_pi fun i => continuous_apply (i : ℕ))⟩

lemma gb_eq (n : ℕ) :
    (gb n : (ℕ → Bool) → ℝ) = (OneSided.initSeg n ⁻¹' TT.badW n).indicator 1 := by
  funext y
  simp only [gb, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
  by_cases h : OneSided.initSeg n y ∈ TT.badW n <;> simp [h, Set.indicator]

lemma initSeg_shift (x : ℕ → Bool) (n i : ℕ) :
    OneSided.initSeg n (OneSided.shift^[i] x) = fun j : Fin n => x (i + j) :=
  funext fun j => by
    simp only [OneSided.initSeg, TwoSided.oneSided_shift_iterate_apply, add_comm]

lemma birkhoffAverage_gb (x : ℕ → Bool) (n N : ℕ) :
    birkhoffAverage ℝ OneSided.shift (gb n) N x =
      (((Finset.range N).filter fun i => ¬ DB.Smooth (win x i n)).card : ℝ) / N := by
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_inv_mul]
  congr 1
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [gb_eq, Set.indicator, mem_preimage, initSeg_shift, TT.badW, Set.mem_ofPred_eq,
    ofFn_eq_win, Pi.one_apply]

/-- A one-sided word whose non-smooth windows have density zero: every weak limit point of its
empirical measures has a natural extension in `M(X)` with the same frequency of `2`. -/
lemma natExt_mem_MX_of (x : ℕ → Bool) (hx : ∀ n, Dens0 fun i => ¬ DB.Smooth (win x i n))
    {ν : ProbabilityMeasure (ℕ → Bool)}
    (hν : MapClusterPt ν atTop
      fun N => (empiricalMeasure OneSided.shift x N).toProbabilityMeasure) :
    ∃ μ ∈ TT.MX, TT.freq μ = (ν : Measure (ℕ → Bool)).real {y | y 0 = true} := by
  have hnull : ∀ n, (ν : Measure (ℕ → Bool)) (OneSided.initSeg n ⁻¹' TT.badW n) = 0 := by
    intro n
    have h := integral_eq_of_tendsto x (gb n) 0
      ((hx n).congr fun N => (birkhoffAverage_gb x n N).symm) hν
    rw [gb_eq, integral_indicator_one (OneSided.measurableSet_initSeg_preimage _)] at h
    exact (measureReal_eq_zero_iff).mp h
  have hinv := OneSided.measurePreserving_shift_of_mapClusterPt x hν
  obtain ⟨μ, ⟨hμp, hμs, hμm⟩, -⟩ := TwoSided.existsUnique_natExt (ν : Measure (ℕ → Bool)) hinv
  have hcyl : ∀ (a : ℤ) (n : ℕ) (w : Fin n → Bool),
      μ (TwoSided.segCylinder a w) = (ν : Measure (ℕ → Bool)) (OneSided.wordCylinder w) := by
    intro a n w
    rw [TwoSided.measure_segCylinder_of_measurePreserving hμs, ← hμm,
      Measure.map_apply TwoSided.measurable_toOneSided (OneSided.measurableSet_wordCylinder w),
      TwoSided.toOneSided_preimage_wordCylinder]
  refine ⟨μ, ⟨hμp, hμs, ?_⟩, ?_⟩
  · have e : TT.Xsᶜ = ⋃ (a : ℤ) (n : ℕ), TwoSided.seg a n ⁻¹' TT.badW n := by
      ext x; simp only [TT.Xs, TT.badW, mem_compl_iff, Set.mem_ofPred_eq, not_forall, mem_iUnion,
        mem_preimage]; rfl
    rw [e]
    refine measure_iUnion_null fun a => measure_iUnion_null fun n => ?_
    rw [TwoSided.measure_seg_preimage]
    simp_rw [hcyl]
    rw [← OneSided.measure_initSeg_preimage]
    exact hnull n
  · rw [TT.freq, ← hμm, map_measureReal_apply TwoSided.measurable_toOneSided
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
    rfl

lemma birkhoffSum_g2 (x : ℕ → Bool) (N : ℕ) :
    birkhoffSum OneSided.shift (TT.g2 : (ℕ → Bool) → ℝ) N x = ((win x 0 N).count true : ℝ) := by
  induction N with
  | zero => simp [birkhoffSum, win]
  | succ N ih =>
      rw [birkhoffSum, Finset.sum_range_succ, ← birkhoffSum, ih, win_add, List.count_append]
      simp only [TT.g2_eq, Set.indicator, Set.mem_ofPred_eq,
        TwoSided.oneSided_shift_iterate_apply, zero_add, Pi.one_apply]
      cases h : x N <;> simp [win, h]

/-- If `U` holds, every one-sided word whose non-smooth windows have density zero has
frequency `½` of the letter `2`. -/
theorem half_of_U (hU : ∀ μ ∈ TT.MX, TT.freq μ = 1 / 2) (x : ℕ → Bool)
    (hx : ∀ n, Dens0 fun i => ¬ DB.Smooth (win x i n)) :
    Tendsto (fun N : ℕ => ((win x 0 N).count true : ℝ) / N) atTop (𝓝 (1 / 2)) := by
  have hB := tendsto_birkhoffAverage_of_forall_mapClusterPt OneSided.shift x TT.g2 (1 / 2)
    fun ν hν => by
      obtain ⟨μ, hμ, hf⟩ := natExt_mem_MX_of x hx hν
      rw [TT.g2_eq, integral_indicator_one (measurableSet_eq_fun (measurable_pi_apply 0)
        measurable_const), ← hf, hU μ hμ]
  refine hB.congr fun N => ?_
  rw [birkhoffAverage, birkhoffSum_g2, smul_eq_mul, div_eq_inv_mul]

/-- **barrier-theorem, §2: `U ⇒ Z`.** Let `W` be the alternating run expansion of `Y` (so `W` has
runs of length at most `2` and `ΔW = Y`), and suppose `Y` and `W` differ on a set of density
zero. If every `μ ∈ M(X)` gives the letter `2` frequency `½` (statement `U`), then the prefix
means of `W` tend to `3/2`. -/
theorem Z_of_U (hU : ∀ μ ∈ TT.MX, TT.freq μ = 1 / 2) {W Y : ℕ → Bool} {c : Bool}
    (hE : ∀ m, win W 0 (P Y m) = E c (win Y 0 m)) (hdef : Dens0 fun i => Y i ≠ W i) :
    Tendsto (fun N : ℕ => (valsum (win W 0 N) : ℝ) / N) atTop (𝓝 (3 / 2)) := by
  have h := (half_of_U hU W (dens0_bad hE hdef)).const_add 1
  norm_num at h
  refine h.congr' (eventually_ge_atTop 1 |>.mono fun N hN => ?_)
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  dsimp only
  rw [valsum_eq, length_win]; push_cast
  field_simp

/-- Non-vacuity: `K` is the alternating run expansion of itself from colour `1` (zero defects). -/
lemma win_k (m : ℕ) : win Kol.k 0 m = pre m := by
  rw [← ofFn_eq_win, TT.ofFn_k, zero_add, seg, List.drop_zero]

lemma hE_K (m : ℕ) : win Kol.k 0 (P Kol.k m) = E false (win Kol.k 0 m) := by
  rw [P, win_k, win_k, E_pre]; rfl

end Kol.BL
