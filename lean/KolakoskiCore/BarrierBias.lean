import KolakoskiCore.BarrierAssemble

/-!
# barrier-theorem §3.3: biased finite histories

If some `μ ∈ M(X)` has `μ[2] ≠ ½`, then there is `δ > 0` such that for every `h` some history of
length `h` from a seed of length 3 to 5 ends in a word whose mean differs from `3/2` by at least
`δ` (`biased_histories`). The note decomposes a row into `h`-tiles and uses the return formula;
here the decomposition is applied to one long window of a point of `X`:

* `exists_biased_window`: for every `N` some point of `X` has a window of length `N` with bias
  at least `|μ[2] − ½| N`, always in the same direction (integrate the letter count);
* `window_hist`: a window of a point of `X` is an `h`-step history up to boundary words of total
  length at most `C_h`;
* `split_bias`: a biased `h`-step image of a word of length at least 3 has a subword of
  length 3 to 5 whose image is as biased.
-/

namespace Kol.BC

open Kol List MeasureTheory Set Kol.TT Kol.BG

/-- The signed bias `σ (valsum w − 3/2 |w|)`. -/
noncomputable def bs (σ : ℝ) (w : List Bool) : ℝ := σ * ((valsum w : ℝ) - 3 / 2 * w.length)

lemma bs_append (σ : ℝ) (u v : List Bool) : bs σ (u ++ v) = bs σ u + bs σ v := by
  simp only [bs, valsum_append, length_append]; push_cast; ring

lemma abs_bs_le {σ : ℝ} (hσ : |σ| = 1) (w : List Bool) : |bs σ w| ≤ w.length / 2 := by
  have h1 : (w.length : ℝ) ≤ valsum w := by exact_mod_cast length_le_valsum w
  have h2 : (valsum w : ℝ) ≤ 2 * w.length := by exact_mod_cast valsum_le w
  rw [bs, abs_mul, hσ, one_mul, abs_le]
  constructor <;> linarith

lemma nxt_le (x : ℤ → Bool) (p : ℤ) : p + 1 ≤ nxt x p ∧ nxt x p ≤ p + 2 := by
  unfold nxt; split_ifs <;> omega

/-- Windows of points of `X` starting at a run start contain an expansion of a window of the
derived point, up to one letter. -/
lemma window_step {y : ℤ → Bool} (hy : y ∈ Xs) (h0 : IsRS y 0) (N : ℕ) :
    ∃ n β, wd y 0 N = E (y 0) (wd (Dz y) 0 n) ++ β ∧ β.length ≤ 1 := by
  have hx := noTri_of_mem_Xs hy
  have key : ∀ N : ℕ, ∃ n : ℕ, rs y n ≤ N ∧ (N : ℤ) < rs y (n + 1) := by
    intro N
    induction N with
    | zero =>
      refine ⟨0, by simp, ?_⟩
      have := rs_succ hx h0 0
      have := nxt_le y (rs y 0)
      simp only [rs_zero, Nat.cast_zero] at *; omega
    | succ N ih =>
      obtain ⟨n, h1, h2⟩ := ih
      by_cases h : ((N + 1 : ℕ) : ℤ) < rs y (n + 1)
      · exact ⟨n, by push_cast; omega, h⟩
      · refine ⟨n + 1, by push_cast at h ⊢; omega, ?_⟩
        have := rs_succ hx h0 (n + 1)
        have := nxt_le y (rs y (n + 1))
        push_cast at h ⊢; omega
  obtain ⟨n, h1, h2⟩ := key N
  have hn := rs_nonneg hx h0 n
  have h3 := rs_succ hx h0 n
  have h4 := nxt_le y (rs y n)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, N = (rs y n).toNat + r := ⟨N - (rs y n).toNat, by omega⟩
  refine ⟨n, wd y (0 + ((rs y n).toNat : ℤ)) r, ?_, ?_⟩
  · rw [hr, wd_add, wd_rs hx h0]
  · rw [length_wd]; omega

/-- **Tile decomposition of a window.** -/
lemma window_hist (h : ℕ) : ∃ C : ℕ, ∀ x ∈ Xs, ∀ N : ℕ, ∃ v c α β,
    wd x 0 N = α ++ hist c v h ++ β ∧ α.length + β.length ≤ C := by
  induction h with
  | zero => exact ⟨0, fun x _ N => ⟨wd x 0 N, fun _ => false, [], [], by simp [hist], by simp⟩⟩
  | succ h ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨2 * C + 2, fun x hx N => ?_⟩
    have hx3 := noTri_of_mem_Xs hx
    obtain ⟨a, ha1, ha⟩ : ∃ a : ℕ, a ≤ 1 ∧ IsRS x a := by
      by_cases h0 : IsRS x 0
      · exact ⟨0, by omega, h0⟩
      · refine ⟨1, le_rfl, fun h1 => hx3 (-1) ?_⟩
        rw [IsRS, not_not] at h0
        norm_num at h0 h1 ⊢
        exact ⟨h0, h1⟩
    rcases lt_or_ge N a with hN | hN
    · refine ⟨[], fun _ => false, wd x 0 N, [], ?_, by simp; omega⟩
      have : ∀ n, hist (fun _ => false) [] n = [] := fun n => by
        induction n with
        | zero => rfl
        | succ n ih => simp [hist, ih]
      simp [this]
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
    set y := zsh a x with hy
    have hyX : y ∈ Xs := zsh_mem_Xs hx _
    have hy0 : IsRS y 0 := isRS_zsh.mpr (by simpa using ha)
    obtain ⟨n, β, e, hβ⟩ := window_step hyX hy0 M
    obtain ⟨v, c, α', β', e', hl⟩ := hC _ (Dz_mem_Xs hyX hy0) n
    have e2 : wd x (0 + (a : ℤ)) M = wd y 0 M := by rw [hy, wd_zsh]
    refine ⟨v, fun i => if i < h then c i else (y 0 ^^ α'.length.bodd), wd x 0 a ++ E (y 0) α',
      E (y 0 ^^ (α' ++ hist c v h).length.bodd) β' ++ β, ?_, ?_⟩
    · rw [wd_add, e2, e, e', E_append, E_append]
      have : hist (fun i => if i < h then c i else (y 0 ^^ α'.length.bodd)) v h = hist c v h :=
        hist_congr v fun i hi => by simp [hi]
      simp only [hist, this, lt_irrefl, ↓reduceIte, append_assoc]
    · have h1 := valsum_le α'
      have h2 := valsum_le β'
      simp only [length_append, length_E, length_wd]
      omega

/-- **Splitting the bias.** -/
lemma split_bias {σ δ : ℝ} (h : ℕ) : ∀ (n : ℕ) (v : List Bool), v.length = n → 3 ≤ v.length →
    ∀ c : ℕ → Bool, δ * (hist c v h).length ≤ bs σ (hist c v h) →
    ∃ T c', 3 ≤ T.length ∧ T.length ≤ 5 ∧ δ * (hist c' T h).length ≤ bs σ (hist c' T h) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro v hv h3 c hb
  by_cases h5 : v.length ≤ 5
  · exact ⟨v, c, h3, h5, hb⟩
  have e : v = v.take 3 ++ v.drop 3 := (take_append_drop 3 v).symm
  by_cases h1 : δ * (hist c (v.take 3) h).length ≤ bs σ (hist c (v.take 3) h)
  · exact ⟨v.take 3, c, by simp; omega, by simp, h1⟩
  · refine ih (v.drop 3).length (by simp; omega) (v.drop 3) rfl (by simp; omega)
      (shiftPh c (v.take 3)) ?_
    rw [e, hist_append, length_append, bs_append] at hb
    push_cast at hb
    linarith [not_le.1 h1]

lemma length_hist_le (c : ℕ → Bool) (v : List Bool) (h : ℕ) :
    (hist c v h).length ≤ 2 ^ h * v.length := by
  induction h with
  | zero => simp [hist]
  | succ h ih =>
    simp only [hist, length_E]
    have := valsum_le (hist c v h)
    rw [pow_succ]; nlinarith

/-- The mean letter count of a window. -/
lemma integral_count {μ : Measure (ℤ → Bool)} (hμ : μ ∈ MX) (N : ℕ) :
    Integrable (fun x => ((wd x 0 N).count true : ℝ)) μ ∧
      ∫ x, ((wd x 0 N).count true : ℝ) ∂μ = N * freq μ := by
  have := MX.prob hμ
  induction N with
  | zero => simp
  | succ N ih =>
    have hS : MeasurableSet {x : ℤ → Bool | x (N : ℤ) = true} :=
      measurableSet_eq_fun (measurable_pi_apply _) measurable_const
    have e : (fun x : ℤ → Bool => ((wd x 0 (N + 1)).count true : ℝ)) =
        fun x => ((wd x 0 N).count true : ℝ) + {x : ℤ → Bool | x (N : ℤ) = true}.indicator 1 x := by
      funext x
      rw [wd_succ, count_append]
      by_cases hx : x (N : ℤ) = true <;> simp [hx, Set.indicator]
    have hi : Integrable ({x : ℤ → Bool | x (N : ℤ) = true}.indicator (1 : (ℤ → Bool) → ℝ)) μ :=
      (integrable_const 1).indicator hS
    rw [e]
    refine ⟨ih.1.add hi, ?_⟩
    rw [integral_add ih.1 hi, ih.2, integral_indicator_one hS]
    have : μ.real {x : ℤ → Bool | x (N : ℤ) = true} = freq μ := by
      rw [freq, measureReal_def, measureReal_def, ← MX.preimage hμ (n := N)
        (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
      congr 2; ext x; simp
    rw [this]; push_cast; ring

/-- **A biased window.** -/
lemma exists_biased_window {μ : Measure (ℤ → Bool)} (hμ : μ ∈ MX) {σ : ℝ} (N : ℕ) :
    ∃ x ∈ Xs, σ * (freq μ - 1 / 2) * N ≤ bs σ (wd x 0 N) := by
  have := MX.prob hμ
  obtain ⟨hi, he⟩ := integral_count hμ N
  have hbs : (fun x => bs σ (wd x 0 N)) =
      fun x => σ * ((wd x 0 N).count true : ℝ) + σ * (-(1 / 2) * N) := by
    funext x; rw [bs, valsum_eq, length_wd]; push_cast; ring
  have hint : Integrable (fun x => bs σ (wd x 0 N)) μ := by
    rw [hbs]; exact (hi.const_mul σ).add (integrable_const _)
  obtain ⟨x, hx, hle⟩ := exists_notMem_null_integral_le hint hμ.2.2
  refine ⟨x, not_not.1 hx, le_trans (le_of_eq ?_) hle⟩
  rw [hbs, integral_add (hi.const_mul σ) (integrable_const _), integral_const_mul, he]
  simp; ring

/-- **Biased finite histories.** -/
theorem biased_histories {μ : Measure (ℤ → Bool)} (hμ : μ ∈ MX) (hf : freq μ ≠ 1 / 2) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ h, ∃ T c, 3 ≤ T.length ∧ T.length ≤ 5 ∧
      δ * (hist c T h).length ≤ |(valsum (hist c T h) : ℝ) - 3 / 2 * (hist c T h).length| := by
  obtain ⟨σ, hσ, η, hη, hησ⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∃ η : ℝ, 0 < η ∧ σ * (freq μ - 1 / 2) = η := by
    rcases lt_or_gt_of_ne hf with h | h
    · exact ⟨-1, by simp, 1 / 2 - freq μ, by linarith, by ring⟩
    · exact ⟨1, by simp, freq μ - 1 / 2, by linarith, by ring⟩
  refine ⟨min (η / 2) (1 / 2), by positivity, min_le_right _ _, fun h => ?_⟩
  obtain ⟨C, hC⟩ := window_hist h
  obtain ⟨N, hN⟩ := exists_nat_ge (C / η + C + 2 ^ h * 3 + 1)
  have hCη : (0 : ℝ) ≤ C / η := by positivity
  obtain ⟨x, hx, hb⟩ := exists_biased_window hμ (σ := σ) N
  obtain ⟨v, c, α, β, e, hl⟩ := hC x hx N
  have hlen := congrArg List.length e
  simp only [length_wd, length_append] at hlen
  have hlR : (α.length : ℝ) + β.length ≤ C := by exact_mod_cast hl
  have hlenR : (N : ℝ) = α.length + (hist c v h).length + β.length := by exact_mod_cast hlen
  have hv3 : 3 ≤ v.length := by
    by_contra hc
    have h1 := length_hist_le c v h
    have h2 : 2 ^ h * v.length ≤ 2 ^ h * 3 := Nat.mul_le_mul_left _ (by omega)
    have h3 : ((hist c v h).length : ℝ) ≤ 2 ^ h * 3 := by exact_mod_cast h1.trans h2
    linarith
  have hbias : min (η / 2) (1 / 2) * (hist c v h).length ≤ bs σ (hist c v h) := by
    rw [hησ, e, bs_append, bs_append] at hb
    have h1 := (abs_le.1 (abs_bs_le hσ α)).2
    have h2 := (abs_le.1 (abs_bs_le hσ β)).2
    have h3 : min (η / 2) (1 / 2) * ((hist c v h).length : ℝ) ≤
        η / 2 * (hist c v h).length := by gcongr; exact min_le_left _ _
    have h4 : (C : ℝ) ≤ η * N := by
      have : C / η ≤ N := by
        have : (0 : ℝ) ≤ C := by positivity
        have : (0 : ℝ) ≤ 2 ^ h * 3 := by positivity
        linarith
      rwa [div_le_iff₀ hη, mul_comm] at this
    have h5 : ((hist c v h).length : ℝ) ≤ N := by
      have : (0 : ℝ) ≤ α.length := by positivity
      have : (0 : ℝ) ≤ β.length := by positivity
      linarith
    nlinarith
  obtain ⟨T, c', h3, h5, hT⟩ := split_bias h _ v rfl hv3 c hbias
  refine ⟨T, c', h3, h5, hT.trans ((le_abs_self _).trans (le_of_eq ?_))⟩
  rw [bs, abs_mul, hσ, one_mul]

end Kol.BC
