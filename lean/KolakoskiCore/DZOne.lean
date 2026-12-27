/-
dekking-zero-one, Theorem 1 (the zero-one law) and Corollary 1.1.
-/
import KolakoskiCore.DZVar

/-!
* `AltI`, `AltII`: the two alternatives. `theorem1`: exactly one holds, with the consequences
  stated in the note.
* `gam_zero_one`, `F_iff_altI`, `FF_iff_altI`: `Γ ∈ {0,1}`, `(F) ⟺ I`.
* `corollary11`: where alternative I sits.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-- **I**: `δ_X` is the only stationary subshift law. -/
def AltI : Prop := ∀ ρ : Measure (Sh BX), Stat ρ → ρ = Measure.dirac (full BX)

/-- **II**: some stationary subshift law gives positive mass to proper subshifts. -/
def AltII : Prop := ∃ ρ : Measure (Sh BX), Stat ρ ∧ ρ {Y | Y.1 ≠ Xs} ≠ 0

lemma stat_dirac : Stat (Measure.dirac (full BX)) :=
  ⟨inferInstance, continuous_T.measurable, by
    rw [Measure.map_dirac' continuous_T.measurable, T_full]⟩

lemma eq_dirac_iff {ρ : Measure (Sh BX)} [IsProbabilityMeasure ρ] :
    ρ = Measure.dirac (full BX) ↔ ρ {Y | Y.1 ≠ Xs} = 0 := by
  have hm : MeasurableSet {Y : Sh BX | Y.1 ≠ Xs} := (measurableSet_eqXs (B := BX)).compl
  constructor
  · rintro h; rw [h, Measure.dirac_apply' _ hm]
    exact Set.indicator_of_notMem (fun h' : (full BX).1 ≠ Xs => h' rfl) _
  · intro h
    have h1 : ∀ᵐ Y ∂ρ, Y = full BX := by
      rw [ae_iff]
      refine measure_mono_null (fun Y hY => ?_) h
      exact fun h' => hY (Subtype.ext h')
    ext S hS
    rw [Measure.dirac_apply' _ hS]
    by_cases hf : full BX ∈ S
    · rw [Set.indicator_of_mem hf, Pi.one_apply, ← prob_compl_eq_zero_iff hS]
      exact measure_mono_null (fun Y hY => fun h' : Y = full BX => hY (by rw [h']; exact hf)) (ae_iff.1 h1)
    · rw [Set.indicator_of_notMem hf]
      exact measure_mono_null (fun Y hY => fun h' : Y = full BX => hf (by rw [← h']; exact hY)) (ae_iff.1 h1)

/-- Exactly one alternative holds. -/
theorem altI_iff_not_altII : AltI ↔ ¬ AltII := by
  constructor
  · rintro h ⟨ρ, hρ, h0⟩
    have := hρ.1
    exact h0 (eq_dirac_iff.1 (h ρ hρ))
  · intro h ρ hρ
    have := hρ.1
    exact eq_dirac_iff.2 (by_contra fun h0 => h ⟨ρ, hρ, h0⟩)

/-! ### Alternative II -/

theorem altII_string (h : AltII) : ∃ t, Null t := by
  obtain ⟨ρ, hρ, h0⟩ := h
  have := hρ.1
  obtain ⟨μ, hμ⟩ := exists_minLaw BX
  have := hμ.prob
  refine hμ.string (hμ.zero_one.resolve_right fun hX => ?_)
  have h1 := hμ.min ρ hρ
  have e : ∫ h, fS (ev 0 h) ∂μ = fS (full BX) := by
    refine (integral_congr_ae (g := fun _ => fS (full BX))
      (hX.mono fun h hh => congrArg fS (Subtype.ext hh : h.1 0 = full BX))).trans ?_
    simp
  rw [e] at h1
  have h2 : ∀ Y : Sh BX, 0 ≤ fS (full BX) - fS Y := fun Y => sub_nonneg.2 (fS_mono Y.2.sub)
  have h3 : ∫ Y, (fS (full BX) - fS Y) ∂ρ = 0 := by
    refine le_antisymm ?_ (integral_nonneg h2)
    rw [integral_sub (integrable_const _) (integrable_fS ρ)]
    simp; linarith
  rw [integral_eq_zero_iff_of_nonneg h2 ((integrable_const _).sub (integrable_fS ρ))] at h3
  refine h0 (measure_mono_null (fun Y hY => ?_) (ae_iff.1 h3))
  intro h'
  have : fS Y < fS (full BX) := fS_strict Y.2.sub fun h => hY (congrArg Subtype.val h)
  simp only [Pi.zero_apply] at h'; linarith

/-! ### Alternative I -/

lemma altI_dU (h : AltI) {U : List Bool} (hU : U ∈ Lg Xs) : dU U = 1 := by
  obtain ⟨ρ, hρ, h2⟩ := exists_stat_le U
  refine le_antisymm (dU_le_one U) (le_trans (le_of_eq ?_) h2)
  rw [h ρ hρ, measureReal_def, Measure.dirac_apply' _ (isClopen_occ U).isOpen.measurableSet,
    Set.indicator_of_mem (show full BX ∈ {Y : Sh BX | U ∈ Lg Y.1} from hU)]
  simp

lemma sym_full : Sym (full BX).1 := fun _ hx => cpl_mem_Xs hx

/-- If both collared expansions of a word occur in `W_{j+1}`, the word occurs in `W_j` at positions
of both parities. -/
lemma Em.both {t : ℕ → Bool} {x : ℕ → ℤ → Bool} (h : Em t x) (j : ℕ) {U : List Bool}
    (hF : ∀ c, Fr c U <:+: Wt t (j + 1)) (b : Bool) :
    ∃ k : ℕ, k.bodd = b ∧ k + U.length ≤ (Wt t j).length ∧ TT.wd (x j) k U.length = U := by
  obtain ⟨A, C, hAC⟩ := hF (b ^^ t j)
  have hN := h.noTri j
  have h0 := h.rs0 j
  have h1 := h.wd (j + 1)
  have hw : TT.wd (x (j + 1)) A.length (Fr (b ^^ t j) U).length = Fr (b ^^ t j) U := by
    rw [← hAC, length_append, length_append, wd_add, wd_add, zero_add] at h1
    exact (append_inj (append_inj h1 (by simp)).1 (by simp)).2
  rw [wd_Fr_iff hN] at hw
  obtain ⟨b1, b2, b3⟩ := hw
  obtain ⟨m, hm⟩ := exists_rs_eq hN h0 (m := (A.length : ℤ) + 1) (by simpa using isRS_zsh.1 b1)
  have hmono := strictMono_rs hN h0
  have hm0 : 0 ≤ m := by
    by_contra hc
    have := hmono (show m < 0 by omega)
    rw [rs_zero] at this; omega
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  have b3' := b3
  rw [hm, Dz_shift hN h0, h.der, wd_zsh, zero_add] at b3
  refine ⟨k, ?_, ?_, b3⟩
  · rw [hm, letter_rsZ hN h0, (h.mem j).2.2, Int.bodd_coe] at b2
    revert b2; cases t j <;> cases k.bodd <;> cases b <;> simp
  · -- the expansion of the occurrence stays inside the row
    have e1 := wd_rs (hN.zsh (A.length + 1)) b1 U.length
    rw [b3'] at e1
    have e2 := congrArg List.length e1
    rw [length_wd] at e2
    have e3 := rs_shift hN h0 k U.length
    rw [← hm] at e3
    have e4 : (0 : ℤ) ≤ TT.rs (zsh (A.length + 1) (x (j + 1))) U.length := by
      have := (strictMono_rs (hN.zsh (A.length + 1)) b1).monotone
        (show (0 : ℤ) ≤ U.length by omega)
      rwa [rs_zero] at this
    have e5 := congrArg List.length hAC
    simp only [length_append, Fr, Fx, length_cons, length_nil] at e5
    have e6 := h.rs j (le_refl (Wt t j).length)
    rw [← len_E (t j)] at e6
    by_contra hc
    have := hmono (show ((Wt t j).length : ℤ) < k + U.length by omega)
    rw [e6] at this
    change ((Wt t (j + 1)).length : ℤ) < _ at this
    rw [len_E] at e2 e5
    omega

lemma hit_of_tests {t : ℕ → Bool} {M j c : ℕ} (h1 : M ≤ c) (h2 : c + M < (Wt t j).length)
    (H : ∀ U : List Bool, U.length = 2 * M + 1 → U ∈ Lg Xs → ∀ b, Fr b U <:+: Wt t (j + 1)) :
    Hit (Wt t j) M c := by
  obtain ⟨z0, hz0, h00⟩ := exists_two (Y := full BX)
  obtain ⟨x, -, hE⟩ := exists_em t hz0 h00
  rw [hE.hit_iff]
  let U := wd (x j) (c - M) (2 * M + 1)
  have hl : U.length = 2 * M + 1 := length_wd _ _ _
  obtain ⟨k, hk1, hk2, hk3⟩ := hE.both j (H U hl (wd_mem_Lg (hE.mem_Xs j) _ _)) (!(c - M).bodd)
  rw [hl] at hk2 hk3
  refine ⟨h1, h2, k + M, by omega, by omega, ?_, fun q hq1 hq2 => ?_⟩
  · have e : c.bodd = ((c - M).bodd ^^ M.bodd) := by rw [← Nat.bodd_add, Nat.sub_add_cancel h1]
    rw [Nat.bodd_add, hk1, e]
    cases (c - M).bodd <;> cases M.bodd <;> simp
  · have := congrArg (fun w : List Bool => w[(q + M).toNat]?) hk3
    simp only [U] at this
    rw [getElem?_wd _ _ (by omega), getElem?_wd _ _ (by omega), Option.some_inj] at this
    rw [show (c : ℤ) + q = c - M + (q + M).toNat by omega,
      show ((k + M : ℕ) : ℤ) + q = k + (q + M).toNat by push_cast; omega]
    exact this.symm

/-- **§4.3**: under I every path through an interior site is hit at almost all levels, uniformly. -/
theorem altI_hits (h : AltI) {d : ℕ} (hd : 1 ≤ d) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t i, IsPt t n i → 3 ≤ i d → i d + 3 < (Wt t d).length →
      (1 - ε) * n ≤ Sm t M n i := by
  classical
  -- the finite set of test words
  have hfin : {w : List Bool | w.length ≤ 4 * M + 5}.Finite := by
    have : {w : List Bool | w.length ≤ 4 * M + 5} = ⋃ n ∈ Finset.range (4 * M + 6),
        {w | w.length = n} := by
      ext w; simp; omega
    rw [this]
    exact (Finset.range _).finite_toSet.biUnion fun n _ => List.finite_length_eq _ n
  let F : Finset (List Bool) := hfin.toFinset.filter fun w => w ∈ Lg Xs
  let δ : ℝ := ε / (8 * (F.card + 1))
  have hδ : 0 < δ := by positivity
  have hF : ∀ᶠ n : ℕ in atTop, ∀ w ∈ F, (1 - δ) * n ≤ bU w n := by
    rw [Filter.eventually_all_finset]
    intro w hw
    have h1 := (tendsto_bU w).1
    rw [altI_dU h (Finset.mem_filter.1 hw).2] at h1
    filter_upwards [h1.eventually_const_le (show 1 - δ < 1 by linarith), eventually_ge_atTop 1]
      with n hn hn1
    rwa [le_div_iff₀ (by exact_mod_cast hn1)] at hn
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hF
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((d + M + 2 : ℝ) / (ε / 4))
  refine ⟨n₁ + n₂ + 1, fun n hn t i hi h3 h3' => ?_⟩
  -- bad levels
  let bad : Finset ℕ := (Finset.range n).filter fun j => ∃ w ∈ F, ¬ w <:+: Wt t j
  have hbad : (bad.card : ℝ) ≤ F.card * (δ * n) := by
    have h1 : bad ⊆ F.biUnion fun w => (Finset.range n).filter fun j => ¬ w <:+: Wt t j := by
      intro j hj
      obtain ⟨hj, w, hw, hj'⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_biUnion.2 ⟨w, hw, Finset.mem_filter.2 ⟨hj, hj'⟩⟩
    have h2 : (bad.card : ℝ) ≤ ∑ w ∈ F,
        (((Finset.range n).filter fun j => ¬ w <:+: Wt t j).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
    refine h2.trans ((Finset.sum_le_card_nsmul _ _ (δ * n) fun w hw => ?_).trans
      (le_of_eq (nsmul_eq_mul _ _)))
    have h4 := (hn₁ n (by omega) w hw).trans (Nat.cast_le.2 (bU_le_oc w t n))
    have h5 := Finset.card_filter_add_card_filter_not (s := Finset.range n) fun j => w <:+: Wt t j
    rw [Finset.card_range] at h5
    have h6 : (oc w t n : ℝ) + ((Finset.range n).filter fun j => ¬ w <:+: Wt t j).card = n := by
      exact_mod_cast h5
    linarith
  -- good levels are hit
  have hgood : ∀ j, d + M ≤ j → j + 1 < n → j + 1 ∉ bad → Hit (Wt t j) M (i j) := by
    intro j h1 h2 h4
    have h5 := margin hi hd h3 h3' (j - d) (by omega)
    rw [show d + (j - d) = j by omega] at h5
    have := mg_ge (j - d)
    refine hit_of_tests (by omega) (by omega) fun U hU hUX b => ?_
    by_contra hc
    refine h4 (Finset.mem_filter.2 ⟨Finset.mem_range.2 h2, Fr b U, Finset.mem_filter.2 ⟨?_, ?_⟩, hc⟩)
    · rw [Set.Finite.mem_toFinset]
      have h7 : (E b U).length ≤ 2 * U.length := by
        rw [len_E]
        have : ∀ k ≤ U.length, Ps U k ≤ 2 * k := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => intro hk; rw [Ps_succ hk]; have := ih (by omega); have := val_le U[k]; omega
        exact this _ le_rfl
      simp only [Set.mem_ofPred_eq, Fr, Fx, length_cons, length_append, length_nil]; omega
    · exact Fr_mem_of_sym (Y := full BX) sym_full (by rw [T_full]; exact hUX) b
  -- count
  have h1 : n - 1 ≤ Sm t M n i + (d + M + 1 + bad.card + bad.card) := by
    have key : ∀ j ∈ Finset.range (n - 1), 1 ≤ ej (Wt t j) M (i j) * ej (Wt t (j + 1)) M (i (j + 1))
        + ((if j < d + M then 1 else 0) + (if j = n - 2 then 1 else 0) +
          (if j + 1 ∈ bad then 1 else 0) + if j + 2 ∈ bad then 1 else 0) := by
      intro j hj
      have hj := Finset.mem_range.1 hj
      by_cases a1 : j < d + M
      · rw [ite_eq_left a1]; omega
      by_cases a2 : j = n - 2
      · rw [ite_eq_left a2]; omega
      by_cases a3 : j + 1 ∈ bad
      · rw [ite_eq_left a3]; omega
      by_cases a4 : j + 2 ∈ bad
      · rw [ite_eq_left a4]; omega
      have b1 := hgood j (by omega) (by omega) a3
      have b2 := hgood (j + 1) (by omega) (by omega) a4
      simp [ej, b1, b2]
    have := Finset.sum_le_sum key
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at this
    refine this.trans (Nat.add_le_add_left ?_ _)
    have c1 : ∑ j ∈ Finset.range (n - 1), (if j < d + M then 1 else 0) ≤ d + M := by
      rw [← Finset.card_filter]
      exact (Finset.card_le_card fun j hj => Finset.mem_range.2 (Finset.mem_filter.1 hj).2).trans
        (Finset.card_range _).le
    have c2 : ∑ j ∈ Finset.range (n - 1), (if j = n - 2 then 1 else 0) ≤ 1 := by
      rw [← Finset.card_filter]
      exact Finset.card_le_one.2 fun a ha b hb => by
        rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]
    have c3 : ∀ s, ∑ j ∈ Finset.range (n - 1), (if j + s ∈ bad then 1 else 0) ≤ bad.card := by
      intro s
      rw [← Finset.card_filter]
      exact Finset.card_le_card_of_injOn (· + s) (fun j hj => (Finset.mem_filter.1 hj).2)
        fun a _ b _ h => Nat.add_right_cancel h
    have := c3 1; have := c3 2; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2 : (n : ℝ) ≤ Sm t M n i + (d + M + 2 + 2 * bad.card) := by
    have : n ≤ Sm t M n i + (d + M + 2 + 2 * bad.card) := by omega
    exact_mod_cast this
  have h4 : (d + M + 2 : ℝ) ≤ ε / 4 * n := by
    rw [div_lt_iff₀ (by positivity)] at hn₂
    have : (n₂ : ℝ) ≤ n := by exact_mod_cast (show n₂ ≤ n by omega)
    nlinarith
  have h5 : (F.card : ℝ) * (δ * n) ≤ ε / 8 * n := by
    have : (F.card : ℝ) * δ ≤ ε / 8 := by
      simp only [δ]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    nlinarith
  linarith

/-- **I**: `S_M = n - o_M(n)` on every path through position `3` of `W₇`, uniformly in `t`. -/
theorem altI_central (h : AltI) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t i, IsPt t n i → i 7 = 3 → (1 - ε) * n ≤ Sm t M n i := by
  obtain ⟨n₀, H⟩ := altI_hits h (d := 7) (by norm_num) M hε
  exact ⟨n₀, fun n hn t i hi h3 => H n hn t i hi h3.ge (by rw [h3]; exact len7 t)⟩

lemma len8 (t : ℕ → Bool) : 9 ≤ (Wt t 8).length := by
  have h7 := len7 t
  have := Ps_grow (t 6) (Wt t 6) (Wt t 7).length 0 (by rw [zero_add]; exact le_rfl)
  rw [zero_add, Ps_zero] at this
  change _ ≤ Ps (Wt t 7) _ at this
  rw [Wt, len_E]; omega

/-- **I**, terminal `2`: starting at an interior `2` of `W₈`, a path of almost full score ends at a
letter `2`. -/
theorem altI_terminal (h : AltI) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t, ∀ e, 3 ≤ e → e + 3 < (Wt t 8).length → (Wt t 8)[e]? = some true →
      ∃ i, IsPt t n i ∧ i 8 = e ∧ (Wt t n)[i n]? = some true ∧ (1 - ε) * n ≤ Sm t M n i := by
  obtain ⟨n₀, H⟩ := altI_hits h (d := 8) (by norm_num) M hε
  refine ⟨n₀ + 10, fun n hn t e h1 h2 he => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = 8 + m := ⟨n - 8, by omega⟩
  obtain ⟨i, hi, hie⟩ := exists_path_to t 8 (x := e) (by omega)
  obtain ⟨s, x, h0, hx, hW⟩ := restart t 8 he
  obtain ⟨y, hy⟩ := exists_two_row s (show 2 ≤ m by omega)
  obtain ⟨i', hi', hie'⟩ := exists_path_to s m (List.getElem?_eq_some_iff.1 hy).1
  have hg := glue hi (h0.trans hie.symm) hx hW hi'
  refine ⟨_, hg, ?_, ?_, H _ (by omega) t _ hg ?_ ?_⟩
  · simp [h0, hi'.1]
  · obtain ⟨y', hy'⟩ := hW m
    have hl := hi'.lt m le_rfl
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, hy', append_assoc,
      getElem?_append_right (by omega), Nat.add_sub_cancel_left, getElem?_append_left hl, hie']
    exact hy
  · simpa [h0, hi'.1] using h1
  · simpa [h0, hi'.1] using h2

/-- `W₈` has an interior `2`. -/
lemma exists_interior (t : ℕ → Bool) :
    ∃ e, 3 ≤ e ∧ e + 3 < (Wt t 8).length ∧ (Wt t 8)[e]? = some true := by
  have h := len8 t
  have g : ∀ q, q < (Wt t 8).length → (Wt t 8)[q]? = some true ∨ (Wt t 8)[q]? = some false :=
    fun q hq => by rw [getElem?_eq_getElem hq]; cases (Wt t 8)[q] <;> simp
  rcases g 3 (by omega) with h3 | h3
  · exact ⟨3, by omega, by omega, h3⟩
  rcases g 4 (by omega) with h4 | h4
  · exact ⟨4, by omega, by omega, h4⟩
  exact ⟨5, by omega, by omega, noThree_E (t 7) (Wt t 7) 3 (show 5 < (Wt t 8).length by omega) h3 h4⟩

theorem altI_gam (h : AltI) : Gam = 1 := by
  refine le_antisymm Gam_le_one (le_of_forall_lt fun δ hδ => ?_)
  refine lt_of_lt_of_le (show δ < (1 + δ) / 2 by linarith) (le_Gam_of_FF fun M _ => ?_)
  obtain ⟨n₀, H⟩ := altI_terminal h M (ε := (1 - δ) / 2) (by linarith)
  refine ⟨n₀ + 2, by omega, fun t => ?_⟩
  obtain ⟨e, h1, h2, h3⟩ := exists_interior t
  obtain ⟨i, hi, -, h4, h5⟩ := H (n₀ + 2) (by omega) t e h1 h2 h3
  exact ⟨i, hi, h4, by convert h5 using 2; ring⟩

/-! ### Theorem 1 -/

/-- **Theorem 1 (zero-one law).** Exactly one of the alternatives I, II holds. Under I, every path
through position `3` of `W₇` has `S_M ≥ (1 - ε) n` for `n ≥ n₀(M, ε)`, uniformly over all strings,
an endpoint `2` can be ensured from an interior `2` of `W₈`, and `Γ = 1`. Under II, one string has
(1.1), and `Γ = 0`. -/
theorem theorem1 :
    (AltI ∧ ¬ AltII ∧
      (∀ M, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t i, IsPt t n i → i 7 = 3 →
        (1 - ε) * n ≤ Sm t M n i ∧ Sm t M n i ≤ n - 1) ∧
      (∀ M, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t, ∃ i, IsPt t n i ∧ 3 ≤ i 8 ∧
        (Wt t 8)[i 8]? = some true ∧ (Wt t n)[i n]? = some true ∧ (1 - ε) * n ≤ Sm t M n i) ∧
      Gam = 1) ∨
    (AltII ∧ ¬ AltI ∧
      (∃ t, Tendsto (fun M : ℕ => limsup (fun n : ℕ => ((sSup (Sc t M n) : ℕ) : ℝ) / n) atTop) atTop
        (𝓝 0)) ∧ Gam = 0) := by
  by_cases h : AltI
  · refine .inl ⟨h, altI_iff_not_altII.1 h, fun M ε hε => ?_, fun M ε hε => ?_, altI_gam h⟩
    · obtain ⟨n₀, H⟩ := altI_central h M hε
      exact ⟨n₀, fun n hn t i hi h3 => ⟨H n hn t i hi h3, Sm_le _ _ _ _⟩⟩
    · obtain ⟨n₀, H⟩ := altI_terminal h M hε
      refine ⟨n₀, fun n hn t => ?_⟩
      obtain ⟨e, h1, h2, h3⟩ := exists_interior t
      obtain ⟨i, hi, he, h4, h5⟩ := H n hn t e h1 h2 h3
      exact ⟨i, hi, he ▸ h1, he ▸ h3, h4, h5⟩
  · have h' : AltII := not_not.1 fun h' => h (altI_iff_not_altII.2 h')
    obtain ⟨t, ht⟩ := altII_string h'
    exact .inr ⟨h', h, ⟨t, ht.limit⟩, ht.gam⟩

theorem altI_iff_gam : AltI ↔ Gam = 1 := by
  refine ⟨altI_gam, fun h => by_contra fun h' => ?_⟩
  obtain ⟨t, ht⟩ := altII_string (not_not.1 fun h'' => h' (altI_iff_not_altII.2 h''))
  rw [ht.gam] at h; norm_num at h

/-- `Γ ∈ {0, 1}`. -/
theorem gam_zero_one : Gam = 0 ∨ Gam = 1 := by
  rcases theorem1 with h | h
  exacts [.inr h.2.2.2.2, .inl h.2.2.2]

/-- `(F) ⟺ I`. -/
theorem F_iff_altI : (∃ δ > 0, FF δ) ↔ AltI := by
  rw [F_iff, altI_iff_gam]
  rcases gam_zero_one with h | h <;> rw [h] <;> norm_num

/-- `(F)` with `δ` fixed to any value in `(0, 1)` is equivalent to `(F)`. -/
theorem FF_iff_altI {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : FF δ ↔ AltI :=
  ⟨fun h => F_iff_altI.1 ⟨δ, h0, h⟩, fun h => FF_of_lt_Gam (by rwa [altI_gam h])⟩

end DZ
end Kol
