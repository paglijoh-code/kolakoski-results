/-
dekking-zero-one, Proposition 6.1: `1 - d(U)` through finite stacks of two-sided rows.
-/
import KolakoskiCore.DZMark
import Mathlib.Analysis.Subadditive

/-!
* `mem_Xs_of_iterates`: a row all of whose derivatives have runs of length at most `2` is smooth.
* `Stk m x`: rows `x_0, …, x_{m-1}` with `Δx_{i+1} = x_i`; `LS U m = L_U(m)`.
* `prop61`: `1 - d(U) = lim_m L_U(m)/m = inf_{m ≥ 1} L_U(m)/m`.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology

variable {B : Base}

/-! ### Rows with all derivatives -/

lemma Dw_infix {u w : List Bool} (h : u <:+: w) (hw : ∀ n ∈ DB.rl w, n ≤ 2) :
    DB.Dw u <:+: DB.Dw w := by
  obtain ⟨A, C, rfl⟩ := h
  have h1 : u ++ C <:+ A ++ u ++ C := ⟨A, by simp⟩
  have h2 := DB.tf_suffix h1 hw
  have h3 : u.reverse <:+ (u ++ C).reverse := by rw [reverse_append]; exact suffix_append _ _
  have h4 := DB.Dw_suffix h3 (by
    intro n hn; rw [DB.rl_reverse, mem_reverse] at hn; exact h2 n hn)
  rw [DB.Dw_reverse, DB.Dw_reverse, reverse_suffix] at h4
  exact h4.isInfix.trans (DB.Dw_suffix h1 hw).isInfix

lemma tf_infix {u w : List Bool} (h : u <:+: w) (hw : ∀ n ∈ DB.rl w, n ≤ 2) :
    ∀ n ∈ DB.rl u, n ≤ 2 := by
  obtain ⟨A, C, rfl⟩ := h
  have h1 : u ++ C <:+ A ++ u ++ C := ⟨A, by simp⟩
  have h2 := DB.tf_suffix h1 hw
  have h3 : u.reverse <:+ (u ++ C).reverse := by rw [reverse_append]; exact suffix_append _ _
  have h4 := DB.tf_suffix h3 (by
    intro n hn; rw [DB.rl_reverse, mem_reverse] at hn; exact h2 n hn)
  intro n hn; exact h4 n (by rw [DB.rl_reverse, mem_reverse]; exact hn)

lemma wd_sub (x : ℤ → Bool) {a b : ℤ} {n m : ℕ} (h1 : a ≤ b) (h2 : b + n ≤ a + m) :
    wd x b n <:+: wd x a m := by
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h1)
  obtain ⟨q, hq⟩ : ∃ q : ℕ, m = p + n + q := ⟨m - (p + n), by omega⟩
  rw [hq, wd_add, wd_add, show a + (p : ℤ) = b by omega]
  exact ⟨_, _, rfl⟩

lemma rs_nat_ge {y : ℤ → Bool} (hN : NoTri y) (h0 : IsRS y 0) (n : ℕ) : (n : ℤ) ≤ rs y n := by
  have := rs_ge hN h0 (show (0 : ℤ) ≤ n by omega); rwa [rs_zero, sub_zero, sub_zero] at this

lemma wd_collar {y : ℤ → Bool} (hN : NoTri y) (h0 : IsRS y 0) (n : ℕ) :
    ∀ k ∈ DB.rl (wd y (-1) ((rs y n).toNat + 2)), k ≤ 2 := by
  have hr := isRS_rs hN h0 (-1)
  set z := zsh (rs y (-1)) y with hz
  have hNz : NoTri z := hN.zsh _
  have hz0 : IsRS z 0 := isRS_zsh.2 (by simpa using hr)
  have h1 := rs_ge hN h0 (show (-1 : ℤ) ≤ 0 by omega)
  have h2 := rs_ge hN h0 (show (n : ℤ) ≤ n + 1 by omega)
  have h3 := rs_nat_ge hN h0 n
  have h4 : rs z ((n + 2 : ℕ) : ℤ) = rs y (n + 1) - rs y (-1) := by
    rw [hz, rs_shift hN h0]; congr 2; push_cast; ring
  rw [rs_zero] at h1
  refine tf_infix (w := wd z 0 (rs z ((n + 2 : ℕ) : ℤ)).toNat) ?_ ?_
  · rw [hz, wd_zsh, zero_add, ← hz, h4]
    exact wd_sub _ (by omega) (by omega)
  · rw [wd_rs hNz hz0, DB.rl_E]
    intro k hk
    obtain ⟨b, -, rfl⟩ := mem_map.1 hk
    exact val_le b

/-- A window sits in a collared window of its derivative. -/
lemma window (x : ℤ → Bool) (hN : NoTri x) (a : ℤ) (n : ℕ) :
    ∃ (y : ℤ → Bool) (k : ℤ), NoTri y ∧ IsRS y 0 ∧ Dz y = zsh k (DD x) ∧
      wd x a n <:+: wd y (-1) ((rs y ((n + 1 : ℕ) : ℤ)).toNat + 2) := by
  obtain ⟨k, hk⟩ := exists_inRun hN a
  have hNa : NoTri (zsh a x) := hN.zsh a
  refine ⟨hd (zsh a x), k, noTri_hd hNa, isRS_hd hNa, hk.DD_eq hN, ?_⟩
  have h1 := rs_nat_ge (noTri_hd hNa) (isRS_hd hNa) (n + 1)
  have e : wd x a n = wd (hd (zsh a x)) (-st (zsh a x)) n := by
    rw [hd, wd_zsh, wd_zsh]; congr 1; ring
  rw [e]
  have h2 : st (zsh a x) = -1 ∨ st (zsh a x) = 0 := (st_cases (zsh a x)).imp And.left And.left
  exact wd_sub _ (by omega) (by push_cast at *; omega)

/-- A row all of whose derivatives have runs of length at most `2` is smooth. -/
theorem mem_Xs_of_iterates {x : ℤ → Bool} (h : ∀ i, NoTri (DD^[i] x)) : x ∈ Xs := by
  have key : ∀ k, ∀ x : ℤ → Bool, (∀ i, NoTri (DD^[i] x)) → ∀ u a n, u <:+: wd x a n →
      ∀ m ∈ DB.rl (DB.Dw^[k] u), m ≤ 2 := by
    intro k
    induction k with
    | zero =>
      intro x h u a n hu
      obtain ⟨y, -, h1, h2, -, h4⟩ := window x (h 0) a n
      exact tf_infix (hu.trans h4) (wd_collar h1 h2 _)
    | succ k ih =>
      intro x h u a n hu
      obtain ⟨y, b, h1, h2, h3, h4⟩ := window x (h 0) a n
      have h5 := Dw_infix (hu.trans h4) (wd_collar h1 h2 _)
      rw [Dw_wd h1 h2, h3, wd_zsh] at h5
      rw [Function.iterate_succ_apply]
      exact ih (DD x) (fun i => by rw [← Function.iterate_succ_apply]; exact h (i + 1)) _ _ _ h5
  exact fun a n k => key k x h _ a n infix_rfl

/-! ### Stacks -/

/-- `x_0, …, x_{m-1}` is a stack: each row above the bottom one has runs of length at most `2` and
its derivative is the row below. -/
def Stk (m : ℕ) (x : ℕ → ℤ → Bool) : Prop := ∀ i, i + 1 < m → NoTri (x (i + 1)) ∧ DD (x (i + 1)) = x i

/-- `U` occurs in the row. -/
def Oc (U : List Bool) (x : ℤ → Bool) : Prop := ∃ a : ℤ, wd x a U.length = U

open Classical in
/-- The number of the first `m` rows omitting `U`. -/
noncomputable def om (U : List Bool) (x : ℕ → ℤ → Bool) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun i => ¬ Oc U (x i)).card

/-- `L_U(m)`: the largest number of rows of a stack of `m` rows omitting `U`. -/
noncomputable def LS (U : List Bool) (m : ℕ) : ℕ := sSup {k | ∃ x, Stk m x ∧ k = om U x m}

lemma om_le (U : List Bool) (x : ℕ → ℤ → Bool) (m : ℕ) : om U x m ≤ m := by
  classical
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma bdd_LS (U : List Bool) (m : ℕ) : BddAbove {k | ∃ x, Stk m x ∧ k = om U x m} :=
  ⟨m, by rintro _ ⟨x, -, rfl⟩; exact om_le _ _ _⟩

lemma om_le_LS {U : List Bool} {m : ℕ} {x : ℕ → ℤ → Bool} (h : Stk m x) : om U x m ≤ LS U m :=
  le_csSup (bdd_LS U m) ⟨x, h, rfl⟩

lemma iterate_mem (Y : Sh B) {y : ℤ → Bool} (hy : y ∈ Y.1) (k : ℕ) : DD^[k] y ∈ (T^[k] Y).1 := by
  induction k with
  | zero => exact hy
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ⟨_, ih, rfl⟩

lemma stk_of_mem {y : ℤ → Bool} (hy : y ∈ Xs) (m : ℕ) : Stk m fun i => DD^[m - 1 - i] y := by
  intro i hi
  refine ⟨noTri_of_mem_Xs ((T^[m - 1 - (i + 1)] (full BX)).2.sub (iterate_mem (full BX) hy _)), ?_⟩
  change DD (DD^[m - 1 - (i + 1)] y) = _
  rw [← Function.iterate_succ_apply' DD]
  congr 2; omega

lemma exists_LS (U : List Bool) (m : ℕ) : ∃ x, Stk m x ∧ om U x m = LS U m := by
  obtain ⟨y, hy⟩ := nonempty_Xs
  obtain ⟨x, h1, h2⟩ := Nat.sSup_mem (s := {k | ∃ x, Stk m x ∧ k = om U x m})
    ⟨_, _, stk_of_mem hy m, rfl⟩ (bdd_LS U m)
  exact ⟨x, h1, h2.symm⟩

lemma LS_le (U : List Bool) (m : ℕ) : LS U m ≤ m := by
  obtain ⟨x, -, h⟩ := exists_LS U m; exact h ▸ om_le _ _ _

lemma LS_add (U : List Bool) (m n : ℕ) : LS U (m + n) ≤ LS U m + LS U n := by
  classical
  obtain ⟨x, h1, h2⟩ := exists_LS U (m + n)
  have h3 : om U x (m + n) = om U x m + om U (fun i => x (m + i)) n := by
    simp only [om, Finset.card_filter]; rw [Finset.sum_range_add]
  rw [← h2, h3]
  exact Nat.add_le_add (om_le_LS fun i hi => h1 i (by omega))
    (om_le_LS fun i hi => h1 (m + i) (by omega))

/-- `1 - d(U) ≤ L_U(m)/m`. -/
lemma le_LS (U : List Bool) (m : ℕ) : m * (1 - dU U) ≤ LS U m := by
  classical
  obtain ⟨ρ, hρ, h⟩ := (variational U).2.2.1
  have := hρ.1
  set A : Set (Sh BX) := {Y | U ∈ Lg Y.1}ᶜ
  have hm : MeasurableSet A := (isClopen_occ U).isOpen.measurableSet.compl
  have hi : ∀ j, Measurable (T (B := BX))^[j] := fun j => hρ.2.measurable.iterate j
  have h1 : ∀ Y : Sh BX, ∑ j ∈ Finset.range m, ((T^[j]) ⁻¹' A).indicator (fun _ => (1 : ℝ)) Y ≤
      LS U m := by
    intro Y
    obtain ⟨y, hy⟩ := Y.2.ne
    refine le_trans ?_ (Nat.cast_le.2 (om_le_LS (stk_of_mem (Y.2.sub hy) m)))
    rw [om, Finset.card_filter, ← Finset.sum_range_reflect]; push_cast
    refine Finset.sum_le_sum fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    by_cases h' : U ∈ Lg (T^[m - 1 - j] Y).1
    · rw [Set.indicator_of_notMem (show Y ∉ (T^[m - 1 - j]) ⁻¹' A from fun h'' => h'' h')]
      split_ifs <;> simp
    · have h2 : ¬ Oc U (DD^[m - 1 - j] y) := fun ⟨a, ha⟩ => h' ⟨_, iterate_mem Y hy _, a, ha⟩
      rw [Set.indicator_of_mem (show Y ∈ (T^[m - 1 - j]) ⁻¹' A from h'), ite_eq_left h2]
  have h2 : ∀ j, Integrable (((T^[j]) ⁻¹' A).indicator fun _ => (1 : ℝ)) ρ := fun j =>
    (integrable_const _).indicator (hi _ hm)
  have h3 := integral_mono (μ := ρ) (integrable_finsetSum _ fun j _ => h2 j)
    (integrable_const (LS U m : ℝ)) h1
  rw [integral_finsetSum _ fun j _ => h2 j] at h3
  simp only [integral_indicator_const _ (hi _ hm), smul_eq_mul, mul_one,
    (hρ.2.iterate _).measureReal_preimage hm.nullMeasurableSet] at h3
  have h4 : ρ.real A = 1 - dU U := by
    rw [h]; exact probReal_compl_eq_one_sub (isClopen_occ U).isOpen.measurableSet
  simp only [h4, Finset.sum_const, Finset.card_range, nsmul_eq_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at h3
  exact h3

/-- A `Δ`-invariant law on all rows, carried by `X`, gives an invariant law on `X`. -/
lemma law_on_X {μ : Measure (ℤ → Bool)} [IsProbabilityMeasure μ] (h1 : MeasurePreserving DD μ μ)
    (h2 : ∀ᵐ x ∂μ, x ∈ Xs) : ∃ lam : Measure BX.Z, IsProbabilityMeasure lam ∧
      MeasurePreserving DZ1 lam lam ∧ lam.map Subtype.val = μ := by
  have hE : MeasurableEmbedding (Subtype.val : BX.Z → ℤ → Bool) :=
    MeasurableEmbedding.subtype_coe measurableSet_Xs
  have hmap : (μ.comap (Subtype.val : BX.Z → ℤ → Bool)).map Subtype.val = μ := by
    rw [hE.map_comap, Subtype.range_coe_subtype]
    exact Measure.restrict_eq_self_of_ae_mem h2
  have hp : IsProbabilityMeasure (μ.comap (Subtype.val : BX.Z → ℤ → Bool)) := by
    refine ⟨?_⟩
    rw [← Set.preimage_univ (f := (Subtype.val : BX.Z → ℤ → Bool)),
      ← hE.map_apply, hmap, measure_univ]
  refine ⟨_, hp, ⟨continuous_DZ1.measurable, ?_⟩, hmap⟩
  refine hE.map_injective ?_
  rw [Measure.map_map measurable_subtype_coe continuous_DZ1.measurable, hmap,
    show (Subtype.val : BX.Z → ℤ → Bool) ∘ DZ1 = DD ∘ Subtype.val from rfl,
    ← Measure.map_map h1.measurable measurable_subtype_coe, hmap, h1.map_eq]

/-- **Limit laws of stacks.** The empirical row laws of taller and taller stacks have a limit which
is a `Δ`-invariant law on `X`. -/
theorem exists_stack_law {x : ℕ → ℕ → ℤ → Bool} (hx : ∀ m, Stk m (x m)) :
    ∃ (lam : Measure BX.Z) (V : Ultrafilter ℕ), IsProbabilityMeasure lam ∧
      MeasurePreserving DZ1 lam lam ∧ (V : Filter ℕ) ≤ atTop ∧
      ∀ A : Set (ℤ → Bool), IsClopen A → Tendsto (fun n : ℕ =>
        (∑ i ∈ Finset.range n, A.indicator (1 : (ℤ → Bool) → ℝ) (x n i)) / n) V
        (𝓝 (lam.real (Subtype.val ⁻¹' A))) := by
  let y : ℕ → ℤ → Bool := fun m => x m (m - 1)
  have hy : ∀ m k, k < m → DD^[k] (y m) = x m (m - 1 - k) := by
    intro m k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega)]
      have := (hx m (m - 1 - (k + 1)) (by omega)).2
      rwa [show m - 1 - (k + 1) + 1 = m - 1 - k by omega] at this
  obtain ⟨μ, V, hV, hinv, hlim⟩ := exists_invariant_limit continuous_DD y tendsto_id
  -- the limit is carried by `X`
  have hN : ∀ᵐ x ∂(μ : Measure (ℤ → Bool)), NoTri x := by
    refine ae_all_iff.2 fun z => ?_
    set A : Set (ℤ → Bool) := {x | x z = x (z + 1) ∧ x (z + 1) = x (z + 2)}
    have hA : IsClopen A := (isClopen_discrete {p : Bool × Bool × Bool | p.1 = p.2.1 ∧ p.2.1 = p.2.2})
      |>.preimage (f := fun x : ℤ → Bool => (x z, x (z + 1), x (z + 2))) (by fun_prop)
    have h2 := tendsto_birkhoffAverage_indicator hlim hA
    have h3 : Tendsto (fun n : ℕ => (1 : ℝ) / n) V (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mono_left hV
    have h4 : (μ : Measure (ℤ → Bool)).real A ≤ 0 := by
      refine le_of_tendsto_of_tendsto' h2 h3 fun n => ?_
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, id_eq]
      rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ k ∈ Finset.range n, A.indicator (1 : (ℤ → Bool) → ℝ) (DD^[k] (y n))
          ≤ ∑ k ∈ Finset.range n, if k = n - 1 then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk := Finset.mem_range.1 hk
            split_ifs with h
            · exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
            · rw [Set.indicator_of_notMem]
              rw [hy n k hk]
              have := (hx n (n - 1 - k - 1) (by omega)).1
              rw [show n - 1 - k - 1 + 1 = n - 1 - k by omega] at this
              exact this z
        _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> simp
    have h5 : (μ : Measure (ℤ → Bool)) A = 0 :=
      (measureReal_eq_zero_iff).1 (le_antisymm h4 measureReal_nonneg)
    exact measure_mono_null (fun x hx => not_not.1 hx) h5
  have hX : ∀ᵐ x ∂(μ : Measure (ℤ → Bool)), x ∈ Xs :=
    (ae_all_iff.2 fun i => (hinv.iterate i).quasiMeasurePreserving.ae hN).mono fun x hx =>
      mem_Xs_of_iterates hx
  obtain ⟨lam, h1, h2, h3⟩ := law_on_X hinv hX
  refine ⟨lam, V, h1, h2, hV, fun A hA => ?_⟩
  rw [← map_measureReal_apply measurable_subtype_coe hA.isOpen.measurableSet, h3]
  refine (tendsto_birkhoffAverage_indicator hlim hA).congr fun n => ?_
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, id_eq]
  rw [div_eq_inv_mul, ← Finset.sum_range_reflect]
  congr 1
  exact Finset.sum_congr rfl fun k hk => by
    have := Finset.mem_range.1 hk
    rw [hy n (n - 1 - k) (by omega), show n - 1 - (n - 1 - k) = k by omega]

/-- The limit of `L_U(m)/m` is at most `1 - d(U)`. -/
lemma LS_limit {U : List Bool} {l : ℝ} (hl : Tendsto (fun m => (LS U m : ℝ) / m) atTop (𝓝 l)) :
    l ≤ 1 - dU U := by
  classical
  choose x hx hxm using exists_LS U
  obtain ⟨lam, V, h1, h2, hV, hlim⟩ := exists_stack_law hx
  let A : ℕ → Set (ℤ → Bool) := fun L => {x | ¬ U <:+: Bl L x}
  have hA : ∀ L, IsClopen (A L) := fun L => isClosed_wd (-L) (2 * L + 1) fun w => ¬ U <:+: w
  have hmA : ∀ L, MeasurableSet ((Subtype.val : BX.Z → ℤ → Bool) ⁻¹' A L) := fun L =>
    measurable_subtype_coe (hA L).isOpen.measurableSet
  have h4 : ∀ L, l ≤ lam.real (Subtype.val ⁻¹' A L) := by
    intro L
    refine le_of_tendsto_of_tendsto' (hl.mono_left hV) (hlim _ (hA L)) fun n => ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    rw [← hxm n, om, Finset.card_filter]; push_cast
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with h
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · rw [Set.indicator_of_mem]; · simp
      rintro ⟨P, R, hPR⟩
      refine h ⟨-L + P.length, ?_⟩
      have e : 2 * L + 1 = P.length + U.length + R.length := by
        have := congrArg length hPR; simp [Bl, length_wd] at this; omega
      rw [Bl, e, wd_add, wd_add] at hPR
      exact (append_inj (append_inj hPR (by simp)).1 (by simp)).2.symm
  have hmono : Antitone fun L => (Subtype.val : BX.Z → ℤ → Bool) ⁻¹' A L :=
    fun L L' h y hy h' => hy (h'.trans (Bl_infix h _))
  have h5 := tendsto_measure_iInter_atTop (μ := lam)
    (fun L => (hmA L).nullMeasurableSet) hmono ⟨0, measure_ne_top _ _⟩
  have h6 : l ≤ lam.real (⋂ L, (Subtype.val : BX.Z → ℤ → Bool) ⁻¹' A L) :=
    ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h5) h4
  have h7 := dU_le (U := U) (stat_map_Ob h1 h2)
  have hO : MeasurableSet {Y : Sh BX | U ∈ Lg Y.1} := (isClopen_occ U).isOpen.measurableSet
  rw [map_measureReal_apply measurable_Ob hO] at h7
  have h8 : (⋂ L, (Subtype.val : BX.Z → ℤ → Bool) ⁻¹' A L) ⊆ (Ob ⁻¹' {Y : Sh BX | U ∈ Lg Y.1})ᶜ := by
    intro y hy hy'
    obtain ⟨a, ha⟩ := mem_Lg_Ob.1 hy'
    refine Set.mem_iInter.1 hy (a.natAbs + U.length) ?_
    rw [Bl]; nth_rewrite 1 [← ha]
    exact wd_sub _ (by omega) (by omega)
  have h9 := (h6.trans (measureReal_mono h8))
  rw [probReal_compl_eq_one_sub (measurable_Ob hO)] at h9
  linarith

/-- **Proposition 6.1.** `1 - d(U) = lim_m L_U(m)/m = inf_{m ≥ 1} L_U(m)/m`. -/
theorem prop61 (U : List Bool) :
    Tendsto (fun m => (LS U m : ℝ) / m) atTop (𝓝 (1 - dU U)) ∧
    IsGLB ((fun m : ℕ => (LS U m : ℝ) / m) '' Set.Ici 1) (1 - dU U) := by
  have hs : Subadditive fun m => (LS U m : ℝ) := fun m n => by
    beta_reduce; exact_mod_cast LS_add U m n
  have hb : BddBelow (Set.range fun m : ℕ => (LS U m : ℝ) / m) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; positivity⟩
  have h1 := hs.tendsto_lim hb
  have h2 : ∀ m : ℕ, 1 ≤ m → 1 - dU U ≤ (LS U m : ℝ) / m := fun m hm => by
    rw [le_div_iff₀ (by exact_mod_cast hm), mul_comm]; exact le_LS U m
  have h3 : hs.lim = 1 - dU U := le_antisymm (LS_limit h1)
    (ge_of_tendsto h1 (by filter_upwards [eventually_ge_atTop 1] with m hm using h2 m hm))
  refine ⟨h3 ▸ h1, ?_, fun b hb' => ?_⟩
  · rintro _ ⟨m, hm, rfl⟩; exact h2 m hm
  · refine ge_of_tendsto (h3 ▸ h1) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm using hb' ⟨m, hm, rfl⟩

end DZ
end Kol
