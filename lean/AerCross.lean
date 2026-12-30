import AerFair

/-! Lemmas 3 and 4 of `results/measures/almost-every-row`: crossing, and almost every `Φ(β)` is a
row; and the zero–one law for the shift of fair colours. -/
namespace Kol.Aer
open Kol.DZ Kol.DZ.Ray List MeasureTheory Filter Topology
open Kol.Ct (measurable_cons)
open scoped ENNReal

variable {β γ : R} {n m : ℕ} {c : Bool} {u v w : List Bool}

lemma meas_of_agr (n : ℕ) {S : Set R} (h : ∀ {β γ}, Agr n β γ → (β ∈ S ↔ γ ∈ S)) :
    MeasurableSet S := (isClopen_of_agr n h).isClosed.measurableSet

/-- The first `n` letters are independent of the others. -/
theorem indep (n : ℕ) : ∀ {S A : Set R}, (∀ {β γ}, Agr n β γ → (β ∈ S ↔ γ ∈ S)) → MeasurableSet A →
    fm (S ∩ tl^[n] ⁻¹' A) = fm S * fm A := by
  induction n with
  | zero =>
    intro S A h _
    rcases S.eq_empty_or_nonempty with rfl | ⟨β, hb⟩
    · simp
    · have : S = Set.univ := Set.eq_univ_of_forall fun γ => (h fun k hk => absurd hk k.not_lt_zero).1 hb
      rw [this, measure_univ, one_mul, Set.univ_inter]; rfl
  | succ n ih =>
    intro S A h hA
    have hS := meas_of_agr (n + 1) h
    have hi (i : Bool) : fm (Ray.cons i ⁻¹' (S ∩ tl^[n + 1] ⁻¹' A)) =
        fm (Ray.cons i ⁻¹' S) * fm A := by
      refine Eq.trans ?_ (ih (S := Ray.cons i ⁻¹' S) (fun {β γ} e => h fun k hk => ?_) hA)
      · rfl
      · cases k with
        | zero => rfl
        | succ k => exact e k (by omega)
    rw [fm_split_two (hS.inter (measurable_tl_iter _ hA)), fm_split_two hS, hi, hi]
    ring

lemma fm_letter (c : Bool) : fm {β | β 0 = c} = 2⁻¹ := by
  have : {β : R | β 0 = c} = Cy 1 fun _ => c := by
    ext β
    exact ⟨fun h k hk => by obtain rfl : k = 0 := by omega
                            exact h, fun h => h 0 Nat.one_pos⟩
  rw [this, fm_Cy, pow_one, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

lemma meas_letter (n : ℕ) (c : Bool) : MeasurableSet {β : R | β n = c} :=
  (measurable_pi_apply n : Measurable fun β : R => β n) (measurableSet_singleton c)

lemma indep_letter {S : Set R} (h : ∀ {β γ}, Agr n β γ → (β ∈ S ↔ γ ∈ S)) (c : Bool) :
    fm (S ∩ {β | β n = c}) = fm S * 2⁻¹ := by
  rw [← fm_letter c, ← indep n h (meas_letter 0 c)]
  congr 2; ext β
  simp [tl_iter_apply]

lemma fm_tl {A : Set R} (hA : MeasurableSet A) (n : ℕ) : fm (tl^[n] ⁻¹' A) = fm A := by
  have := indep n (S := Set.univ) (fun _ => Iff.rfl) hA
  rwa [Set.univ_inter, measure_univ, one_mul] at this

/-- `β + τ^{(n)}` is fair. -/
theorem fm_fl (n : ℕ) : ∀ {S : Set R}, MeasurableSet S → fm (fl n ⁻¹' S) = fm S := by
  induction n with
  | zero =>
    intro S _
    congr 1; ext β
    have : fl 0 β = β := funext fun k => Bool.xor_false _
    rw [Set.mem_preimage, this]
  | succ n ih =>
    intro S hS
    have hs : Measurable fun β : R => (Uw n β).length.bodd := by
      refine measurable_to_bool ?_
      exact meas_of_agr n fun {β γ} h => by
        rw [Set.mem_preimage, Set.mem_preimage, show Uw n β = Uw n γ from Ew_congr _ _ h]
    have hf : Measurable (fl n) := (continuous_of_agr fun N => ⟨N + n, fun β γ h k hk => by
      by_cases t : k < n
      · exact fl_congr (h.mono (by omega)) k t
      · rw [fl, fl, xo, xo, h k (by omega), ta_congr n (h.mono (by omega))]⟩).measurable
    have hS' : MeasurableSet {γ : R | Ray.cons (γ 0) (fl n (tl γ)) ∈ S} := by
      have : {γ : R | Ray.cons (γ 0) (fl n (tl γ)) ∈ S} =
          ⋃ i, {γ : R | γ 0 = i} ∩ {γ | Ray.cons i (fl n (tl γ)) ∈ S} := by
        ext γ; simp
      rw [this]
      exact .iUnion fun i => (meas_letter 0 i).inter
        ((measurable_cons i).comp (hf.comp Ct.measurable_tl') hS)
    have e : fl (n + 1) ⁻¹' S = {β | Ray.cons (β 0 ^^ (Uw n (tl β)).length.bodd) (tl β) ∈
        {γ : R | Ray.cons (γ 0) (fl n (tl γ)) ∈ S}} := by
      ext β
      have : fl (n + 1) β = Ray.cons (β 0 ^^ (Uw n (tl β)).length.bodd) (fl n (tl β)) := by
        funext k; cases k <;> rfl
      rw [Set.mem_preimage, this]; rfl
    rw [e, fm_twist hs hS', fm_split_two hS', fm_split_two hS]
    have (i : Bool) : fm (Ray.cons i ⁻¹' {γ : R | Ray.cons (γ 0) (fl n (tl γ)) ∈ S}) =
        fm (Ray.cons i ⁻¹' S) := ih (measurable_cons i hS)
    rw [this, this]

/-! ### Lemma 3 -/

/-- `w` occurs in the `n`-fold expansion of `u`. -/
def Oe (u w : List Bool) (n : ℕ) : Set R := {β | w <:+: Ew u n β}

lemma Oe_agr {β γ : R} (h : Agr n β γ) : β ∈ Oe u w n ↔ γ ∈ Oe u w n := by
  rw [Oe, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Ew_congr _ _ h]

lemma Oe_meas (u w : List Bool) (n : ℕ) : MeasurableSet (Oe u w n) :=
  meas_of_agr n Oe_agr

/-- `w` occurs in exactly one of `W_n(1; v)` and `W_n(1; Av)`. -/
def Dn (w : List Bool) (n : ℕ) : Set R :=
  (Oe [false] w n \ fl n ⁻¹' Oe [false] w n) ∪ (fl n ⁻¹' Oe [false] w n \ Oe [false] w n)

lemma fl_meas (w : List Bool) (n : ℕ) : MeasurableSet (fl n ⁻¹' Oe [false] w n) :=
  meas_of_agr n fun {β γ} h => Oe_agr (β := fl n β) (γ := fl n γ) (fl_congr h)

lemma Dn_meas (w : List Bool) (n : ℕ) : MeasurableSet (Dn w n) :=
  ((Oe_meas _ _ _).diff (fl_meas _ _)).union ((fl_meas _ _).diff (Oe_meas _ _ _))

lemma top_split (u : List Bool) (w : List Bool) (n : ℕ) :
    fm.real (Oe u w (n + 1)) =
      (fm.real (Oe (E false u) w n) + fm.real (Oe (E true u) w n)) / 2 := by
  have key (i : Bool) : fm.real (Oe u w (n + 1) ∩ {β | β n = i}) = fm.real (Oe (E i u) w n) / 2 := by
    have : Oe u w (n + 1) ∩ {β | β n = i} = Oe (E i u) w n ∩ {β | β n = i} := by
      ext β
      refine and_congr_left fun h => ?_
      change w <:+: _ ↔ w <:+: _
      rw [Ew_top, show β n = i from h]
    rw [this, measureReal_def, indep_letter Oe_agr, ENNReal.toReal_mul, measureReal_def]
    simp [div_eq_mul_inv]
  rw [← measureReal_inter_add_sdiff (meas_letter n false), key false, add_div, ← key true]
  congr 2; ext β
  simp

/-- **Lemma 3**, first statement. -/
theorem three_cross (w : List Bool) : Tendsto (fun n => fm.real (Dn w n)) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n => fm.real (Oe [false] w n)
  let b : ℕ → ℝ := fun n => fm.real (Oe [true] w n)
  let q : ℕ → ℝ := fun n => fm.real (Oe [false, false] w n)
  have h1 (n) : b n = 2 * a (n + 1) - a n := by
    have : a (n + 1) = (a n + b n) / 2 := top_split [false] w n
    linarith
  have h2 (n) : q n ≤ 2 * b (n + 1) - b n := by
    have : b (n + 1) = (q n + fm.real (Oe [true, true] w n)) / 2 := top_split [true] w n
    have le : b n ≤ fm.real (Oe [true, true] w n) :=
      measureReal_mono fun β (h : w <:+: _) =>
        h.trans (Ew_prefix (u := [true]) ⟨[true], rfl⟩ n β).isInfix
    linarith
  have mono : Monotone fun n => a (n + 1) := monotone_nat_of_le_succ fun n =>
    measureReal_mono fun β (h : w <:+: _) => h.trans (Uw_succ_prefix (by omega) β).isInfix
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun n => a (n + 1)) atTop (𝓝 L) :=
    ⟨_, tendsto_atTop_ciSup mono ⟨1, by rintro _ ⟨n, rfl⟩; exact measureReal_le_one⟩⟩
  have ha : Tendsto a atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).1 hL
  have hb : Tendsto b atTop (𝓝 L) := by
    have := (hL.const_mul 2).sub ha
    rw [show 2 * L - L = L by ring] at this
    exact this.congr fun n => (h1 n).symm
  have up : Tendsto (fun n => 2 * (2 * b (n + 1) - b n) - 2 * a n) atTop (𝓝 0) := by
    have := ((((tendsto_add_atTop_iff_nat 1).2 hb).const_mul 2).sub hb).const_mul 2 |>.sub
      (ha.const_mul 2)
    rwa [show 2 * (2 * L - L) - 2 * L = 0 by ring] at this
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) up
  refine le_trans ?_ (sub_le_sub_right (mul_le_mul_of_nonneg_left (h2 n) two_pos.le) _)
  have sub : Oe [false] w n ∪ fl n ⁻¹' Oe [false] w n ⊆ Oe [false, false] w n := by
    rintro β (h | h)
    · exact IsInfix.trans h (Ew_prefix (u := [false]) ⟨[false], rfl⟩ n β).isInfix
    · refine IsInfix.trans h ?_
      rw [cross [false] n β]; exact (suffix_append _ _).isInfix
  have u := measureReal_mono (μ := fm) sub
  have e : fm.real (fl n ⁻¹' Oe [false] w n) = a n := by
    rw [measureReal_def, fm_fl n (Oe_meas _ _ _)]; rfl
  have x := measureReal_union_add_inter (μ := fm) (s := Oe [false] w n) (fl_meas w n)
  have y := measureReal_inter_add_sdiff (μ := fm) (s := Oe [false] w n) (fl_meas w n)
  have z := measureReal_inter_add_sdiff (μ := fm) (s := fl n ⁻¹' Oe [false] w n) (Oe_meas [false] w n)
  rw [Set.inter_comm] at z
  have t := measureReal_union_le (μ := fm) (Oe [false] w n \ fl n ⁻¹' Oe [false] w n)
    (fl n ⁻¹' Oe [false] w n \ Oe [false] w n)
  change fm.real (Dn w n) ≤ _ at t
  change _ ≤ 2 * q n - 2 * a n
  change _ + _ = a n + _ at x
  change _ + _ = a n at y
  change _ ≤ q n at u
  linarith

/-! ### Lemma 4 -/

lemma fm_block (c : Bool) (N m : ℕ) : fm {β | ∀ j < m, β (N + j) = c} = ENNReal.ofReal ((1 / 2) ^ m) := by
  rw [← fm_Cy m fun _ => c, ← fm_tl (measurableSet_Cy m _) N]
  congr 1; ext β
  simp only [Set.mem_preimage, mem_Cy, Agr, tl_iter_apply, Set.mem_ofPred_eq, add_comm N]

/-- A letter `c` comes again and again outside of sets whose probabilities tend to 0. -/
lemma ae_letter (c : Bool) {D : ℕ → Set R} (hD : Tendsto (fun n => fm (D n)) atTop (𝓝 0)) :
    ∀ᵐ β ∂fm, ∀ N, ∃ n ≥ N, β n = c ∧ β ∉ D n := by
  rw [ae_all_iff]; intro N
  rw [ae_iff]
  refine le_antisymm ?_ bot_le
  have h1 (m : ℕ) : fm {β | ¬ ∃ n ≥ N, β n = c ∧ β ∉ D n} ≤ ENNReal.ofReal ((1 / 2) ^ m) := by
    have lim : Tendsto (fun M => ENNReal.ofReal ((1 / 2) ^ m) + ∑ j ∈ Finset.range m, fm (D (M + j)))
        atTop (𝓝 (ENNReal.ofReal ((1 / 2) ^ m) + ∑ _j ∈ Finset.range m, 0)) :=
      tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ => (tendsto_add_atTop_iff_nat j).2 hD)
    rw [Finset.sum_const_zero, add_zero] at lim
    refine ge_of_tendsto lim (eventually_atTop.2 ⟨N, fun M hM => ?_⟩)
    rw [← fm_block (!c) M m]
    refine (measure_mono fun β hb => ?_).trans ((measure_union_le _ _).trans
      (add_le_add_right (measure_biUnion_finset_le _ _) _))
    by_cases t : ∀ j < m, β (M + j) = !c
    · exact .inl t
    · push Not at t
      obtain ⟨j, hj, e⟩ := t
      refine .inr (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hj)) ?_)
      by_contra hd
      exact hb ⟨M + j, by omega, by revert e; cases β (M + j) <;> cases c <;> decide, hd⟩
  refine ge_of_tendsto (x := atTop) ?_ (Eventually.of_forall h1)
  have := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num))
  rwa [ENNReal.ofReal_zero] at this

lemma ae_Gd : ∀ᵐ β ∂fm, Gd β := by
  filter_upwards [ae_letter true (D := fun _ => ∅) (by simp)] with β h N
  obtain ⟨n, hn, e, -⟩ := h N
  exact ⟨n, hn, e⟩

lemma sg_of_pr {y : ℕ → Bool} {M : ℕ} {p t : List Bool} (h : pr M y = p ++ (w ++ t)) :
    sg y p.length w.length = w := by
  have hn : M = p.length + (w.length + t.length) := by
    have := congrArg length h
    rwa [len_pr, length_append, length_append] at this
  rw [hn, pr_add, sg_add] at h
  have := (append_inj h (by rw [len_pr])).2
  exact (append_inj this (by rw [len_sg])).1

/-- **Lemma 4**, the case `i = 0`: almost every `Φ(β)` is a row. -/
theorem ae_row_Phi : ∀ᵐ β ∂fm, Row (Phi β) := by
  have h : ∀ᵐ β ∂fm, ∀ w : List Bool, ∀ N, ∃ n ≥ N, β n = false ∧ β ∉ Dn w n := by
    rw [ae_all_iff]; intro w
    refine ae_letter false ?_
    have := ENNReal.tendsto_ofReal (three_cross w)
    rw [ENNReal.ofReal_zero] at this
    exact this.congr fun n => ENNReal.ofReal_toReal (measure_ne_top _ _)
  filter_upwards [h, ae_Gd] with β h g K N
  obtain ⟨n1, h1, e1⟩ := (oy_Phi g).1 (oy_pr K (Phi β))
  obtain ⟨n2, h2, e2⟩ := Uw_long g N
  obtain ⟨n, hn, b, d⟩ := h (pr K (Phi β)) (n1 + n2)
  have o1 : β ∈ Oe [false] (pr K (Phi β)) n := e1.trans (Uw_mono h1 (by omega) β).isInfix
  have o2 : fl n β ∈ Oe [false] (pr K (Phi β)) n := by
    by_contra o2; exact d (.inl ⟨o1, o2⟩)
  have a := Phi_up 2 n g
  have t : pr 2 (Phi (tl^[n] β)) = [false, Phi (tl^[n] β) 1] := by
    have : Phi (tl^[n] β) 0 = false := by rw [Phi_zero, tl_iter_apply, zero_add, b]
    rw [← this]; simp [pr, DZ.Ray.pre]
  rw [t, cross [_] n β] at a
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  obtain ⟨s, s', o2⟩ := o2.trans (Ew_letter (Phi (tl^[r + 1] β) 1) r (fl (r + 1) β)).isInfix
  rw [← o2, append_assoc, ← append_assoc] at a
  have := sg_of_pr a
  rw [len_pr] at this
  refine ⟨_, ?_, sg_eq.1 this⟩
  have := (Uw_mono h2 (show n2 ≤ r + 1 by omega) β).length_le
  rw [length_append]; omega

lemma ae_iter {p : R → Prop} (h : ∀ᵐ β ∂fm, p β) (i : ℕ) : ∀ᵐ β ∂fm, p (tl^[i] β) := by
  have m : MeasurePreserving (tl^[i] : R → R) fm fm :=
    ⟨measurable_tl_iter i, Measure.ext fun A hA => by
      rw [Measure.map_apply (measurable_tl_iter i) hA, fm_tl hA]⟩
  exact m.quasiMeasurePreserving.ae h

/-- **Lemma 4.** For almost every `β` all `Φ(σⁱβ)` are rows. -/
theorem four : ∀ᵐ β ∂fm, ∀ i, Row (Phi (tl^[i] β)) := ae_all_iff.2 (ae_iter ae_row_Phi)

/-! ### Zero–one law -/

/-- An event that passes from `β` to `σβ` has probability 0 or 1. -/
theorem fair_zero_one {S : Set R} (hS : MeasurableSet S) (h : ∀ᵐ β ∂fm, β ∈ S → tl β ∈ S) :
    fm S = 0 ∨ fm S = 1 := by
  have one : S =ᵐ[fm] tl ⁻¹' S := by
    refine ae_eq_of_ae_subset_of_measure_ge h ?_ hS.nullMeasurableSet (measure_ne_top _ _)
    exact (fm_tl hS 1).le
  have it (n : ℕ) : S =ᵐ[fm] tl^[n] ⁻¹' S := by
    induction n with
    | zero => filter_upwards with β using Iff.rfl
    | succ n ih =>
      refine ih.trans ?_
      have := ae_iter one n
      filter_upwards [this] with β hb
      rw [Function.iterate_succ']; exact hb
  have ind (n : ℕ) (v : R) : fm (S ∩ Cy n v) = fm S * fm (Cy n v) := by
    rw [mul_comm, ← indep n (S := Cy n v) (fun {β γ} e => ?_) hS, Set.inter_comm]
    · exact measure_congr (by filter_upwards [it n] with β t using and_congr_right fun _ => t)
    · exact ⟨fun t k hk => (e k hk).symm.trans (t k hk), fun t k hk => (e k hk).trans (t k hk)⟩
  have ext : fm.restrict S = fm S • fm := ext_Cy fun n v => by
    rw [Measure.restrict_apply (measurableSet_Cy _ _), Set.inter_comm, ind, smul_apply, smul_eq_mul]
  have := congrArg (fun μ : Measure R => μ S) ext
  simp only [Measure.restrict_apply hS, Set.inter_self, smul_apply, smul_eq_mul] at this
  by_cases z : fm S = 0
  · exact .inl z
  · right
    have := (ENNReal.mul_eq_left z (measure_ne_top _ _)).1 this.symm
    exact this

end Kol.Aer
