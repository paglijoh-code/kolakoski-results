import CtLow
import KolakoskiCore.DZFairMeas

/-!
# The contact set: the fair law

Public note: `results/returns/contact-set`, "The fair law", Lemma 1.3 and Theorem 5.1.
`EU f` is the mean of `f` over the types when the letter is uniform and the ray has the fair law
`fm`. `F3` is the fact (F3) quoted from `results/returns/packing-ratio`.
-/

namespace Kol
namespace Ct
open DZ DZ.Ray Filter Topology MeasureTheory
open scoped ENNReal NNReal

lemma measurable_cons (i : Bool) : Measurable (cons i) :=
  (continuous_of_agr fun n => ⟨n, fun _ _ h => (cons_congr.2 h).mono (by omega)⟩).measurable
lemma measurable_g (i : Bool) : Measurable (Ray.g i) :=
  (continuous_of_agr fun n => ⟨n, fun _ _ h => g_congr h⟩).measurable
lemma measurable_tl' : Measurable (tl : R → R) :=
  (continuous_of_agr fun n => ⟨n+1, fun _ _ h => h.tl⟩).measurable

lemma fm_succ (n : ℕ) (v w : R) : fm (Cy (n+1) v) = 2⁻¹ * fm (Cy n w) := by
  rw [fm_Cy, fm_Cy, pow_succ, mul_comm, ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num

lemma cons_pre (i : Bool) (n : ℕ) (v : R) :
    cons i ⁻¹' Cy (n+1) v = if v 0 = i then Cy n (tl v) else ∅ := by
  ext u
  rw [Set.mem_preimage, mem_Cy, agr_succ]
  split_ifs with h
  · simp [h, mem_Cy]
  · simp [Ne.symm h]

/-- The first letter of a fair ray is fair and independent of the rest. -/
lemma fm_half : fm = (2⁻¹ : ℝ≥0∞) • (fm.map (cons false) + fm.map (cons true)) := by
  refine ext_Cy fun n v => ?_
  rw [smul_apply, add_apply, Measure.map_apply (measurable_cons _)
    (measurableSet_Cy _ _), Measure.map_apply (measurable_cons _) (measurableSet_Cy _ _),
    smul_eq_mul]
  rcases n with _ | n
  · have h : ∀ v : R, Cy 0 v = Set.univ := fun v => Set.eq_univ_of_forall fun w k hk => by omega
    rw [h, Set.preimage_univ, Set.preimage_univ, measure_univ, one_add_one_eq_two,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  · rw [cons_pre, cons_pre, fm_succ n v (tl v)]
    cases v 0 <;> simp

lemma fm_g (i : Bool) : fm.map (Ray.g i) = fm := by
  refine ext_Cy fun n v => ?_
  rw [Measure.map_apply (measurable_g i) (measurableSet_Cy _ _)]
  have : Ray.g i ⁻¹' Cy n v = Cy n (gi i v) := by
    ext u
    rw [Set.mem_preimage, mem_Cy, mem_Cy]
    exact ⟨fun h => by have := gi_congr (c := i) h; rwa [gi_g] at this,
      fun h => by have := g_congr (c := i) h; rwa [g_gi] at this⟩
  rw [this, fm_Cy, fm_Cy]

lemma lint_half {F : R → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v, F v ∂fm = 2⁻¹ * (∫⁻ u, F (cons false u) ∂fm + ∫⁻ u, F (cons true u) ∂fm) := by
  conv_lhs => rw [fm_half]
  rw [lintegral_smul_measure, lintegral_add_measure, lintegral_map hF (measurable_cons _),
    lintegral_map hF (measurable_cons _), smul_eq_mul]

/-- The mean over the types. -/
noncomputable def EU (f : Bool → R → ℝ≥0∞) : ℝ≥0∞ :=
  2⁻¹ * (∫⁻ v, f false v ∂fm + ∫⁻ v, f true v ∂fm)

variable {c : ℝ≥0∞} {f f' : Bool → R → ℝ≥0∞}

lemma meas_pair (hf : ∀ s, Measurable (f s)) {φ : Bool → R → R} (hφ : ∀ i, Measurable (φ i)) :
    Measurable fun v : R => f (v 0) (φ (v 0) (tl v)) := by
  have h : (fun v : R => f (v 0) (φ (v 0) (tl v))) =
      fun v => if v 0 = true then f true (φ true (tl v)) else f false (φ false (tl v)) := by
    funext v; cases h : v 0 <;> simp
  rw [h]
  exact Measurable.ite (show MeasurableSet ((fun v : R => v 0) ⁻¹' {true}) from
    measurable_pi_apply 0 (measurableSet_singleton true))
    ((hf _).comp ((hφ _).comp measurable_tl')) ((hf _).comp ((hφ _).comp measurable_tl'))

lemma meas_Tc (hf : ∀ s, Measurable (f s)) (s : Bool) : Measurable (Tc c f s) := by
  have h1 := meas_pair hf (φ := fun _ u => u) fun _ => measurable_id
  have h2 := meas_pair hf (φ := fun i u => Ray.g i u) measurable_g
  unfold Tc
  cases s
  · simpa using h1.const_mul c
  · simpa using (h1.add h2).const_mul c

lemma meas_iter (hf : ∀ s, Measurable (f s)) (n : ℕ) : ∀ s, Measurable ((Tc c)^[n] f s) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact meas_Tc ih

lemma meas_lh (h : ℕ) (s : Bool) : Measurable (lh c h s) := (lh_cont c h s).measurable
lemma meas_ll (s : Bool) : Measurable (ll c s) := by
  have : ll c s = fun v => ⨆ h, lh c h s v := rfl
  rw [this]; exact Measurable.iSup fun h => meas_lh h s

lemma EU_mono (h : ∀ s v, f s v ≤ f' s v) : EU f ≤ EU f' :=
  mul_le_mul' le_rfl (add_le_add (lintegral_mono (h _)) (lintegral_mono (h _)))

lemma EU_add (hf : ∀ s, Measurable (f s)) : EU (fun s v => f s v + f' s v) = EU f + EU f' := by
  rw [EU, lintegral_add_left (hf _), lintegral_add_left (hf _), EU, EU]; ring

lemma EU_mul (a : ℝ≥0∞) (hf : ∀ s, Measurable (f s)) : EU (fun s v => a * f s v) = a * EU f := by
  rw [EU, lintegral_const_mul _ (hf _), lintegral_const_mul _ (hf _), EU]; ring

lemma EU_Ib : EU Ib = 2⁻¹ := by simp [EU, Ib]

lemma int_first (hf : ∀ s, Measurable (f s)) : ∫⁻ v, f (v 0) (tl v) ∂fm = EU f := by
  rw [lint_half (meas_pair hf (φ := fun _ u => u) fun _ => measurable_id)]; rfl

lemma int_second (hf : ∀ s, Measurable (f s)) :
    ∫⁻ v, f (v 0) (Ray.g (v 0) (tl v)) ∂fm = EU f := by
  rw [lint_half (meas_pair hf (φ := fun i u => Ray.g i u) measurable_g)]
  have h : ∀ i, ∫⁻ u, f i (Ray.g i u) ∂fm = ∫⁻ u, f i u ∂fm := fun i => by
    conv_rhs => rw [← fm_g i]
    rw [lintegral_map (hf i) (measurable_g i)]
  exact congrArg _ (congrArg₂ _ (h false) (h true))

lemma int_Tc (hf : ∀ s, Measurable (f s)) (s : Bool) :
    ∫⁻ v, Tc c f s v ∂fm = c * ((if s then 2 else 1) * EU f) := by
  have h1 := meas_pair hf (φ := fun _ u => u) fun _ => measurable_id
  have h2 := meas_pair hf (φ := fun i u => Ray.g i u) measurable_g
  unfold Tc
  cases s
  · simp only [Bool.false_eq_true, ite_false, add_zero]
    rw [lintegral_const_mul _ h1, int_first hf, one_mul]
  · simp only [ite_true]
    have h3 : Measurable fun v : R => f (v 0) (tl v) + f (v 0) (Ray.g (v 0) (tl v)) := h1.add h2
    rw [lintegral_const_mul _ h3, lintegral_add_left h1, int_first hf, int_second hf,
      two_mul]

/-- `T_c` multiplies the mean by `3c/2`. -/
lemma EU_Tc (hf : ∀ s, Measurable (f s)) : 2 * EU (Tc c f) = 3 * c * EU f := by
  rw [EU, int_Tc hf, int_Tc hf, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  simp only [Bool.false_eq_true, ite_false, ite_true]; ring

/-- `T` preserves the mean. -/
lemma EU_T (hf : ∀ s, Measurable (f s)) : EU (Tc qa f) = EU f := by
  have h := EU_Tc (c := qa) hf
  rw [qa_three] at h
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).1 h

lemma EU_iter (hf : ∀ s, Measurable (f s)) (n : ℕ) : EU ((Tc qa)^[n] f) = EU f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', EU_T (meas_iter hf n), ih]

/-- `E_U Z_j = 1`. -/
lemma EU_Zn (n : ℕ) : EU (Zn n) = 1 := by
  have h : Zn n = (Tc qa)^[n] fun _ _ => 1 := by funext s v; exact (Zn_iter n s v).symm
  rw [h, EU_iter fun _ => measurable_const]
  simp only [EU, lintegral_const, measure_univ, mul_one, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma cut_one {F : Bool → R → ℝ≥0∞} (hF : ∀ s, Measurable (F s)) {φ : Bool → R → R}
    (hφ : ∀ i, Measurable (φ i)) (n : ℕ) (w : R) :
    ∫⁻ v in Cy (n+1) w, F (v 0) (φ (v 0) (tl v)) ∂fm =
      2⁻¹ * ∫⁻ u in Cy n (tl w), F (w 0) (φ (w 0) u) ∂fm := by
  have hm := meas_pair hF hφ
  rw [← lintegral_indicator (measurableSet_Cy _ _), lint_half (hm.indicator (measurableSet_Cy _ _)),
    ← lintegral_indicator (measurableSet_Cy _ _)]
  congr 1
  have key : ∀ i u, (Cy (n+1) w).indicator (fun v => F (v 0) (φ (v 0) (tl v))) (cons i u) =
      if w 0 = i then (Cy n (tl w)).indicator (fun u => F (w 0) (φ (w 0) u)) u else 0 := by
    intro i u
    have h1 : cons i u ∈ Cy (n+1) w ↔ w 0 = i ∧ u ∈ Cy n (tl w) := by
      rw [mem_Cy, agr_succ, eq_comm]; rfl
    by_cases h2 : w 0 = i
    · subst h2
      by_cases h3 : u ∈ Cy n (tl w)
      · rw [Set.indicator_of_mem (h1.2 ⟨rfl, h3⟩), ite_eq_left rfl, Set.indicator_of_mem h3]; rfl
      · rw [Set.indicator_of_notMem fun h => h3 (h1.1 h).2, ite_eq_left rfl,
          Set.indicator_of_notMem h3]
    · rw [Set.indicator_of_notMem fun h => h2 (h1.1 h).1, ite_eq_right h2]
  simp only [key]
  cases w 0 <;> simp

lemma cut_g {F : R → ℝ≥0∞} (hF : Measurable F) (i : Bool) (n : ℕ) (w : R) :
    ∫⁻ u in Cy n w, F (Ray.g i u) ∂fm = ∫⁻ u in Cy n (Ray.g i w), F u ∂fm := by
  conv_rhs => rw [← fm_g i]
  rw [setLIntegral_map (measurableSet_Cy _ _) hF (measurable_g i)]
  congr 2
  ext u
  rw [Set.mem_preimage, mem_Cy, mem_Cy]
  exact ⟨g_congr, fun h => by have := gi_congr (c := i) h; rwa [gi_g, gi_g] at this⟩

/-- **(F3)** of the packing-ratio note, for every weight `c`: on the atom of the types that have
the letter `s` and a ray in a cylinder of length `n`, the mean of `T^{n+1} f` is `c^{n+1} L_{n+1}`
times the mean of `f`. For `c = 2/3` this is `E[T^j f | F_j] = Z_j E f`, `j = n+1`. -/
theorem F3 (hf : ∀ s, Measurable (f s)) (n : ℕ) : ∀ (s : Bool) (w : R),
    ∫⁻ v in Cy n w, (Tc c)^[n+1] f s v ∂fm =
      fm (Cy n w) * (c^(n+1) * (Ln (n+1) s w : ℝ≥0∞)) * EU f := by
  induction n with
  | zero =>
    intro s w
    have h : Cy 0 w = Set.univ := Set.eq_univ_of_forall fun w k hk => by omega
    rw [h, Measure.restrict_univ, measure_univ]
    change ∫⁻ v, Tc c f s v ∂fm = _
    rw [int_Tc hf, Ln_succ, Ln_zero, Ln_zero]
    cases s
    · simp
    · simp only [ite_true]; push_cast; ring
  | succ n ih =>
    intro s w
    set F := (Tc c)^[n+1] f with hF
    have hm : ∀ s, Measurable (F s) := meas_iter hf (n+1)
    have h1 := meas_pair hm (φ := fun _ u => u) fun _ => measurable_id
    have h2 := meas_pair hm (φ := fun i u => Ray.g i u) measurable_g
    have e1 := cut_one hm (φ := fun _ u => u) (fun _ => measurable_id) n w
    have e2 := cut_one hm (φ := fun i u => Ray.g i u) measurable_g n w
    rw [cut_g (hm _), ih] at e2
    rw [ih] at e1
    have e3 : fm (Cy n (Ray.g (w 0) (tl w))) = fm (Cy n (tl w)) := by rw [fm_Cy, fm_Cy]
    rw [e3] at e2
    rw [Function.iterate_succ_apply', ← hF, fm_succ n w (tl w), Ln_succ]
    unfold Tc
    cases s
    · simp only [Bool.false_eq_true, ite_false, add_zero]
      rw [lintegral_const_mul _ h1, e1]; ring
    · simp only [ite_true]
      have h3 : Measurable fun v : R => F (v 0) (tl v) + F (v 0) (Ray.g (v 0) (tl v)) := h1.add h2
      rw [lintegral_const_mul _ h3, lintegral_add_left h1, e1, e2]; push_cast; ring

/-- `b`, the fair mean of the packing value. -/
noncomputable def bb : ℝ≥0∞ := EU (ll qa)

lemma lint_ne_top (hb : EU f ≠ ∞) (s : Bool) : ∫⁻ v, f s v ∂fm ≠ ∞ := fun h => hb (by
  rw [EU]; cases s <;> rw [h] <;> simp [ENNReal.mul_top])

/-- When the mean is finite, `T^n l = l` almost everywhere. -/
lemma iter_ae (hb : bb ≠ ∞) (n : ℕ) (s : Bool) :
    (Tc qa)^[n] (ll qa) s =ᵐ[fm] ll qa s := by
  have hm := meas_iter (c := qa) (f := ll qa) meas_ll n
  have h1 : ∀ s, ∫⁻ v, (Tc qa)^[n] (ll qa) s v ∂fm ≤ ∫⁻ v, ll qa s v ∂fm := fun s =>
    lintegral_mono fun v => iter_ll_le qa n s v
  have h2 := EU_iter (f := ll qa) meas_ll n
  rw [EU, EU] at h2
  have h3 := (ENNReal.mul_right_inj (by norm_num) (by norm_num)).1 h2
  have hf := lint_ne_top (f := ll qa) hb
  refine ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall fun v => iter_ll_le qa n s v)
    ((h1 s).trans_lt (hf s).lt_top).ne (meas_ll s).aemeasurable ?_
  have h4 := h1 false
  have h5 := h1 true
  by_contra h6
  have h6 := not_le.1 h6
  refine absurd h3 (ne_of_lt ?_)
  cases s
  · exact ENNReal.add_lt_add_of_lt_of_le ((h5.trans_lt (hf true).lt_top).ne) h6 h5
  · exact ENNReal.add_lt_add_of_le_of_lt ((h4.trans_lt (hf false).lt_top).ne) h4 h6

lemma Zn_bb (hb : bb ≠ ∞) (n : ℕ) (w : R) : 1 ≤ Zn (n+1) true w * bb := by
  have h1 := F3 (c := qa) (f := ll qa) meas_ll n true w
  have h2 : ∫⁻ v in Cy n w, (Tc qa)^[n+1] (ll qa) true v ∂fm = ∫⁻ v in Cy n w, ll qa true v ∂fm :=
    lintegral_congr_ae (ae_restrict_of_ae (iter_ae hb (n+1) true))
  have h3 : fm (Cy n w) ≤ ∫⁻ v in Cy n w, ll qa true v ∂fm := by
    rw [← setLIntegral_one]; exact lintegral_mono fun v => one_le_ll qa v
  rw [← h2, h1, mul_assoc] at h3
  have hp : fm (Cy n w) ≠ 0 := by rw [fm_Cy]; simp
  nth_rw 1 [← mul_one (fm (Cy n w))] at h3
  exact (ENNReal.mul_le_mul_iff_right hp (measure_ne_top _ _)).1 h3

/-- **Lemma 1.3**: `b ≥ 1/c_*`, where `1/0 = ∞`. -/
theorem one_three : cs⁻¹ ≤ bb := by
  by_cases hb : bb = ∞
  · rw [hb]; exact le_top
  · have h : ∀ n, 1 ≤ cn (n+1) * bb := fun n => by
      obtain ⟨v, hv⟩ := mm_mem (n+1)
      have := Zn_bb hb n v
      rwa [Zn, hv] at this
    have h0 : bb ≠ 0 := fun h0 => by have := h 0; rw [h0, mul_zero] at this; simp at this
    rw [ENNReal.inv_le_iff_inv_le]
    refine le_iInf fun n => ?_
    rw [ENNReal.inv_le_iff_le_mul (fun _ => h0) fun h => absurd h hb, mul_comm]
    rcases n with _ | n
    · exact (h 1).trans (mul_le_mul' (cn_two_le.trans cn_values.1.ge) le_rfl)
    · exact h n

/-- `b` is the limit of the means of `l_h`. -/
lemma EU_ll (c : ℝ≥0∞) : EU (ll c) = ⨆ h, EU (lh c h) := by
  have h : ∀ s, ∫⁻ v, ll c s v ∂fm = ⨆ h, ∫⁻ v, lh c h s v ∂fm := fun s =>
    lintegral_iSup (fun h => meas_lh h s) fun i j e v => lh_mono c s v e
  rw [EU, h, h, ENNReal.iSup_add_iSup_of_monotone
    (fun i j e => lintegral_mono fun v => lh_mono c _ v e)
    (fun i j e => lintegral_mono fun v => lh_mono c _ v e), ENNReal.mul_iSup]
  rfl

/-! ### Contacts with equidistributed rows -/

/-- The law of the types: a fair letter and, independently, a fair ray. -/
noncomputable def UU : Measure (Bool × R) :=
  (2⁻¹ : ℝ≥0∞) • (fm.map (fun v => (false, v)) + fm.map (fun v => (true, v)))

lemma lint_UU {F : Bool × R → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, F t ∂UU = EU fun s v => F (s, v) := by
  rw [UU, lintegral_smul_measure, lintegral_add_measure, lintegral_map hF measurable_prodMk_left,
    lintegral_map hF measurable_prodMk_left, smul_eq_mul]; rfl

instance : IsProbabilityMeasure UU := ⟨by
  rw [← lintegral_one, lint_UU measurable_const]
  simp only [EU, lintegral_const, measure_univ, mul_one, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- The row-counting law: the type of a uniformly chosen letter of `W_n(2, v)`. -/
noncomputable def rowLaw (n : ℕ) (v : R) : Measure (Bool × R) :=
  (Ln n true v : ℝ≥0∞)⁻¹ • ((row n (true, v)).map Measure.dirac).sum

lemma lint_list {F : Bool × R → ℝ≥0∞} (hF : Measurable F) (L : List (Bool × R)) :
    ∫⁻ t, F t ∂(L.map Measure.dirac).sum = (L.map F).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons, List.sum_cons, lintegral_add_measure, ih, lintegral_dirac' _ hF,
      List.map_cons, List.sum_cons]

lemma Ln_ne (n : ℕ) (s : Bool) (v : R) : (Ln n s v : ℝ≥0∞) ≠ 0 :=
  Nat.cast_ne_zero.2 (Ln_pos n s v).ne'

instance (n : ℕ) (v : R) : IsProbabilityMeasure (rowLaw n v) := ⟨by
  rw [← lintegral_one, rowLaw, lintegral_smul_measure, lint_list measurable_const]
  simp only [List.map_const', List.sum_replicate, row_length, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Ln_ne _ _ _) (ENNReal.natCast_ne_top _)⟩

/-- `T^n f(2, v) = Z_n(v) ν_n(f)`. -/
theorem iter_rowLaw {F : Bool × R → ℝ≥0∞} (hF : Measurable F) (n : ℕ) (v : R) :
    (Tc qa)^[n] (fun s v => F (s, v)) true v = Zn n true v * ∫⁻ t, F t ∂rowLaw n v := by
  rw [iter_row, rowLaw, lintegral_smul_measure, lint_list hF, Zn, smul_eq_mul, mul_assoc,
    ← mul_assoc (Ln n true v : ℝ≥0∞), ENNReal.mul_inv_cancel (Ln_ne _ _ _)
      (ENNReal.natCast_ne_top _), one_mul]

lemma cont_lh (c : ℝ≥0∞) (h : ℕ) : Continuous fun t : Bool × R => lh c h t.1 t.2 :=
  continuous_prod_of_discrete_left.2 fun s => lh_cont c h s

lemma lh_iter (h n : ℕ) : ∀ s v, (Tc qa)^[n] (lh qa h) s v ≤ ll qa s v := fun s v => by
  refine le_trans ?_ (iter_ll_le qa n s v)
  have : ∀ n s v, (Tc qa)^[n] (lh qa h) s v ≤ (Tc qa)^[n] (ll qa) s v := by
    intro n
    induction n with
    | zero => exact fun s v => lh_le_ll qa h s v
    | succ n ih =>
      intro s v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact Tc_mono le_rfl ih s v
  exact this n s v

/-- **Theorem 5.1(1)**: `Z_n(v) ν_n(l_h) ≤ 1` for a contact `v`. -/
theorem five_one_a {v : R} (hv : v ∈ Con) (n h : ℕ) :
    ∫⁻ t, lh qa h t.1 t.2 ∂rowLaw n v ≤ (Zn n true v)⁻¹ := by
  have h1 := iter_rowLaw (cont_lh qa h).measurable n v
  have h2 := lh_iter h n true v
  have h3 : ll qa true v = 1 := hv
  have h4 : Zn n true v * ∫⁻ t, lh qa h t.1 t.2 ∂rowLaw n v ≤ 1 := by
    rw [← h1, ← h3]; exact h2
  exact ENNReal.le_inv_iff_mul_le.2 (by rwa [mul_comm])

lemma lh_ne_top (h : ℕ) : ∀ s v, lh qa h s v ≠ ∞ := by
  induction h with
  | zero => intro s v; cases s <;> simp [lh, Ib]
  | succ h ih =>
    intro s v
    refine (max_lt ?_ ?_).ne
    · cases s <;> simp [Ib]
    · refine (ENNReal.mul_ne_top qa_ne_top (ENNReal.add_ne_top.2 ⟨ih _ _, ?_⟩)).lt_top
      split_ifs
      · exact ih _ _
      · exact ENNReal.zero_ne_top

/-- The row law as a point of the space of probability laws. -/
noncomputable def rowP (n : ℕ) (v : R) : ProbabilityMeasure (Bool × R) := ⟨rowLaw n v, inferInstance⟩

/-- The law of the types as a point of that space. -/
noncomputable def UP : ProbabilityMeasure (Bool × R) := ⟨UU, inferInstance⟩

/-- **Theorem 5.1(2)**: if the row laws of a contact converge weakly to the fair law along some
heights, then `Z_n → c_*` along these heights. -/
theorem five_one_b {v : R} (hv : v ∈ Con) {ι : Type*} {F : Filter ι} {n : ι → ℕ}
    (hw : Tendsto (fun i => rowP (n i) v) F (𝓝 UP)) :
    Tendsto (fun i => Zn (n i) true v) F (𝓝 cs) := by
  refine tendsto_order.2 ⟨fun d hd => ?_, fun d hd => ?_⟩
  · exact Eventually.of_forall fun i => hd.trans_le ((iInf_le _ _).trans (cn_le _ _))
  · have h1 : d⁻¹ < bb := (ENNReal.inv_lt_inv.2 hd).trans_le one_three
    rw [bb, EU_ll] at h1
    obtain ⟨h, hh⟩ := lt_iSup_iff.1 h1
    have hc : Continuous fun t : Bool × R => (lh qa h t.1 t.2).toNNReal :=
      ENNReal.continuousOn_toNNReal.comp_continuous (cont_lh qa h) fun t => lh_ne_top h _ _
    have h2 := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hw
      (BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩)
    have e : ∀ t : Bool × R, ((lh qa h t.1 t.2).toNNReal : ℝ≥0∞) = lh qa h t.1 t.2 := fun t =>
      ENNReal.coe_toNNReal (lh_ne_top h _ _)
    simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, e,
      rowP, UP, ProbabilityMeasure.coe_mk] at h2
    rw [lint_UU (cont_lh qa h).measurable] at h2
    filter_upwards [h2.eventually_const_lt hh] with i hi
    exact ENNReal.inv_lt_inv.1 (hi.trans_le (five_one_a hv (n i) h))

end Ct
end Kol
#print axioms Kol.Ct.one_three
#print axioms Kol.Ct.five_one_b
