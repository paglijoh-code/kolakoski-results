import TowEnt

/-! # One ray of the Kolakoski recursion: descendants and their shares

`results/measures/one-ray`, 4.1. The descendants of a set of places of one row take a share of every later
row. Under the length law `nm` = ν̃ these shares are martingales, so they converge almost surely. -/

namespace Kol.Tow
open Kol.DZ hiding lp
open Kol.DZ.Ray Kol.OM Filter Topology MeasureTheory

/-! ### Means under the length law -/

lemma int_nm {n : ℕ} {g : R → ℝ} (hg : DepN n g) : ∫ v, g v ∂nm = ∫ v, lr n v * g v ∂fm := by
  have hl : Measurable fun v => ENNReal.ofReal (lr n v) :=
    ((lr_dep n).measurable.mono (Fil.le n) le_rfl).ennreal_ofReal
  have e : nm.trim (Fil.le n) = (fm.withDensity fun v => ENNReal.ofReal (lr n v)).trim (Fil.le n) := by
    refine @Measure.ext _ (Fil n) _ _ fun S hS => ?_
    rw [trim_measurableSet_eq _ hS, trim_measurableSet_eq _ hS, withDensity_apply _ (Fil.le n _ hS),
      nm_Fil hS]
  rw [integral_trim (Fil.le n) hg.measurable.stronglyMeasurable, e,
    ← integral_trim (Fil.le n) hg.measurable.stronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hl (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun v => by
    simp only [ENNReal.toReal_ofReal (lr_pos n v).le, smul_eq_mul])

lemma dep_ind {n : ℕ} {g : R → ℝ} (hg : DepN n g) {A : Set R} (hA : MeasurableSet[Fil n] A) :
    DepN n (A.indicator g) := fun v w h => by
  have := (mem_Fil.1 hA) v w h
  by_cases hv : v ∈ A
  · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (this.1 hv), hg v w h]
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (mt this.2 hv)]

lemma set_nm {n : ℕ} {g : R → ℝ} (hg : DepN n g) {A : Set R} (hA : MeasurableSet[Fil n] A) :
    ∫ v in A, g v ∂nm = ∫ v in A, lr n v * g v ∂fm := by
  rw [← integral_indicator (Fil.le n _ hA), int_nm (dep_ind hg hA), ← integral_indicator (Fil.le n _ hA)]
  exact integral_congr_ae (ae_of_all _ fun v => by
    by_cases h : v ∈ A
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h])

lemma step_nm {n : ℕ} {f g : R → ℝ} (hf : DepN n f) (hg : DepN (n + 1) g)
    (h : ∀ v, (LL (n + 2) v : ℝ) * g v + LL (n + 2) (flp n v) * g (flp n v) = 3 * LL (n + 1) v * f v)
    {A : Set R} (hA : MeasurableSet[Fil n] A) : ∫ v in A, f v ∂nm = ∫ v in A, g v ∂nm := by
  have hd : DepN (n + 1) fun v => lr (n + 1) v * g v := fun v w e => by
    beta_reduce; rw [lr_dep _ _ _ e, hg _ _ e]
  rw [set_nm hf hA, set_nm hg (Fil.mono n.le_succ _ hA)]
  have h1 := setIntegral_flp hA hd.integrable
  have h2 : ∀ v, lr (n + 1) v * g v + lr (n + 1) (flp n v) * g (flp n v) = 2 * (lr n v * f v) := by
    intro v
    have p : (0 : ℝ) < (3 / 2) ^ n := by positivity
    have := h v
    unfold lr
    rw [pow_succ]
    field_simp
    linarith
  simp only [h2] at h1
  rw [integral_const_mul] at h1
  linarith

/-- The filtration of the letters from the date N on. -/
def FilS (N : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace R) where
  seq n := Fil (N + n)
  mono' _ _ h := Fil.mono (Nat.add_le_add_left h N)
  le' n := Fil.le (N + n)

/-- **Bounded martingales of the length law converge almost surely.** -/
theorem mart_conv {f : ℕ → R → ℝ} (N : ℕ) (hd : ∀ n, DepN (N + n) (f n)) {K : ℝ}
    (hb : ∀ n v, |f n v| ≤ K)
    (h : ∀ n v, (LL (N + n + 2) v : ℝ) * f (n + 1) v + LL (N + n + 2) (flp (N + n) v) * f (n + 1) (flp (N + n) v) =
      3 * LL (N + n + 1) v * f n v) :
    ∀ᵐ v ∂nm, ∃ c, Tendsto (fun n => f n v) atTop (𝓝 c) := by
  have hm : Martingale f (FilS N) nm := by
    refine martingale_of_setIntegral_eq_succ (fun n => (hd n).measurable.stronglyMeasurable)
      (fun n => (hd n).integrable) fun n A hA => ?_
    exact step_nm (hd n) (hd (n + 1)) (h n) hA
  refine hm.submartingale.exists_ae_tendsto_of_bdd (lt_of_le_of_lt (iSup_le fun n => ?_)
    (ENNReal.ofReal_lt_top (r := K)))
  refine (eLpNorm_le_of_ae_bound (C := K) (hd n).integrable.aestronglyMeasurable (ae_of_all _ fun v => by
    rw [Real.norm_eq_abs]; exact hb n v)).trans ?_
  rw [measure_univ, ENNReal.one_rpow, one_mul]

/-- Nonnegative martingales of the length law converge almost surely. -/
theorem mart_conv_nonneg {f : ℕ → R → ℝ} (N : ℕ) (hd : ∀ n, DepN (N + n) (f n)) (hb : ∀ n v, 0 ≤ f n v)
    (h : ∀ n v, (LL (N + n + 2) v : ℝ) * f (n + 1) v + LL (N + n + 2) (flp (N + n) v) * f (n + 1) (flp (N + n) v) =
      3 * LL (N + n + 1) v * f n v) :
    ∀ᵐ v ∂nm, ∃ c, Tendsto (fun n => f n v) atTop (𝓝 c) := by
  have hm : Martingale f (FilS N) nm := by
    refine martingale_of_setIntegral_eq_succ (fun n => (hd n).measurable.stronglyMeasurable)
      (fun n => (hd n).integrable) fun n A hA => ?_
    exact step_nm (hd n) (hd (n + 1)) (h n) hA
  refine hm.submartingale.exists_ae_tendsto_of_bdd (lt_of_le_of_lt (iSup_le fun n => ?_)
    (ENNReal.ofReal_lt_top (r := ∫ v, f 0 v ∂nm)))
  rw [eLpNorm_one_eq_lintegral_eNorm (hd n).integrable.aestronglyMeasurable]
  have : ∀ v, ‖f n v‖ₑ = ENNReal.ofReal (f n v) := fun v => Real.eNorm_of_nonneg (hb n v)
  simp only [this]
  rw [← ofReal_integral_eq_lintegral_ofReal (hd n).integrable (ae_of_all _ (hb n))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have := hm.setIntegral_eq (Nat.zero_le n) (MeasurableSet.univ (α := R))
  rw [setIntegral_univ, setIntegral_univ] at this; exact this.symm

/-! ### Descendants -/

/-- The letters h, …, h+r−1 of a ray. -/
def us (h : ℕ) (v : R) : ℕ → List Bool
  | 0 => []
  | r + 1 => us h v r ++ [v (h + r)]

lemma length_us (h : ℕ) (v : R) (r : ℕ) : (us h v r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [us, List.length_append, ih]; rfl

lemma Wf_snocc (w ts : List Bool) (b : Bool) : Wf w (ts ++ [b]) = E b (Wf w ts) := by
  induction ts generalizing w with
  | nil => rfl
  | cons t ts ih => exact ih _

lemma Wf_two (w ts zs : List Bool) : Wf w (ts ++ zs) = Wf (Wf w ts) zs := by
  induction ts generalizing w with
  | nil => rfl
  | cons t ts ih => exact ih _

/-- The descendants, r rows later, of the first x places of the row h. -/
def Jr (h x : ℕ) (v : R) (r : ℕ) : List Bool := Wf ((Wt v h).take x) (us h v r)

lemma Jr_succ (h x : ℕ) (v : R) (r : ℕ) : Jr h x v (r + 1) = E (v (h + r)) (Jr h x v r) := Wf_snocc _ _ _

lemma Wf_Wt (h : ℕ) (v : R) (r : ℕ) : Wf (Wt v h) (us h v r) = Wt v (h + r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [us, Wf_snocc, ih]; rfl

lemma Wt_bits (v : R) (n : ℕ) : Wt v n = W true (us 0 v n) := by
  have := Wf_Wt 0 v n
  rw [Nat.zero_add] at this; exact this.symm

lemma Jr_prefix (h x : ℕ) (v : R) (r : ℕ) : Jr h x v r <+: Wt v (h + r) := by
  rw [← Wf_Wt]
  nth_rw 1 [← List.take_append_drop x (Wt v h)]
  rw [Wf_append]; exact List.prefix_append _ _

lemma us_congr {h r : ℕ} {v w : R} (e : ∀ j < h + r, v j = w j) : us h v r = us h w r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [us, us, ih fun j hj => e j (by omega), e (h + r) (by omega)]

lemma Jr_congr {h x r : ℕ} {v w : R} (e : ∀ j < h + r, v j = w j) : Jr h x v r = Jr h x w r := by
  rw [Jr, Jr, us_congr e, DZ.Wt_congr fun j hj => e j (by omega)]

/-- The number of these descendants. -/
def pp (h x : ℕ) (v : R) (r : ℕ) : ℕ := (Jr h x v r).length

lemma pp_le (h x : ℕ) (v : R) (r : ℕ) : pp h x v r ≤ LL (h + r) v := (Jr_prefix h x v r).length_le

lemma pp_mono {h x y : ℕ} (hxy : x ≤ y) (v : R) (r : ℕ) : pp h x v r ≤ pp h y v r := by
  unfold pp Jr
  rw [show (Wt v h).take x = ((Wt v h).take y).take x by rw [List.take_take, min_eq_left hxy]]
  nth_rw 2 [← List.take_append_drop x ((Wt v h).take y)]
  rw [Wf_append, List.length_append]; exact Nat.le_add_right _ _

lemma pp_zero (h : ℕ) (v : R) (r : ℕ) : pp h 0 v r = 0 := by
  rw [pp, Jr, List.take_zero, DB.Wf_nil_word]; rfl

lemma pp_full (h : ℕ) (v : R) (r : ℕ) : pp h (LL h v) v r = LL (h + r) v := by
  rw [pp, Jr, List.take_of_length_le (show (Wt v h).length ≤ LL h v from le_rfl), Wf_Wt]; rfl

lemma pp_flp (h x : ℕ) (v : R) (r : ℕ) :
    (pp h x v (r + 2) : ℝ) + pp h x (flp (h + r) v) (r + 2) = 3 * pp h x v (r + 1) := by
  have e : Jr h x (flp (h + r) v) r = Jr h x v r := Jr_congr (flp_agr (h + r) v)
  unfold pp
  rw [Jr_succ _ _ _ (r + 1), Jr_succ, Jr_succ _ _ (flp (h + r) v) (r + 1), Jr_succ _ _ (flp (h + r) v) r, e,
    flp_self]
  exact two_E _ _ _ _

/-- Their share of the row. -/
noncomputable def sh (h x : ℕ) (v : R) (r : ℕ) : ℝ := (pp h x v r : ℝ) / LL (h + r) v

lemma sh_nonneg (h x : ℕ) (v : R) (r : ℕ) : 0 ≤ sh h x v r := by unfold sh; positivity

lemma sh_le (h x : ℕ) (v : R) (r : ℕ) : sh h x v r ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast pp_le h x v r) (by positivity)

/-- **The shares converge**, for almost every ray, every row and every prefix of it. -/
theorem share_conv : ∀ᵐ v ∂nm, ∀ h x : ℕ, ∃ c, Tendsto (fun r => sh h x v r) atTop (𝓝 c) := by
  refine ae_all_iff.2 fun h => ae_all_iff.2 fun x => ?_
  have := mart_conv (f := fun n v => sh h x v (n + 1)) h (fun n v w e => ?_) (K := 1) (fun n v => ?_)
    fun n v => ?_
  · filter_upwards [this] with v ⟨c, hc⟩
    exact ⟨c, (tendsto_add_atTop_iff_nat 1).1 hc⟩
  · have hJ : pp h x v (n + 1) = pp h x w (n + 1) := by
      have : (Wf ((Wt v h).take x) (us h v n)) = Wf ((Wt w h).take x) (us h w n) := Jr_congr e
      rw [pp, pp, Jr_succ, Jr_succ, length_E', length_E', Jr, Jr, this]
    change (pp h x v (n + 1) : ℝ) / LL (h + n + 1) v = pp h x w (n + 1) / LL (h + n + 1) w
    rw [hJ, LL_succ_congr e]
  · rw [abs_of_nonneg (sh_nonneg _ _ _ _)]; exact sh_le _ _ _ _
  · change (LL (h + n + 2) v : ℝ) * (pp h x v (n + 2) / LL (h + n + 2) v) +
      LL (h + n + 2) (flp (h + n) v) * (pp h x (flp (h + n) v) (n + 2) / LL (h + n + 2) (flp (h + n) v)) =
      3 * LL (h + n + 1) v * (pp h x v (n + 1) / LL (h + n + 1) v)
    rw [mul_div_cancel₀ _ (LL_pos _ _).ne', mul_div_cancel₀ _ (LL_pos _ _).ne', mul_assoc,
      mul_div_cancel₀ _ (LL_pos _ _).ne', pp_flp]

/-! ### The identity (8) and the bound for all prefixes -/

/-- The defect of the prefix of length y of the row n. -/
noncomputable def de (n y : ℕ) (v : R) : ℝ := (d ((Wt v n).take y) : ℝ) - y * db n v

lemma one_le_LL (n : ℕ) (v : R) : 1 ≤ LL n v := one_le_Wt v n

/-- C_n: the largest defect of a prefix, divided by the length of the row. -/
noncomputable def CC (n : ℕ) (v : R) : ℝ :=
  (Finset.range (LL n v + 1)).sup' ⟨0, by simp⟩ (fun y => |de n y v|) / LL n v

lemma db_abs (n : ℕ) (v : R) : |db n v| ≤ 1 := by
  have h1 := LL_real_pos n v
  rw [db, bias, abs_div, Nat.abs_cast]
  refine (div_le_one h1).2 ?_
  have h2 := List.count_true_add_count_false (l := Wt v n)
  have h3 : (LL n v : ℤ) = (Wt v n).count true + (Wt v n).count false := by exact_mod_cast h2.symm
  have h4 : |d (Wt v n)| ≤ (LL n v : ℤ) := by rw [d, abs_le]; constructor <;> omega
  exact_mod_cast h4

/-- (8): the change of the share of a prefix is its defect. -/
theorem eight (h x : ℕ) (v : R) (r : ℕ) :
    sh h x v (r + 1) - sh h x v r = de (h + r) (pp h x v r) v / (LL (h + r) v * (3 + db (h + r) v)) := by
  have h1 := LL_real_pos (h + r) v
  have h2 := (abs_le.1 (db_abs (h + r) v)).1
  have e1 : (pp h x v (r + 1) : ℝ) = (3 * pp h x v r + d (Jr h x v r)) / 2 := by
    rw [pp, Jr_succ, lenE_real]; rfl
  have e2 : (LL (h + r + 1) v : ℝ) = LL (h + r) v * (3 + db (h + r) v) / 2 := by
    have := ratio (h + r) v
    rw [div_eq_iff h1.ne'] at this; rw [this]; ring
  have e3 : (Wt v (h + r)).take (pp h x v r) = Jr h x v r :=
    (List.prefix_iff_eq_take.1 (Jr_prefix h x v r)).symm
  have h3 : (3 + db (h + r) v) ≠ 0 := by linarith
  rw [sh, sh, de, e3, e1, show h + (r + 1) = h + r + 1 from rfl, e2]
  field_simp; ring

lemma de_step (n : ℕ) (v : R) {y z : ℕ} (hyz : y ≤ z) (hz : z ≤ LL n v) :
    |de n z v| ≤ |de n y v| + 2 * ((z : ℝ) - y) := by
  have e : (Wt v n).take z = (Wt v n).take y ++ ((Wt v n).take z).drop y := by
    nth_rw 1 [← List.take_append_drop y ((Wt v n).take z)]
    rw [List.take_take, min_eq_left hyz]
  set u := ((Wt v n).take z).drop y with hu
  have hl : u.length = z - y := by
    rw [hu, List.length_drop, List.length_take, min_eq_left (show z ≤ (Wt v n).length from hz)]
  have h1 : |d u| ≤ (u.length : ℤ) := by
    have h2 := List.count_true_add_count_false (l := u)
    rw [d, abs_le]; constructor <;> omega
  have h2 : |(d u : ℝ)| ≤ (z : ℝ) - y := by
    rw [← Nat.cast_sub hyz, ← hl]; exact_mod_cast h1
  have h3 : de n z v = de n y v + (d u - ((z : ℝ) - y) * db n v) := by
    rw [de, de, e, d_append]; push_cast; ring
  have h4 : |((z : ℝ) - y) * db n v| ≤ (z : ℝ) - y := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hyz))]
    exact mul_le_of_le_one_right (sub_nonneg.2 (Nat.cast_le.2 hyz)) (db_abs n v)
  rw [h3]
  have := abs_add_le (de n y v) (d u - ((z : ℝ) - y) * db n v)
  have h5 := abs_sub (d u : ℝ) (((z : ℝ) - y) * db n v)
  linarith

/-- The bound of C by the changes of the shares and the largest share of one place. -/
theorem CC_le (h r : ℕ) (v : R) {a b : ℝ}
    (ha : ∀ x ≤ LL h v, |sh h x v (r + 1) - sh h x v r| ≤ a)
    (hb : ∀ x < LL h v, sh h (x + 1) v r - sh h x v r ≤ b) : CC (h + r) v ≤ 4 * a + 2 * b := by
  have h1 := LL_real_pos (h + r) v
  rw [CC, div_le_iff₀ h1]
  refine Finset.sup'_le _ _ fun y hy => ?_
  have hy' : y ≤ LL (h + r) v := Nat.lt_succ_iff.1 (Finset.mem_range.1 hy)
  have at_x : ∀ x ≤ LL h v, |de (h + r) (pp h x v r) v| ≤ 4 * a * LL (h + r) v := by
    intro x hx
    have := ha x hx
    have h2 := abs_le.1 (db_abs (h + r) v)
    have h3 : 0 < (LL (h + r) v : ℝ) * (3 + db (h + r) v) := mul_pos h1 (by linarith)
    rw [eight, abs_div, abs_of_pos h3, div_le_iff₀ h3] at this
    have h4 : 0 ≤ a := (abs_nonneg _).trans (ha x hx)
    have h5 : a * (LL (h + r) v * (3 + db (h + r) v)) ≤ a * (LL (h + r) v * 4) := by gcongr; linarith
    linarith
  obtain ⟨x, hx, h2, h3⟩ : ∃ x < LL h v, pp h x v r ≤ y ∧ y ≤ pp h (x + 1) v r := by
    by_contra hc
    push Not at hc
    have : ∀ x ≤ LL h v, pp h x v r ≤ y ∧ (x = LL h v → pp h x v r < y ∨ x = 0) := by
      intro x hx
      induction x with
      | zero => exact ⟨by rw [pp_zero]; exact Nat.zero_le _, fun _ => Or.inr rfl⟩
      | succ x ih =>
        have := hc x hx (ih (by omega)).1
        exact ⟨this.le, fun _ => Or.inl this⟩
    rcases (this _ le_rfl).2 rfl with h' | h'
    · rw [pp_full] at h'; omega
    · have := one_le_LL h v; omega
  have h4 := de_step (h + r) v h2 hy'
  have h5 := at_x x hx.le
  have h6 := hb x hx
  rw [sh, sh, ← sub_div, div_le_iff₀ h1] at h6
  have h7 : (y : ℝ) ≤ pp h (x + 1) v r := by exact_mod_cast h3
  linarith

end Kol.Tow
