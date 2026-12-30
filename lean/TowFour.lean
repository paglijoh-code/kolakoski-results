import TowMart

/-! # One ray of the Kolakoski recursion: Lemma 4.1 and Theorem 4

`results/measures/one-ray`, 4.2 and 4.3. -/

namespace Kol.Tow
open Kol.DZ hiding lp
open Kol.DZ.Ray Kol.OM Filter Topology MeasureTheory

/-! ### The parts of a row -/

/-- The lengths of the descendants of the single places of `w` under the phases `ts`. -/
def pts : List Bool → List Bool → List ℝ
  | [], _ => []
  | a :: w, ts => ((W a ts).length : ℝ) :: pts w (Bf [a] ts)

lemma length_pts (w ts : List Bool) : (pts w ts).length = w.length := by
  induction w generalizing ts with
  | nil => rfl
  | cons a w ih => rw [pts, List.length_cons, ih, List.length_cons]

lemma Wf_cons_word (a : Bool) (w ts : List Bool) : Wf (a :: w) ts = W a ts ++ Wf w (Bf [a] ts) := by
  rw [← List.singleton_append, Wf_append]; rfl

lemma sum_pts (w ts : List Bool) : (pts w ts).sum = (Wf w ts).length := by
  induction w generalizing ts with
  | nil => rw [pts, DB.Wf_nil_word]; simp
  | cons a w ih => rw [pts, List.sum_cons, ih, Wf_cons_word, List.length_append]; push_cast; rfl

lemma pts_nonneg (w ts : List Bool) : ∀ x ∈ pts w ts, 0 ≤ x := by
  induction w generalizing ts with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons a w ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | h
    · positivity
    · exact ih _ x h

lemma part_mem (w ts : List Bool) (x : ℕ) (hx : x < w.length) :
    ((Wf (w.take (x + 1)) ts).length : ℝ) - (Wf (w.take x) ts).length ∈ pts w ts := by
  induction w generalizing ts x with
  | nil => exact absurd hx (Nat.not_lt_zero _)
  | cons a w ih =>
    cases x with
    | zero =>
      rw [List.take_succ_cons, List.take_zero, List.take_zero, DB.Wf_nil_word, pts]
      simp [W]
    | succ x =>
      rw [List.take_succ_cons, List.take_succ_cons, Wf_cons_word, Wf_cons_word, List.length_append,
        List.length_append, pts]
      refine List.mem_cons_of_mem _ ?_
      have := ih (Bf [a] ts) x (Nat.lt_of_succ_lt_succ hx)
      push_cast
      rwa [add_sub_add_left_eq_sub]

/-- The sum over the phases of a sum over the parts. -/
lemma Sg_pts (r : ℕ) (F : ℝ → ℝ) (w : List Bool) : Sg r (fun us => ((pts w us).map F).sum) =
    w.count true * Sg r (fun us => F (W true us).length) +
      w.count false * Sg r (fun us => F (W false us).length) := by
  induction w with
  | nil => simp only [pts, List.map_nil, List.sum_nil, List.count_nil, Sg_const]; simp
  | cons a w ih =>
    simp only [pts, List.map_cons, List.sum_cons]
    rw [Sg_add, Sg_Bf r [a] fun us => ((pts w us).map F).sum, ih]
    cases a <;> simp <;> ring

lemma ES_count (h : ℕ) (φ : ℕ → ℝ) (A B : ℝ) :
    ES h (fun w => φ w.length * (w.count true * A + w.count false * B)) =
      (A + B) / 2 * ES h fun w => φ w.length * w.length := by
  have e1 := ES_not h fun w => φ w.length * (w.count true * A + w.count false * B)
  have e2 : ES h (fun w => φ w.length * (w.count true * A + w.count false * B) +
      φ (w.map (!·)).length * ((w.map (!·)).count true * A + (w.map (!·)).count false * B)) =
      ES h fun w => (A + B) * (φ w.length * w.length) := by
    refine ES_congr fun c ts _ => ?_
    generalize W c ts = w
    have t1 : (w.map (!·)).count true = w.count false := List.count_map_of_injective w (!·) (by decide) false
    have t2 : (w.map (!·)).count false = w.count true := List.count_map_of_injective w (!·) (by decide) true
    have t3 : (w.length : ℝ) = w.count true + w.count false := by
      exact_mod_cast (List.count_true_add_count_false (l := w)).symm
    rw [List.length_map, t1, t2, t3]; ring
  rw [ES_add, e1, ES_mul] at e2
  linarith

lemma Sg_two (h r : ℕ) (F : List Bool → List Bool → ℝ) (c : Bool) (G : List Bool → ℝ)
    (e : ∀ ts zs : List Bool, ts.length = h → zs.length = r → G (ts ++ zs) = F (W c ts) zs) :
    Sg (h + r) G = Sg h fun ts => Sg r (F (W c ts)) := by
  rw [Sg_append]; exact Sg_congr fun ts h1 => Sg_congr fun zs h2 => e ts zs h1 h2

/-- The relative entropy of the shares, times the length. -/
noncomputable def GG (w zs : List Bool) : ℝ :=
  (Wf w zs).length * Real.log w.length - ps (Wf w zs).length + ((pts w zs).map ps).sum

/-- **The mean relative entropy of the shares of the places of a row.** -/
lemma ES_GG (h r : ℕ) : ES h (fun w => Sg r (GG w)) = 2 * 3 ^ (h + r) * (Ph h - (Ph (h + r) - Ph r)) := by
  have a1 : ES h (fun w => Sg r fun zs => ((Wf w zs).length : ℝ) * Real.log w.length) =
      3 ^ r * ES h fun w => ps w.length := by
    have : ES h (fun w => Sg r fun zs => ((Wf w zs).length : ℝ) * Real.log w.length) =
        ES h fun w => (fun n : ℕ => Real.log n) w.length * (w.count true * Sg r (fun us => ((W true us).length : ℝ)) +
          w.count false * Sg r (fun us => ((W false us).length : ℝ))) := by
      refine ES_congr fun c ts _ => ?_
      generalize W c ts = w
      have h1 := Sg_pts r (fun x => x) w
      simp only [List.map_id_fun', id, sum_pts] at h1
      rw [← h1, ← Sg_mul]
      exact Sg_congr fun _ _ => mul_comm _ _
    rw [this, ES_count h (fun n : ℕ => Real.log n)]
    have h2 : Sg r (fun us => ((W true us).length : ℝ)) + Sg r (fun us => ((W false us).length : ℝ)) =
      2 * 3 ^ r := ES_len r
    rw [h2, mul_div_cancel_left₀ _ (two_ne_zero)]
    exact congrArg _ (ES_congr fun c ts _ => mul_comm _ _)
  have a2 : ES h (fun w => Sg r fun zs => ps (Wf w zs).length) = ES (h + r) fun w => ps w.length := by
    have q : ∀ c, Sg (h + r) (fun ts => ps (W c ts).length) = Sg h fun ts => Sg r fun zs => ps (Wf (W c ts) zs).length :=
      fun c => Sg_two h r (fun w zs => ps (Wf w zs).length) c _ fun ts zs _ _ => by rw [W, Wf_two]; rfl
    rw [ES, ES, q, q]
  have a3 : ES h (fun w => Sg r fun zs => ((pts w zs).map ps).sum) = 3 ^ h * ES r fun w => ps w.length := by
    have : ES h (fun w => Sg r fun zs => ((pts w zs).map ps).sum) =
        ES h fun w => (fun _ : ℕ => (1 : ℝ)) w.length * (w.count true * Sg r (fun us => ps (W true us).length) +
          w.count false * Sg r (fun us => ps (W false us).length)) :=
      ES_congr fun c ts _ => by rw [Sg_pts, one_mul]
    rw [this, ES_count h (fun _ : ℕ => (1 : ℝ))]
    simp only [one_mul]
    rw [ES_len, ES]; ring
  have a4 : ES h (fun w => Sg r (GG w)) = ES h (fun w => Sg r fun zs => ((Wf w zs).length : ℝ) * Real.log w.length) +
      -1 * ES h (fun w => Sg r fun zs => ps (Wf w zs).length) + ES h (fun w => Sg r fun zs => ((pts w zs).map ps).sum) := by
    rw [← ES_mul, ← ES_add, ← ES_add]
    refine ES_congr fun c ts _ => ?_
    rw [← Sg_mul, ← Sg_add, ← Sg_add]
    exact Sg_congr fun zs _ => by unfold GG; ring
  rw [a4, a1, a2, a3, Ph, Ph, Ph, pow_add]
  field_simp; ring

/-! ### From the types to the rays -/

lemma us_ch (v : R) (n : ℕ) : us 0 v n = Cr.ch (fun b t => t ++ [b]) [] v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [us, ih, Nat.zero_add]; rfl

lemma Ew_Sg (n : ℕ) (F : List Bool → ℝ) (w : List Bool) :
    2 ^ n * Cr.Ew (fun b t => t ++ [b]) n F w = Sg n fun ts => F (w ++ ts) := by
  induction n generalizing w with
  | zero => simp [Cr.Ew, Sg]
  | succ n ih =>
    rw [Sg]
    have h1 := ih (w ++ [true]); have h2 := ih (w ++ [false])
    simp only [List.append_assoc, List.singleton_append] at h1 h2
    rw [← h1, ← h2, Cr.Ew, pow_succ]; ring

/-- The fair mean of a function of the first n letters. -/
lemma int_us (n : ℕ) (F : List Bool → ℝ) : 2 ^ n * ∫ v, F (us 0 v n) ∂fm = Sg n F := by
  simp only [us_ch]
  rw [Cr.int_ch, Ew_Sg]; rfl

/-- The length law of a set of rays described by n letters, against the row n. -/
lemma nm_types (n : ℕ) (D : List Bool → Prop) [DecidablePred D] :
    nm.real {v | D (us 0 v n)} ≤
      Sg n (fun ts => if D ts then ((W true ts).length : ℝ) else 0) / 3 ^ n := by
  have hS : MeasurableSet[Fil n] {v | D (us 0 v n)} := mem_Fil.2 fun v w e => by
    change D _ ↔ D _
    rw [us_congr fun j hj => e j (by omega)]
  have hd : DepN n fun v => (if D (us 0 v n) then ((W true (us 0 v n)).length : ℝ) else 0) :=
    fun v w e => by beta_reduce; rw [us_congr fun j hj => e j (by omega)]
  rw [← nm_Fil_real hS, ← integral_indicator (Fil.le n _ hS), ← int_us, le_div_iff₀ (by positivity)]
  have key : ∫ v, {v | D (us 0 v n)}.indicator (fun v => lr n v) v ∂fm ≤
      ∫ v, (2 / 3) ^ n * (if D (us 0 v n) then ((W true (us 0 v n)).length : ℝ) else 0) ∂fm := by
    refine integral_mono (dep_ind (lr_dep n) hS).integrable (hd.integrable.const_mul _) fun v => ?_
    by_cases h : D (us 0 v n)
    · rw [Set.indicator_of_mem (show v ∈ {v | D (us 0 v n)} from h)]
      beta_reduce
      rw [ite_eq_left h, ← Wt_bits, lr, div_le_iff₀ (by positivity)]
      have h1 : (LL (n + 1) v : ℝ) ≤ 2 * LL n v := by
        have h3 := ratio n v
        rw [div_eq_iff (LL_real_pos n v).ne'] at h3
        rw [h3]
        exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (db_abs n v)).2]) (LL_real_pos n v).le
      calc (LL (n + 1) v : ℝ) ≤ 2 * LL n v := h1
        _ = (2 / 3 * (3 / 2)) ^ n * (2 * LL n v) := by norm_num
        _ = _ := by rw [mul_pow]; change _ = _ * (LL n v : ℝ) * _; ring
    · rw [Set.indicator_of_notMem (show v ∉ {v | D (us 0 v n)} from h)]
      beta_reduce
      rw [ite_eq_right h, mul_zero]
  rw [integral_const_mul] at key
  calc _ ≤ ((2 / 3) ^ n * ∫ v, (if D (us 0 v n) then ((W true (us 0 v n)).length : ℝ) else 0) ∂fm) * 3 ^ n :=
        mul_le_mul_of_nonneg_right key (by positivity)
    _ = (2 / 3 * 3) ^ n * ∫ v, (if D (us 0 v n) then ((W true (us 0 v n)).length : ℝ) else 0) ∂fm := by
        rw [mul_pow]; ring
    _ = _ := by norm_num

/-- Some place of the row h has at least the share δ of the row h+r. -/
def Big (h r : ℕ) (δ : ℝ) (v : R) : Prop := ∃ x < LL h v, δ ≤ sh h (x + 1) v r - sh h x v r

lemma big_measurable (h r : ℕ) (δ : ℝ) : MeasurableSet {v | Big h r δ v} := by
  refine Fil.le (h + r + 1) _ (mem_Fil.2 fun v w e => ?_)
  have e' : ∀ j < h + r, v j = w j := fun j hj => e j (by omega)
  have e1 : LL h v = LL h w := by rw [LL, LL, DZ.Wt_congr fun j hj => e' j (by omega)]
  have e2 : LL (h + r) v = LL (h + r) w := by rw [LL, LL, DZ.Wt_congr e']
  have e3 : ∀ x, sh h x v r = sh h x w r := fun x => by rw [sh, sh, pp, pp, Jr_congr e', e2]
  change Big _ _ _ _ ↔ Big _ _ _ _
  simp only [Big, e1, e3]

/-- **The finite form of Lemma 4.1.** -/
theorem big_le : ∃ e : ℕ → ℝ, Tendsto (fun h : ℕ => e h / h) atTop (𝓝 0) ∧
    ∀ h m : ℕ, ∀ δ : ℝ, 0 < δ → δ * Real.log (lm h) * nm.real {v | Big h (m + 1) δ v} ≤ 2 * (e h + Real.log 2) := by
  classical
  obtain ⟨e, h1, h2⟩ := defect
  refine ⟨e, h1, fun h m δ hδ => ?_⟩
  set r := m + 1 with hr
  let D' : List Bool → List Bool → Prop := fun w zs => ∃ a ∈ pts w zs, δ * (Wf w zs).length ≤ a
  let D : List Bool → Prop := fun ts => D' (W true (ts.take h)) (ts.drop h)
  have hsplit : ∀ v, us 0 v (h + r) = us 0 v h ++ us h v r := by
    intro v
    clear hr
    clear_value r
    induction r with
    | zero => simp [us]
    | succ r ih => rw [← Nat.add_assoc, us, ih, us, List.append_assoc, Nat.zero_add]
  have hsub : {v | Big h r δ v} ⊆ {v | D (us 0 v (h + r))} := by
    rintro v ⟨x, hx, h3⟩
    change D' (W true ((us 0 v (h + r)).take h)) ((us 0 v (h + r)).drop h)
    rw [hsplit, List.take_left' (length_us 0 v h), List.drop_left' (length_us 0 v h), ← Wt_bits]
    refine ⟨_, part_mem (Wt v h) (us h v r) x hx, ?_⟩
    rw [sh, sh, ← sub_div, le_div_iff₀ (LL_pos _ _)] at h3
    rw [Wf_Wt]; exact h3
  have h4 := (measureReal_mono hsub (measure_ne_top nm _)).trans (nm_types (h + r) D)
  have h5 : Sg (h + r) (fun ts => if D ts then ((W true ts).length : ℝ) else 0) =
      Sg h fun ts => Sg r fun zs => if D' (W true ts) zs then ((Wf (W true ts) zs).length : ℝ) else 0 := by
    refine Sg_two h r (fun w zs => if D' w zs then ((Wf w zs).length : ℝ) else 0) true _ fun ts zs h6 _ => ?_
    have : D (ts ++ zs) = D' (W true ts) zs := by
      change D' _ _ = _
      rw [List.take_left' h6, List.drop_left' h6]
    simp only [this]
    rw [show W true (ts ++ zs) = Wf (W true ts) zs from Wf_two _ _ _]
  have hl : 0 ≤ Real.log (lm h) := Real.log_nonneg (by exact_mod_cast one_le_lm h)
  have key : ∀ w zs : List Bool, ∀ a ∈ pts w zs,
      a * Real.log w.length ≤ GG w zs + Real.log 2 * (Wf w zs).length := by
    intro w zs a ha
    have := sum_ps_part (pts w zs) (pts_nonneg w zs) ha
    rw [length_pts, sum_pts] at this
    unfold GG; linarith
  have key0 : ∀ (c : Bool) (ts zs : List Bool), 0 ≤ GG (W c ts) zs + Real.log 2 * (Wf (W c ts) zs).length := by
    intro c ts zs
    have hne : 0 < (pts (W c ts) zs).length := by rw [length_pts]; exact W_pos c ts
    have ha := List.getElem_mem hne
    refine (mul_nonneg (pts_nonneg _ zs _ ha) (Real.log_nonneg ?_)).trans (key _ _ _ ha)
    exact_mod_cast W_pos c ts
  have h7 : δ * Real.log (lm h) * (Sg h fun ts => Sg r fun zs =>
        if D' (W true ts) zs then ((Wf (W true ts) zs).length : ℝ) else 0) ≤
      ES h (fun w => Sg r (GG w)) + Real.log 2 * ES h (fun w => Sg r fun zs => ((Wf w zs).length : ℝ)) := by
    rw [← ES_mul, ← ES_add, ES, ← Sg_mul]
    refine le_add_of_le_of_nonneg (Sg_mono fun ts hts => ?_) ?_
    · rw [← Sg_mul, ← Sg_mul, ← Sg_add]
      refine Sg_mono fun zs _ => ?_
      have h8 : Real.log (lm h) ≤ Real.log (W true ts).length := by
        refine Real.log_le_log (by exact_mod_cast one_le_lm h) ?_
        rw [← hts]; exact_mod_cast lm_le ts
      by_cases hD : D' (W true ts) zs
      · rw [ite_eq_left hD]
        obtain ⟨a, ha, h9⟩ := hD
        have q1 : δ * (Wf (W true ts) zs).length * Real.log (lm h) ≤ a * Real.log (W true ts).length :=
          mul_le_mul h9 h8 hl (pts_nonneg _ zs a ha)
        linarith [key _ _ a ha]
      · rw [ite_eq_right hD, mul_zero]; exact key0 true ts zs
    · refine le_of_eq_of_le ((Sg_const h 0).trans (mul_zero _)).symm (Sg_mono fun ts _ => ?_)
      rw [← Sg_mul, ← Sg_add]
      exact le_of_eq_of_le ((Sg_const r 0).trans (mul_zero _)).symm (Sg_mono fun zs _ => key0 false ts zs)
  have h9 : ES h (fun w => Sg r fun zs => ((Wf w zs).length : ℝ)) = 2 * 3 ^ (h + r) := by
    rw [← ES_len]
    have q : ∀ c, Sg (h + r) (fun ts => ((W c ts).length : ℝ)) = Sg h fun ts => Sg r fun zs => ((Wf (W c ts) zs).length : ℝ) :=
      fun c => Sg_two h r (fun w zs => ((Wf w zs).length : ℝ)) c _ fun ts zs _ _ => by rw [W, Wf_two]; rfl
    rw [ES, ES, q, q]
  rw [ES_GG, h9] at h7
  have h10 := h2 h m
  rw [← hr] at h10
  have p : (0 : ℝ) < 3 ^ (h + r) := by positivity
  rw [h5, le_div_iff₀ p] at h4
  have h11 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hδ.le hl)
  have h12 : 2 * (3 : ℝ) ^ (h + r) * (Ph h - (Ph (h + r) - Ph r)) ≤ 2 * 3 ^ (h + r) * e h :=
    mul_le_mul_of_nonneg_left h10 (by positivity)
  refine le_of_mul_le_mul_right ?_ p
  linarith

/-! ### Lemma 4.1 and Theorem 4 -/

lemma log_lm : Tendsto (fun h : ℕ => (h : ℝ) / Real.log (lm h)) atTop (𝓝 (1 / Real.log lamM)) := by
  have h1 : Tendsto (fun h : ℕ => Real.log (lm h) / h) atTop (𝓝 (Real.log lamM)) := by
    refine ((Real.continuousAt_log lamM_pos.ne').tendsto.comp tendsto_lm).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with h hh
    simp only [Function.comp]
    rw [Real.log_rpow (by exact_mod_cast one_le_lm h)]; ring
  have h2 : Real.log lamM ≠ 0 := (Real.log_pos (by linarith [rate_bounds.1])).ne'
  exact (h1.inv₀ h2).congr (fun h => by rw [inv_div]) |>.trans (by rw [one_div])

/-- The largest limiting share of one place of the row h is at least ε. -/
def Atom (h : ℕ) (ε : ℝ) (v : R) : Prop :=
  ∃ x < LL h v, ∃ a b, Tendsto (fun r => sh h x v r) atTop (𝓝 a) ∧
    Tendsto (fun r => sh h (x + 1) v r) atTop (𝓝 b) ∧ ε ≤ b - a

/-- **Lemma 4.1.** The limiting shares have no atom: for almost every ray and every ε, some row has no place
whose limiting share is ε or more. -/
theorem no_atom {ε : ℝ} (hε : 0 < ε) : ∀ᵐ v ∂nm, ∃ h, ¬ Atom h ε v := by
  obtain ⟨e, h1, h2⟩ := big_le
  set β : ℕ → ℝ := fun h => 2 * (e h + Real.log 2) / (ε / 2 * Real.log (lm h)) with hβ
  have hlog : ∀ᶠ h : ℕ in atTop, 0 < Real.log (lm h) := by
    have := (tendsto_order.1 log_lm).1 0 (one_div_pos.2 (Real.log_pos (by linarith [rate_bounds.1])))
    filter_upwards [this, eventually_gt_atTop 0] with h h3 h4
    by_contra hc
    exact absurd h3 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg h) (not_lt.1 hc)))
  have hβ0 : Tendsto β atTop (𝓝 0) := by
    have h3 : Tendsto (fun h : ℕ => Real.log 2 / (h : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h4 := (((h1.add h3).const_mul (2 * (2 / ε))).mul log_lm)
    rw [add_zero, mul_zero, zero_mul] at h4
    refine h4.congr' ?_
    filter_upwards [hlog, eventually_gt_atTop 0] with h h5 h6
    have h7 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h6.ne'
    simp only [hβ]
    field_simp
  have hA : ∀ᶠ h in atTop, nm {v | Atom h ε v} ≤ ENNReal.ofReal (β h) := by
    filter_upwards [hlog] with h hh
    set V : ℕ → Set R := fun N => ⋂ r ≥ N, {v | Big h (r + 1) (ε / 2) v} with hV
    have hsub : {v | Atom h ε v} ⊆ ⋃ N, V N := by
      rintro v ⟨x, hx, a, b, ha, hb, hab⟩
      have := (tendsto_order.1 (hb.sub ha)).1 (ε / 2) (by linarith)
      obtain ⟨N, hN⟩ := eventually_atTop.1 this
      refine Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 fun r hr => ⟨x, hx, (hN (r + 1) (by omega)).le⟩⟩
    have hmono : Monotone V := fun N M hNM v hv =>
      Set.mem_iInter₂.2 fun r hr => Set.mem_iInter₂.1 hv r (hNM.trans hr)
    refine (measure_mono hsub).trans (le_of_tendsto (tendsto_measure_iUnion_atTop hmono) (Eventually.of_forall fun N => ?_))
    refine (measure_mono (Set.biInter_subset_of_mem (show N ∈ {r | r ≥ N} from le_refl N))).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hβ, le_div_iff₀ (mul_pos (by linarith) hh), mul_comm]
    exact h2 h N (ε / 2) (by linarith)
  have hz : nm {v | ∀ h, Atom h ε v} = 0 := by
    refine le_antisymm (ge_of_tendsto (x := atTop) (f := fun h => ENNReal.ofReal (β h)) ?_ ?_) bot_le
    · simpa using ENNReal.tendsto_ofReal hβ0
    · filter_upwards [hA] with h hh
      exact (measure_mono (show {v | ∀ h, Atom h ε v} ⊆ {v | Atom h ε v} from fun v hv => hv h)).trans hh
  rw [ae_iff]
  refine (congrArg nm ?_).trans hz
  ext v; simp

/-- **Theorem 4.** For almost every ray the defects of all prefixes of the row r, divided by its length, tend
to 0. -/
theorem theorem_four : ∀ᵐ v ∂nm, Tendsto (fun r => CC r v) atTop (𝓝 0) := by
  have h1 : ∀ᵐ v ∂nm, ∀ n : ℕ, ∃ h, ¬ Atom h (1 / ((n : ℝ) + 1)) v :=
    ae_all_iff.2 fun n => no_atom (by positivity)
  filter_upwards [h1, share_conv] with v h2 h3
  choose c hc using h3
  have h0 : ∀ r, 0 ≤ CC r v := fun r => by
    refine div_nonneg ((abs_nonneg (de r 0 v)).trans ?_) (Nat.cast_nonneg _)
    exact Finset.le_sup' (fun y => |de r y v|) (by simp)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun r => ha.trans_le (h0 r), fun a ha => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < a / 8 by linarith)
  obtain ⟨h, hh⟩ := h2 n
  have e1 : ∀ᶠ r in atTop, ∀ x ∈ Finset.range (LL h v + 1), |sh h x v (r + 1) - sh h x v r| < a / 8 := by
    refine (Finset.eventually_all _).2 fun x _ => ?_
    have := (((tendsto_add_atTop_iff_nat 1).2 (hc h x)).sub (hc h x)).abs
    rw [sub_self, abs_zero] at this
    exact (tendsto_order.1 this).2 _ (by linarith)
  have e2 : ∀ᶠ r in atTop, ∀ x ∈ Finset.range (LL h v), sh h (x + 1) v r - sh h x v r < a / 8 := by
    refine (Finset.eventually_all _).2 fun x hx => ?_
    refine (tendsto_order.1 ((hc h (x + 1)).sub (hc h x))).2 _ ?_
    by_contra hc'
    exact hh ⟨x, Finset.mem_range.1 hx, _, _, hc h x, hc h (x + 1), hn.le.trans (not_lt.1 hc')⟩
  have e3 : ∀ᶠ r in atTop, CC (h + r) v < a := by
    filter_upwards [e1, e2] with r h4 h5
    have := CC_le h r v (fun x hx => (h4 x (Finset.mem_range.2 (by omega))).le)
      fun x hx => (h5 x (Finset.mem_range.2 hx)).le
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 e3
  filter_upwards [eventually_ge_atTop (h + N)] with r hr
  have := hN (r - h) (by omega)
  rwa [show h + (r - h) = r by omega] at this

end Kol.Tow
