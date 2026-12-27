import KolakoskiCore.DZFarB

/-!
# dekking-zero-one §10.10: Theorem 19(a)

If `β` is `nx`-invariant and its predictor is nearly antisymmetric under the complement, then
`E k ≥ 2`, and (10.8) holds by the mean test. With the cases before, every admissible law with a
summable memory and (10.20) satisfies (10.8).
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology
open scoped ENNReal

section potential
variable {β : Measure R} [IsProbabilityMeasure β] {n₀ : ℕ} {ε : ℝ} {δ : ℕ → ℝ}
  {q : List Bool → ℝ}

/-- `E ∑_{m<N} x^m (±1)` after `v`. -/
noncomputable def Vp (β : Measure R) (x : ℝ) : ℕ → List Bool → ℝ
  | 0, _ => 0
  | n + 1, v => (2 * (ws β (v ++ [true]) / ws β v) - 1)
      + x * (ws β (v ++ [true]) / ws β v * Vp β x n (v ++ [true])
        + (1 - ws β (v ++ [true]) / ws β v) * Vp β x n (v ++ [false]))

/-- The bounds for the coupling. -/
lemma exists_g (hε : 0 < ε) (hδ : ∀ d, 0 ≤ δ d) (hs : Summable δ) :
    ∃ (g : ℕ → ℝ) (H : ℝ), g 0 = 0 ∧ (∀ d, 0 ≤ g d ∧ g d ≤ H) ∧
      ∀ d t, 0 ≤ t → t ≤ 2 * δ d → t ≤ 1 - 2 * ε → 2 * t + g d ≤ (1 - t) * g (d + 1) := by
  let D : ℕ → ℝ := fun d => ∑ i ∈ Finset.range d, δ i
  have hD0 : ∀ d, 0 ≤ D d := fun d => Finset.sum_nonneg fun i _ => hδ i
  have hDT : ∀ d, D d ≤ ∑' i, δ i := fun d => hs.sum_le_tsum _ fun i _ => hδ i
  refine ⟨fun d => 4 * D d * Real.exp (D d / ε), 4 * (∑' i, δ i) * Real.exp ((∑' i, δ i) / ε),
    by simp [D], fun d => ⟨by have := hD0 d; positivity, ?_⟩, fun d t h0 h1 h2 => ?_⟩
  · have := hD0 d; have := hDT d
    have : 0 ≤ ∑' i, δ i := (hD0 d).trans (hDT d)
    simp only []
    gcongr
  · have hd := hδ d
    have e : D (d + 1) = D d + δ d := Finset.sum_range_succ _ _
    simp only [e, add_div, Real.exp_add]
    have h3 : 1 ≤ (1 - t) * Real.exp (δ d / ε) := by
      have h4 : δ d / ε + 1 ≤ Real.exp (δ d / ε) := Real.add_one_le_exp _
      have h5 : t ≤ (1 - t) * (δ d / ε) := by
        rw [← mul_div_assoc, le_div_iff₀ hε]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 - t by linarith)]
    have hE : 1 ≤ Real.exp (D d / ε) := Real.one_le_exp (div_nonneg (hD0 d) hε.le)
    have h6 : 0 ≤ 4 * (D d + δ d) * Real.exp (D d / ε) := by have := hD0 d; positivity
    calc 2 * t + 4 * D d * Real.exp (D d / ε)
        ≤ 4 * (D d + δ d) * Real.exp (D d / ε) := by nlinarith
      _ ≤ 4 * (D d + δ d) * Real.exp (D d / ε) * ((1 - t) * Real.exp (δ d / ε)) :=
        le_mul_of_one_le_right h6 h3
      _ = _ := by ring

omit [IsProbabilityMeasure β] in
lemma pos_snoc (hε : 0 < ε) (hq : Reg n₀ ε δ q (ws β)) {v : List Bool} (hv : n₀ ≤ v.length)
    (h : 0 < ws β v) (b : Bool) : 0 < ws β (v ++ [b]) :=
  (mul_pos hε h).trans_le (hq.low v b hv)

omit [IsProbabilityMeasure β] in
lemma Vp_pair (hε : 0 < ε) (hq : Reg n₀ ε δ q (ws β))
    (hJ : ∀ z, |q (J z) - (1 - q z)| ≤ δ z.length) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {g : ℕ → ℝ} {H : ℝ} (hg0 : g 0 = 0) (hg : ∀ d, 0 ≤ g d ∧ g d ≤ H)
    (hgs : ∀ d t, 0 ≤ t → t ≤ 2 * δ d → t ≤ 1 - 2 * ε → 2 * t + g d ≤ (1 - t) * g (d + 1))
    (N : ℕ) : ∀ u u' z, n₀ ≤ u.length → n₀ ≤ u'.length → 0 < ws β (u ++ z) →
      0 < ws β (u' ++ J z) → |Vp β x N (u ++ z) + Vp β x N (u' ++ J z)| ≤ H - g z.length := by
  induction N with
  | zero => intro u u' z _ _ _ _; simp only [Vp, add_zero, abs_zero]; linarith [(hg z.length).2]
  | succ N ih =>
    intro u u' z hu hu' h h'
    have hJl : (J z).length = z.length := by simp [J]
    set v := u ++ z with hv
    set v' := u' ++ J z with hv'
    have hvl : n₀ ≤ v.length := by simp [hv]; omega
    have hvl' : n₀ ≤ v'.length := by simp [hv']; omega
    have ps := fun b => pos_snoc hε hq hvl h b
    have ps' := fun b => pos_snoc hε hq hvl' h' b
    have hJs : ∀ b, J (z ++ [b]) = J z ++ [!b] := fun b => by simp [J]
    have i1 := ih u u' (z ++ [true]) hu hu' (by simpa [hv] using ps true)
      (by rw [hJs]; simpa [hv'] using ps' false)
    have i2 := ih u u' (z ++ [false]) hu hu' (by simpa [hv] using ps false)
      (by rw [hJs]; simpa [hv'] using ps' true)
    have i3 := ih (v ++ [true]) (v' ++ [true]) [] (by simp; omega) (by simp; omega)
      (by simpa using ps true) (by simpa [J] using ps' true)
    have i4 := ih (v ++ [false]) (v' ++ [false]) [] (by simp; omega) (by simp; omega)
      (by simpa using ps false) (by simpa [J] using ps' false)
    rw [hJs, ← List.append_assoc, ← List.append_assoc, ← hv, ← hv', List.length_append,
      List.length_singleton] at i1 i2
    simp only [J, List.map_nil, List.append_nil, List.length_nil, hg0, sub_zero] at i3 i4
    simp only [Bool.not_true, Bool.not_false] at i1 i2
    set p := ws β (v ++ [true]) / ws β v with hp
    set p' := ws β (v' ++ [true]) / ws β v' with hp'
    have pb : ∀ {y : List Bool}, n₀ ≤ y.length → 0 < ws β y →
        ε ≤ ws β (y ++ [true]) / ws β y ∧ ws β (y ++ [true]) / ws β y ≤ 1 - ε := fun {y} hy h => by
      have h2 := hq.low y true hy; have h3 := hq.low y false hy; have h4 := hq.add y
      exact ⟨(le_div_iff₀ h).2 h2, (div_le_iff₀ h).2 (by linarith)⟩
    have pq : ∀ u z, n₀ ≤ u.length → 0 < ws β (u ++ z) →
        |ws β (u ++ z ++ [true]) / ws β (u ++ z) - q z| ≤ δ z.length / 2 := fun u z hu h => by
      have := hq.reg u z hu
      rw [div_sub' h.ne', abs_div, abs_of_pos h, div_le_iff₀ h, mul_comm (ws β (u ++ z)) (q z)]
      exact this
    obtain ⟨b1, b2⟩ := pb hvl h
    obtain ⟨b1', b2'⟩ := pb hvl' h'
    have q1 := pq u z hu h
    have q2 := pq u' (J z) hu' h'
    rw [hJl] at q2
    have q3 := hJ z
    rw [← hv, ← hp] at q1
    rw [← hv', ← hp'] at q2
    rw [← hp] at b1 b2
    rw [← hp'] at b1' b2'
    set s := p + p' - 1 with hs
    have s1 : |s| ≤ 2 * δ z.length := by
      rw [abs_le] at q1 q2 q3 ⊢; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2]
    have s2 : |s| ≤ 1 - 2 * ε := by rw [abs_le]; constructor <;> linarith
    have G := hgs _ _ (abs_nonneg s) s1 s2
    have g1 := hg (z.length + 1)
    simp only [Vp]
    rw [← hp, ← hp']
    set a := Vp β x N (v ++ [true]); set b := Vp β x N (v ++ [false])
    set a' := Vp β x N (v' ++ [true]); set b' := Vp β x N (v' ++ [false])
    set h1 := H - g (z.length + 1) with hh1
    have Y : |p * a + (1 - p) * b + (p' * a' + (1 - p') * b')| ≤ (1 - |s|) * h1 + |s| * H := by
      rcases le_or_gt 0 s with h0 | h0
      · rw [abs_of_nonneg h0]
        have e : p * a + (1 - p) * b + (p' * a' + (1 - p') * b')
            = (1 - p') * (a + b') + (1 - p) * (b + a') + s * (a + a') := by rw [hs]; ring
        have e2 : (1 - s) * h1 + s * H = (1 - p') * h1 + (1 - p) * h1 + s * H := by rw [hs]; ring
        rw [e, e2]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [abs_mul, abs_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_left i1 (by linarith)
        · rw [abs_mul, abs_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_left i2 (by linarith)
        · rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left i3 h0
      · rw [abs_of_neg h0]
        have e : p * a + (1 - p) * b + (p' * a' + (1 - p') * b')
            = p * (a + b') + p' * (b + a') + -s * (b + b') := by rw [hs]; ring
        have e2 : (1 - -s) * h1 + -s * H = p * h1 + p' * h1 + -s * H := by rw [hs]; ring
        rw [e, e2]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [abs_mul, abs_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_left i1 (by linarith)
        · rw [abs_mul, abs_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_left i2 (by linarith)
        · rw [abs_mul, abs_of_pos (by linarith)]
          exact mul_le_mul_of_nonneg_left i4 (by linarith)
    have e3 : 2 * p - 1 + x * (p * a + (1 - p) * b) + (2 * p' - 1 + x * (p' * a' + (1 - p') * b'))
        = 2 * s + x * (p * a + (1 - p) * b + (p' * a' + (1 - p') * b')) := by rw [hs]; ring
    rw [e3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hx0]
    have h5 := (mul_le_of_le_one_left (abs_nonneg _) hx1).trans Y
    have h6 : (1 - |s|) * h1 + |s| * H = H - (1 - |s|) * g (z.length + 1) := by rw [hh1]; ring
    linarith

/-- The signed mass of the letter at place `n`. -/
noncomputable def Xm (β : Measure R) (n : ℕ) : ℝ :=
  SW n fun v => ws β (v ++ [true]) - ws β (v ++ [false])

lemma Vp_sum (x : ℝ) (N : ℕ) : ∀ n, SW n (fun v => ws β v * Vp β x N v)
    = ∑ m ∈ Finset.range N, x ^ m * Xm β (n + m) := by
  induction N with
  | zero => intro n; simp [Vp, SW_zero]
  | succ N ih =>
    intro n
    have h1 : ∀ v, ws β v * Vp β x (N + 1) v = (ws β (v ++ [true]) - ws β (v ++ [false]))
        + x * (ws β (v ++ [false]) * Vp β x N (v ++ [false])
          + ws β (v ++ [true]) * Vp β x N (v ++ [true])) := fun v => by
      have h := ws_add β v
      have h2 := ws_nonneg β (v ++ [false]); have h3 := ws_nonneg β (v ++ [true])
      simp only [Vp]
      rcases (ws_nonneg β v).eq_or_lt with h0 | h0
      · rw [← h0] at h ⊢
        rw [show ws β (v ++ [false]) = 0 by linarith, show ws β (v ++ [true]) = 0 by linarith]
        simp
      · set p := ws β (v ++ [true]) / ws β v with hp
        have h4 : ws β (v ++ [true]) = p * ws β v := (div_mul_cancel₀ _ h0.ne').symm
        have h5 : ws β (v ++ [false]) = (1 - p) * ws β v := by linarith
        rw [h4, h5]; ring
    simp only [h1]
    rw [SW_add, SW_mul]
    have h2 := ih (n + 1)
    rw [SW] at h2
    rw [h2, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    simp only [pow_zero, one_mul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_succ, show n + 1 + m = n + (m + 1) by ring]; ring

lemma abs_Xm (n : ℕ) : |Xm β n| ≤ 1 := by
  have h1 := SW_mass' (ws_add β) n
  rw [ws_nil] at h1
  rw [abs_le]; constructor
  · have h2 : SW n (fun v => -1 * ws β v) = -1 := by rw [SW_mul, h1]; norm_num
    rw [← h2]
    exact SW_mono fun v _ => by linarith [ws_add β v, ws_nonneg β (v ++ [true])]
  · rw [← h1]
    exact SW_mono fun v _ => by linarith [ws_add β v, ws_nonneg β (v ++ [false])]

/-- **The discounted sums of the signs are bounded.** -/
theorem exists_sum_bound (hε : 0 < ε) (hq : Reg n₀ ε δ q (ws β)) (hδ : ∀ d, 0 ≤ δ d)
    (hs : Summable δ) (hJ : ∀ z, |q (J z) - (1 - q z)| ≤ δ z.length) :
    ∃ K, 0 ≤ K ∧ ∀ x, 0 ≤ x → x < 1 → |∑' m, x ^ m * Xm β m| ≤ K := by
  obtain ⟨g, H, hg0, hg, hgs⟩ := exists_g hε hδ hs
  have hH : 0 ≤ H := (hg 0).1.trans (hg 0).2
  refine ⟨n₀ + H / 2, by positivity, fun x hx0 hx1 => ?_⟩
  have hsum : Summable fun m => x ^ m * Xm β m :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one hx0 hx1) fun m => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (abs_Xm m)
  rw [← hsum.sum_add_tsum_nat_add n₀]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∑ m ∈ Finset.range n₀, |x ^ m * Xm β m| ≤ ∑ m ∈ Finset.range n₀, (1:ℝ) :=
      Finset.sum_le_sum fun m _ => by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hx0 hx1.le)).trans (abs_Xm m)
    simpa using this
  · have e : ∀ m, x ^ (m + n₀) * Xm β (m + n₀) = x ^ n₀ * (x ^ m * Xm β (n₀ + m)) := fun m => by
      rw [pow_add, Nat.add_comm m n₀]; ring
    simp only [e]
    rw [tsum_mul_left, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hx0 hx1.le)).trans ?_
    have hs2 : Summable fun m => x ^ m * Xm β (n₀ + m) :=
      Summable.of_norm_bounded (summable_geometric_of_lt_one hx0 hx1) fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (abs_Xm _)
    refine le_of_tendsto hs2.tendsto_sum_tsum_nat.abs (Eventually.of_forall fun N => ?_)
    rw [← Vp_sum]
    have hV : ∀ v, v.length = n₀ → |ws β v * Vp β x N v| ≤ H / 2 * ws β v := fun v hv => by
      rcases (ws_nonneg β v).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · have := Vp_pair hε hq hJ hx0 hx1.le hg0 hg hgs N v v [] hv.ge hv.ge (by simpa using h0)
          (by simpa [J] using h0)
        simp only [J, List.map_nil, List.append_nil, List.length_nil, hg0, sub_zero] at this
        rw [← two_mul, abs_mul, abs_two] at this
        rw [abs_mul, abs_of_pos h0]; nlinarith
    have h1 := SW_mass' (ws_add β) n₀
    rw [ws_nil] at h1
    have h2 : SW n₀ (fun v => H / 2 * ws β v) = H / 2 := by rw [SW_mul, h1, mul_one]
    rw [abs_le]; constructor
    · rw [← h2, neg_eq_neg_one_mul, ← SW_mul]
      exact SW_mono fun v hv => by linarith [(abs_le.1 (hV v hv)).1]
    · rw [← h2]; exact SW_mono fun v hv => (abs_le.1 (hV v hv)).2

lemma Xm_eq (n : ℕ) : ∫ w : R, (if w n then (1:ℝ) else 0) ∂β = (1 + Xm β n) / 2 := by
  let g : List Bool → ℝ := fun v => if v.getLastD false then 1 else 0
  have h1 := SW_int β (n + 1) g
  have h2 : ∀ w : R, g (pre (n + 1) w) = if w n then (1:ℝ) else 0 := fun w => by
    simp [g, pre_succ]
  simp only [h2] at h1
  rw [← h1, SW]
  have h3 := SW_mass' (ws_add β) n
  rw [ws_nil] at h3
  have h4 : ∀ v, g (v ++ [false]) * ws β (v ++ [false]) + g (v ++ [true]) * ws β (v ++ [true])
      = 1 / 2 * (ws β v + (ws β (v ++ [true]) - ws β (v ++ [false]))) := fun v => by
    rw [ws_add β v]; simp [g]; ring
  simp only [h4]
  rw [SW_mul, SW_add, h3, Xm]; ring

end potential

/-- **The mean run length is at least `2`** when the signs have bounded discounted sums. -/
theorem two_le_Ek {β : Measure R} (hβ : Adm β) (hinv : β.map nx = β) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, 0 ≤ x → x < 1 → |∑' m, x ^ m * Xm β m| ≤ K) : 2 ≤ Ek β := by
  have := hβ.prob
  have key : ∀ x : ℝ, 0 < x → x < 1 → x / ((1 - x) * (1 + K) + 1 / 2) ≤ Ek β := by
    intro x hx0 hx1
    have hx2 : 0 < 1 - x := by linarith
    let F : ℕ → R → ℝ := fun m w => x ^ (m + 1) * if w m then (1:ℝ) else 0
    let φ : R → ℝ := fun w => ∑' m, F m w
    have hF0 : ∀ m w, 0 ≤ F m w := fun m w => by
      simp only [F]; split_ifs <;> [simpa using pow_nonneg hx0.le _; simp]
    have hF1 : ∀ m w, F m w ≤ x ^ (m + 1) := fun m w => by
      simp only [F]; split_ifs <;> simp [pow_nonneg hx0.le]
    have hg := summable_geometric_of_lt_one hx0.le hx1
    have hg1 : Summable fun m => x ^ (m + 1) := (summable_nat_add_iff 1).2 hg
    have hFs : ∀ w, Summable fun m => F m w := fun w =>
      Summable.of_nonneg_of_le (fun m => hF0 m w) (fun m => hF1 m w) hg1
    have hg2 : ∑' m, x ^ (m + 1) = x / (1 - x) := by
      simp only [pow_succ]; rw [tsum_mul_right, tsum_geometric_of_lt_one hx0.le hx1]
      rw [div_eq_mul_inv, mul_comm]
    have hφ0 : ∀ w, 0 ≤ φ w := fun w => tsum_nonneg fun m => hF0 m w
    have hφ1 : ∀ w, φ w ≤ x / (1 - x) := fun w => by
      rw [← hg2]; exact (hFs w).tsum_le_tsum (fun m => hF1 m w) hg1
    have hFm : ∀ m, Measurable (F m) := fun m =>
      (Measurable.ite (measurableSet_one m) measurable_const measurable_const).const_mul _
    have hφm : Measurable φ := measurable_of_tendsto_metrizable
      (f := fun n w => ∑ m ∈ Finset.range n, F m w)
      (fun n => Finset.measurable_sum _ fun m _ => hFm m)
      (tendsto_pi_nhds.2 fun w => (hFs w).tendsto_sum_tsum_nat)
    -- the recursion
    have hrec : ∀ w j, Beg j w → φ w = x ^ (j + 1) * (1 + φ (nx w)) := fun w j hj => by
      simp only [φ]
      rw [← (hFs w).sum_add_tsum_nat_add (j + 1), Finset.sum_range_succ,
        Finset.sum_eq_zero fun m hm => by simp [F, hj.1 m (Finset.mem_range.1 hm)], zero_add,
        mul_add, mul_one, ← tsum_mul_left]
      congr 1
      · simp [F, hj.2]
      · refine tsum_congr fun m => ?_
        simp only [F]
        rw [nx_beg hj, tl_iter_apply, ← mul_assoc, ← pow_add]
        congr 2; ring
    have hint : Integrable φ β := integrable_of_bd hφm (C := x / (1 - x)) fun w => by
      rw [abs_of_nonneg (hφ0 w)]; exact hφ1 w
    -- the mean of `φ`
    have hE : ∫ w, φ w ∂β ≤ 1 / (2 * (1 - x)) + K := by
      have hFi : ∀ m, Integrable (F m) β := fun m => integrable_of_bd (hFm m) (C := x ^ (m + 1))
        fun w => by rw [abs_of_nonneg (hF0 m w)]; exact hF1 m w
      have h1 : ∀ m, ∫ w, F m w ∂β = x ^ (m + 1) * ((1 + Xm β m) / 2) := fun m => by
        simp only [F]; rw [integral_const_mul, Xm_eq]
      have h2 : ∑' m, ∫ w, F m w ∂β = ∫ w, φ w ∂β := by
        refine integral_tsum_of_summable_integral_norm hFi ?_
        refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun w => norm_nonneg _)
          (fun m => ?_) hg1
        have : ∫ w, ‖F m w‖ ∂β ≤ ∫ _, x ^ (m + 1) ∂β :=
          integral_mono (hFi m).norm (integrable_const _) fun w => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hF0 m w)]; exact hF1 m w
        simpa using this
      have hsX : Summable fun m => x ^ m * Xm β m :=
        Summable.of_norm_bounded hg fun m => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (abs_Xm m)
      have h3 : ∫ w, φ w ∂β = x / 2 * ((1 - x)⁻¹ + ∑' m, x ^ m * Xm β m) := by
        rw [← h2, ← tsum_geometric_of_lt_one hx0.le hx1, ← hg.tsum_add hsX, ← tsum_mul_left]
        exact tsum_congr fun m => by rw [h1, pow_succ]; ring
      rw [h3]
      have h4 := (abs_le.1 (h x hx0.le hx1)).2
      have h5 : 0 < (1 - x)⁻¹ := inv_pos.2 hx2
      have h6 : 1 / (2 * (1 - x)) = 1 / 2 * (1 - x)⁻¹ := by field_simp
      rw [h6]; nlinarith
    set c : ℝ := 1 / (2 * (1 - x)) + K with hc
    have hc0 : 0 < c := by positivity
    -- the logarithms
    have l1 : Integrable (fun w => Real.log (1 + φ w)) β :=
      integrable_of_bd (Real.measurable_log.comp (hφm.const_add 1)) (C := x / (1 - x)) fun w => by
        have h0 := hφ0 w
        rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + φ w by linarith), hφ1 w]
    have l2 : Integrable (fun w => Real.log (1 + φ (nx w))) β :=
      integrable_of_bd (Real.measurable_log.comp ((hφm.comp measurable_nx).const_add 1))
        (C := x / (1 - x)) fun w => by
        have h0 := hφ0 (nx w)
        rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + φ (nx w) by linarith), hφ1 (nx w)]
    have l3 : ∫ w, Real.log (1 + φ (nx w)) ∂β = ∫ w, Real.log (1 + φ w) ∂β := by
      conv_rhs => rw [← hinv]
      exact (integral_map measurable_nx.aemeasurable
        (Real.measurable_log.comp (hφm.const_add 1)).aestronglyMeasurable).symm
    have hle : ∀ᵐ w ∂β, (Real.log (1 + c) - Real.log c) - (φ w - c) / (c * (1 + c))
        ≤ Real.log (1 + φ w) - (Real.log x * kk w + Real.log (1 + φ (nx w))) := by
      filter_upwards [hβ.fin] with w ⟨j, hj⟩
      have h0 := hφ0 (nx w)
      have hp : 0 < φ w := by rw [hrec w j hj]; positivity
      have h1 : Real.log x * kk w + Real.log (1 + φ (nx w)) = Real.log (φ w) := by
        rw [hrec w j hj, Real.log_mul (by positivity) (by positivity), Real.log_pow, kk_beg hj]
        ring
      rw [h1]
      set y := φ w
      have h2 := Real.log_le_sub_one_of_pos (show 0 < y * (1 + c) / ((1 + y) * c) by positivity)
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul hp.ne' (by positivity),
        Real.log_mul (by positivity) hc0.ne'] at h2
      have h3 : y * (1 + c) / ((1 + y) * c) - 1 ≤ (y - c) / (c * (1 + c)) := by
        rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        have : (y * (1 + c) - (1 + y) * c) = y - c := by ring
        rw [this]
        nlinarith [mul_nonneg hc0.le (sq_nonneg (y - c))]
      linarith
    have J1 : Integrable (fun w => φ w - c) β := hint.sub (integrable_const c)
    have J2 : Integrable (fun w => (φ w - c) / (c * (1 + c))) β := J1.div_const _
    have J3 : Integrable (fun w => Real.log x * kk w + Real.log (1 + φ (nx w))) β :=
      (hβ.int.const_mul (Real.log x)).add l2
    have I := integral_mono_ae
      (f := fun w => (Real.log (1 + c) - Real.log c) - (φ w - c) / (c * (1 + c)))
      (g := fun w => Real.log (1 + φ w) - (Real.log x * kk w + Real.log (1 + φ (nx w))))
      ((integrable_const _).sub J2) (l1.sub J3) hle
    rw [integral_sub (integrable_const _) J2,
      integral_div, integral_sub hint (integrable_const c),
      integral_sub l1 J3,
      integral_add (hβ.int.const_mul (Real.log x)) l2, integral_const_mul, l3] at I
    simp only [integral_const, probReal_univ, one_smul] at I
    change _ ≤ _ - (Real.log x * Ek β + _) at I
    have I2 : (∫ w, φ w ∂β - c) / (c * (1 + c)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have I3 : 1 / (1 + c) ≤ Real.log (1 + c) - Real.log c := by
      have := Real.log_le_sub_one_of_pos (show 0 < c / (1 + c) by positivity)
      rw [Real.log_div hc0.ne' (by positivity)] at this
      have e : c / (1 + c) - 1 = -(1 / (1 + c)) := by field_simp; ring
      linarith
    have I4 : -Real.log x ≤ (1 - x) / x := by
      have := Real.log_le_sub_one_of_pos (inv_pos.2 hx0)
      rw [Real.log_inv] at this
      refine this.trans (le_of_eq ?_); field_simp
    have hEk := hβ.one_le
    have I5 : 1 / (1 + c) ≤ (1 - x) / x * Ek β := by
      have := mul_le_mul_of_nonneg_right I4 (show 0 ≤ Ek β by linarith)
      linarith
    have e : x / ((1 - x) * (1 + K) + 1 / 2) = x / (1 - x) * (1 / (1 + c)) := by
      rw [hc]; field_simp; ring
    rw [e]
    calc _ ≤ x / (1 - x) * ((1 - x) / x * Ek β) := mul_le_mul_of_nonneg_left I5 (by positivity)
      _ = Ek β := by field_simp
  have hlim : Tendsto (fun x : ℝ => x / ((1 - x) * (1 + K) + 1 / 2)) (𝓝[<] 1) (𝓝 2) := by
    have : ContinuousAt (fun x : ℝ => x / ((1 - x) * (1 + K) + 1 / 2)) 1 := by
      have h1 : ContinuousAt (fun x : ℝ => (1 - x) * (1 + K) + 1 / 2) 1 := by fun_prop
      have h3 : (1 - (1:ℝ)) * (1 + K) + 1 / 2 ≠ 0 := by
        rw [sub_self, zero_mul, zero_add]; exact one_div_ne_zero two_ne_zero
      exact continuousAt_id.div h1 h3
    have h2 := this.tendsto
    norm_num at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
  exact key x hx.1 hx.2

lemma ext_ws {μ ν : Measure R} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ v, ws μ v = ws ν v) : μ = ν := by
  refine ext_Cy fun n v => ?_
  have := h (pre n v)
  rw [ws_pre, ws_pre] at this
  rw [← ofReal_measureReal, ← ofReal_measureReal, this]

/-- **Theorem 19(a).** An admissible law with a summable memory and (10.20) satisfies (10.8). -/
theorem theorem19a {β : Measure R} (hβ : Adm β) {n₀ : ℕ} {ε : ℝ} {δ : ℕ → ℝ} (hε : 0 < ε)
    (hF : Far β n₀ ε δ) (hs : Summable δ) (hl : ∀ τ > 0, ∃ᶠ d in atTop, 2 ^ d * δ d < τ) :
    JSineq β := by
  have := hβ.prob
  obtain ⟨q, hq, hδ, hq1, hqc⟩ := hF.exists_reg hε
  by_cases hη : ∃ v, eta β v ≠ 0
  · obtain ⟨v, hv⟩ := hη
    exact JSineq_of_fair hβ hq hδ hs (fair_of_eta hβ hε hq hδ hs hqc hl hv)
  push Not at hη
  by_cases ho : ∀ τ > 0, ∃ n, hS β n < τ
  · exact JSineq_of_overlap hβ ho
  push Not at ho
  obtain ⟨c, hc, ho⟩ := ho
  have hq2 : ∀ z, 0 ≤ q z ∧ q z ≤ 1 := fun z =>
    ⟨hε.le.trans (hq1 z).1, by linarith [(hq1 z).2]⟩
  obtain ⟨e, he, hA⟩ := exists_portrait hε (by linarith [(hq1 []).1, (hq1 []).2]) hq hδ
    (fun d => hs.le_tsum d fun i _ => hδ i) hq2 hc ho
  by_cases hz : ∃ v, v ≠ [] ∧ e v = false
  · obtain ⟨v, hv, h0⟩ := hz
    refine JSineq_of_fair hβ hq hδ hs (fair_of_app hβ hq hδ hs hqc hl he hv h0 (c := 2) fun u z => ?_)
    have := hA u z
    rw [abs_le] at this ⊢
    split_ifs at this ⊢ <;> constructor <;> linarith [this.1, this.2]
  · push Not at hz
    have hz' : ∀ y, e ([false] ++ y) = true := fun y => by simpa using hz ([false] ++ y) (by simp)
    have hJ : ∀ z, |q (J z) - (1 - q z)| ≤ δ z.length := fun z => by
      have h1 := hA [false] z
      have h2 : ∀ z, act (fun y => e ([false] ++ y)) z = J z := fun z => by
        induction z with
        | nil => rfl
        | cons x z ih =>
          simp only [hz'] at ih ⊢
          simp only [act, ih, J, List.map_cons]; simp
      rw [h2, hz'] at h1; simpa using h1
    obtain ⟨K, hK, hb⟩ := exists_sum_bound hε hq hδ hs hJ
    have := prob_nx β
    have hinv : β.map nx = β := ext_ws fun v => by
      have := hη v; simp only [eta] at this; linarith
    have h2 := two_le_Ek hβ hinv hK hb
    refine theorem14_test ?_
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    have h3 : Real.log (4 / 3) ≤ Real.log (3 / 2) := Real.log_le_log (by norm_num) (by norm_num)
    have h4 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    nlinarith

lemma Far.delta_nn {β : Measure R} [IsProbabilityMeasure β] {n₀ : ℕ} {ε : ℝ} {δ : ℕ → ℝ}
    (hε : 0 < ε) (hF : Far β n₀ ε δ) (d : ℕ) : 0 ≤ δ d := by
  obtain ⟨_, _, h, _⟩ := hF.exists_reg hε; exact h d

/-- Theorem 19(a) when the memory decays like `θ^d` with `θ < 1/2`. -/
theorem theorem19a_geo {β : Measure R} (hβ : Adm β) {n₀ : ℕ} {ε : ℝ} {δ : ℕ → ℝ} (hε : 0 < ε)
    (hF : Far β n₀ ε δ) {C θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1 / 2) (h : ∀ d, δ d ≤ C * θ ^ d) :
    JSineq β := by
  have := hβ.prob
  have hs : Summable fun d => C * θ ^ d :=
    (summable_geometric_of_lt_one h0 (by linarith)).mul_left C
  refine theorem19a hβ hε hF (Summable.of_nonneg_of_le (hF.delta_nn hε) h hs) fun τ hτ => ?_
  have ht : Tendsto (fun d : ℕ => C * (2 * θ) ^ d) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith)
      (show 2 * θ < 1 by linarith)).const_mul C
  refine ((ht.eventually_lt_const hτ).mono fun d hd => ?_).frequently
  refine lt_of_le_of_lt ?_ hd
  rw [mul_pow]
  nlinarith [h d, pow_pos (show (0:ℝ) < 2 by norm_num) d]

/-- **Theorem 19(a) for Markov laws.** From some place on `β` is homogeneous Markov of order `r`
with positive transitions: after a word ending in `s`, `|s| = r`, the next letter is `2` with
probability `π s`. -/
theorem theorem19a_markov {β : Measure R} (hβ : Adm β) {n₀ r : ℕ} {π : List Bool → ℝ}
    (hπ : ∀ s, s.length = r → 0 < π s ∧ π s < 1)
    (h : ∀ u s, n₀ ≤ u.length → s.length = r → ws β (u ++ s ++ [true]) = π s * ws β (u ++ s)) :
    JSineq β := by
  have := hβ.prob
  have hf : {s : List Bool | s.length = r}.Finite := List.finite_length_eq Bool r
  obtain ⟨s₀, hs₀, hm⟩ := Set.exists_min_image _ (fun s => min (π s) (1 - π s)) hf
    ⟨List.replicate r false, by simp⟩
  simp only [Set.mem_ofPred_eq] at hs₀ hm
  set ε := min (π s₀) (1 - π s₀)
  have hε : 0 < ε := lt_min (hπ _ hs₀).1 (by linarith [(hπ _ hs₀).2])
  have hsp : ∀ w : List Bool, r ≤ w.length → ∃ u s, w = u ++ s ∧ s.length = r := fun w hw =>
    ⟨w.take (w.length - r), w.drop (w.length - r), (List.take_append_drop _ _).symm, by
      simp; omega⟩
  have hpb : ∀ w, |psi β w| ≤ 1 := fun w => by
    have h1 := ws_add β w
    have h2 := ws_nonneg β (w ++ [true]); have h3 := ws_nonneg β (w ++ [false])
    have h4 : 0 ≤ ws β (w ++ [true]) / ws β w := div_nonneg h2 (ws_nonneg _ _)
    have h5 : ws β (w ++ [true]) / ws β w ≤ 1 := div_le_one_of_le₀ (by linarith) (ws_nonneg _ _)
    rw [psi, abs_le]; constructor <;> linarith
  have hF : Far β (n₀ + r) ε fun d => if d < r then 2 else 0 := by
    refine ⟨fun v b hv hp => ?_, fun u u' z hu hu' hp hp' => ?_⟩
    · obtain ⟨u, s, rfl, hs⟩ := hsp v (by omega)
      have h1 := h u s (by simp at hv; omega) hs
      have h2 := ws_add β (u ++ s)
      have h3 := hm s hs
      have h4 : ε ≤ π s := h3.trans (min_le_left _ _)
      have h5 : ε ≤ 1 - π s := h3.trans (min_le_right _ _)
      cases b
      · nlinarith
      · rw [h1]; exact mul_le_mul_of_nonneg_right h4 hp.le
    · split_ifs with hz
      · have := hpb (u ++ z); have := hpb (u' ++ z)
        exact (abs_sub _ _).trans (by linarith)
      · obtain ⟨y, s, rfl, hs⟩ := hsp z (by omega)
        have h1 := h (u ++ y) s (by simp; omega) hs
        have h2 := h (u' ++ y) s (by simp; omega) hs
        rw [List.append_assoc u, ] at h1
        rw [List.append_assoc u'] at h2
        rw [psi, psi, h1, h2, mul_div_cancel_right₀ _ hp.ne', mul_div_cancel_right₀ _ hp'.ne']
        simp
  refine theorem19a hβ hε hF (summable_of_ne_finset_zero (s := Finset.range r) fun d hd => ?_)
    fun τ hτ => ?_
  · rw [ite_eq_right]; simpa using hd
  · refine ((eventually_ge_atTop r).mono fun d hd => ?_).frequently
    rw [ite_eq_right (by omega), mul_zero]; exact hτ

end Ray
end DZ
end Kol
