import KolakoskiCore.DZFarA

/-!
# dekking-zero-one §10.10: a law and its reflection far out

`SW n F` is the sum of `F` over the words of length `n`. With `P = ws β`, `Q v = P (ρ v)`, the sums
`hS n = SW n (P Q / (P + Q))` decrease. If they tend to `0`, `Hc β ≤ 0` and (10.8) holds. Otherwise
there are long words after which the conditional laws of `β` and `ρβ` are as close as we like on
the next `D` letters, and a limit of the sections of `ρ` at such words satisfies (10.22).
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology
open scoped ENNReal

/-- The sum over the words of length `n`. -/
noncomputable def SW : ℕ → (List Bool → ℝ) → ℝ
  | 0, F => F []
  | n + 1, F => SW n fun v => F (v ++ [false]) + F (v ++ [true])

lemma SW_mono {n : ℕ} {F G : List Bool → ℝ} (h : ∀ v, v.length = n → F v ≤ G v) :
    SW n F ≤ SW n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl
  | succ n ih => exact ih fun v hv => add_le_add (h _ (by simp [hv])) (h _ (by simp [hv]))

lemma SW_congr {n : ℕ} {F G : List Bool → ℝ} (h : ∀ v, v.length = n → F v = G v) :
    SW n F = SW n G :=
  le_antisymm (SW_mono fun v hv => (h v hv).le) (SW_mono fun v hv => (h v hv).ge)

lemma SW_add (n : ℕ) (F G : List Bool → ℝ) : SW n (fun v => F v + G v) = SW n F + SW n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih => simp only [SW]; rw [← ih]; exact SW_congr fun v _ => by ring

lemma SW_mul (n : ℕ) (c : ℝ) (F : List Bool → ℝ) : SW n (fun v => c * F v) = c * SW n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => simp only [SW]; rw [← ih]; exact SW_congr fun v _ => by ring

lemma SW_sub (n : ℕ) (F G : List Bool → ℝ) : SW n (fun v => F v - G v) = SW n F - SW n G := by
  have := SW_add n F fun v => -1 * G v
  rw [SW_mul] at this
  rw [sub_eq_add_neg, ← neg_one_mul, ← this]
  exact SW_congr fun v _ => by ring

lemma SW_zero (n : ℕ) : SW n (fun _ => 0) = 0 := by
  simpa using SW_mul n 0 fun _ => 0

lemma SW_nonneg {n : ℕ} {F : List Bool → ℝ} (h : ∀ v, v.length = n → 0 ≤ F v) : 0 ≤ SW n F := by
  rw [← SW_zero n]; exact SW_mono h

lemma SW_split (n D : ℕ) (F : List Bool → ℝ) :
    SW (n + D) F = SW n fun v => SW D fun s => F (v ++ s) := by
  induction D generalizing F with
  | zero => simp [SW]
  | succ D ih => rw [← Nat.add_assoc, SW, ih]; simp only [SW, List.append_assoc]

lemma SW_mass {M : List Bool → ℝ} (h : ∀ v, M v = M (v ++ [false]) + M (v ++ [true])) (n : ℕ)
    (v : List Bool) : SW n (fun s => M (v ++ s)) = M v := by
  induction n with
  | zero => simp [SW]
  | succ n ih =>
    rw [← ih, SW]
    exact SW_congr fun s _ => by rw [h (v ++ s)]; simp only [List.append_assoc]

lemma SW_mass' {M : List Bool → ℝ} (h : ∀ v, M v = M (v ++ [false]) + M (v ++ [true])) (n : ℕ) :
    SW n M = M [] := SW_mass h n []

lemma SW_pos {n : ℕ} {F : List Bool → ℝ} (h : 0 < SW n F) : ∃ v, v.length = n ∧ 0 < F v := by
  by_contra H
  push Not at H
  have := SW_mono H
  rw [SW_zero] at this; linarith

lemma le_SW {F : List Bool → ℝ} (s : List Bool) (h : ∀ v, v.length = s.length → 0 ≤ F v) :
    F s ≤ SW s.length F := by
  induction s using List.reverseRecOn generalizing F with
  | nil => exact le_rfl
  | append_singleton s b ih =>
    rw [List.length_append, List.length_singleton, SW]
    refine le_trans ?_ (ih fun v hv => add_nonneg (h _ (by simp [hv])) (h _ (by simp [hv])))
    have h1 := h (s ++ [false]) (by simp); have h2 := h (s ++ [true]) (by simp)
    cases b <;> linarith

lemma SW_int (μ : Measure R) [IsFiniteMeasure μ] (n : ℕ) (g : List Bool → ℝ) :
    SW n (fun v => g v * ws μ v) = ∫ w, g (pre n w) ∂μ := by
  have hd : DepN n fun w : R => g (pre n w) := fun v w h => by
    simp only [pre_eq_iff.2 (mem_Cy.2 h)]
  have hi := hd.integrable (μ := μ)
  let H : List Bool → ℝ := fun v => ∫ w in {w | pre v.length w = v}, g (pre n w) ∂μ
  have hH : ∀ v, H v = H (v ++ [false]) + H (v ++ [true]) := fun v => by
    simp only [H]
    rw [← setIntegral_union _ (measurableSet_ws _) hi.integrableOn hi.integrableOn]
    · congr 2; ext w
      simp only [Set.mem_union, Set.mem_ofPred_eq, pre_snoc_iff]
      cases w v.length <;> simp
    · refine Set.disjoint_left.2 fun w h1 h2 => ?_
      rw [Set.mem_ofPred_eq, pre_snoc_iff] at h1 h2
      exact absurd (h1.2.symm.trans h2.2) (by simp)
  have h1 := SW_mass' hH n
  have h2 : H [] = ∫ w, g (pre n w) ∂μ := by simp [H, pre]
  rw [← h2, ← h1]
  refine SW_congr fun v hv => ?_
  subst hv
  simp only [H]
  rw [setIntegral_congr_fun (g := fun _ => g v) (measurableSet_ws v) fun w hw => by
    simp only [Set.mem_ofPred_eq] at hw; simp only [hw], setIntegral_const, smul_eq_mul, mul_comm]; rfl

section two
variable (β : Measure R) [IsProbabilityMeasure β]

/-- The mass after the reflection. -/
noncomputable def Qm (v : List Bool) : ℝ := ws β (act eR v)
/-- The total. -/
noncomputable def Nm (v : List Bool) : ℝ := ws β v + Qm β v
/-- The share of `β`. -/
noncomputable def fr (v : List Bool) : ℝ := ws β v / Nm β v
/-- The overlap at level `n`. -/
noncomputable def hS (n : ℕ) : ℝ := SW n fun v => ws β v * (1 - fr β v)

variable {β}

omit [IsProbabilityMeasure β] in
lemma Qm_nn (v : List Bool) : 0 ≤ Qm β v := ws_nonneg _ _
omit [IsProbabilityMeasure β] in
lemma Nm_nn (v : List Bool) : 0 ≤ Nm β v := add_nonneg (ws_nonneg _ _) (Qm_nn _)

lemma Qm_add (v : List Bool) : Qm β v = Qm β (v ++ [false]) + Qm β (v ++ [true]) := by
  simp only [Qm, act_eR_snoc]
  have := ws_add β (act eR v)
  cases eR v <;> simp <;> linarith

lemma Nm_add (v : List Bool) : Nm β v = Nm β (v ++ [false]) + Nm β (v ++ [true]) := by
  simp only [Nm]; linarith [ws_add β v, Qm_add (β := β) v]

omit [IsProbabilityMeasure β] in
lemma fr_mul (v : List Bool) : fr β v * Nm β v = ws β v := by
  rcases (Nm_nn (β := β) v).eq_or_lt with h | h
  · have h1 := ws_nonneg β v; have h2 := Qm_nn (β := β) v
    rw [← h, mul_zero]; simp only [Nm] at h; linarith
  · exact div_mul_cancel₀ _ h.ne'

omit [IsProbabilityMeasure β] in
lemma fr_nn (v : List Bool) : 0 ≤ fr β v := div_nonneg (ws_nonneg _ _) (Nm_nn _)

omit [IsProbabilityMeasure β] in
lemma fr_le (v : List Bool) : fr β v ≤ 1 :=
  div_le_one_of_le₀ (by simp only [Nm]; linarith [Qm_nn (β := β) v]) (Nm_nn _)

omit [IsProbabilityMeasure β] in
lemma fr_rho (v : List Bool) (h : 0 < Nm β v) : fr β (act eR v) = 1 - fr β v := by
  have : Nm β (act eR v) = Nm β v := by simp only [Nm, Qm, act_eR_eR]; ring
  rw [eq_sub_iff_add_eq, fr, fr, this, ← add_div]
  refine (div_eq_one_iff_eq h.ne').2 ?_
  simp only [Nm, Qm]; ring

/-- If the overlap tends to `0`, (10.8) holds. -/
theorem JSineq_of_overlap (hβ : Adm β) (h : ∀ τ > 0, ∃ n, hS β n < τ) : JSineq β := by
  rw [JSineq_iff hβ]
  refine le_trans ?_ (mul_nonneg (Real.log_nonneg (by norm_num)) (by linarith [hβ.one_le]))
  have main : ∀ η : ℝ, 0 < η → η < 1 / 2 → Hc β ≤ -Real.log (1 - 2 * η) := by
    intro η h0 h1
    refine le_of_forall_pos_le_add fun τ hτ => ?_
    obtain ⟨n, hn⟩ := h (τ * η) (by positivity)
    let G : R → ℝ := fun w => (1 - 2 * η) * fr β (pre n w) + η
    have hd : DepN n G := fun v w h => by simp only [G, pre_eq_iff.2 (mem_Cy.2 h)]
    have hGm : Measurable G := hd.measurable.mono (Fil.le n) le_rfl
    have hGη : ∀ w, η ≤ G w := fun w =>
      le_add_of_nonneg_left (mul_nonneg (by linarith) (fr_nn _))
    have hGs : ∀ w, G w + G (rho w) ≤ 1 := fun w => by
      simp only [G, act_eR]
      rcases (Nm_nn (β := β) (pre n w)).eq_or_lt with h2 | h2
      · have h3 : Nm β (act eR (pre n w)) = 0 := by
          rw [h2]; simp only [Nm, Qm, act_eR_eR]; ring
        simp only [fr, ← h2, h3, div_zero]; linarith
      · rw [fr_rho _ h2]; linarith
    refine (Hc_le hGm h0 hGη hGs).trans ?_
    have hle : ∀ w, -Real.log (G w) ≤ -Real.log (1 - 2 * η) + 1 / η * (1 - fr β (pre n w)) :=
      fun w => by
        set x := fr β (pre n w)
        have hx0 : 0 ≤ x := fr_nn _
        have hx1 : x ≤ 1 := fr_le _
        have p : 0 < x + η := by linarith
        have h2 : Real.log ((1 - 2 * η) * (x + η)) ≤ Real.log (G w) := by
          refine Real.log_le_log (mul_pos (by linarith) p) ?_
          simp only [G]; nlinarith
        rw [Real.log_mul (by linarith) p.ne'] at h2
        have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 p)
        rw [Real.log_inv] at h3
        have h4 : (x + η)⁻¹ - 1 ≤ 1 / η * (1 - x) := by
          rw [inv_eq_one_div, div_sub_one p.ne', div_mul_eq_mul_div, one_mul,
            div_le_div_iff₀ p h0]
          nlinarith
        linarith
    have hint : Integrable (fun w => 1 - fr β (pre n w)) β :=
      (show DepN n fun w : R => 1 - fr β (pre n w) from fun v w h => by
        simp only [pre_eq_iff.2 (mem_Cy.2 h)]).integrable
    have h2 : ∫ w, (1 - fr β (pre n w)) ∂β = hS β n := by
      rw [← SW_int β n fun v => 1 - fr β v]; exact SW_congr fun v _ => mul_comm _ _
    calc _ ≤ ∫ w, (-Real.log (1 - 2 * η) + 1 / η * (1 - fr β (pre n w))) ∂β :=
          integral_mono (integrable_of_bd (Real.measurable_log.comp hGm).neg fun w =>
            abs_log_le h0 (hGη w) (by linarith [hGs w, hGη (rho w)]))
            ((integrable_const _).add (hint.const_mul _)) hle
      _ = -Real.log (1 - 2 * η) + 1 / η * hS β n := by
          rw [integral_add (integrable_const _) (hint.const_mul _), integral_const_mul, h2]; simp
      _ ≤ _ := by
          have : 1 / η * hS β n ≤ τ := by
            rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h0]; exact hn.le
          linarith
  have hc : Tendsto (fun η : ℝ => -Real.log (1 - 2 * η)) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun η : ℝ => -Real.log (1 - 2 * η)) 0 :=
      (ContinuousAt.log (by fun_prop) (by norm_num)).neg
    have h2 := this.tendsto
    simp only [mul_zero, sub_zero, Real.log_one, neg_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 / 2 by norm_num)] with η hη
  exact main η hη.1 hη.2

/-- The variance identity. -/
lemma var_id (D : ℕ) (v : List Bool) :
    SW D (fun s => Nm β (v ++ s) * (fr β (v ++ s) - fr β v) ^ 2)
      = SW D (fun s => fr β (v ++ s) * ws β (v ++ s)) - fr β v * ws β v := by
  have h1 : ∀ s, Nm β (v ++ s) * (fr β (v ++ s) - fr β v) ^ 2
      = fr β (v ++ s) * ws β (v ++ s) - (2 * fr β v * ws β (v ++ s)
        - fr β v ^ 2 * Nm β (v ++ s)) := fun s => by
    have := fr_mul (β := β) (v ++ s)
    rw [← this]; ring
  simp only [h1]
  rw [SW_sub, SW_sub, SW_mul, SW_mul, SW_mass (ws_add β), SW_mass Nm_add]
  rw [← fr_mul (β := β) v]; ring

/-- **Close conditional laws.** -/
theorem exists_close {c : ℝ} (hc : 0 < c) (h : ∀ n, c ≤ hS β n) (N D : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ v, N ≤ v.length ∧ 0 < ws β v ∧ 0 < Qm β v ∧
      ∀ s, s.length ≤ D → |Qm β (v ++ s) / Qm β v - ws β (v ++ s) / ws β v| ≤ τ := by
  let Φ : ℕ → ℝ := fun n => SW n fun v => fr β v * ws β v
  have hΦ : ∀ n j, Φ (n + j) - Φ n
      = SW n fun v => SW j fun s => Nm β (v ++ s) * (fr β (v ++ s) - fr β v) ^ 2 := fun n j => by
    simp only [Φ, SW_split, var_id, SW_sub]
  have hV : ∀ v j, 0 ≤ SW j fun s => Nm β (v ++ s) * (fr β (v ++ s) - fr β v) ^ 2 := fun v j =>
    SW_nonneg fun s _ => mul_nonneg (Nm_nn _) (sq_nonneg _)
  have hmono : Monotone Φ := monotone_nat_of_le_succ fun n => by
    have := hΦ n 1
    have h2 := SW_nonneg (n := n) fun v _ => hV v 1
    linarith
  have hbd : ∀ n, Φ n ≤ 1 := fun n => by
    have h1 := SW_mass' (ws_add β) n
    rw [ws_nil] at h1
    rw [← h1]
    exact SW_mono fun v _ => mul_le_of_le_one_left (ws_nonneg _ _) (fr_le v)
  have hconv := tendsto_atTop_ciSup hmono ⟨1, by rintro _ ⟨n, rfl⟩; exact hbd n⟩
  set M : ℝ := (4 / (c * τ)) ^ 2 with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨n, hn, hnN⟩ := ((hconv.eventually_const_lt
    (show (⨆ i, Φ i) - c / (4 * M * (D + 1)) < ⨆ i, Φ i from sub_lt_self _ (by positivity))).and
      (eventually_ge_atTop N)).exists
  have hinc : ∀ j, Φ (n + j) - Φ n ≤ c / (4 * M * (D + 1)) := fun j => by
    have := le_ciSup (f := Φ) ⟨1, by rintro _ ⟨n, rfl⟩; exact hbd n⟩ (n + j)
    linarith
  let L : List Bool → ℝ := fun v => ∑ j ∈ Finset.range (D + 1),
    SW j fun s => Nm β (v ++ s) * (fr β (v ++ s) - fr β v) ^ 2
  have hL0 : ∀ v, 0 ≤ L v := fun v => Finset.sum_nonneg fun j _ => hV v j
  have hsum : ∀ m, SW n (fun v => ∑ j ∈ Finset.range m,
      SW j fun s => Nm β (v ++ s) * (fr β (v ++ s) - fr β v) ^ 2)
      ≤ m * (c / (4 * M * (D + 1))) := fun m => by
    induction m with
    | zero => simp [SW_zero]
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      rw [SW_add, ← hΦ]; push_cast
      linarith [hinc m]
  have hL : M * SW n L ≤ c / 4 := by
    have := mul_le_mul_of_nonneg_left (hsum (D + 1)) hM0.le
    refine this.trans (le_of_eq ?_); push_cast; field_simp
  have hNt : SW n (Nm β) = 2 := by
    rw [SW_mass' Nm_add]; simp only [Nm, Qm, act_nil, ws_nil]; norm_num
  have hpos : 0 < SW n fun v => (ws β v * (1 - fr β v) - c / 4 * Nm β v) - M * L v := by
    rw [SW_sub, SW_sub, SW_mul, SW_mul, hNt]
    have := h n
    simp only [hS] at this
    linarith
  obtain ⟨v, hv, hv1⟩ := SW_pos hpos
  have hNv := Nm_nn (β := β) v
  have h1 : c / 4 * Nm β v < ws β v * (1 - fr β v) := by
    nlinarith [mul_nonneg hM0.le (hL0 v)]
  have hP : 0 < ws β v := by
    rcases (ws_nonneg β v).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at h1; nlinarith
    · exact h0
  have hNp : 0 < Nm β v := by simp only [Nm]; linarith [Qm_nn (β := β) v]
  have hQe : 1 - fr β v = Qm β v / Nm β v := by
    rw [eq_div_iff hNp.ne', sub_mul, fr_mul]; simp only [Nm]; ring
  have hQ : 0 < Qm β v := by
    rcases (Qm_nn (β := β) v).eq_or_lt with h0 | h0
    · rw [hQe, ← h0, zero_div, mul_zero] at h1; nlinarith
    · exact h0
  have hPQ : c / 4 * Nm β v ^ 2 ≤ ws β v * Qm β v := by
    rw [hQe, ← mul_div_assoc, lt_div_iff₀ hNp] at h1; nlinarith
  have hLv : M * L v ≤ Nm β v := by
    have h2 : ws β v * (1 - fr β v) ≤ Nm β v := by
      have h3 := fr_nn (β := β) v
      have : ws β v ≤ Nm β v := by simp only [Nm]; linarith
      nlinarith
    nlinarith
  refine ⟨v, by omega, hP, hQ, fun s hs => ?_⟩
  have h2 : Nm β (v ++ s) * (fr β (v ++ s) - fr β v) ^ 2 ≤ L v :=
    (le_SW (F := fun s => Nm β (v ++ s) * (fr β (v ++ s) - fr β v) ^ 2) s
      fun _ _ => mul_nonneg (Nm_nn _) (sq_nonneg _)).trans
    (Finset.single_le_sum (f := fun j => SW j fun s =>
      Nm β (v ++ s) * (fr β (v ++ s) - fr β v) ^ 2) (fun j _ => hV v j)
      (Finset.mem_range.2 (by omega)))
  have h3 : Nm β (v ++ s) ≤ Nm β v := by
    rw [← SW_mass (Nm_add (β := β)) s.length v]
    exact le_SW (F := fun s => Nm β (v ++ s)) s fun _ _ => Nm_nn _
  set d := fr β (v ++ s) - fr β v with hd
  have h4 : (Nm β (v ++ s) * |d|) ^ 2 ≤ (c * τ / 4 * Nm β v) ^ 2 := by
    have h5 : M * (c * τ / 4) ^ 2 = 1 := by rw [hM, ← mul_pow]; field_simp
    have h6 : L v ≤ (c * τ / 4) ^ 2 * Nm β v := by
      have := mul_le_mul_of_nonneg_left hLv (sq_nonneg (c * τ / 4))
      calc L v = M * (c * τ / 4) ^ 2 * L v := by rw [h5, one_mul]
        _ ≤ _ := by linarith
    calc _ = Nm β (v ++ s) * (Nm β (v ++ s) * d ^ 2) := by rw [mul_pow, sq_abs]; ring
      _ ≤ Nm β v * ((c * τ / 4) ^ 2 * Nm β v) :=
        mul_le_mul h3 (h2.trans h6) (mul_nonneg (Nm_nn _) (sq_nonneg _)) hNv
      _ = _ := by ring
  have h5 := abs_le_of_sq_le_sq h4 (by positivity)
  have h6 := (abs_le.1 h5).2
  have key : Qm β (v ++ s) / Qm β v - ws β (v ++ s) / ws β v
      = -(Nm β (v ++ s) * d * Nm β v) / (ws β v * Qm β v) := by
    rw [div_sub_div _ _ hQ.ne' hP.ne', mul_comm (Qm β v) (ws β v)]
    congr 1
    have e1 := fr_mul (β := β) v
    have e2 := fr_mul (β := β) (v ++ s)
    have e3 : Qm β (v ++ s) = Nm β (v ++ s) - ws β (v ++ s) := by simp only [Nm]; ring
    have e4 : Qm β v = Nm β v - ws β v := by simp only [Nm]; ring
    rw [e3, e4, hd, ← e1, ← e2]; ring
  rw [key, abs_div, abs_neg, abs_mul, abs_mul, abs_of_nonneg (Nm_nn _), abs_of_nonneg hNv,
    abs_of_pos (mul_pos hP hQ), div_le_iff₀ (mul_pos hP hQ)]
  calc _ ≤ c * τ / 4 * Nm β v * Nm β v := mul_le_mul_of_nonneg_right h6 hNv
    _ = τ * (c / 4 * Nm β v ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPQ hτ.le

variable {n₀ : ℕ} {ε : ℝ} {δ : ℕ → ℝ} {q : List Bool → ℝ}

/-- (10.22) up to a small error, for the next `D` letters. -/
theorem exists_sec (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : Reg n₀ ε δ q (ws β)) (hδ : ∀ d, 0 ≤ δ d)
    {Δ : ℝ} (hΔ : ∀ d, δ d ≤ Δ) (hq1 : ∀ z, 0 ≤ q z ∧ q z ≤ 1)
    {c : ℝ} (hc : 0 < c) (h : ∀ n, c ≤ hS β n) (D : ℕ) : ∃ v, ∀ u z, u.length + z.length < D →
      |q (act (fun y => eS v (u ++ y)) z) - (if eS v (u ++ z) then 1 - q z else q z)|
        ≤ δ z.length + 1 / (D + 1) := by
  have hΔ0 : 0 ≤ Δ := (hδ 0).trans (hΔ 0)
  set τ : ℝ := ε ^ D / ((3 + Δ) * (D + 1)) with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨v, hv, hP, hQ, hcl⟩ := exists_close hc h n₀ D hτ0
  refine ⟨v, fun u z huz => ?_⟩
  set w := v ++ u with hw
  set z' := act (fun y => eS v (u ++ y)) z with hz'
  have e1 : act eR (w ++ z) = act eR w ++ z' := by
    rw [act_eR_app]; congr 2; funext y; simp [eS, hw]
  have e2 : eS v (u ++ z) = eR (w ++ z) := by simp [eS, hw]
  have hlz : z'.length = z.length := length_act _ _
  have hwl : n₀ ≤ w.length := by simp [hw]; omega
  have g1 := hq.reg w z hwl
  have g2 := hq.reg (act eR w) z' (by rwa [length_act])
  rw [hlz, ← e1] at g2
  have c1 := hcl (u ++ z) (by simp; omega)
  have c2 := hcl (u ++ z ++ [true]) (by simp; omega)
  rw [show v ++ (u ++ z) = w ++ z by simp [hw]] at c1
  rw [show v ++ (u ++ z ++ [true]) = w ++ z ++ [true] by simp [hw]] at c2
  have low : ∀ s : List Bool, ε ^ s.length * ws β v ≤ ws β (v ++ s) := fun s => by
    induction s using List.reverseRecOn with
    | nil => simp
    | append_singleton s b ih =>
      rw [← List.append_assoc, List.length_append, List.length_singleton, pow_succ]
      refine le_trans ?_ (hq.low (v ++ s) b (by simp; omega))
      nlinarith [mul_le_mul_of_nonneg_left ih hε.le]
  set a := ws β (w ++ z) / ws β v with ha
  set a2 := ws β (w ++ z ++ [true]) / ws β v with ha2
  set b := Qm β (w ++ z) / Qm β v with hb
  set b2 := Qm β (w ++ z ++ [true]) / Qm β v with hb2
  have ha0 : ε ^ D ≤ a := by
    rw [ha, le_div_iff₀ hP]
    have h1 := low (u ++ z)
    rw [show v ++ (u ++ z) = w ++ z by simp [hw]] at h1
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hP.le) h1
    exact pow_le_pow_of_le_one hε.le hε1 (by simp; omega)
  have hb0 : 0 ≤ b := div_nonneg (Qm_nn _) hQ.le
  have g1' : |a2 - q z * a| ≤ δ z.length / 2 * a := by
    rw [ha2, ha, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hP, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right g1 hP.le
  have hQs : ws β (act eR (w ++ z) ++ [true])
      = if eR (w ++ z) then Qm β (w ++ z) - Qm β (w ++ z ++ [true])
        else Qm β (w ++ z ++ [true]) := by
    have h1 := Qm_add (β := β) (w ++ z)
    split_ifs with h
    · rw [h1, add_sub_cancel_right, Qm, act_eR_snoc, h]; rfl
    · rw [Qm, act_eR_snoc]; simp only [Bool.not_eq_true] at h; rw [h]; rfl
  have g2' : |(if eR (w ++ z) then b - b2 else b2) - q z' * b| ≤ δ z.length / 2 * b := by
    have h1 : (if eR (w ++ z) then b - b2 else b2)
        = ws β (act eR (w ++ z) ++ [true]) / Qm β v := by
      rw [hQs]; split_ifs
      · rw [hb, hb2, sub_div]
      · rfl
    rw [h1, hb, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hQ, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right g2 hQ.le
  rw [e2]
  have d0 := hδ z.length
  have dΔ := hΔ z.length
  obtain ⟨q0, q1⟩ := hq1 z'
  have hap : 0 < a := (pow_pos hε D).trans_le ha0
  have c3 : |q z' * (b - a)| ≤ τ := by
    rw [abs_mul, abs_of_nonneg q0]
    exact (mul_le_of_le_one_left (abs_nonneg _) q1).trans c1
  have c4 : δ z.length / 2 * b ≤ δ z.length / 2 * a + Δ / 2 * τ := by
    have h1 := (abs_le.1 c1).2
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ δ z.length / 2 by linarith)
    have h3 := mul_le_mul_of_nonneg_right (show δ z.length / 2 ≤ Δ / 2 by linarith) hτ0.le
    nlinarith
  have fin : |(q z' - (if eR (w ++ z) then 1 - q z else q z)) * a|
      ≤ δ z.length * a + (3 + Δ) * τ := by
    rw [abs_le] at c1 c2 c3 g1' g2' ⊢
    have : 0 ≤ Δ * τ := by positivity
    split_ifs at g2' ⊢ <;> constructor <;>
      linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, g1'.1, g1'.2, g2'.1, g2'.2]
  rw [abs_mul, abs_of_pos hap] at fin
  have h3 : (3 + Δ) * τ ≤ 1 / (D + 1) * a := by
    have : (3 + Δ) * τ = 1 / (D + 1) * ε ^ D := by rw [hτ]; field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left ha0 (by positivity)
  exact le_of_mul_le_mul_right (by linarith) hap

/-- **(10.22) for a limit portrait.** -/
theorem exists_portrait (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : Reg n₀ ε δ q (ws β)) (hδ : ∀ d, 0 ≤ δ d)
    {Δ : ℝ} (hΔ : ∀ d, δ d ≤ Δ) (hq1 : ∀ z, 0 ≤ q z ∧ q z ≤ 1)
    {c : ℝ} (hc : 0 < c) (h : ∀ n, c ≤ hS β n) : ∃ e, Sec true e ∧ ∀ u z,
      |q (act (fun y => e (u ++ y)) z) - (if e (u ++ z) then 1 - q z else q z)| ≤ δ z.length := by
  classical
  choose v hv using fun D => exists_sec hε hε1 hq hδ hΔ hq1 hc h D
  let F : Filter ℕ := hyperfilter ℕ
  let e : Por := fun z => decide (∀ᶠ D in F, eS (v D) z = true)
  have he : ∀ z, ∀ᶠ D in F, eS (v D) z = e z := fun z => by
    by_cases h : ∀ᶠ D in F, eS (v D) z = true
    · filter_upwards [h] with D hD; rw [hD]; simp [e, h]
    · have := Ultrafilter.eventually_not.2 h
      filter_upwards [this] with D hD; simp only [Bool.not_eq_true] at hD
      rw [hD]; simp [e, h]
  have hall : ∀ n, ∀ᶠ D in F, ∀ z : List Bool, z.length ≤ n → eS (v D) z = e z := fun n => by
    have hf : {z : List Bool | z.length ≤ n}.Finite := List.finite_length_le Bool n
    exact (Filter.eventually_all_finite hf).2 fun z _ => he z
  have hF : F ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  refine ⟨e, ⟨fun w => ?_, fun w => ?_⟩, fun u z => ?_⟩
  · obtain ⟨D, hD⟩ := (hall (w.length + 1)).exists
    rw [← hD _ (by simp), ← hD _ (by simp)]; exact (sec_eS (v D)).sib w
  · obtain ⟨D, hD⟩ := (hall (w.length + 2)).exists
    rw [← hD _ (by simp), ← hD _ (by simp), ← hD _ (by simp)]; exact (sec_eS (v D)).par w
  · refine le_of_forall_pos_le_add fun τ hτ => ?_
    have h1 : ∀ᶠ D : ℕ in F, 1 / ((D : ℝ) + 1) < τ :=
      hF (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hτ)
    obtain ⟨D, hD, h2, h3⟩ := ((hall (u.length + z.length)).and
      (h1.and (hF (eventually_gt_atTop (u.length + z.length))))).exists
    have := hv D u z h3
    rw [hD (u ++ z) (by simp)] at this
    rw [act_congr (f := fun y => e (u ++ y)) fun y hy => hD _ (by simp; omega)] at this
    linarith

end two

end Ray
end DZ
end Kol
