import KolakoskiCore.DZEntropy

/-!
# dekking-zero-one, §10: Theorem 14, the entropy formula for `λ₊`

* `kk`, `nx`: the cost `k(w)` and the target `σ^{k(w)} w` of the edge `w`.
* `Adm β`: admissible laws; `Ek β = E_β k`.
* `Hc_le_log`: the upper bound `H_β(w₁ | [w]) ≤ log λ₊ · E_β k`.
* `exists_adm`: attainment, by a weak limit of the edge laws along a uniform path in a longest
  expansion.  Continuous guesses replace the note's stationary Markov chain.
* `theorem14`: `log λ₊ = max_β H_β(w₁ | [w]) / E_β k`.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology
open scoped ENNReal

open scoped Classical in
/-- `k(w)`: the position after the first `2` (`0` if there is none). -/
noncomputable def kk (w : R) : ℕ := if h : ∃ j, Beg j w then h.choose + 1 else 0

/-- `σ^{k(w)} w`. -/
noncomputable def nx (w : R) : R := tl^[kk w] w

lemma kk_beg {j : ℕ} {w : R} (h : Beg j w) : kk w = j + 1 := by
  have h' : ∃ j, Beg j w := ⟨j, h⟩
  rw [kk, dite_eq_left h', h'.choose_spec.unique h]

lemma nx_beg {j : ℕ} {w : R} (h : Beg j w) : nx w = tl^[j + 1] w := by rw [nx, kk_beg h]

lemma kk_eq_succ {j : ℕ} {w : R} : kk w = j + 1 ↔ Beg j w := by
  refine ⟨fun h => ?_, kk_beg⟩
  by_cases h' : ∃ j, Beg j w
  · obtain ⟨i, hi⟩ := h'
    rw [kk_beg hi] at h
    obtain rfl : i = j := by omega
    exact hi
  · rw [kk, dite_eq_right h'] at h; omega

lemma measurable_kk : Measurable kk := by
  have hs : ∀ j, MeasurableSet (kk ⁻¹' {j + 1}) := fun j => by
    have : kk ⁻¹' {j + 1} = {w | Beg j w} := ext fun w => kk_eq_succ
    rw [this]; exact measurableSet_Beg j
  refine measurable_to_countable' fun n => ?_
  rcases n with _ | j
  · have : kk ⁻¹' {0} = (⋃ j, kk ⁻¹' {j + 1})ᶜ := by
      ext w
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · intro h j; omega
      · intro h
        by_contra h0
        exact h (kk w - 1) (by omega)
    rw [this]; exact (MeasurableSet.iUnion hs).compl
  · exact hs j

lemma measurable_nx : Measurable nx := by
  have h : Measurable fun p : ℕ × R => tl^[p.1] p.2 :=
    measurable_from_prod_countable_right fun n => measurable_tl_iter n
  exact h.comp (measurable_kk.prodMk measurable_id)

/-- **Admissible** laws. -/
structure Adm (β : Measure R) : Prop where
  prob : IsProbabilityMeasure β
  fin : ∀ᵐ w ∂β, ∃ j, Beg j w
  int : Integrable (fun w => (kk w : ℝ)) β
  stat : β.map can = β.map (can ∘ nx)

/-- `E_β k`. -/
noncomputable def Ek (β : Measure R) : ℝ := ∫ w, (kk w : ℝ) ∂β

lemma Adm.one_le {β : Measure R} (h : Adm β) : 1 ≤ Ek β := by
  have := h.prob
  have h1 : ∫ _ : R, (1 : ℝ) ∂β ≤ Ek β := by
    refine integral_mono_ae (integrable_const _) h.int ?_
    filter_upwards [h.fin] with w ⟨j, hj⟩
    rw [kk_beg hj]; push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  simpa using h1

lemma IsTab.depN {d : ℕ} {f : R → ℝ} (h : IsTab d f) : DepN (d + 2) f := fun _ _ hv =>
  h.2 _ _ ((can_congr hv).mono (by omega))

lemma IsTab.measurable {d : ℕ} {f : R → ℝ} (h : IsTab d f) : Measurable f :=
  h.depN.measurable.mono (Fil.le' _) le_rfl

/-- **Theorem 14**, the upper bound. -/
theorem Hc_le_log {β : Measure R} (hβ : Adm β) : Hc β ≤ Real.log lamP * Ek β := by
  have := hβ.prob
  have hE := hβ.one_le
  have h32 : (3:ℝ) / 2 ≤ lamP := rate_bounds.2.2.1
  have hl : 0 < lamP := by linarith
  -- it is enough to treat `t > λ₊`
  suffices H : ∀ t, lamP < t → Hc β ≤ Real.log t * Ek β by
    have hc : Tendsto (fun t => Real.log t * Ek β) (𝓝[>] lamP) (𝓝 (Real.log lamP * Ek β)) :=
      ((Real.continuousAt_log hl.ne').mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun t ht => H t ht)
  intro t ht
  obtain ⟨s, hs1, hs2⟩ := exists_between ht
  obtain ⟨d, f, hf, hA⟩ := exists_tab_plus hs1
  obtain ⟨c, C, hc, hb⟩ := hf.bdd
  have hs0 : 0 < s := hl.trans hs1
  have ht0 : 0 < t := hs0.trans hs2
  have hf0 := hf.1
  have hfm := hf.measurable
  set η : ℝ := (1 - s / t) / 2 with hη
  have hst : s / t < 1 := (div_lt_one ht0).2 hs2
  have hη0 : 0 < η := by linarith
  have hT : ∀ w, Tm t f w ≤ s / t * Tm s f w := fun w => by
    rcases beg_cases w with ⟨j, h⟩ | h
    · rw [Tm_beg h, Tm_beg h]
      have h1 : (s / t) ^ (j + 1) ≤ s / t :=
        pow_le_of_le_one (by positivity) hst.le (by omega)
      have h2 : f (tl^[j + 1] w) / t ^ (j + 1)
          = (s / t) ^ (j + 1) * (f (tl^[j + 1] w) / s ^ (j + 1)) := by
        rw [div_pow]; field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (div_nonneg (hf0 _).le (by positivity))
    · rw [Tm_none h, Tm_none h, mul_zero]
  have hTn : ∀ w, 0 ≤ Tm t f w := Tm_nonneg ht0.le fun v => (hf0 v).le
  let G : R → ℝ := fun w => Tm t f w / f w + η
  have hG : Measurable G := ((measurable_Tm hfm).div hfm).add_const _
  have hGη : ∀ w, η ≤ G w := fun w => le_add_of_nonneg_left (div_nonneg (hTn w) (hf0 w).le)
  have hGs : ∀ w, G w + G (rho w) ≤ 1 := fun w => by
    simp only [G]
    rw [hf.st w]
    have h1 : Tm t f w + Tm t f (rho w) ≤ s / t * f w := by
      have h2 := mul_le_mul_of_nonneg_left (hA w) (by positivity : 0 ≤ s / t)
      rw [Ac] at h2
      linarith [hT w, hT (rho w)]
    have h3 : Tm t f w / f w + Tm t f (rho w) / f w ≤ s / t := by
      rw [← add_div, div_le_iff₀ (hf0 w)]; exact h1
    linarith
  refine (Hc_le hG hη0 hGη hGs).trans ?_
  have hlb : ∀ w, |Real.log (f w)| ≤ max |Real.log c| |Real.log C| := fun w =>
    abs_le_max_abs_abs (Real.log_le_log hc (hb w).1) (Real.log_le_log (hf0 w) (hb w).2)
  have hlm : Measurable fun w => Real.log (f w) := Real.measurable_log.comp hfm
  have i1 : Integrable (fun w => Real.log (f w)) β := integrable_of_bd hlm hlb
  have i2 : Integrable (fun w => Real.log (f (nx w))) β :=
    integrable_of_bd (hlm.comp measurable_nx) fun w => hlb _
  have e : ∫ w, Real.log (f (nx w)) ∂β = ∫ w, Real.log (f w) ∂β := by
    have h1 : ∀ w, Real.log (f w) = (fun x => Real.log (f x)) (can w) := fun w => by
      simp only [hf.st.can]
    calc _ = ∫ w, (fun x => Real.log (f x)) ((can ∘ nx) w) ∂β :=
          integral_congr_ae (ae_of_all _ fun w => h1 _)
      _ = ∫ x, Real.log (f x) ∂(β.map (can ∘ nx)) :=
          (integral_map (measurable_can.comp measurable_nx).aemeasurable
            hlm.aestronglyMeasurable).symm
      _ = ∫ x, Real.log (f x) ∂(β.map can) := by rw [hβ.stat]
      _ = ∫ w, (fun x => Real.log (f x)) (can w) ∂β :=
          integral_map measurable_can.aemeasurable hlm.aestronglyMeasurable
      _ = _ := integral_congr_ae (ae_of_all _ fun w => (h1 w).symm)
  have hle : ∫ w, -Real.log (G w) ∂β
      ≤ ∫ w, (Real.log t * kk w + (Real.log (f w) - Real.log (f (nx w)))) ∂β := by
    refine integral_mono_ae (integrable_of_bd (Real.measurable_log.comp hG).neg fun w =>
      abs_log_le hη0 (hGη w) (by linarith [hGs w, hGη (rho w)]))
      ((hβ.int.const_mul _).add (i1.sub i2)) ?_
    filter_upwards [hβ.fin] with w ⟨j, hj⟩
    have h1 : 0 < Tm t f w / f w := by
      rw [Tm_beg hj]; exact div_pos (div_pos (hf0 _) (by positivity)) (hf0 _)
    have h2 := Real.log_le_log h1 (show Tm t f w / f w ≤ G w from le_add_of_nonneg_right hη0.le)
    rw [Tm_beg hj, Real.log_div (div_pos (hf0 _) (by positivity)).ne' (hf0 _).ne',
      Real.log_div (hf0 _).ne' (by positivity), Real.log_pow] at h2
    rw [nx_beg hj, kk_beg hj]
    linarith
  refine hle.trans (le_of_eq ?_)
  rw [integral_add (g := fun w => Real.log (f w) - Real.log (f (nx w)))
    (hβ.int.const_mul _) (i1.sub i2), integral_sub i1 i2, e, sub_self, add_zero,
    integral_const_mul]; rfl

/-! ### The finite paths -/

lemma logsum {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ 1) :
    (x + y) * Real.log (x + y)
      ≤ (x * -Real.log a + x * Real.log x) + (y * -Real.log b + y * Real.log y) := by
  have key : ∀ {x a s : ℝ}, 0 < x → 0 < a → 0 < s →
      x * Real.log s ≤ x * -Real.log a + x * Real.log x + (s * a - x) := by
    intro x a s hx ha hs
    have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hs ha) hx)
    rw [Real.log_div (by positivity) hx.ne', Real.log_mul hs.ne' ha.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h hx.le
    have h3 : x * (s * a / x - 1) = s * a - x := by field_simp
    nlinarith
  have hs : 0 < x + y := by positivity
  have h1 := key hx ha hs
  have h2 := key hy hb hs
  have h3 := mul_le_mul_of_nonneg_left hab hs.le
  nlinarith

/-- The edges on the paths below `w`, one path for each of `S` leaves. -/
structure Pth (Q : Measure R) (n : ℕ) : Prop where
  fm : IsFiniteMeasure Q
  int : ∀ f : R → ℝ, Integrable f Q
  fin : ∀ᵐ w ∂Q, ∃ j, Beg j w

/-- The three estimates on `n` levels, for a start `w` with `S` leaves. -/
structure Est (Q : Measure R) (n : ℕ) (S : ℝ) (w : R) : Prop extends Pth Q n where
  tele : ∀ (f : R → ℝ) (M : ℝ), IsSt f → (∀ w, |f w| ≤ M) →
    |∫ w, (f w - f (nx w)) ∂Q - S * f w| ≤ M * S
  cost : ∫ w, (kk w : ℝ) ∂Q ≤ n * S

lemma Pth.zero (n : ℕ) : Pth 0 n := ⟨inferInstance, fun _ => integrable_zero_measure, by simp⟩

lemma paths (n : ℕ) : ∀ v, ∃ Q : Measure R, Est Q n (LL n v) v ∧
    ∀ (G : R → ℝ) (c : ℝ), 0 ≤ c → (∀ w, 0 < G w) → (∀ w, G w + G (rho w) ≤ 1) →
      (∀ w, -Real.log (G w) ≤ c) →
      (LL n v : ℝ) * Real.log (LL n v) - c * LL n v ≤ ∫ w, -Real.log (G w) ∂Q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro v
  rcases n with _ | n
  · refine ⟨0, ⟨Pth.zero 0, fun f M _ hM => ?_, by simp⟩, fun G c hc _ _ _ => ?_⟩
    · simpa [LL_zero] using hM v
    · simpa [LL_zero] using hc
  -- one branch
  have br : ∀ w, ∃ Q : Measure R, Est Q (n + 1) (SS (n + 1) w) w ∧ (0:ℝ) < SS (n + 1) w ∧
      ∀ (G : R → ℝ) (c : ℝ), 0 ≤ c → (∀ w, 0 < G w) → (∀ w, G w + G (rho w) ≤ 1) →
      (∀ w, -Real.log (G w) ≤ c) →
      ((SS (n + 1) w : ℝ) * -Real.log (G w) + (SS (n + 1) w : ℝ) * Real.log (SS (n + 1) w))
        - c * SS (n + 1) w ≤ ∫ w, -Real.log (G w) ∂Q := by
    intro w
    have hstop : (∀ i < n + 1, w i = false) → _ := fun h => SS_none h
    rcases beg_cases w with ⟨j, h⟩ | h
    · by_cases hj : j + 1 ≤ n + 1
      · obtain ⟨Q, hQ, hG⟩ := ih (n + 1 - (j + 1)) (by omega) (nx w)
        have := hQ.fm
        have eS : SS (n + 1) w = LL (n + 1 - (j + 1)) (nx w) := by rw [SS_beg h hj, nx_beg h]
        rw [eS]
        set S : ℕ := LL (n + 1 - (j + 1)) (nx w)
        have hS : 0 < S := by exact_mod_cast LL_pos (n + 1 - (j + 1)) (nx w)
        have hdi : ∀ g : R → ℝ, Integrable g ((S : ℝ≥0∞) • Measure.dirac w) := fun g =>
          (integrable_dirac (by simp)).smul_measure (by simp)
        have hI : ∀ g : R → ℝ, ∫ x, g x ∂((S : ℝ≥0∞) • Measure.dirac w + Q)
            = S * g w + ∫ x, g x ∂Q := fun g => by
          rw [integral_add_measure (hdi g) (hQ.int g), integral_smul_measure, integral_dirac]
          simp
        have hfd : IsFiniteMeasure ((S : ℝ≥0∞) • Measure.dirac w) :=
          Measure.smul_finite _ (by simp)
        refine ⟨(S : ℝ≥0∞) • Measure.dirac w + Q, ⟨⟨inferInstance, fun g =>
          (hdi g).add_measure (hQ.int g), ?_⟩, fun f M hf hM => ?_, ?_⟩, by exact_mod_cast hS,
          fun G c hc h0 h1 h2 => ?_⟩
        · rw [ae_add_measure_iff]
          refine ⟨Measure.ae_smul_measure ?_ _, hQ.fin⟩
          rw [ae_dirac_eq]; exact ⟨j, h⟩
        · rw [hI]
          have := hQ.tele f M hf hM
          convert this using 2; ring
        · rw [hI, kk_beg h]
          have := hQ.cost
          have e : ((n + 1 - (j + 1) : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) :=
            Nat.cast_sub hj
          rw [e] at this; linarith
        · rw [hI]; linarith [hG G c hc h0 h1 h2]
      · have h1 := hstop fun i hi => h.1 i (by omega)
        refine ⟨0, ⟨Pth.zero _, fun f M _ hM => ?_, by simp; positivity⟩, by rw [h1]; simp,
          fun G c hc h0 _ h2 => ?_⟩
        · simpa [h1] using hM w
        · simpa [h1] using h2 w
    · have h1 := hstop fun i _ => h i
      refine ⟨0, ⟨Pth.zero _, fun f M _ hM => ?_, by simp; positivity⟩, by rw [h1]; simp,
        fun G c hc h0 _ h2 => ?_⟩
      · simpa [h1] using hM w
      · simpa [h1] using h2 w
  obtain ⟨Q1, e1, p1, g1⟩ := br v
  obtain ⟨Q2, e2, p2, g2⟩ := br (rho v)
  have := e1.fm; have := e2.fm
  have hI : ∀ g : R → ℝ, ∫ x, g x ∂(Q1 + Q2) = ∫ x, g x ∂Q1 + ∫ x, g x ∂Q2 := fun g =>
    integral_add_measure (e1.int g) (e2.int g)
  have eL : (LL (n + 1) v : ℝ) = SS (n + 1) v + SS (n + 1) (rho v) := by rw [LL_succ]; push_cast; rfl
  refine ⟨Q1 + Q2, ⟨⟨inferInstance, fun g => (e1.int g).add_measure (e2.int g), ?_⟩,
    fun f M hf hM => ?_, ?_⟩, fun G c hc h0 h1 h2 => ?_⟩
  · rw [ae_add_measure_iff]; exact ⟨e1.fin, e2.fin⟩
  · have a1 := e1.tele f M hf hM
    have a2 := e2.tele f M hf hM
    rw [hf v] at a2
    rw [hI, eL]
    rw [abs_le] at a1 a2 ⊢
    constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]
  · rw [hI, eL]; linarith [e1.cost, e2.cost]
  · rw [hI, eL]
    linarith [g1 G c hc h0 h1 h2, g2 G c hc h0 h1 h2, logsum p1 p2 (h0 v) (h0 (rho v)) (h1 v)]

/-! ### Attainment -/

/-- The indicator of `k(w) > i`. -/
def tl0 (i : ℕ) (w : R) : ℝ := if ∀ i' < i, w i' = false then 1 else 0

lemma isClopen_first (i : ℕ) : IsClopen {w : R | ∀ i' < i, w i' = false} := by
  have : {w : R | ∀ i' < i, w i' = false} = ⋂ i' ∈ Finset.range i, {w : R | w i' = false} := by
    ext w; simp
  rw [this]
  exact isClopen_biInter_finset fun k _ =>
    (isClopen_discrete {false}).preimage (continuous_apply (A := fun _ : ℕ => Bool) k)

lemma continuous_ind {P : R → Prop} [DecidablePred P] (hP : IsClopen {w | P w}) {f g : R → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun w => if P w then f w else g w := by
  refine continuous_if (fun w hw => ?_) hf.continuousOn hg.continuousOn
  rw [hP.frontier_eq] at hw; exact hw.elim

lemma continuous_tl0 (i : ℕ) : Continuous (tl0 i) :=
  continuous_ind (isClopen_first i) continuous_const continuous_const

lemma tl0_nonneg (i : ℕ) (w : R) : 0 ≤ tl0 i w := by rw [tl0]; split_ifs <;> simp
lemma tl0_le (i : ℕ) (w : R) : tl0 i w ≤ 1 := by rw [tl0]; split_ifs <;> simp

lemma tl0_beg {j : ℕ} {w : R} (h : Beg j w) (i : ℕ) : tl0 i w = if i < j + 1 then 1 else 0 := by
  rw [tl0]
  by_cases hi : i < j + 1
  · rw [ite_eq_left hi, ite_eq_left fun i' hi' => h.1 i' (by omega)]
  · rw [ite_eq_right hi, ite_eq_right fun h' => ?_]
    have := h' j (by omega); rw [h.2] at this; cases this

lemma sum_tl0 {j : ℕ} {w : R} (h : Beg j w) (N : ℕ) :
    ∑ i ∈ Finset.range N, tl0 i w = (min N (j + 1) : ℕ) := by
  simp only [tl0_beg h]
  rw [Finset.sum_boole]
  congr 1
  have : (Finset.range N).filter (fun i => i < j + 1) = Finset.range (min N (j + 1)) := by
    ext i; simp
  rw [this, Finset.card_range]

lemma isClopen_Beg (j : ℕ) : IsClopen {w : R | Beg j w} :=
  (isClopen_first j).inter
    ((isClopen_discrete {true}).preimage (continuous_apply (A := fun _ : ℕ => Bool) j))

lemma continuous_tl_iter (m : ℕ) : Continuous (tl^[m] : R → R) :=
  continuous_pi fun n => by simp only [tl_iter_apply]; exact continuous_apply (n + m)

open scoped Classical in
/-- `f (nx w)`, cut off at cost `N`. -/
noncomputable def cutf (f : R → ℝ) (N : ℕ) (w : R) : ℝ :=
  ∑ j ∈ Finset.range N, if Beg j w then f (tl^[j + 1] w) else 0

lemma continuous_cutf {f : R → ℝ} (hf : Continuous f) (N : ℕ) : Continuous (cutf f N) := by
  classical
  exact continuous_finsetSum _ fun j _ => continuous_ind (isClopen_Beg j) (hf.comp (continuous_tl_iter _)) continuous_const

lemma cutf_err {f : R → ℝ} {M : ℝ} (hM : ∀ w, |f w| ≤ M) (N : ℕ) {w : R} (hw : ∃ j, Beg j w) :
    |f (nx w) - cutf f N w| ≤ M * tl0 N w := by
  classical
  obtain ⟨j, h⟩ := hw
  have e : cutf f N w = if j < N then f (tl^[j + 1] w) else 0 := by
    rw [cutf]
    have : ∀ i ∈ Finset.range N, (if Beg i w then f (tl^[i + 1] w) else 0)
        = if j = i then f (tl^[j + 1] w) else 0 := fun i _ => by
      by_cases hi : Beg i w
      · obtain rfl := hi.unique h; simp [hi]
      · rw [ite_eq_right hi, ite_eq_right]; rintro rfl; exact hi h
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]; simp
  rw [e, nx_beg h, tl0_beg h]
  by_cases hj : j < N
  · rw [ite_eq_left hj, ite_eq_right (by omega)]; simp
  · rw [ite_eq_right hj, ite_eq_left (by omega)]; simpa using hM _

/-- Edge laws of the uniform path in a longest expansion. -/
lemma exists_edge_laws : ∃ (C : ℝ) (β : ℕ → ProbabilityMeasure R) (r e : ℕ → ℝ),
    Tendsto e atTop (𝓝 0) ∧ (∀ n, 0 ≤ e n) ∧ (∀ n, r n ∈ Icc 0 C) ∧
    (∀ n (f : R → ℝ), Integrable f (β n : Measure R)) ∧
    (∀ n, ∀ᵐ w ∂(β n : Measure R), ∃ j, Beg j w) ∧
    (∀ n, ∫ w, (kk w : ℝ) ∂(β n : Measure R) ≤ r n) ∧
    (∀ n (f : R → ℝ) (M : ℝ), IsSt f → (∀ w, |f w| ≤ M) →
      |∫ w, (f w - f (nx w)) ∂(β n : Measure R)| ≤ 2 * M * e n) ∧
    (∀ n (G : R → ℝ) (c : ℝ), 0 ≤ c → (∀ w, 0 < G w) → (∀ w, G w + G (rho w) ≤ 1) →
      (∀ w, -Real.log (G w) ≤ c) →
      r n * Real.log lamP - c * e n ≤ ∫ w, -Real.log (G w) ∂(β n : Measure R)) := by
  have h32 : (3:ℝ) / 2 ≤ lamP := rate_bounds.2.2.1
  have hl : 0 < lamP := by linarith
  have hg : Real.log 2 < 2 * Real.log lamP := by
    have h1 : Real.log 2 < Real.log ((3/2 : ℝ) ^ 2) := Real.log_lt_log (by norm_num) (by norm_num)
    have h2 := Real.log_le_log (by norm_num) (pow_le_pow_left₀ (by norm_num) h32 2)
    rw [Real.log_pow lamP 2] at h2; push_cast at h2; linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set D : ℝ := 2 * Real.log lamP - Real.log 2 with hD
  have hD0 : 0 < D := by linarith
  set C : ℝ := 2 * Real.log 2 / D with hC
  have hC0 : 0 < C := by positivity
  have hst : ∀ n : ℕ, ∃ (β : ProbabilityMeasure R) (r : ℝ), r ∈ Icc 0 C ∧
      (∀ (f : R → ℝ), Integrable f (β : Measure R)) ∧
      (∀ᵐ w ∂(β : Measure R), ∃ j, Beg j w) ∧
      (∫ w, (kk w : ℝ) ∂(β : Measure R) ≤ r) ∧
      (∀ (f : R → ℝ) (M : ℝ), IsSt f → (∀ w, |f w| ≤ M) →
        |∫ w, (f w - f (nx w)) ∂(β : Measure R)| ≤ 2 * M * (C * (1 / ((n : ℝ) + 1)))) ∧
      (∀ (G : R → ℝ) (c : ℝ), 0 ≤ c → (∀ w, 0 < G w) → (∀ w, G w + G (rho w) ≤ 1) →
        (∀ w, -Real.log (G w) ≤ c) →
        r * Real.log lamP - c * (C * (1 / ((n : ℝ) + 1))) ≤ ∫ w, -Real.log (G w) ∂(β : Measure R)) := by
    intro n
    obtain ⟨v, hv⟩ := exists_LL_lp (n + 2)
    obtain ⟨Q, hQ, hG⟩ := paths (n + 2) v
    have := hQ.fm
    set L : ℝ := (LL (n + 2) v : ℝ) with hL
    have hL0 : 0 < L := LL_pos _ _
    set m : ℝ := (n : ℝ) + 2 with hm
    have hm0 : 0 < m := by positivity
    have hm2 : 2 ≤ m := by rw [hm]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hlog : m * Real.log lamP ≤ Real.log L := by
      have h1 : lamP ^ (n + 2) ≤ L := by
        have := lamP_pow_le (n + 2)
        rw [← hv] at this; exact this
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2; push_cast at h2; exact h2
    set T : ℝ := Q.real univ with hT
    -- the number of edges
    have hTl : L * (m * Real.log lamP - Real.log 2) ≤ T * Real.log 2 := by
      have h1 := hG (fun _ => 1 / 2) (Real.log 2) hl2.le (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => by rw [one_div, Real.log_inv, neg_neg])
      rw [integral_const, one_div, Real.log_inv, neg_neg, smul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left hlog hL0.le
      nlinarith
    have hmD : m * (D / 2) ≤ m * Real.log lamP - Real.log 2 := by
      have := mul_le_mul_of_nonneg_right hm2 hl2.le
      rw [hD]; nlinarith
    have hT1 : L * m * D ≤ 2 * T * Real.log 2 := by
      have := mul_le_mul_of_nonneg_left hmD hL0.le
      nlinarith
    have hT0 : 0 < T := by
      by_contra h
      have h1 : 0 < L * m * D := by positivity
      nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h)) hl2.le]
    have hrC : m * L / T ≤ C := by
      rw [hC, div_le_div_iff₀ hT0 hD0]; linarith
    have hLT : L / T ≤ C * (1 / ((n : ℝ) + 1)) := by
      have h1 : L / T = m * L / T / m := by field_simp
      rw [h1, mul_one_div]
      exact div_le_div₀ hC0.le hrC (by positivity) (by rw [hm]; linarith)
    have hQ0 : Q univ ≠ 0 := fun h => by
      rw [hT, measureReal_def, h] at hT0; simp at hT0
    have hp : IsProbabilityMeasure ((Q univ)⁻¹ • Q) := ⟨by
      rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hQ0 (measure_ne_top _ _)]⟩
    have hI : ∀ f : R → ℝ, ∫ w, f w ∂((Q univ)⁻¹ • Q) = (∫ w, f w ∂Q) / T := fun f => by
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, hT, measureReal_def]; ring
    refine ⟨⟨(Q univ)⁻¹ • Q, hp⟩, m * L / T, ⟨by positivity, hrC⟩, fun f => ?_, ?_, ?_,
      fun f M hf hM => ?_, fun G c hc h0 h1 h2 => ?_⟩
    · exact (hQ.int f).smul_measure (ENNReal.inv_ne_top.2 hQ0)
    · exact Measure.ae_smul_measure hQ.fin _
    · change ∫ w, (kk w : ℝ) ∂((Q univ)⁻¹ • Q) ≤ _
      rw [hI]
      have := hQ.cost
      push_cast at this
      exact div_le_div_of_nonneg_right this hT0.le
    · change |∫ w, (f w - f (nx w)) ∂((Q univ)⁻¹ • Q)| ≤ _
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM v)
      rw [hI, abs_div, abs_of_pos hT0]
      have h1 := hQ.tele f M hf hM
      have h2 : |∫ w, (f w - f (nx w)) ∂Q| ≤ 2 * M * L := by
        have h3 := abs_le.1 (hM v)
        rw [abs_le] at h1 ⊢
        constructor <;> nlinarith [h1.1, h1.2, h3.1, h3.2]
      calc _ ≤ 2 * M * L / T := div_le_div_of_nonneg_right h2 hT0.le
        _ = 2 * M * (L / T) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hLT (by positivity)
    · change _ ≤ ∫ w, -Real.log (G w) ∂((Q univ)⁻¹ • Q)
      rw [hI]
      have h3 := div_le_div_of_nonneg_right (hG G c hc h0 h1 h2) hT0.le
      refine le_trans ?_ h3
      have h4 := mul_le_mul_of_nonneg_left hLT hc
      have h5 : m * L / T * Real.log lamP ≤ L * Real.log L / T := by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hT0.le
        nlinarith [mul_le_mul_of_nonneg_left hlog hL0.le]
      have h6 : (L * Real.log L - c * L) / T = L * Real.log L / T - c * (L / T) := by ring
      rw [h6]; linarith
  choose β r h1 h2 h3 h4 h5 h6 using hst
  refine ⟨C, β, r, fun n => C * (1 / ((n : ℝ) + 1)), ?_, fun n => by positivity,
    h1, h2, h3, h4, h5, h6⟩
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C

/-- **Theorem 14**, attainment. -/
theorem exists_adm : ∃ β : Measure R, Adm β ∧ Real.log lamP * Ek β ≤ Hc β := by
  obtain ⟨C, β, r, e, he, he0, hr, hint, hfin, hk, htel, hent⟩ := exists_edge_laws
  have h32 : (3:ℝ) / 2 ≤ lamP := rate_bounds.2.2.1
  have hlog : 0 ≤ Real.log lamP := Real.log_nonneg (by linarith)
  obtain ⟨μ, U, hU, hμ⟩ := exists_weakLimit β
  have hz : Tendsto e U (𝓝 0) := he.mono_left hU
  obtain ⟨κ, hκ, hrκ⟩ : ∃ κ ∈ Icc 0 C, Tendsto r U (𝓝 κ) := by
    obtain ⟨κ, hκ, h⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map r)
      (le_principal_iff.2 (Filter.mem_map.2 (univ_mem' hr)))
    exact ⟨κ, hκ, h⟩
  have hC0 : 0 ≤ C := (hr 0).1.trans (hr 0).2
  -- tails
  have hsum : ∀ N, ∫ w, ∑ i ∈ Finset.range N, tl0 i w ∂(μ : Measure R) ≤ κ := fun N => by
    refine le_of_tendsto_of_tendsto' (hμ _ (continuous_finsetSum _ fun i _ => continuous_tl0 i))
      hrκ fun n => le_trans (integral_mono_ae (hint n _) (hint n _) ?_) (hk n)
    filter_upwards [hfin n] with w ⟨j, hj⟩
    rw [sum_tl0 hj, kk_beg hj]; exact_mod_cast min_le_right _ _
  have htn : ∀ n N, ∫ w, tl0 N w ∂(β n : Measure R) ≤ C / (N + 1) := fun n N => by
    rw [le_div_iff₀ (by positivity), ← integral_mul_const]
    refine le_trans (integral_mono_ae (hint n _) (hint n _) ?_) ((hk n).trans (hr n).2)
    filter_upwards [hfin n] with w ⟨j, hj⟩
    rw [tl0_beg hj, kk_beg hj]
    split_ifs with h
    · rw [one_mul]; exact_mod_cast h
    · rw [zero_mul]; positivity
  have htμ : ∀ N, ∫ w, tl0 N w ∂(μ : Measure R) ≤ C / (N + 1) := fun N =>
    le_of_tendsto' (hμ _ (continuous_tl0 N)) fun n => htn n N
  have hCz : Tendsto (fun N : ℕ => C / ((N : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have tI : ∀ N, Integrable (tl0 N) (μ : Measure R) := fun N =>
    integrable_of_bd (continuous_tl0 N).measurable (C := 1) fun w =>
      abs_le.2 ⟨by linarith [tl0_nonneg N w], tl0_le N w⟩
  -- the constant ray has no mass
  have hF : ∀ᵐ w ∂(μ : Measure R), ∃ j, Beg j w := by
    have h1 : (μ : Measure R).real {w | ¬ ∃ j, Beg j w} ≤ 0 := by
      refine ge_of_tendsto' hCz fun N => le_trans ?_ (htμ N)
      have hm : MeasurableSet {w : R | ¬ ∃ j, Beg j w} := by
        have : {w : R | ¬ ∃ j, Beg j w} = (⋃ j, {w | Beg j w})ᶜ := by ext; simp
        rw [this]; exact (MeasurableSet.iUnion measurableSet_Beg).compl
      rw [← integral_indicator_one hm]
      refine integral_mono ((integrable_const 1).indicator hm) (tI N) fun w => ?_
      by_cases hw : w ∈ {w : R | ¬ ∃ j, Beg j w}
      · rw [indicator_of_mem hw, tl0, ite_eq_left]
        · rfl
        · rcases beg_cases w with h | h
          exacts [absurd h hw, fun i _ => h i]
      · rw [indicator_of_notMem hw]; exact tl0_nonneg N w
    rw [ae_iff]
    exact (measureReal_eq_zero_iff).1 (le_antisymm h1 measureReal_nonneg)
  -- the mean cost
  have hkm : Measurable fun w => (kk w : ℝ) := measurable_from_top.comp measurable_kk
  have hlin : ∫⁻ w, ENNReal.ofReal (kk w : ℝ) ∂(μ : Measure R) ≤ ENNReal.ofReal κ := by
    have e1 : ∫⁻ w, ENNReal.ofReal (kk w : ℝ) ∂(μ : Measure R)
        ≤ ∫⁻ w, ⨆ N, ENNReal.ofReal (∑ i ∈ Finset.range N, tl0 i w) ∂(μ : Measure R) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hF] with w ⟨j, hj⟩
      refine le_trans ?_ (le_iSup _ (j + 1))
      rw [sum_tl0 hj, kk_beg hj, min_self]
    have hsm : ∀ N, Measurable fun w => ∑ i ∈ Finset.range N, tl0 i w := fun N =>
      (continuous_finsetSum _ fun i _ => continuous_tl0 i).measurable
    refine e1.trans ?_
    rw [lintegral_iSup (fun N => (hsm N).ennreal_ofReal) fun a b hab w =>
      ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 hab) fun i _ _ => tl0_nonneg i w)]
    refine iSup_le fun N => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun i _ => tI i)
      (ae_of_all _ fun w => Finset.sum_nonneg fun i _ => tl0_nonneg i w)]
    exact ENNReal.ofReal_le_ofReal (hsum N)
  have hkI : Integrable (fun w => (kk w : ℝ)) (μ : Measure R) := by
    refine ⟨hkm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w => Nat.cast_nonneg _)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  have hEk : Ek (μ : Measure R) ≤ κ := by
    rw [Ek, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => Nat.cast_nonneg _)
      hkm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hκ.1 hlin
  refine ⟨μ, ⟨inferInstance, hF, hkI, ?_⟩, ?_⟩
  -- the marginals
  · have p1 : IsProbabilityMeasure ((μ : Measure R).map can) :=
      (Measure.isProbabilityMeasure_map_iff measurable_can.aemeasurable).2 inferInstance
    have p2 : IsProbabilityMeasure ((μ : Measure R).map (can ∘ nx)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_can.comp measurable_nx).aemeasurable).2 inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
    rw [integral_map measurable_can.aemeasurable F.continuous.measurable.aestronglyMeasurable,
      integral_map (measurable_can.comp measurable_nx).aemeasurable
        F.continuous.measurable.aestronglyMeasurable]
    set f : R → ℝ := fun w => F (can w) with hf
    have hfc : Continuous f := F.continuous.comp continuous_can
    have hfs : IsSt f := fun w => by simp only [hf, can_rho]
    set M : ℝ := ‖F‖
    have hM : ∀ w, |f w| ≤ M := fun w => F.norm_coe_le_norm _
    have hM0 : 0 ≤ M := norm_nonneg F
    change ∫ w, f w ∂(μ : Measure R) = ∫ w, f (nx w) ∂(μ : Measure R)
    have cI : ∀ N, Integrable (cutf f N) (μ : Measure R) := fun N => by
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
        (continuous_cutf hfc N).continuousOn
      exact integrable_of_bd (continuous_cutf hfc N).measurable fun x => hB x (mem_univ x)
    have fI : Integrable f (μ : Measure R) := integrable_of_bd hfc.measurable hM
    have nI : Integrable (fun w => f (nx w)) (μ : Measure R) :=
      integrable_of_bd (hfc.measurable.comp measurable_nx) fun w => hM _
    have hN : ∀ N : ℕ, |∫ w, f w ∂(μ : Measure R) - ∫ w, f (nx w) ∂(μ : Measure R)|
        ≤ 2 * M * (C / (N + 1)) := fun N => by
      have a1 : |∫ w, (f w - cutf f N w) ∂(μ : Measure R)| ≤ M * (C / (N + 1)) := by
        have h1 := (hμ _ (hfc.sub (continuous_cutf hfc N))).abs
        have h2 : Tendsto (fun n => 2 * M * e n + M * (C / (N + 1))) U
            (𝓝 (2 * M * 0 + M * (C / (N + 1)))) := (hz.const_mul _).add_const _
        rw [mul_zero, zero_add] at h2
        refine le_of_tendsto_of_tendsto' h1 h2 fun n => ?_
        have h3 : ∫ w, (f w - cutf f N w) ∂(β n : Measure R)
            = ∫ w, (f w - f (nx w)) ∂(β n : Measure R)
              + ∫ w, (f (nx w) - cutf f N w) ∂(β n : Measure R) := by
          rw [← integral_add (hint n _) (hint n _)]
          exact integral_congr_ae (ae_of_all _ fun w => by dsimp only; ring)
        have h4 : |∫ w, (f (nx w) - cutf f N w) ∂(β n : Measure R)| ≤ M * (C / (N + 1)) := by
          refine (abs_integral_le_integral_abs).trans
            ((integral_mono_ae (hint n _) (hint n _) ?_).trans
              ((integral_const_mul M (tl0 N)).trans_le
                (mul_le_mul_of_nonneg_left (htn n N) hM0)))
          filter_upwards [hfin n] with w hw using cutf_err hM N hw
        change |∫ w, (f w - cutf f N w) ∂(β n : Measure R)| ≤ _
        rw [h3]
        exact (abs_add_le _ _).trans (add_le_add (htel n f M hfs hM) h4)
      have a2 : |∫ w, (f (nx w) - cutf f N w) ∂(μ : Measure R)| ≤ M * (C / (N + 1)) := by
        refine (abs_integral_le_integral_abs).trans
          ((integral_mono_ae (nI.sub (cI N)).abs ((tI N).const_mul M) ?_).trans
            ((integral_const_mul M (tl0 N)).trans_le
              (mul_le_mul_of_nonneg_left (htμ N) hM0)))
        filter_upwards [hF] with w hw using cutf_err hM N hw
      rw [integral_sub fI (cI N)] at a1
      rw [integral_sub nI (cI N)] at a2
      rw [abs_le] at a1 a2 ⊢
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have h0 : |∫ w, f w ∂(μ : Measure R) - ∫ w, f (nx w) ∂(μ : Measure R)| ≤ 0 := by
      refine ge_of_tendsto' (x := atTop) ?_ hN
      simpa using hCz.const_mul (2 * M)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)
  -- the entropy
  · refine (mul_le_mul_of_nonneg_left hEk hlog).trans ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨G, η, hη, hGc, hGη, hGs, hGe⟩ := exists_guess (β := (μ : Measure R)) hε
    refine le_trans ?_ hGe
    have h1 : ∀ w, G w ≤ 1 := fun w => by linarith [hGs w, hGη (rho w)]
    have hη1 : η ≤ 1 := (hGη fun _ => true).trans (h1 _)
    have h2 := hμ (fun w => -Real.log (G w))
      ((hGc.log fun w => (hη.trans_le (hGη w)).ne').neg)
    have h3 : Tendsto (fun n => r n * Real.log lamP - -Real.log η * e n) U
        (𝓝 (κ * Real.log lamP - -Real.log η * 0)) :=
      (hrκ.mul_const _).sub (hz.const_mul _)
    rw [mul_zero, sub_zero, mul_comm] at h3
    exact le_of_tendsto_of_tendsto' h3 h2 fun n =>
      hent n G (-Real.log η) (by linarith [Real.log_nonpos hη.le hη1])
        (fun w => hη.trans_le (hGη w)) hGs
        fun w => (le_abs_self _).trans (abs_log_le hη (hGη w) (h1 w))

/-- **Theorem 14**, formula (10.7). -/
theorem theorem14 : IsGreatest {x : ℝ | ∃ β : Measure R, Adm β ∧ x = Hc β / Ek β}
    (Real.log lamP) := by
  constructor
  · obtain ⟨β, h, hle⟩ := exists_adm
    have := h.one_le
    exact ⟨β, h, by rw [eq_div_iff (by linarith)]; exact le_antisymm hle (Hc_le_log h)⟩
  · rintro x ⟨β, h, rfl⟩
    have := h.one_le
    rw [div_le_iff₀ (by linarith)]; exact Hc_le_log h

end Ray
end DZ
end Kol
