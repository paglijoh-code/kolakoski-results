import KolakoskiCore.DZFar

/-!
# dekking-zero-one §10.10: the case `η ≠ 0`

`η = β - β.map nx` on words. Admissibility gives `η(ρv) = -η(v)` (10.23). If `η` does not vanish,
the predictor is nearly fair.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology
open scoped ENNReal

lemma act_eR_eR (v : List Bool) : act eR (act eR v) = v := by
  obtain ⟨r, hr⟩ := exists_ray v
  rw [← hr, ← act_eR, ← act_eR, rho_rho]

/-- The section of `ρ` at `v`. -/
abbrev eS (v : List Bool) : Por := fun z => eR (v ++ z)

lemma sec_eS (v : List Bool) : Sec true (eS v) := sec_eR.section v

lemma eS_zero (v : List Bool) : ∃ z, z ≠ [] ∧ eS v z = false := by
  have hw : Wf [true] v ≠ [] := by
    have h : ∀ (v w : List Bool), w ≠ [] → Wf w v ≠ [] := by
      intro v
      induction v with
      | nil => exact fun w h => h
      | cons x xs ih =>
        intro w h
        refine ih _ fun h0 => h ?_
        have := congrArg List.length h0
        rw [length_E'] at this
        exact List.length_eq_zero_iff.1 (by simp at this; exact this.1 ▸ rfl)
    exact h v _ (by simp)
  obtain ⟨z, hz, h⟩ := exists_zero hw
  exact ⟨z, hz, by rw [← h]; simp only [eS, eR, Wf_app']⟩

lemma act_eR_app (v z : List Bool) : act eR (v ++ z) = act eR v ++ act (eS v) z := act_append _ _ _

lemma act_eR_snoc (v : List Bool) (b : Bool) : act eR (v ++ [b]) = act eR v ++ [b ^^ eR v] :=
  act_snoc _ _ _

lemma act_eR_iff {u v : List Bool} : act eR u = v ↔ u = act eR v :=
  ⟨fun h => by rw [← h, act_eR_eR], fun h => by rw [h, act_eR_eR]⟩

lemma prob_nx (β : Measure R) [IsProbabilityMeasure β] : IsProbabilityMeasure (β.map nx) :=
  (Measure.isProbabilityMeasure_map_iff measurable_nx.aemeasurable).2 inferInstance

lemma ws_rho (β : Measure R) (v : List Bool) : ws (β.map rho) v = ws β (act eR v) := by
  unfold ws
  rw [map_measureReal_apply measurable_rho (measurableSet_ws v), length_act]
  congr 1; ext w
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, act_eR, act_eR_iff]

lemma ws_can {μ : Measure R} [IsFiniteMeasure μ] (v : List Bool) :
    (μ.map can).real {w | pre v.length w = v ∨ pre v.length w = act eR v}
      = if act eR v = v then ws μ v else ws μ v + ws μ (act eR v) := by
  have hm : MeasurableSet {w | pre v.length w = v ∨ pre v.length w = act eR v} := by
    have := (measurableSet_ws v).union (measurableSet_ws (act eR v))
    rwa [length_act] at this
  rw [map_measureReal_apply measurable_can hm]
  have e : can ⁻¹' {w | pre v.length w = v ∨ pre v.length w = act eR v}
      = {w | pre v.length w = v ∨ pre v.length w = act eR v} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rcases can_eq_or w with h | h <;> rw [h]
    rw [act_eR, act_eR_iff, act_eR_iff, act_eR_eR]
    exact or_comm
  rw [e]
  split_ifs with h
  · simp only [h, or_self]; rfl
  · have h2 : ws μ (act eR v) = μ.real {w | pre v.length w = act eR v} := by
      unfold ws; rw [length_act]
    have hm2 := measurableSet_ws (act eR v)
    rw [length_act] at hm2
    have hd : _root_.Disjoint {w : R | pre v.length w = v} {w : R | pre v.length w = act eR v} :=
      Set.disjoint_left.2 fun w h1 h2 => h (Eq.trans (Eq.symm h2) h1)
    rw [h2, ws, ← measureReal_union hd hm2]
    rfl

/-- The defect of `nx`-invariance. -/
noncomputable def eta (β : Measure R) (v : List Bool) : ℝ := ws β v - ws (β.map nx) v

/-- **(10.23).** -/
theorem eta_rho {β : Measure R} (hβ : Adm β) (v : List Bool) :
    eta β (act eR v) = - eta β v := by
  have := hβ.prob
  have := prob_nx β
  have h1 := ws_can (μ := β) v
  rw [hβ.stat, ← Measure.map_map measurable_can measurable_nx, ws_can] at h1
  unfold eta
  split_ifs at h1 with h
  · rw [h]; linarith
  · linarith

lemma eta_add (β : Measure R) [IsProbabilityMeasure β] (v : List Bool) :
    eta β v = eta β (v ++ [false]) + eta β (v ++ [true]) := by
  have := prob_nx β
  unfold eta; linarith [ws_add β v, ws_add (β.map nx) v]

/-- `1^j 2 v`. -/
def pj (j : ℕ) (v : List Bool) : List Bool := List.replicate j false ++ true :: v

lemma pj_app (j : ℕ) (v z : List Bool) : pj j (v ++ z) = pj j v ++ z := by simp [pj]

lemma pre_pj {j : ℕ} {v : List Bool} {w : R} :
    pre (pj j v).length w = pj j v ↔ Beg j w ∧ pre v.length (tl^[j + 1] w) = v := by
  obtain ⟨r, hr⟩ := exists_ray v
  have h1 : pj j v = pre (j + 1 + v.length) (put j r) := by
    refine List.ext_getElem (by simp [pj, length_pre]; omega) fun i h1 h2 => ?_
    have hb := beg_put j r
    have ht := tl_put j r
    simp only [pre, List.getElem_ofFn]
    simp only [pj, List.length_append, List.length_replicate, List.length_cons] at h1
    rcases lt_trichotomy i j with h | h | h
    · rw [hb.1 i h]; simp [pj, h]
    · subst h; rw [hb.2]; simp [pj]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ i by omega)
      have : put j r (j + 1 + k) = r k := by
        rw [← congrFun ht k, tl_iter_apply]; congr 1; omega
      rw [this]
      have h3 : r k = v[k]'(by omega) := by
        have := congrArg (fun l => l[k]?) hr
        simpa [pre, List.getElem?_ofFn, show k < v.length by omega] using this
      rw [h3]; simp only [pj]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate, show j + 1 + k - j = k + 1 by omega,
        List.getElem_cons_succ]
  have hl : (pj j v).length = j + 1 + v.length := by simp [pj]; omega
  rw [hl]; conv_lhs => rw [h1]
  conv_rhs => rw [← hr]
  rw [length_pre, pre_eq_iff, pre_eq_iff, mem_Cy, mem_Cy]
  have hb := beg_put j r
  have ht := tl_put j r
  constructor
  · intro h
    refine ⟨⟨fun i hi => by rw [h i (by omega), hb.1 i hi], by rw [h j (by omega), hb.2]⟩,
      fun k hk => ?_⟩
    rw [← ht, tl_iter_apply, tl_iter_apply]; exact h _ (by omega)
  · rintro ⟨h, h'⟩ i hi
    rcases lt_trichotomy i j with h2 | h2 | h2
    · rw [h.1 i h2, hb.1 i h2]
    · subst h2; rw [h.2, hb.2]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ i by omega)
      have := h' k (by omega)
      rw [← ht, tl_iter_apply, tl_iter_apply] at this
      rwa [Nat.add_comm (j + 1) k]

lemma hasSum_nx {β : Measure R} (hβ : Adm β) (v : List Bool) :
    HasSum (fun j => ws β (pj j v)) (ws (β.map nx) v) := by
  have := hβ.prob
  have hms : ∀ j, MeasurableSet {w : R | pre (pj j v).length w = pj j v} :=
    fun j => measurableSet_ws _
  have hd : Pairwise (Function.onFun _root_.Disjoint fun j => {w : R | pre (pj j v).length w = pj j v}) := by
    intro i j hij
    refine Set.disjoint_left.2 fun w h1 h2 => hij ?_
    exact (pre_pj.1 h1).1.unique (pre_pj.1 h2).1
  have h1 := measure_iUnion hd hms (μ := β)
  have h2 : β (nx ⁻¹' {w | pre v.length w = v}) = β (⋃ j, {w : R | pre (pj j v).length w = pj j v}) := by
    refine measure_congr ?_
    filter_upwards [hβ.fin] with w ⟨j, hj⟩
    change pre v.length (nx w) = v ↔ w ∈ ⋃ j, {w : R | pre (pj j v).length w = pj j v}
    rw [Set.mem_iUnion]
    constructor
    · intro h; exact ⟨j, pre_pj.2 ⟨hj, by rwa [← nx_beg hj]⟩⟩
    · rintro ⟨i, h⟩; have := pre_pj.1 h; rw [nx_beg this.1]; exact this.2
  have h3 : ws (β.map nx) v = (∑' j, β {w : R | pre (pj j v).length w = pj j v}).toReal := by
    unfold ws; rw [map_measureReal_apply measurable_nx (measurableSet_ws v), measureReal_def, h2, h1]
  rw [h3, ENNReal.tsum_toReal_eq fun j => measure_ne_top _ _]
  exact ENNReal.hasSum_toReal (by rw [← h1]; exact measure_ne_top _ _)

lemma Reg.nx {β : Measure R} (hβ : Adm β) {n₀ : ℕ} {ε : ℝ} {δ : ℕ → ℝ} {q : List Bool → ℝ}
    (h : Reg n₀ ε δ q (ws β)) : Reg n₀ ε δ q (ws (β.map nx)) := by
  have := hβ.prob
  have := prob_nx β
  refine ⟨ws_nonneg _, ws_add _, fun v b hv => ?_, fun u z hu => ?_⟩
  · refine hasSum_le (fun j => ?_) ((hasSum_nx hβ v).mul_left ε) (hasSum_nx hβ (v ++ [b]))
    rw [pj_app]; exact h.low _ b (by simp [pj]; omega)
  · have h1 := (hasSum_nx hβ (u ++ z ++ [true])).sub ((hasSum_nx hβ (u ++ z)).mul_left (q z))
    rw [← h1.tsum_eq, ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded ((hasSum_nx hβ (u ++ z)).mul_left _) fun j => ?_
    rw [Real.norm_eq_abs, pj_app, pj_app]
    exact h.reg (pj j u) z (by simp [pj]; omega)

section main
variable {β : Measure R} {n₀ : ℕ} {ε : ℝ} {δ : ℕ → ℝ} {q : List Bool → ℝ}

/-- (10.22) and a zero of the portrait give (10.8). -/
theorem fair_of_app (hβ : Adm β) (hq : Reg n₀ ε δ q (ws β)) (hδ : ∀ d, 0 ≤ δ d)
    (hs : Summable δ) (hc : ∀ y z, |q (y ++ z) - q z| ≤ δ z.length / 2)
    (hl : ∀ τ > 0, ∃ᶠ d in atTop, 2 ^ d * δ d < τ)
    {e : Por} (he : Sec true e) {v : List Bool} (hv : v ≠ []) (h0 : e v = false) {c : ℝ}
    (hA : ∀ u z, |(2 * q (act (fun y => e (u ++ y)) z) - 1)
      - (if e (u ++ z) then - (2 * q z - 1) else 2 * q z - 1)| ≤ c * δ z.length) : ∀ z, |2 * q z - 1| ≤ δ z.length := by
  refine fun z => le_of_forall_pos_le_add fun τ hτ => ?_
  obtain ⟨d, hd, h1⟩ := Filter.frequently_atTop.1 (hl (τ / (|c| + 1)) (by positivity)) z.length
  let y := List.replicate (d - z.length) true ++ z
  have hy : y.length = d := by simp [y]; omega
  have h2 := fair he hv h0 (f := fun z => 2 * q z - 1) (c := fun d => c * δ d) hA y
  have h3 := hc (List.replicate (d - z.length) true) z
  have h4 : 2 ^ y.length * (c * δ y.length) ≤ τ := by
    rw [hy]
    have h5 : 0 ≤ 2 ^ d * δ d := mul_nonneg (by positivity) (hδ d)
    rw [lt_div_iff₀ (by positivity)] at h1
    calc 2 ^ d * (c * δ d) = c * (2 ^ d * δ d) := by ring
      _ ≤ (|c| + 1) * (2 ^ d * δ d) :=
        mul_le_mul_of_nonneg_right ((le_abs_self c).trans (by linarith)) h5
      _ ≤ τ := by linarith
  have h5 := h2.trans h4
  change |2 * q y - 1| ≤ τ at h5
  change |q y - q z| ≤ _ at h3
  rw [abs_le] at h3 h5 ⊢
  constructor <;> linarith [h3.1, h3.2, h5.1, h5.2]

set_option maxHeartbeats 2000000 in
/-- The case `η ≠ 0`. -/
theorem fair_of_eta (hβ : Adm β) (hε : 0 < ε) (hq : Reg n₀ ε δ q (ws β)) (hδ : ∀ d, 0 ≤ δ d)
    (hs : Summable δ) (hc : ∀ y z, |q (y ++ z) - q z| ≤ δ z.length / 2)
    (hl : ∀ τ > 0, ∃ᶠ d in atTop, 2 ^ d * δ d < τ) {v : List Bool} (hv : eta β v ≠ 0) :
    ∀ z, |2 * q z - 1| ≤ δ z.length := by
  have := hβ.prob
  have hq' := hq.nx hβ
  set S : List Bool → ℝ := fun v => ws β v + ws (β.map nx) v with hS
  have hSn : ∀ v, 0 ≤ S v := fun v => add_nonneg (hq.nn v) (hq'.nn v)
  have hSa : ∀ v, S v = S (v ++ [false]) + S (v ++ [true]) := fun v => by
    simp only [hS]; linarith [hq.add v, hq'.add v]
  have hSl : ∀ v b, n₀ ≤ v.length → ε * S v ≤ S (v ++ [b]) := fun v b h => by
    simp only [hS]; linarith [hq.low v b h, hq'.low v b h]
  have heS : ∀ v, |eta β v| ≤ S v := fun v => by
    have h1 := hq.nn v; have h2 := hq'.nn v
    simp only [eta, hS]; rw [abs_le]; constructor <;> linarith
  have hea := eta_add β
  have her := eta_rho hβ
  have reg1 : ∀ u z, n₀ ≤ u.length → |eta β (u ++ z ++ [true]) - q z * eta β (u ++ z)|
      ≤ δ z.length / 2 * S (u ++ z) := fun u z h => by
    have h1 := abs_le.1 (hq.reg u z h); have h2 := abs_le.1 (hq'.reg u z h)
    simp only [eta, hS]; rw [abs_le]; constructor <;> nlinarith
  have reg2 : ∀ u z, n₀ ≤ u.length → |S (u ++ z ++ [true]) - q z * S (u ++ z)|
      ≤ δ z.length / 2 * S (u ++ z) := fun u z h => by
    have h1 := abs_le.1 (hq.reg u z h); have h2 := abs_le.1 (hq'.reg u z h)
    simp only [hS]; rw [abs_le]; constructor <;> nlinarith
  -- choose a branch
  set T : List Bool → ℝ := fun v => S v + S (act eR v) with hT
  have hTa : ∀ v, T v = T (v ++ [false]) + T (v ++ [true]) := fun v => by
    simp only [hT, act_eR_snoc]
    have h1 := hSa v; have h2 := hSa (act eR v)
    cases eR v <;> simp at * <;> linarith
  set a : ℝ := |eta β v| / T v with ha
  have hTv : 0 < T v := by
    have := abs_pos.2 hv
    simp only [hT]; linarith [heS v, hSn (act eR v)]
  have ha0 : 0 < a := div_pos (abs_pos.2 hv) hTv
  have branch : ∀ n, ∃ u, u.length = v.length + n ∧ eta β u ≠ 0 ∧ a * T u ≤ |eta β u| := by
    intro n
    induction n with
    | zero => exact ⟨v, rfl, hv, by rw [ha, div_mul_cancel₀ _ hTv.ne']⟩
    | succ n ih =>
      obtain ⟨u, hu, h1, h2⟩ := ih
      by_contra H
      push Not at H
      have h3 : ∀ b, |eta β (u ++ [b])| ≤ a * T (u ++ [b]) ∧
          (eta β (u ++ [b]) ≠ 0 → |eta β (u ++ [b])| < a * T (u ++ [b])) := fun b => by
        by_cases h : eta β (u ++ [b]) = 0
        · refine ⟨?_, fun h' => absurd h h'⟩
          rw [h, abs_zero]
          exact mul_nonneg ha0.le (add_nonneg (hSn _) (hSn _))
        · have := H (u ++ [b]) (by simp [hu]; ring) h
          exact ⟨this.le, fun _ => this⟩
      have h4 := hTa u
      have h5 := hea u
      have h6 : |eta β u| ≤ |eta β (u ++ [false])| + |eta β (u ++ [true])| := by
        rw [h5]; exact abs_add_le _ _
      have h7 : a * T u = a * T (u ++ [false]) + a * T (u ++ [true]) := by rw [h4]; ring
      by_cases h : eta β (u ++ [false]) = 0
      · have h8 : eta β (u ++ [true]) ≠ 0 := fun h' => h1 (by rw [h5, h, h', add_zero])
        linarith [(h3 false).1, (h3 true).2 h8]
      · linarith [(h3 false).2 h, (h3 true).1]
  -- far out the tail is small
  obtain ⟨D, hD⟩ : ∃ D, ∀ m, ∑ i ∈ Finset.range m, δ (D + i) ≤ a * ε / 2 := by
    have h1 := (tendsto_sum_nat_add δ).eventually_lt_const (show 0 < a * ε / 2 by positivity)
    obtain ⟨D, h2⟩ := h1.exists
    refine ⟨D, fun m => le_trans ?_ h2.le⟩
    have := ((summable_nat_add_iff (f := δ) D).2 hs).sum_le_tsum (Finset.range m) fun i _ => hδ _
    simpa only [Nat.add_comm D] using this
  obtain ⟨v₀, hlen, hv0, hr⟩ := branch (n₀ + D)
  have h00 : ∀ w, S w ≤ T w ∧ S (act eR w) ≤ T w := fun w =>
    ⟨le_add_of_nonneg_right (hSn _), le_add_of_nonneg_left (hSn _)⟩
  -- the ratio stays large
  have keep : ∀ w, n₀ + D ≤ w.length → a * S w ≤ |eta β w| → ∀ z,
      (a - (∑ i ∈ Finset.range z.length, δ (D + i)) / ε) * S (w ++ z) ≤ |eta β (w ++ z)| := by
    intro w hw h1 z
    induction z using List.reverseRecOn with
    | nil => simpa using h1
    | append_singleton z b ih =>
      rw [← List.append_assoc, List.length_append, List.length_singleton, Finset.sum_range_succ]
      set r := a - (∑ i ∈ Finset.range z.length, δ (D + i)) / ε with hrdef
      have hr1 : r * S (w ++ z) ≤ |eta β (w ++ z)| := ih
      have hsplit : w ++ z = w.take (w.length - D) ++ (w.drop (w.length - D) ++ z) := by
        rw [← List.append_assoc, List.take_append_drop]
      have hl1 : n₀ ≤ (w.take (w.length - D)).length := by simp; omega
      have hl2 : (w.drop (w.length - D) ++ z).length = D + z.length := by simp; omega
      have g1 := reg1 _ (w.drop (w.length - D) ++ z) hl1
      have g2 := reg2 _ (w.drop (w.length - D) ++ z) hl1
      rw [← hsplit, hl2] at g1 g2
      set Q := q (w.drop (w.length - D) ++ z)
      have hS0 := hSn (w ++ z)
      have hlow := hSl (w ++ z) b (by simp; omega)
      have hd0 := hδ (D + z.length)
      have hrε : r - δ (D + z.length) / ε = a - (∑ i ∈ Finset.range z.length, δ (D + i)
          + δ (D + z.length)) / ε := by rw [hrdef]; ring
      rw [← hrε]
      suffices H : r * S (w ++ z ++ [b]) - δ (D + z.length) * S (w ++ z) ≤ |eta β (w ++ z ++ [b])| by
        have : δ (D + z.length) * S (w ++ z) ≤ δ (D + z.length) / ε * S (w ++ z ++ [b]) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hε]
          nlinarith [mul_le_mul_of_nonneg_left hlow hd0]
        linarith [sub_mul r (δ (D + z.length) / ε) (S (w ++ z ++ [b]))]
      by_cases hr0 : r ≤ 0
      · exact le_trans (by nlinarith [hSn (w ++ z ++ [b]), mul_nonneg hd0 hS0]) (abs_nonneg _)
      push Not at hr0
      have hS1 := hSn (w ++ z ++ [b])
      -- `r ≤ 1` unless the mass vanishes
      rcases hS0.eq_or_lt with hS00 | hS00
      · have : S (w ++ z ++ [b]) = 0 := by
          have h3 := hSa (w ++ z)
          have h4 := hSn (w ++ z ++ [false]); have h5 := hSn (w ++ z ++ [true])
          cases b <;> linarith
        rw [this, ← hS00]; simp
      have hr2 : r ≤ 1 := by
        have := hr1.trans (heS (w ++ z))
        by_contra h; push Not at h; nlinarith
      have hP : ∃ P, |eta β (w ++ z ++ [b]) - P * eta β (w ++ z)|
            ≤ δ (D + z.length) / 2 * S (w ++ z) ∧
          |S (w ++ z ++ [b]) - P * S (w ++ z)| ≤ δ (D + z.length) / 2 * S (w ++ z) := by
        cases b
        · refine ⟨1 - Q, ?_, ?_⟩
          · rw [← abs_neg]; convert g1 using 2; rw [hea (w ++ z)]; ring
          · rw [← abs_neg]; convert g2 using 2; rw [hSa (w ++ z)]; ring
        · exact ⟨Q, g1, g2⟩
      obtain ⟨P, p1, p2⟩ := hP
      have p3 := abs_sub_abs_le_abs_sub (P * eta β (w ++ z)) (eta β (w ++ z ++ [b]))
      rw [abs_sub_comm, abs_mul] at p3
      have p4 := (abs_le.1 p2).2
      have p5 : |P| * (r * S (w ++ z)) ≤ |P| * |eta β (w ++ z)| :=
        mul_le_mul_of_nonneg_left hr1 (abs_nonneg _)
      have p6 : r * S (w ++ z ++ [b]) ≤ r * (P * S (w ++ z) + δ (D + z.length) / 2 * S (w ++ z)) :=
        mul_le_mul_of_nonneg_left (by linarith) hr0.le
      have p7 : r * (P * S (w ++ z)) ≤ |P| * (r * S (w ++ z)) := by
        have := mul_le_mul_of_nonneg_right (le_abs_self P) (mul_nonneg hr0.le hS0)
        linarith
      have p8 : r * (δ (D + z.length) / 2 * S (w ++ z)) ≤ 1 * (δ (D + z.length) / 2 * S (w ++ z)) :=
        mul_le_mul_of_nonneg_right hr2 (by positivity)
      linarith
  have half : ∀ w, n₀ + D ≤ w.length → a * S w ≤ |eta β w| → ∀ z,
      a / 2 * S (w ++ z) ≤ |eta β (w ++ z)| := fun w hw h z => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (hSn _)) (keep w hw h z)
    have := div_le_div_of_nonneg_right (hD z.length) hε.le
    have h2 : a * ε / 2 / ε = a / 2 := by field_simp
    linarith
  have hr1 : a * S v₀ ≤ |eta β v₀| := (mul_le_mul_of_nonneg_left (h00 v₀).1 ha0.le).trans hr
  have hr2 : a * S (act eR v₀) ≤ |eta β (act eR v₀)| := by
    rw [her, abs_neg]; exact (mul_le_mul_of_nonneg_left (h00 v₀).2 ha0.le).trans hr
  have hpos : ∀ z, 0 < |eta β (v₀ ++ z)| := fun z => by
    have h1 : 0 < S (v₀ ++ z) := by
      induction z using List.reverseRecOn with
      | nil => simpa using (abs_pos.2 hv0).trans_le (heS v₀)
      | append_singleton z b ih =>
        rw [← List.append_assoc]
        exact (mul_pos hε ih).trans_le (hSl _ b (by simp; omega))
    exact (by positivity : 0 < a / 2 * S (v₀ ++ z)).trans_le (half v₀ (by omega) hr1 z)
  obtain ⟨z₁, hz1, hz2⟩ := eS_zero v₀
  refine fair_of_app hβ hq hδ hs hc hl (sec_eS v₀) hz1 hz2 (c := 4 / a) fun u z => ?_
  -- (10.22)
  set w := v₀ ++ u with hw
  set z' := act (fun y => eS v₀ (u ++ y)) z with hz'
  have e1 : act eR (w ++ z) = act eR w ++ z' := by
    rw [act_eR_app]; congr 2; funext y; simp [eS, hw]
  have e2 : eS v₀ (u ++ z) = eR (w ++ z) := by simp [eS, hw]
  have hlz : z'.length = z.length := length_act _ _
  have hwl : n₀ ≤ w.length := by simp [hw]; omega
  have g1 := reg1 w z hwl
  have g2 := reg1 (act eR w) z' (by rwa [length_act])
  rw [hlz, ← e1] at g2
  have k1 : a / 2 * S (w ++ z) ≤ |eta β (w ++ z)| := by
    rw [hw, List.append_assoc]; exact half v₀ (by omega) hr1 _
  have k2 : a / 2 * S (act eR (w ++ z)) ≤ |eta β (w ++ z)| := by
    have := half (act eR v₀) (by rw [length_act]; omega) hr2 (act (eS v₀) (u ++ z))
    rw [← act_eR_app, her, abs_neg] at this
    rw [hw, List.append_assoc]; exact this
  have hp : 0 < |eta β (w ++ z)| := by rw [hw, List.append_assoc]; exact hpos _
  have her2 : eta β (act eR (w ++ z) ++ [true])
      = if eR (w ++ z) then - eta β (w ++ z ++ [false]) else - eta β (w ++ z ++ [true]) := by
    split_ifs with h
    · rw [← her, act_eR_snoc, h]; rfl
    · rw [← her, act_eR_snoc]; simp only [Bool.not_eq_true] at h; rw [h]; rfl
  rw [her2, her] at g2
  rw [e2]
  have hh := hea (w ++ z)
  have d0 := hδ z.length
  have k3 : δ z.length / 2 * S (w ++ z) ≤ δ z.length / a * |eta β (w ++ z)| := by
    have := mul_le_mul_of_nonneg_left k1 (show 0 ≤ δ z.length / a by positivity)
    refine le_trans (le_of_eq ?_) this; field_simp
  have k4 : δ z.length / 2 * S (act eR (w ++ z)) ≤ δ z.length / a * |eta β (w ++ z)| := by
    have := mul_le_mul_of_nonneg_left k2 (show 0 ≤ δ z.length / a by positivity)
    refine le_trans (le_of_eq ?_) this; field_simp
  have g1' := g1.trans k3
  have g2' := g2.trans k4
  have fin : |(q z' - (if eR (w ++ z) then 1 - q z else q z)) * eta β (w ++ z)|
      ≤ 2 * (δ z.length / a) * |eta β (w ++ z)| := by
    rw [abs_le] at g1' g2' ⊢
    split_ifs at g2' ⊢ <;> constructor <;> nlinarith [g1'.1, g1'.2, g2'.1, g2'.2]
  rw [abs_mul] at fin
  have fin2 := le_of_mul_le_mul_right fin hp
  have e3 : 4 / a * δ z.length = 2 * (2 * (δ z.length / a)) := by ring
  rw [e3, abs_le]
  rw [abs_le] at fin2
  split_ifs at fin2 ⊢ <;> constructor <;> linarith [fin2.1, fin2.2]

end main

end Ray
end DZ
end Kol
