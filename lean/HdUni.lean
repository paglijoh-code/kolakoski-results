import HdPar

/-!
# measures/history-density, Theorem 4 (b): uniform agreement at the returns

* `two_dens`: a place that agrees with site 0 in the letter and in the first m digits, but not in the whole history,
  starts a second history class inside the places of the first m digits. So d(z) + d(z′) ≤ d_m(z).
* `return_fix`: if d > 0 almost surely, then the probability under Q that the word before the k-th later copy of
  x₀…x_{n−1} changes the column is at most ε, for all k and all large n.
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology Kol.Uq
open Dk hiding pt
open FG hiding Q
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open scoped ENNReal
variable {x y : ℤ → Bool}

lemma Q_le (E : Set Om) : Q E ≤ 2*(nu.prod du) E := by
  rw [Q,smul_apply,smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_apply_le _ _) _

lemma Q_row_le (E : Set (ℤ → Bool)) : Q.real (Prod.fst ⁻¹' E) ≤ 2*nu.real E := by
  have h := Q_le (Prod.fst ⁻¹' E)
  have : (Prod.fst ⁻¹' E : Set Om) = E ×ˢ univ := by ext; simp
  rw [this,Measure.prod_prod,measure_univ,mul_one] at h
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) h
  rw [ENNReal.toReal_mul] at this
  rw [show (Prod.fst ⁻¹' E : Set Om) = E ×ˢ univ by ext; simp]
  exact this

/-- A shift of the row by a measure-preserving map that keeps the letter. -/
lemma Q_shift {T : (ℤ → Bool) → ℤ → Bool} (hT : MeasurePreserving T nu nu) {B : Set Om} (hB : MeasurableSet B) :
    Q {w | T w.1 0 = w.1 0 ∧ (T w.1,w.2) ∈ B} ≤ Q B := by
  have mp : MeasurePreserving (Prod.map T id) (nu.prod du) (nu.prod du) := hT.prod (.id du)
  have m : MeasurableSet {w : Om | T w.1 0 = w.1 0 ∧ (T w.1,w.2) ∈ B} :=
    (measurableSet_eq_fun ((measurable_pi_apply 0).comp (hT.measurable.comp measurable_fst))
      ((measurable_pi_apply 0).comp measurable_fst)).inter (mp.measurable hB)
  rw [Q,smul_apply,smul_apply,Measure.restrict_apply m,Measure.restrict_apply hB]
  refine mul_le_mul_right ?_ _
  rw [← mp.measure_preimage (hB.inter meas_Gd).nullMeasurableSet]
  refine measure_mono ?_
  rintro w ⟨⟨a,b⟩,c⟩
  exact ⟨b,Eq.trans (show lt (w.2 0) = w.1 0 from c) a.symm⟩

/-- A property of almost every history holds at every place with the same letter. -/
lemma Q_places {p : Om → Prop} (h : ∀ᵐ w ∂Q, p w) :
    ∀ᵐ w ∂Q, ∀ j : ℤ, w.1 j = w.1 0 → p (zsh j w.1,w.2) := by
  obtain ⟨T,hT,mT,nT⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ae_all_iff.2 fun j => ?_
  have a := Q_shift (mp_zsh nu_mem j) mT
  rw [nT] at a
  have b := measure_eq_zero_iff_ae_notMem.1 (le_antisymm a bot_le)
  filter_upwards [b] with w c e
  by_contra no
  refine c ⟨?_,hT no⟩
  rw [zsh_apply,zero_add]; exact e

lemma d_ne (σ : ℤ) (z : Z) : d σ z ≠ ⊤ := ((d_one σ z).trans_lt ENNReal.one_lt_top).ne

/-- **Two history classes inside the places of the first m digits.** -/
lemma two_dens : ∀ᵐ w ∂Q, ∀ m j : ℕ, (j:ℤ) ∈ Sw m (pt w) → (j:ℤ) ∉ Sw ⊤ (pt w) →
    (d 1 (pt w)).toReal+(d 1 (zsh j w.1,co w.2)).toReal ≤ (D 1 m (pt w)).toReal := by
  have a : ∀ᵐ w ∂Q, Tendsto (rt 1 (Sw ⊤ (pt w))) atTop (𝓝 (d 1 (pt w))) :=
    ae_of_ae_map Uq.measurable_pt.aemeasurable (dens lw_Q 1)
  have b : ∀ᵐ w ∂Q, ∀ m : ℕ, Tendsto (rt 1 (Sw m (pt w))) atTop (𝓝 (D 1 m (pt w))) :=
    ae_all_iff.2 fun m => ae_of_ae_map Uq.measurable_pt.aemeasurable (lim_D lw_Q 1 m)
  filter_upwards [a,b,Q_places a] with w a b c m j h1 h2
  classical
  have a := rt_real (d_ne _ _) a
  have b := rt_real (D_ne _ _ _) (b m)
  have c := rt_real (d_ne _ _) (c j h1.1)
  change Tendsto (fun N : ℕ => (cn 1 (Sw ⊤ (zsh j w.1,co w.2)) N:ℝ)/N) atTop
    (𝓝 (d 1 (zsh j w.1,co w.2)).toReal) at c
  set x := w.1
  set s := co w.2
  have h1 : (j:ℤ) ∈ Sw m (x,s) := h1
  have h2 : (j:ℤ) ∉ Sw ⊤ (x,s) := h2
  have key (N : ℕ) : cn 1 (Sw ⊤ (x,s)) N+cn 1 (Sw ⊤ (zsh j x,s)) N ≤ cn 1 (Sw m (x,s)) N+j := by
    have im : (((Finset.range N).filter fun k : ℕ => 1*(k:ℤ) ∈ Sw ⊤ (zsh j x,s)).image fun k => k+j).card =
        cn 1 (Sw ⊤ (zsh j x,s)) N := by
      unfold cn
      rw [Finset.card_image_of_injective _ (add_left_injective j)]
    have grow : cn 1 (Sw m (x,s)) (N+j) ≤ cn 1 (Sw m (x,s)) N+j := by
      unfold cn
      rw [Finset.range_add,Finset.filter_union]
      refine (Finset.card_union_le _ _).trans (add_le_add le_rfl ((Finset.card_filter_le _ _).trans ?_))
      simp
    refine le_trans ?_ grow
    rw [← im]
    unfold cn
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun i hi => ?_
      rcases Finset.mem_union.1 hi with q | q
      · obtain ⟨p,q⟩ := Finset.mem_filter.1 q
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := Finset.mem_range.1 p; omega),Sw_anti le_top _ q⟩
      · obtain ⟨k,q',rfl⟩ := Finset.mem_image.1 q
        obtain ⟨p,q⟩ := Finset.mem_filter.1 q'
        refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := Finset.mem_range.1 p; omega),?_⟩
        rw [one_mul] at q ⊢
        have e : ((k+j:ℕ):ℤ) = (j:ℤ)+k := by push_cast; ring
        rw [e]
        refine ⟨?_,fun i hi => ?_⟩
        · have := q.1
          show x (j+k) = x 0
          change x (k+j) = x (0+j) at this
          rw [add_comm,this,zero_add]; exact h1.1
        · show cr x (j+k) s i = s i
          rw [cr_add]
          show cr (zsh j x) k (cr x j s) i = s i
          have g : Agr m (cr x j s) s := fun i hi => h1.2 i (Nat.cast_lt.2 hi)
          rw [((cr_Au (zsh j x) k) m _ _).2 g i (Nat.cast_lt.1 hi)]
          exact q.2 i (ENat.natCast_lt_top i)
    · refine Finset.disjoint_left.2 fun i p q => h2 ?_
      obtain ⟨-,p⟩ := Finset.mem_filter.1 p
      obtain ⟨k,q',rfl⟩ := Finset.mem_image.1 q
      obtain ⟨-,q⟩ := Finset.mem_filter.1 q'
      rw [one_mul] at q p
      have e : ((k+j:ℕ):ℤ) = (j:ℤ)+k := by push_cast; ring
      rw [e] at p
      refine ⟨h1.1,fun i _ => ?_⟩
      have p1 : cr x (j+k) s = s := funext fun i => p.2 i (ENat.natCast_lt_top i)
      have q1 : cr (zsh j x) k s = s := funext fun i => q.2 i (ENat.natCast_lt_top i)
      rw [cr_add] at p1
      have : cr x j s = s := (cr (zsh j x) k).injective (Eq.trans p1 q1.symm)
      exact congrFun this i
  have l := (b.add (tendsto_const_div_atTop_nhds_zero_nat (j:ℝ)))
  rw [add_zero] at l
  refine le_of_tendsto_of_tendsto' (a.add c) l fun N => ?_
  show (cn 1 (Sw ⊤ (x,s)) N:ℝ)/N+(cn 1 (Sw ⊤ (zsh j x,s)) N:ℝ)/N ≤ (cn 1 (Sw m (x,s)) N:ℝ)/N+(j:ℝ)/N
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast key N) (Nat.cast_nonneg _)

/-- Antitone events with a null intersection are small in the end. -/
lemma small_event {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {E : ℕ → Set X}
    (mE : ∀ i, MeasurableSet (E i)) (anti : Antitone E) (z : μ (⋂ i, E i) = 0) {ε : ℝ} (h0 : 0 < ε) :
    ∃ i, μ.real (E i) ≤ ε := by
  have t := tendsto_measure_iInter_atTop (μ := μ) (fun i => (mE i).nullMeasurableSet) anti ⟨0,measure_ne_top _ _⟩
  rw [z] at t
  have t := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t
  exact ((t.eventually (gt_mem_nhds (by simpa using h0))).exists).imp fun i h => le_of_lt h

/-- **Uniform agreement at the returns**, as an event of a row and a column. -/
theorem return_fix (hd : ∀ᵐ w ∂Q, 0 < d 1 (pt w)) {ε : ℝ} (h0 : 0 < ε) : ∃ N, ∀ n ≥ N, ∀ k : ℕ,
    Q.real {w | (Cp.tm (Cp.pw n) k w.1:ℤ) ∉ Sw ⊤ (pt w)} ≤ ε := by
  obtain ⟨f,mf,hf⟩ := global_lock (theorem_four_a hd)
  have hf : ∀ᵐ y ∂nu, f (zsh 1 y) = !f y := hf.mono fun y h => by rw [h]; simp [FL.neg]
  have e4 : 0 < ε/4 := by positivity
  have md : Measurable fun w : Om => (d 1 (pt w)).toReal := ((measurable_d 1).comp Uq.measurable_pt).ennreal_toReal
  have mD (m : ℕ) : Measurable fun w : Om => (D 1 m (pt w)).toReal :=
    ((measurable_D 1 m).comp Uq.measurable_pt).ennreal_toReal
  -- small densities are rare
  obtain ⟨i,hi⟩ := small_event (μ := Q) (E := fun i : ℕ => {w | (d 1 (pt w)).toReal ≤ 1/((i:ℝ)+1)})
    (fun i => measurableSet_le md measurable_const)
    (fun i j h w q => show (d 1 (pt w)).toReal ≤ 1/((i:ℝ)+1) from
      le_trans (show _ ≤ _ from q) (Nat.one_div_le_one_div h)) (by
      refine measure_eq_zero_iff_ae_notMem.2 (hd.mono fun w p q => ?_)
      have p := ENNReal.toReal_pos p.ne' (d_ne _ _)
      obtain ⟨i,hi⟩ := exists_nat_one_div_lt p
      exact absurd (mem_iInter.1 q i) (not_le.2 hi)) e4
  set δ : ℝ := 1/((i:ℝ)+1)
  have δ0 : 0 < δ := Nat.one_div_pos_of_nat
  -- the densities of the first m digits are close to d
  obtain ⟨m,hm⟩ := small_event (μ := Q) (E := fun m : ℕ => {w | (d 1 (pt w)).toReal+δ ≤ (D 1 m (pt w)).toReal})
    (fun m => measurableSet_le (md.add_const _) (mD m))
    (fun i j h w q => le_trans (show _ ≤ _ from q)
      (ENNReal.toReal_mono (D_ne _ _ _) (D_anti 1 (by exact_mod_cast h) _))) (by
      refine measure_eq_zero_iff_ae_notMem.2 (.of_forall fun w q => ?_)
      have t : Tendsto (fun m : ℕ => D 1 m (pt w)) atTop (𝓝 (d 1 (pt w))) :=
        tendsto_atTop_iInf fun i j h => D_anti 1 (by exact_mod_cast h) _
      have t := (ENNReal.tendsto_toReal (d_ne 1 (pt w))).comp t
      have := ge_of_tendsto' t fun m => mem_iInter.1 q m
      linarith) e4
  obtain ⟨N,hN⟩ := predict mf hf m (ε := ε/4) e4
  refine ⟨N+1,fun n hn k => ?_⟩
  have mp := Cp.rk_mp (Cp.cl_pw n) nu_mem fun _ => k
  let T : (ℤ → Bool) → ℤ → Bool := Cp.Rk (Cp.pw n) fun _ => k
  let B : Set Om := {w | (d 1 (pt w)).toReal ≤ δ}
  let E1 : Set Om := Prod.fst ⁻¹' {x | ∃ s : R, ¬ Agr m (cr x (Cp.tm (Cp.pw n) k x) s) s}
  let E2 : Set Om := {w | T w.1 0 = w.1 0 ∧ (T w.1,w.2) ∈ B}
  let E3 : Set Om := {w | (d 1 (pt w)).toReal+δ ≤ (D 1 m (pt w)).toReal}
  have rc : ∀ᵐ w ∂Q, Cp.Rc (Cp.pw n) w.1 := by
    have h : ∀ᵐ x ∂np, Cp.Rc (Cp.pw n) x := by
      obtain ⟨V,hV,mV,nV⟩ := exists_measurable_superset_of_null (ae_iff.1 (Cp.ae_rc (Cp.cl_pw n) nu_mem))
      exact ae_iff.2 (measure_mono_null hV ((np_null mV).2 nV))
    rw [← Q_fst] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have sub : ({w | (Cp.tm (Cp.pw n) k w.1:ℤ) ∉ Sw ⊤ (pt w)} : Set Om) ≤ᵐ[Q] (E1 ∪ (E2 ∪ E3) : Set Om) := by
    filter_upwards [two_dens,rc] with w t rc no
    have l : w.1 (Cp.tm (Cp.pw n) k w.1) = w.1 0 := by
      have := Cp.long_pw (n := n) (N := 1) (by omega) w.1 (T w.1) (mem_univ _) (Cp.tm_mem rc k) 0 one_pos
      change w.1 (0+Cp.tm (Cp.pw n) k w.1) = w.1 0 at this
      rwa [zero_add] at this
    have l0 : T w.1 0 = w.1 0 := by
      show w.1 (0+_) = _
      rw [zero_add]; exact l
    by_cases a : Agr m (cr w.1 (Cp.tm (Cp.pw n) k w.1) (co w.2)) (co w.2)
    · have q := t m _ ⟨l,fun i hi => a i (Nat.cast_lt.1 hi)⟩ no
      by_cases b : (T w.1,w.2) ∈ B
      · exact .inr (.inl ⟨l0,b⟩)
      · refine .inr (.inr ?_)
        have b : δ < (d 1 (T w.1,co w.2)).toReal := not_le.1 b
        show _+δ ≤ _
        change (d 1 (pt w)).toReal+(d 1 (T w.1,co w.2)).toReal ≤ _ at q
        linarith
    · exact .inl ⟨co w.2,a⟩
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)).trans ?_
  change Q.real _ ≤ _
  have h1 : Q.real E1 ≤ 2*(ε/4) := (Q_row_le _).trans (by linarith [hN n (by omega) k])
  have h2 : Q.real E2 ≤ ε/4 := (ENNReal.toReal_mono (measure_ne_top _ _)
    (Q_shift mp (measurableSet_le md measurable_const))).trans hi
  have h3 := measureReal_union_le (μ := Q) E1 (E2 ∪ E3)
  have h4 := measureReal_union_le (μ := Q) E2 E3
  have h5 : Q.real E3 ≤ ε/4 := hm
  linarith
end Kol.Hd
