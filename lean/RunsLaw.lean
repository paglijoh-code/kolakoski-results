import RunsThm

/-! column-match-runs: pair mass and atoms of the limit laws of histories. -/
namespace Kol.Runs
open Filter Topology MeasureTheory Kol.Hist

abbrev Ray := ℕ → Bool
/-- The law of the complete histories of the first N+1 cuts. -/
noncomputable def emp (N : ℕ) : Measure Ray :=
  ((N+1 : ℕ) : ENNReal)⁻¹ • ∑ x ∈ Finset.range (N+1), Measure.dirac (Col x)

instance (N : ℕ) : IsProbabilityMeasure (emp N) := ⟨by
  unfold emp
  rw [smul_apply,sum_apply]
  simp only [measure_univ,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)⟩
noncomputable def empP (N : ℕ) : ProbabilityMeasure Ray := ⟨emp N,inferInstance⟩

lemma tendsto_real {L : Filter ℕ} {f : ℕ → ProbabilityMeasure Ray} {ν : ProbabilityMeasure Ray}
    (h : Tendsto f L (𝓝 ν)) {S : Set Ray} (hS : IsClopen S) :
    Tendsto (fun i => (f i : Measure Ray).real S) L (𝓝 ((ν : Measure Ray).real S)) :=
  (NNReal.continuous_coe.tendsto _).comp
    (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h hS)

/-- The rays agreeing with z for t bits. -/
def cyl (t : ℕ) (z : Ray) : Set Ray := {y | ∀ j < t, y j = z j}
lemma clopen_cyl (t : ℕ) (z : Ray) : IsClopen (cyl t z) := by
  have : cyl t z = ⋂ j ∈ Finset.range t, {y : Ray | y j = z j} := by
    ext y
    simp only [cyl,Set.mem_ofPred_eq,Set.mem_iInter,Finset.mem_range]
  rw [this]
  exact isClopen_biInter_finset fun j _ =>
    (isClopen_discrete ({z j} : Set Bool)).preimage (continuous_apply j)

/-- Cuts below N with the same t bits as z. -/
def cnt (t : ℕ) (z : Ray) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun x => phs t x = (List.range t).map z).card
lemma mem_cyl (t x : ℕ) (z : Ray) : Col x ∈ cyl t z ↔ phs t x = (List.range t).map z := by
  unfold phs
  rw [List.map_inj_left]
  exact forall_congr' fun j => by rw [List.mem_range]; rfl

lemma emp_cyl (N t : ℕ) (z : Ray) : (emp N).real (cyl t z) = (cnt t z (N+1) : ℝ)/(N+1 : ℕ) := by
  unfold emp cnt
  rw [measureReal_ennreal_smul_apply,measureReal_def,sum_apply,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,Finset.card_filter]
  have s : ∀ x, Measure.dirac (Col x) (cyl t z) =
      ((if phs t x = (List.range t).map z then 1 else 0 : ℕ) : ENNReal) := by
    intro x
    rw [Measure.dirac_apply' _ (clopen_cyl t z).1.measurableSet]
    by_cases h : phs t x = (List.range t).map z
    · rw [Set.indicator_of_mem ((mem_cyl t x z).2 h),ite_eq_left h]; simp
    · rw [Set.indicator_of_notMem (mt (mem_cyl t x z).1 h),ite_eq_right h]; simp
  simp_rw [s]
  rw [← Nat.cast_sum,ENNReal.toReal_natCast,inv_mul_eq_div]

lemma cnt_sq (t : ℕ) (z : Ray) (N : ℕ) : cnt t z N*cnt t z N ≤ (Et t N).card := by
  unfold cnt
  rw [← Finset.card_product]
  refine Finset.card_le_card fun q hq => ?_
  obtain ⟨a,b⟩ := Finset.mem_product.1 hq
  obtain ⟨a,a'⟩ := Finset.mem_filter.1 a
  obtain ⟨b,b'⟩ := Finset.mem_filter.1 b
  exact mem_Et.2 ⟨⟨Finset.mem_range.1 a,Finset.mem_range.1 b⟩,a'.trans b'.symm⟩

/-- Some string carries at least the average pair mass. -/
lemma heavy (t : ℕ) {N : ℕ} (hN : 0 < N) : ∃ z, (Et t N).card ≤ N*cnt t z N := by
  obtain ⟨x,hx,mx⟩ := Finset.exists_max_image (Finset.range N) (fun x => cnt t (Col x) N)
    ⟨0,Finset.mem_range.2 hN⟩
  refine ⟨Col x,?_⟩
  have e : (Et t N).card = ∑ y ∈ Finset.range N, cnt t (Col y) N := by
    unfold Et cnt
    rw [Finset.card_filter,Finset.sum_product]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun q _ => if_congr eq_comm rfl rfl
  rw [e]
  refine (Finset.sum_le_card_nsmul _ _ _ mx).trans ?_
  rw [Finset.card_range,smul_eq_mul]

lemma cyl_anti (z : Ray) : Antitone fun t => cyl t z := fun s t h y hy j hj => hy j (by omega)
lemma inter_cyl (z : Ray) : ⋂ t, cyl t z = {z} := by
  ext y
  rw [Set.mem_iInter,Set.mem_singleton_iff]
  exact ⟨fun h => funext fun j => h (j+1) j (Nat.lt_succ_self j),by rintro rfl; exact fun t j _ => rfl⟩

/-- The pair masses tend to zero exactly when no prefix limit law of the complete histories has an
atom. -/
theorem atoms : Tendsto e atTop (𝓝 0) ↔ ∀ ν : ProbabilityMeasure Ray,
    MapClusterPt ν atTop empP → ∀ z, (ν : Measure Ray) {z} = 0 := by
  constructor
  · intro H ν hν z
    obtain ⟨U,UT,hU⟩ := mapClusterPt_iff_ultrafilter.1 hν
    have le : ∀ t, (ν : Measure Ray).real {z}^2 ≤ e t := by
      intro t
      have lim : Tendsto (fun N => (emp N).real (cyl t z)) U (𝓝 ((ν : Measure Ray).real (cyl t z))) :=
        tendsto_real hU (clopen_cyl t z)
      have a : (ν : Measure Ray).real {z} ≤ (ν : Measure Ray).real (cyl t z) :=
        measureReal_mono (by rintro y rfl j _; rfl)
      refine (pow_le_pow_left₀ measureReal_nonneg a 2).trans ?_
      refine le_of_forall_gt fun q hq => ?_
      obtain ⟨q',b',b⟩ := exists_between hq
      have ev := eventually_lt_of_limsup_lt b' ⟨1,eventually_map.2 (Eventually.of_forall fun N =>
        (pair_bdd t N).2)⟩
      have ev' : ∀ᶠ N in (U : Filter ℕ), ((Et t (N+1)).card : ℝ)/((N+1 : ℕ) : ℝ)^2 < q' :=
        UT ((tendsto_add_atTop_nat 1).eventually ev)
      refine lt_of_le_of_lt (le_of_tendsto (lim.pow 2) ?_) b
      filter_upwards [ev'] with N hN
      rw [emp_cyl,div_pow]
      refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hN.le
      rw [sq]; exact_mod_cast cnt_sq t z (N+1)
    have z0 : (ν : Measure Ray).real {z}^2 ≤ 0 := ge_of_tendsto' H le
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 
      ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm z0 (sq_nonneg _)))
  · intro H
    by_contra no
    have anti : ∀ s t, s ≤ t → e t ≤ e s := fun s t h => limsup_le_limsup
      (Eventually.of_forall fun N => div_le_div_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card (Et_anti h N)) (by positivity))
      ⟨0,fun a ha => by
        obtain ⟨N,hN⟩ := (eventually_map.1 ha).exists
        exact (pair_bdd t N).1.trans hN⟩
      ⟨1,eventually_map.2 (Eventually.of_forall fun N => (pair_bdd s N).2)⟩
    have pos : ∀ t, 0 ≤ e t := fun t =>
      le_limsup_of_frequently_le (Frequently.of_forall fun N => (pair_bdd t N).1)
        ⟨1,eventually_map.2 (Eventually.of_forall fun N => (pair_bdd t N).2)⟩
    obtain ⟨ε,e0,he⟩ : ∃ ε > 0, ∀ t, ε ≤ e t := by
      by_contra! q
      refine no (Metric.tendsto_atTop.2 fun ε e0 => ?_)
      obtain ⟨t,ht⟩ := q ε e0
      refine ⟨t,fun s hs => ?_⟩
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (pos s)]
      exact (anti t s hs).trans_lt ht
    have pick : ∀ t, ∃ N ≥ t, ∃ z, ε/2 ≤ (cnt t z (N+1) : ℝ)/(N+1 : ℕ) := by
      intro t
      have fr := frequently_lt_of_lt_limsup (u := fun N : ℕ => ((Et t N).card : ℝ)/(N : ℝ)^2)
        ⟨0,fun a ha => by
          obtain ⟨N,hN⟩ := (eventually_map.1 ha).exists
          exact (pair_bdd t N).1.trans hN⟩ (show ε/2 < e t by linarith [he t])
      obtain ⟨M,hM,m⟩ := frequently_atTop.1 fr (t+1)
      obtain ⟨N,rfl⟩ : ∃ N, M = N+1 := ⟨M-1,by omega⟩
      obtain ⟨z,hz⟩ := heavy t (Nat.succ_pos N)
      refine ⟨N,by omega,z,m.le.trans ?_⟩
      have p : (0 : ℝ) < (N+1 : ℕ) := by positivity
      rw [div_le_div_iff₀ (pow_pos p 2) p]
      have : ((Et t (N+1)).card : ℝ) ≤ (N+1 : ℕ)*cnt t z (N+1) := by exact_mod_cast hz
      nlinarith
    choose N hN z hz using pick
    let U : Ultrafilter ℕ := Ultrafilter.of atTop
    have UT : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    obtain ⟨y,-,hy⟩ := isCompact_univ.ultrafilter_le_nhds (U.map z) (by simp)
    obtain ⟨ν,-,hν⟩ := isCompact_univ.ultrafilter_le_nhds (U.map fun t => empP (N t)) (by simp)
    have hν' : Tendsto (fun t => empP (N t)) U (𝓝 ν) := hν
    have NT : Tendsto N U atTop := (tendsto_atTop_mono hN tendsto_id).mono_left UT
    have cl : MapClusterPt ν atTop empP :=
      mapClusterPt_iff_ultrafilter.2 ⟨U.map N,NT,tendsto_map'_iff.2 hν'⟩
    have low : ∀ t, ε/2 ≤ (ν : Measure Ray).real (cyl t y) := by
      intro t
      have lim : Tendsto (fun s => (emp (N s)).real (cyl t y)) U
          (𝓝 ((ν : Measure Ray).real (cyl t y))) := tendsto_real hν' (clopen_cyl t y)
      refine ge_of_tendsto lim ?_
      have near : ∀ᶠ s in (U : Filter ℕ), z s ∈ cyl t y :=
        hy ((clopen_cyl t y).isOpen.mem_nhds fun j _ => rfl)
      have ev : ∀ᶠ s in (U : Filter ℕ), t ≤ s := UT (eventually_ge_atTop t)
      filter_upwards [near,ev] with s h1 h2
      rw [emp_cyl]
      refine (hz s).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      have : cnt s (z s) (N s+1) ≤ cnt t y (N s+1) := by
        refine Finset.card_le_card fun x hx => ?_
        obtain ⟨a,b⟩ := Finset.mem_filter.1 hx
        refine Finset.mem_filter.2 ⟨a,(mem_cyl t x y).1 fun j hj => ?_⟩
        exact ((mem_cyl s x (z s)).2 b j (by omega)).trans (h1 j hj)
      exact_mod_cast this
    have con : Tendsto (fun t => (ν : Measure Ray).real (cyl t y)) atTop
        (𝓝 ((ν : Measure Ray).real {y})) := by
      rw [← inter_cyl]
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
        (tendsto_measure_iInter_atTop (fun t => (clopen_cyl t y).1.measurableSet.nullMeasurableSet)
          (cyl_anti y) ⟨0,measure_ne_top _ _⟩)
    have := ge_of_tendsto' con low
    rw [measureReal_def,H ν cl y] at this
    simp only [ENNReal.toReal_zero] at this
    linarith

/-- With only finitely many complete histories the pair masses stay away from zero. -/
theorem finite_histories (fin : (Set.range Col).Finite) : ¬ Tendsto e atTop (𝓝 0) := by
  intro H
  let C := fin.toFinset
  have c0 : 0 < C.card := Finset.card_pos.2 ⟨Col 0,(Set.Finite.mem_toFinset _).2 ⟨0,rfl⟩⟩
  have cr : (0 : ℝ) < C.card := by exact_mod_cast c0
  have low : ∀ t, 1/(C.card : ℝ) ≤ e t := by
    intro t
    refine le_limsup_of_frequently_le (Eventually.frequently ?_)
      ⟨1,eventually_map.2 (Eventually.of_forall fun N => (pair_bdd t N).2)⟩
    filter_upwards [eventually_gt_atTop 0] with N hN
    have p : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_div_iff₀ cr (pow_pos p 2),one_mul]
    classical
    let f : Ray → ℕ := fun z => ((Finset.range N).filter fun x => Col x = z).card
    have s : N = ∑ z ∈ C, f z := by
      have := Finset.card_eq_sum_card_fiberwise (f := Col) (s := Finset.range N) (t := C)
        (fun x _ => Finset.mem_coe.2 ((Set.Finite.mem_toFinset _).2 ⟨x,rfl⟩))
      rwa [Finset.card_range] at this
    have cs : N^2 ≤ C.card*∑ z ∈ C, f z^2 := by
      conv_lhs => rw [s]
      exact sq_sum_le_card_mul_sum_sq
    have pairs : ∑ z ∈ C, f z^2 ≤ (Et t N).card := by
      have e1 : ∑ z ∈ C, f z^2 = (C.sigma fun z => ((Finset.range N).filter fun x => Col x = z) ×ˢ
          ((Finset.range N).filter fun x => Col x = z)).card := by
        rw [Finset.card_sigma]
        exact Finset.sum_congr rfl fun z _ => by rw [Finset.card_product,sq]
      rw [e1]
      refine Finset.card_le_card_of_injOn (fun q => q.2) ?_ ?_
      · intro q hq
        obtain ⟨-,h⟩ := Finset.mem_sigma.1 hq
        obtain ⟨a,b⟩ := Finset.mem_product.1 h
        obtain ⟨a,a'⟩ := Finset.mem_filter.1 a
        obtain ⟨b,b'⟩ := Finset.mem_filter.1 b
        exact Finset.mem_coe.2 (mem_Et.2 ⟨⟨Finset.mem_range.1 a,Finset.mem_range.1 b⟩,
          col_iff.1 (a'.trans b'.symm) t⟩)
      · rintro ⟨z,q⟩ hq ⟨z',q'⟩ hq' h
        dsimp only at h
        subst h
        have a := (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_sigma.1 hq).2).1).2
        have b := (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_sigma.1 hq').2).1).2
        dsimp only at a b
        rw [← a,← b]
    have := cs.trans (Nat.mul_le_mul_left _ pairs)
    have : (N : ℝ)^2 ≤ C.card*(Et t N).card := by exact_mod_cast this
    linarith
  have := ge_of_tendsto' H low
  have : 0 < 1/(C.card : ℝ) := by positivity
  linarith

end Kol.Runs
#print axioms Kol.Runs.atoms
#print axioms Kol.Runs.finite_histories
