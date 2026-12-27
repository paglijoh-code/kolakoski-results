import CxCentre

/-! complexity-exponent, §5, the one-sided version of Proposition 2. -/
namespace Kol.CX
open List Set TT Function Filter Topology MeasureTheory
variable {a i j m n L N : ℕ} {u v w : List Bool} {μ : Measure (ℕ → Bool)}

/-- The shift on one-sided sequences. -/
def s1 (x : ℕ → Bool) : ℕ → Bool := fun n => x (n+1)

lemma s1_iter (i : ℕ) (x : ℕ → Bool) : s1^[i] x = fun n => x (n+i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',ih]; funext n; change x _ = x _; congr 1; omega

lemma cont_s1 : Continuous s1 := continuous_pi fun n => continuous_apply (n+1)

/-- The one-sided sequences with all factors in L(K). -/
def Y1 : Set (ℕ → Bool) := {x | ∀ n, ∃ p, ∀ i < n, k (p+i) = x i}

/-- They form the orbit closure of K in {1,2}^ℕ. -/
theorem Y1_eq : Y1 = closure (range fun a => s1^[a] k) := by
  ext x
  constructor
  · intro h
    choose p hp using h
    refine mem_closure_of_tendsto (f := fun n => s1^[p n] k) (b := atTop) ?_
      (Eventually.of_forall fun n => ⟨p n,rfl⟩)
    refine tendsto_pi_nhds.2 fun i => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with n hn
    rw [s1_iter]; change x i = k (i+p n); rw [Nat.add_comm]; exact (hp n i hn).symm
  · intro h n
    have op : IsOpen {y : ℕ → Bool | ∀ i < n, y i = x i} := by
      have : {y : ℕ → Bool | ∀ i < n, y i = x i} = ⋂ i ∈ Finset.range n, {y | y i = x i} := by
        ext y; simp
      rw [this]
      refine isOpen_biInter_finset fun i _ => ?_
      exact (isOpen_discrete ({x i} : Set Bool)).preimage
        (f := fun y : ℕ → Bool => y i) (continuous_apply i)
    obtain ⟨y,h1,p,rfl⟩ := mem_closure_iff.1 h _ op fun _ _ => rfl
    refine ⟨p,fun i hi => ?_⟩
    have := h1 i hi
    change s1^[p] k i = x i at this
    rw [s1_iter] at this
    rw [Nat.add_comm]; exact this

/-- The one-sided cylinder. -/
def cy (w : List Bool) : Set (ℕ → Bool) := {x | (ofFn fun i : Fin w.length => x i) = w}

lemma clopen_cy (w : List Bool) : IsClopen (cy w) := by
  have : Continuous fun x : ℕ → Bool => fun i : Fin w.length => x i :=
    continuous_pi fun i => continuous_apply (i : ℕ)
  exact (isClopen_discrete {f : Fin w.length → Bool | ofFn f = w}).preimage this

lemma meas_cy (w : List Bool) : MeasurableSet (cy w) := (clopen_cy w).1.measurableSet

/-- Invariant probabilities on the one-sided orbit closure. -/
def Law1 : Set (Measure (ℕ → Bool)) :=
  {μ | IsProbabilityMeasure μ ∧ MeasurePreserving s1 μ μ ∧ μ Y1ᶜ = 0}

lemma shift_one (h : MeasurePreserving s1 μ μ) (i : ℕ) (w : List Bool) :
    μ (s1^[i] ⁻¹' cy w) = μ (cy w) := (h.iterate i).measure_preimage (meas_cy w).nullMeasurableSet

lemma one_le (hμ : μ ∈ Law1) (w : List Bool) (L : ℕ) : L*μ.real (cy w) ≤ nu w L := by
  classical
  have := hμ.1
  have ms (i : ℕ) : MeasurableSet (s1^[i] ⁻¹' cy w) := (cont_s1.iterate i).measurable (meas_cy w)
  have int (i : ℕ) : Integrable ((s1^[i] ⁻¹' cy w).indicator (1 : (ℕ → Bool) → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (ms i)
  have e : ∫ x, ∑ i ∈ Finset.range L, (s1^[i] ⁻¹' cy w).indicator (1 : (ℕ → Bool) → ℝ) x ∂μ =
      L*μ.real (cy w) := by
    rw [integral_finsetSum _ fun i _ => int i,Finset.sum_congr rfl fun i _ => by
      rw [integral_indicator_one (ms i),measureReal_def,shift_one hμ.2.1 i,← measureReal_def]]
    simp
  have le : ∫ x, ∑ i ∈ Finset.range L, (s1^[i] ⁻¹' cy w).indicator (1 : (ℕ → Bool) → ℝ) x ∂μ ≤
      ∫ _, (nu w L : ℝ) ∂μ := by
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => int i) (integrable_const _) ?_
    have ae : ∀ᵐ x ∂μ, x ∈ Y1 := by rw [ae_iff]; exact hμ.2.2
    filter_upwards [ae] with x hx
    obtain ⟨p,hp⟩ := hx (L+w.length)
    refine le_trans ?_ (Nat.cast_le.2 (ct_le_nu w p L))
    rw [ct,Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases q : x ∈ s1^[i] ⁻¹' cy w
    · have o : Occ w (p+i) := by
        have q' : (ofFn fun j : Fin w.length => (s1^[i] x) j) = w := q
        rw [s1_iter] at q'
        rw [Occ,← ofFn_seg]
        refine Eq.trans (congrArg ofFn (funext fun j => ?_)) q'
        have := hp (i+j) (by have := Finset.mem_range.1 hi; omega)
        rw [Nat.add_assoc,this,Nat.add_comm]
      rw [indicator_of_mem q,ite_eq_left o]; rfl
    · rw [indicator_of_notMem q]; split_ifs <;> simp
  rw [e,integral_const,probReal_univ,one_smul] at le
  exact le

/-- The half to the right of a two-sided sequence. -/
def half (x : ℤ → Bool) : ℕ → Bool := fun n => x n

lemma cont_half : Continuous half := continuous_pi fun n => continuous_apply (n : ℤ)

/-- The one-sided image of an invariant probability has the same values μ[w]. -/
lemma law_half {μ : Measure (ℤ → Bool)} (hμ : μ ∈ DZ.Law FC.Yh) :
    μ.map half ∈ Law1 ∧ ∀ w, (μ.map half) (cy w) = μ (cyl w) := by
  have := hμ.1
  have mh := cont_half.measurable
  have com : s1 ∘ half = half ∘ zsh 1 := by
    funext x n; change x ((n+1 : ℕ) : ℤ) = x ((n : ℤ)+1); push_cast; rfl
  refine ⟨⟨(Measure.isProbabilityMeasure_map_iff mh.aemeasurable).2 inferInstance,⟨cont_s1.measurable,?_⟩,?_⟩,fun w => ?_⟩
  · rw [Measure.map_map cont_s1.measurable mh,com,← Measure.map_map mh (measurable_zsh 1),
      hμ.2.1.map_eq]
  · have m1 : MeasurableSet Y1 := by rw [Y1_eq]; exact isClosed_closure.measurableSet
    rw [Measure.map_apply mh m1.compl]
    refine measure_mono_null (t := FC.Yhᶜ) (fun x hx hX => hx ?_) hμ.2.2
    intro n
    obtain ⟨p,hp⟩ := hX 0 n
    refine ⟨p,fun i hi => ?_⟩
    rw [← ofFn_seg] at hp
    have := congrFun (ofFn_injective hp) ⟨i,hi⟩
    change x (0+(i : ℤ)) = k (p+i) at this
    rw [zero_add] at this
    exact this.symm
  · rw [Measure.map_apply mh (meas_cy w)]
    congr 1
    ext x
    change (ofFn fun i : Fin w.length => x ((i : ℕ) : ℤ)) = w ↔
      (ofFn fun i : Fin w.length => x (0+((i : ℕ) : ℤ))) = w
    simp only [zero_add]

/-- Proposition 2 for the one-sided orbit closure. -/
theorem one_sided (w : List Bool) : IsGreatest ((fun μ => μ.real (cy w)) '' Law1) (BD w) := by
  constructor
  · obtain ⟨μ,hμ,e⟩ := (proposition_two w).1
    refine ⟨μ.map half,(law_half hμ).1,?_⟩
    change (μ.map half).real _ = _
    rw [measureReal_def,(law_half hμ).2,← measureReal_def]; exact e
  · rintro _ ⟨μ,hμ,rfl⟩
    refine ge_of_tendsto (BD_tendsto w) ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    change μ.real _ ≤ _
    rw [le_div_iff₀ (Nat.cast_pos.2 hL),mul_comm]
    exact one_le hμ w L

/-- The measure centre of the one-sided orbit closure. -/
def Z1 : Set (ℕ → Bool) := closure (⋃ μ ∈ Law1, μ.support)

/-- L₊(K) is the language of the measure centre of the one-sided orbit closure. -/
theorem one_sided_centre : w ∈ LP ↔ ∃ x ∈ Z1, ∃ a : ℕ, s1^[a] x ∈ cy w := by
  constructor
  · intro h
    obtain ⟨μ,hμ,e⟩ := (one_sided w).1
    have h' : 0 < μ (cy w) := by
      refine pos_of_ne_zero fun q => ?_
      have h1 : 0 < BD w := h
      change μ.real (cy w) = BD w at e
      rw [measureReal_def,q,ENNReal.toReal_zero] at e
      linarith
    obtain ⟨x,h1,h2⟩ := Measure.nonempty_inter_support_of_pos h'
    exact ⟨x,subset_closure (mem_iUnion₂.2 ⟨μ,hμ,h2⟩),0,h1⟩
  · rintro ⟨x,hx,a,h⟩
    have op : IsOpen (s1^[a] ⁻¹' cy w) := (clopen_cy w).2.preimage (cont_s1.iterate a)
    obtain ⟨y,h1,h2⟩ := mem_closure_iff.1 hx _ op h
    obtain ⟨μ,hμ,h3⟩ := mem_iUnion₂.1 h2
    have := hμ.1
    have h4 := (Measure.mem_support_iff_forall y).1 h3 _ (op.mem_nhds h1)
    rw [shift_one hμ.2.1] at h4
    exact (ENNReal.toReal_pos h4.ne' (measure_ne_top _ _)).trans_le ((one_sided w).2 ⟨μ,hμ,rfl⟩)
end Kol.CX
#print axioms Kol.CX.Y1_eq
#print axioms Kol.CX.one_sided
#print axioms Kol.CX.one_sided_centre
