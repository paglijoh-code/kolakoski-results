import LlBand

/-! limit-laws, Theorem 1 for one invariant law: a law which dominates its run-start measure. -/
namespace Kol.Ll
open List Set MeasureTheory Filter Topology Kol.TT Kol.TZ Kol.FG Kol.DZ
open Kol.FS (DC Ms der law_MX eq_of_mem)

variable {W : Set (ℤ → Bool)} {μ : Measure (ℤ → Bool)} {bm bp : ℝ} {G A : Set (ℤ → Bool)}

/-- Level-n starts whose n-th derivative lies in A. -/
def Sn (A : Set (ℤ → Bool)) : ℕ → Set (ℤ → Bool)
  | 0 => A
  | n+1 => Bs ∩ DD ⁻¹' Sn A n

lemma meas_Sn (hA : MeasurableSet A) (n : ℕ) : MeasurableSet (Sn A n) := by
  induction n with
  | zero => exact hA
  | succ n ih => exact measurableSet_Bs.inter (measurable_DD ih)

lemma Sn_iter {n : ℕ} {x : ℤ → Bool} (h : x ∈ Sn A n) : DD^[n] x ∈ A := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih h.2

lemma Sn_Aset (n : ℕ) : Sn A n ⊆ Aset n := by
  induction n with
  | zero => exact subset_univ _
  | succ n ih =>
    rintro x ⟨a,b⟩
    refine ⟨a,?_⟩
    have := ih b
    rwa [DD_of_isRS (mem_Bs_iff.1 a)] at this

/-- The run-start measure of a set. -/
lemma A_real (hG : MeasurableSet G) : (BD.A μ).real G = μ.real (Bs ∩ DD ⁻¹' G) := by
  have e : Dz ⁻¹' G ∩ Bs = Bs ∩ DD ⁻¹' G := by
    ext x
    refine ⟨fun h => ⟨h.2,?_⟩,fun h => ⟨?_,h.1⟩⟩
    · change DD x ∈ G; rw [DD_of_isRS (mem_Bs_iff.1 h.2)]; exact h.1
    · have := h.2
      change DD x ∈ G at this
      rwa [DD_of_isRS (mem_Bs_iff.1 h.1)] at this
  rw [Measure.real,BD.A,Measure.map_apply measurable_Dz hG,
    Measure.restrict_apply (measurable_Dz hG),e]; rfl

lemma iter_mem (h : DC W) (A : Ms W) (n : ℕ) {x : ℤ → Bool} (hx : x ∈ A.1) :
    DD^[n] x ∈ ((der h)^[n] A).1 := by
  induction n generalizing x A with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact ih (der h A) ⟨x,hx,rfl⟩

lemma Sn_disj (h : DC W) (A : Ms W) (ne : ∀ d ≥ 1, (der h)^[d] A ≠ A) :
    Pairwise (Function.onFun _root_.Disjoint (Sn A.1)) := by
  have key (i d : ℕ) (d1 : 1 ≤ d) (x) (a : x ∈ Sn A.1 i) (b : x ∈ Sn A.1 (i+d)) : False := by
    have a' := iter_mem h A d (Sn_iter a)
    have b' := Sn_iter b
    rw [Nat.add_comm,Function.iterate_add_apply] at b'
    exact ne d d1 (Subtype.ext (eq_of_mem ((der h)^[d] A).2.2 A.2.2 a' b'))
  intro i j ij
  rw [Function.onFun,Set.disjoint_left]
  intro x a b
  rcases lt_or_gt_of_ne ij with l | l
  · exact key i (j-i) (by omega) x a (by rwa [Nat.add_sub_cancel' l.le])
  · exact key j (i-j) (by omega) x b (by rwa [Nat.add_sub_cancel' l.le])

/-- **Theorem 1(a),(c)** for one law: the share of a minimal subsystem that does not return under D
is at most 1-1/b, where b is the mean letter of the derivative of the law. -/
theorem share_le (h : DC W) (hμ : μ ∈ Law W) (le : BD.A μ ≤ μ) (A : Ms W)
    (ne : ∀ d ≥ 1, (der h)^[d] A ≠ A) : μ.real A.1 ≤ 1-1/mb (Palm μ) := by
  have M := law_MX h.sub hμ
  have := hμ.1
  have mA := A.2.2.closed.measurableSet
  have fin : IsFiniteMeasure (BD.A μ) := isFiniteMeasure_of_le μ le
  have b (n : ℕ) : μ.real A.1 ≤ 1-1/mb (Palm μ)+(3/4)^n := by
    set T := ⋃ i ∈ Finset.range n, Sn A.1 i
    have mT : MeasurableSet T := Finset.measurableSet_biUnion _ fun i _ => meas_Sn mA i
    have dis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (Sn A.1) :=
      fun i _ j _ ij => Sn_disj h A ne ij
    have e1 : μ.real T = ∑ i ∈ Finset.range n, μ.real (Sn A.1 i) :=
      measureReal_biUnion_finset dis fun i _ => meas_Sn mA i
    have e2 : (BD.A μ).real T = ∑ i ∈ Finset.range n, μ.real (Sn A.1 (i+1)) := by
      rw [measureReal_biUnion_finset dis fun i _ => meas_Sn mA i]
      exact Finset.sum_congr rfl fun i _ => A_real (meas_Sn mA i)
    have c : (BD.A μ).real Tᶜ ≤ μ.real Tᶜ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (le Tᶜ)
    have u : (BD.A μ).real univ = 1/mb (Palm μ) := by
      rw [A_real .univ,preimage_univ,inter_univ,Bs_real M,one_div]
    have s1 := measureReal_add_measureReal_compl (μ := μ) mT
    have s2 := measureReal_add_measureReal_compl (μ := BD.A μ) mT
    rw [probReal_univ] at s1
    rw [u] at s2
    have tel := Finset.sum_range_sub' (fun i => μ.real (Sn A.1 i)) n
    rw [Finset.sum_sub_distrib,← e1,← e2] at tel
    have z : μ.real (Sn A.1 n) ≤ (3/4)^n :=
      (measureReal_mono (Sn_Aset n) (measure_ne_top _ _)).trans (Aset_le M n)
    change _ = μ.real A.1-_ at tel
    linarith
  have t : Tendsto (fun n : ℕ => 1-1/mb (Palm μ)+(3/4 : ℝ)^n) atTop (𝓝 (1-1/mb (Palm μ)+0)) :=
    tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [add_zero] at t
  exact ge_of_tendsto' t b

theorem share_band (h : DC W) (hb : MB W bm bp) (b0 : 0 < bm) (hμ : μ ∈ Law W) (le : BD.A μ ≤ μ)
    (A : Ms W) (ne : ∀ d ≥ 1, (der h)^[d] A ≠ A) : μ.real A.1 ≤ 1-1/bp := by
  have s := hb _ (palm_law h hμ)
  have := one_div_le_one_div_of_le (by linarith [s.1]) s.2
  linarith [share_le h hμ le A ne]

lemma inv_mem (A : Ms W) : FG.Inv A.1 :=
  ⟨A.2.2.closed.measurableSet,by ext x; exact A.2.2.inv x⟩

/-- One step along the forward orbit. -/
lemma step_up (h : DC W) (hb : MB W bm bp) (b0 : 0 < bm) (hμ : μ ∈ Law W) (hG : FG.Inv G)
    {U : Set (ℤ → Bool)} (mU : MeasurableSet U) (sub : ∀ x ∈ G, DD x ∈ U) :
    μ.real G/bp ≤ (BD.A μ).real U := by
  have := hμ.1
  rw [A_real mU]
  exact (share h hb b0 hμ hG).1.trans
    (measureReal_mono (fun x hx => ⟨hx.1,sub x hx.2⟩) (measure_ne_top _ _))

/-- **Theorem 1, periodic case.** -/
theorem share_period (h : DC W) (hb : MB W bm bp) (b0 : 1 < bm) (b1 : 1 < bp) (hμ : μ ∈ Law W)
    (le : BD.A μ ≤ μ) (A : Ms W) {p : ℕ} (p1 : 1 ≤ p)
    (ne : ∀ i < p, ∀ j < p, i ≠ j → (der h)^[i] A ≠ (der h)^[j] A) :
    μ.real A.1 ≤ (1-1/bp)/(1-(1/bp)^p) := by
  have := hμ.1
  have fin : IsFiniteMeasure (BD.A μ) := isFiniteMeasure_of_le μ le
  set r := 1/bp
  have r0 : 0 < r := by positivity
  have r1 : r < 1 := (div_lt_one (by linarith)).2 b1
  have g (i : ℕ) : μ.real A.1*r^i ≤ μ.real ((der h)^[i] A).1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have a := step_up h hb (by linarith) hμ (inv_mem ((der h)^[i] A))
        (inv_mem ((der h)^[i+1] A)).meas (fun x hx => by
          rw [Function.iterate_succ_apply']; exact ⟨x,hx,rfl⟩)
      have b : (BD.A μ).real ((der h)^[i+1] A).1 ≤ μ.real ((der h)^[i+1] A).1 :=
        ENNReal.toReal_mono (measure_ne_top _ _) (le _)
      have c := mul_le_mul_of_nonneg_right ih r0.le
      have d : μ.real ((der h)^[i] A).1/bp = μ.real ((der h)^[i] A).1*r := by
        rw [div_eq_mul_one_div]
      rw [pow_succ,← mul_assoc]
      linarith
  have s : ∑ i ∈ Finset.range p, μ.real ((der h)^[i] A).1 ≤ 1 := by
    rw [← measureReal_biUnion_finset (fun i hi j hj ij => ?_)
      (fun i _ => (inv_mem ((der h)^[i] A)).meas)]
    · exact measureReal_le_one
    · rw [Function.onFun,Set.disjoint_left]
      intro x a b
      exact ne i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) ij
        (Subtype.ext (eq_of_mem ((der h)^[i] A).2.2 ((der h)^[j] A).2.2 a b))
  have t := (Finset.sum_le_sum fun i (_ : i ∈ Finset.range p) => g i).trans s
  rw [← Finset.mul_sum,geom_sum_eq r1.ne] at t
  have q : r^p < 1 := pow_lt_one₀ r0.le r1 (by omega)
  have e : (r^p-1)/(r-1) = (1-r^p)/(1-r) := by rw [← neg_sub,← neg_sub 1 r,neg_div_neg_eq]
  rw [e,← mul_div_assoc,div_le_one (by linarith)] at t
  rwa [le_div_iff₀ (by linarith)]

lemma pull_iter {n : ℕ} {x : ℤ → Bool} (h : x ∈ pull^[n] A) : DD^[n] x ∈ A := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    rw [Function.iterate_succ_apply]
    exact ih h.2

lemma inv_union {s : ℕ → Set (ℤ → Bool)} (h : ∀ i, FG.Inv (s i)) : FG.Inv (⋃ i, s i) :=
  ⟨.iUnion fun i => (h i).1,by rw [preimage_iUnion]; exact iUnion_congr fun i => (h i).2⟩

/-- **Theorem 1(b)** for one law with run-start measure between μ/bp and μ/bm. -/
theorem share_rows (h : DC W) (hb : MB W bm bp) (b0 : 0 < bm) (bb : bm ≤ bp) (hμ : μ ∈ Law W)
    (lo : ∀ G, MeasurableSet G → μ.real G/bp ≤ (BD.A μ).real G)
    (hi : ∀ G, MeasurableSet G → (BD.A μ).real G ≤ μ.real G/bm) (A : Ms W)
    (ne : ∀ d ≥ 1, (der h)^[d] A ≠ A) : μ.real A.1 ≤ (bp-bm)/(bp+bm) := by
  have M := law_MX h.sub hμ
  have := hμ.1
  have ia := inv_mem A
  set U := ⋃ i : ℕ, ((der h)^[i+1] A).1
  set V := ⋃ i : ℕ, pull^[i+1] A.1
  have iU : FG.Inv U := inv_union fun i => inv_mem _
  have ip (n : ℕ) : FG.Inv (pull^[n] A.1) := by
    induction n with
    | zero => exact ia
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.pull
  have iV : FG.Inv V := inv_union fun i => ip _
  have AU : Disjoint A.1 U := by
    rw [Set.disjoint_left]; intro x a b
    obtain ⟨i,b⟩ := mem_iUnion.1 b
    exact ne (i+1) (by omega) (Subtype.ext (eq_of_mem ((der h)^[i+1] A).2.2 A.2.2 b a))
  have AV : Disjoint A.1 V := by
    rw [Set.disjoint_left]; intro x a b
    obtain ⟨i,b⟩ := mem_iUnion.1 b
    exact ne (i+1) (by omega) (Subtype.ext (eq_of_mem ((der h)^[i+1] A).2.2 A.2.2
      (iter_mem h A _ a) (pull_iter b)))
  have UV : Disjoint U V := by
    rw [Set.disjoint_left]; intro x a b
    obtain ⟨j,a⟩ := mem_iUnion.1 a
    obtain ⟨i,b⟩ := mem_iUnion.1 b
    have c := iter_mem h _ (i+1) a
    rw [← Function.iterate_add_apply] at c
    exact ne (i+1+(j+1)) (by omega) (Subtype.ext (eq_of_mem ((der h)^[i+1+(j+1)] A).2.2 A.2.2 c
      (pull_iter b)))
  have eAU := measureReal_union (μ := μ) AU iU.meas
  have eAV := measureReal_union (μ := μ) AV iV.meas
  have tot : μ.real A.1+μ.real U+μ.real V ≤ 1 := by
    rw [← eAU,← measureReal_union (disjoint_union_left.2 ⟨AV,UV⟩) iV.meas]
    exact measureReal_le_one
  have inv2 {S T : Set (ℤ → Bool)} (s : FG.Inv S) (t : FG.Inv T) : FG.Inv (S ∪ T) :=
    ⟨s.1.union t.1,by rw [preimage_union,s.2,t.2]⟩
  have u : (μ.real A.1+μ.real U)/bp ≤ μ.real U/bm := by
    rw [← eAU]
    refine (step_up h hb b0 hμ (inv2 ia iU) iU.meas fun x hx => ?_).trans (hi U iU.meas)
    rcases hx with hx | hx
    · exact mem_iUnion.2 ⟨0,x,hx,rfl⟩
    · obtain ⟨i,hx⟩ := mem_iUnion.1 hx
      refine mem_iUnion.2 ⟨i+1,?_⟩
      rw [Function.iterate_succ_apply']; exact ⟨x,hx,rfl⟩
  have v : (μ.real A.1+μ.real V)/bp ≤ μ.real V/bm := by
    rw [← eAV]
    refine (lo _ (inv2 ia iV).meas).trans (le_trans ?_ (share h hb b0 hμ iV).2)
    rw [A_real (inv2 ia iV).meas]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_Xs M] with x hx y
    refine ⟨y.1,?_⟩
    rcases y.2 with q | q
    · exact mem_iUnion.2 ⟨0,hx,q⟩
    · obtain ⟨i,q⟩ := mem_iUnion.1 q
      refine mem_iUnion.2 ⟨i+1,?_⟩
      rw [Function.iterate_succ_apply']; exact ⟨hx,q⟩
  have p0 : 0 < bp := by linarith
  rw [div_le_div_iff₀ p0 b0] at u v
  rw [le_div_iff₀ (by linarith)]
  have a0 : 0 ≤ μ.real A.1 := measureReal_nonneg
  have w := mul_le_mul_of_nonneg_left tot (sub_nonneg.2 bb)
  nlinarith

end Kol.Ll
#print axioms Kol.Ll.share_le
#print axioms Kol.Ll.share_period
#print axioms Kol.Ll.share_rows
