import CxMain
import FinMeas
import KolakoskiCore.FCTails
import KolakoskiCore.FCCorY

/-! complexity-exponent, §5: Proposition 2 (upper Banach densities are maxima over the invariant
probabilities; the measure centre), and p₊(n) ≥ n+1 of §4.6. -/
namespace Kol.CX
open List Set TT TZ OM FG DZ Function Filter Topology MeasureTheory
variable {a b i j m n L N : ℕ} {u v w : List Bool} {μ : Measure (ℤ → Bool)}

/-- [u] = {x : x₀⋯x_{|u|−1} = u}. -/
def cyl (u : List Bool) : Set (ℤ → Bool) := {x | wd x 0 u.length = u}

lemma clopen_cyl (u : List Bool) : IsClopen (cyl u) := isClosed_wd 0 u.length (· = u)

lemma meas_cyl (u : List Bool) : MeasurableSet (cyl u) := (clopen_cyl u).1.measurableSet

lemma shift_cyl (u : List Bool) (z : ℤ) : zsh z ⁻¹' cyl u = {x | wd x z u.length = u} := by
  ext x; change wd (zsh z x) 0 _ = u ↔ _; rw [wd_zsh,zero_add]; rfl

lemma shift_all (h : MeasurePreserving (zsh 1) μ μ) (z : ℤ) {S : Set (ℤ → Bool)}
    (hS : MeasurableSet S) : μ (zsh z ⁻¹' S) = μ S := by
  have nat (n : ℕ) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) : μ (zsh (n : ℤ) ⁻¹' S) = μ S := by
    have := h.iterate n
    rw [zsh_one_iterate] at this
    exact this.measure_preimage hS.nullMeasurableSet
  obtain ⟨n,rfl | rfl⟩ := z.eq_nat_or_neg
  · exact nat n hS
  · rw [← nat n (measurable_zsh _ hS),← preimage_comp]
    congr 1
    ext x
    change zsh (-(n : ℤ)) (zsh n x) ∈ S ↔ x ∈ S
    rw [zsh_zsh,neg_add_cancel,zsh_zero]

/-- K on the nonnegative places, the letter 1 on the others. -/
def yK : ℤ → Bool := fun z => if 0 ≤ z then k z.toNat else false

lemma wd_yK (a n : ℕ) : wd yK a n = seg a (a+n) := by
  rw [← ofFn_seg,wd]
  rfl

/-- The uniform law on L shifts of yK. -/
noncomputable def em (a L : ℕ) : Measure (ℤ → Bool) :=
  (L : ENNReal)⁻¹ • ∑ i ∈ Finset.range L, Measure.dirac (zsh ((a+i : ℕ) : ℤ) yK)

lemma em_prob (a : ℕ) (hL : 1 ≤ L) : IsProbabilityMeasure (em a L) := by
  refine ⟨?_⟩
  have : (L : ENNReal) ≠ 0 := by simp; omega
  simp [em,ENNReal.inv_mul_cancel this (ENNReal.natCast_ne_top _)]

lemma em_int (a L : ℕ) (f : BoundedContinuousFunction (ℤ → Bool) ℝ) :
    ∫ x, f x ∂(em a L) = (∑ i ∈ Finset.range L, f (zsh ((a+i : ℕ) : ℤ) yK))/L := by
  rw [em,integral_smul_measure,integral_finsetSum_measure fun t _ => f.integrable _]
  simp [integral_dirac,div_eq_inv_mul]

/-- The indicator of a cylinder. -/
noncomputable def ind (u : List Bool) : BoundedContinuousFunction (ℤ → Bool) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨_,(clopen_cyl u).continuous_indicator (continuous_one (M := ℝ))⟩

lemma ind_int (u : List Bool) [IsProbabilityMeasure μ] : ∫ x, ind u x ∂μ = μ.real (cyl u) :=
  integral_indicator_one (meas_cyl u)

lemma em_cyl (a L : ℕ) (u : List Bool) : ∫ x, ind u x ∂(em a L) = (ct u a L : ℝ)/L := by
  classical
  rw [em_int]
  congr 1
  rw [ct,Finset.card_filter]
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (cyl u).indicator 1 _ = _
  have : zsh ((a+i : ℕ) : ℤ) yK ∈ cyl u ↔ Occ u (a+i) := by
    change wd (zsh _ yK) 0 _ = u ↔ _
    rw [wd_zsh,zero_add,wd_yK]; rfl
  by_cases h : Occ u (a+i)
  · rw [indicator_of_mem (this.2 h),ite_eq_left h]; exact Nat.cast_one.symm
  · rw [indicator_of_notMem (fun q => h (this.1 q)),ite_eq_right h]; exact Nat.cast_zero.symm

/-- Empirical laws of longer and longer windows of K have limits that are invariant and carried
by X_K; the frequency of every word converges along the subsequence. -/
theorem empirical (a L : ℕ → ℕ) (h1 : ∀ j, 1 ≤ L j) (hL : Tendsto L atTop atTop) :
    ∃ μ ∈ Law FC.Yh, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ u, Tendsto (fun j => (ct u (a (φ j)) (L (φ j)) : ℝ)/L (φ j)) atTop (𝓝 (μ.real (cyl u))) := by
  let ν : ℕ → ProbabilityMeasure (ℤ → Bool) := fun j => ⟨em (a j) (L j),em_prob _ (h1 j)⟩
  obtain ⟨m,-,φ,hφ,hm⟩ :=
    (isCompact_univ (X := ProbabilityMeasure (ℤ → Bool))).isSeqCompact (x := ν) fun _ => trivial
  have T := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hm
  have freq (u : List Bool) :
      Tendsto (fun j => (ct u (a (φ j)) (L (φ j)) : ℝ)/L (φ j)) atTop
        (𝓝 ((m : Measure (ℤ → Bool)).real (cyl u))) := by
    have := T (ind u)
    rw [ind_int] at this
    exact this.congr fun j => em_cyl _ _ _
  have inv : MeasurePreserving (zsh 1) (m : Measure (ℤ → Bool)) m := by
    refine ⟨measurable_zsh 1,?_⟩
    have := (Measure.isProbabilityMeasure_map_iff (μ := (m : Measure (ℤ → Bool)))
      (measurable_zsh 1).aemeasurable).2 inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map (measurable_zsh 1).aemeasurable f.continuous.aestronglyMeasurable]
    let g := f.compContinuous ⟨zsh 1,OM.continuous_zsh 1⟩
    have d := (T g).sub (T f)
    have z : Tendsto (fun j => ∫ x, g x ∂(ν (φ j) : Measure (ℤ → Bool))-
        ∫ x, f x ∂(ν (φ j) : Measure (ℤ → Bool))) atTop (𝓝 0) := by
      have small : Tendsto (fun j => 2*‖f‖/(L (φ j) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (hL.comp hφ.tendsto_atTop))
      refine squeeze_zero_norm (fun j => ?_) small
      change ‖∫ x, g x ∂(em _ _)-∫ x, f x ∂(em _ _)‖ ≤ _
      rw [em_int,em_int,← sub_div,← Finset.sum_sub_distrib]
      have e : ∀ i ∈ Finset.range (L (φ j)), g (zsh ((a (φ j)+i : ℕ) : ℤ) yK)-
          f (zsh ((a (φ j)+i : ℕ) : ℤ) yK) =
          (fun i => f (zsh ((a (φ j)+i : ℕ) : ℤ) yK)) (i+1)-
            (fun i => f (zsh ((a (φ j)+i : ℕ) : ℤ) yK)) i := by
        intro i _
        change f (zsh 1 (zsh _ yK))-_ = f _-_
        rw [zsh_zsh]
        congr 3; push_cast; ring
      rw [(Finset.sum_congr rfl e).trans (Finset.sum_range_sub _ _),norm_div,Real.norm_natCast]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      have a1 := f.norm_coe_le_norm (zsh ((a (φ j)+L (φ j) : ℕ) : ℤ) yK)
      have a2 := f.norm_coe_le_norm (zsh ((a (φ j)+0 : ℕ) : ℤ) yK)
      rw [two_mul]; exact add_le_add a1 a2
    exact sub_eq_zero.1 (tendsto_nhds_unique d z)
  refine ⟨m,⟨inferInstance,inv,?_⟩,φ,hφ,freq⟩
  have none : ∀ᵐ x ∂(m : Measure (ℤ → Bool)), ∀ (u : List Bool) (z : ℤ), u ∉ LK →
      wd x z u.length ≠ u := by
    rw [ae_all_iff]; intro u
    rw [ae_all_iff]; intro z
    by_cases hu : u ∈ LK
    · exact Eventually.of_forall fun _ q => absurd hu q
    have c0 (a L : ℕ) : ct u a L = 0 := by
      classical
      rw [ct,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
      exact fun i _ o => hu ⟨_,o⟩
    have zero : (m : Measure (ℤ → Bool)).real (cyl u) = 0 := by
      refine tendsto_nhds_unique (freq u) ?_
      simp only [c0,Nat.cast_zero,zero_div]; exact tendsto_const_nhds
    rw [ae_iff]
    refine measure_mono_null (t := zsh z ⁻¹' cyl u) (fun x hx => ?_) ?_
    · rw [shift_cyl]; by_contra q; exact hx fun _ => q
    · rw [shift_all inv z (meas_cyl u)]; exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 zero
  change ∀ᵐ x ∂(m : Measure (ℤ → Bool)), x ∈ FC.Yh
  filter_upwards [none] with x hx
  intro z n
  by_contra! q
  refine hx (wd x z n) z (fun ⟨p,o⟩ => q p ?_) (by rw [length_wd])
  rw [Occ,length_wd] at o; exact o.symm

/-- First half of Proposition 2: L·μ[w] ≤ ν_w(L). -/
theorem mass_le (hμ : μ ∈ Law FC.Yh) (w : List Bool) (L : ℕ) : L*μ.real (cyl w) ≤ nu w L := by
  classical
  have := hμ.1
  have int (i : ℕ) : Integrable ((zsh (i : ℤ) ⁻¹' cyl w).indicator (1 : (ℤ → Bool) → ℝ)) μ :=
    int_ind (measurable_zsh _ (meas_cyl w))
  have e : ∫ x, ∑ i ∈ Finset.range L, (zsh (i : ℤ) ⁻¹' cyl w).indicator (1 : (ℤ → Bool) → ℝ) x ∂μ =
      L*μ.real (cyl w) := by
    rw [integral_finsetSum _ fun i _ => int i,Finset.sum_congr rfl fun i _ => by
      rw [integral_indicator_one (measurable_zsh _ (meas_cyl w)),measureReal_def,
        shift_all hμ.2.1 i (meas_cyl w),← measureReal_def]]
    simp
  have le : ∫ x, ∑ i ∈ Finset.range L, (zsh (i : ℤ) ⁻¹' cyl w).indicator (1 : (ℤ → Bool) → ℝ) x ∂μ ≤
      ∫ _, (nu w L : ℝ) ∂μ := by
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => int i) (integrable_const _) ?_
    have ae : ∀ᵐ x ∂μ, x ∈ FC.Yh := by rw [ae_iff]; exact hμ.2.2
    filter_upwards [ae] with x hx
    obtain ⟨p,hp⟩ := hx 0 (L+w.length)
    refine le_trans ?_ (Nat.cast_le.2 (ct_le_nu w p L))
    rw [ct,Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases q : x ∈ zsh (i : ℤ) ⁻¹' cyl w
    · have q' : wd x i w.length = w := by rwa [shift_cyl] at q
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range.1 hi).le
      have o : Occ (wd x 0 (i+d+w.length)) p := by rw [Occ,length_wd]; exact hp.symm
      have o' : Occ w (p+i) := by
        rw [Nat.add_assoc,wd_add,Nat.add_comm d,wd_add,zero_add,q'] at o
        have := (occ_append.1 (occ_append.1 o).2).1
        rwa [length_wd] at this
      rw [indicator_of_mem q,ite_eq_left o']; rfl
    · rw [indicator_of_notMem q]; split_ifs <;> simp
  rw [e,integral_const,probReal_univ,one_smul] at le
  exact le

/-- Proposition 2: BD(w) is the maximum of μ[w] over the invariant probabilities on X_K. -/
theorem proposition_two (w : List Bool) : IsGreatest ((fun μ => μ.real (cyl w)) '' Law FC.Yh) (BD w) := by
  constructor
  · choose a ha using fun j : ℕ => nu_attained w (j+1)
    obtain ⟨μ,hμ,φ,hφ,H⟩ := empirical a (fun j => j+1) (fun j => by omega)
      (tendsto_add_atTop_nat 1)
    refine ⟨μ,hμ,tendsto_nhds_unique (H w) ?_⟩
    have := (BD_tendsto w).comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
    refine this.congr fun j => ?_
    change (nu w (φ j+1) : ℝ)/((φ j+1 : ℕ) : ℝ) = _
    rw [ha]
  · rintro _ ⟨μ,hμ,rfl⟩
    refine ge_of_tendsto (BD_tendsto w) ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    rw [le_div_iff₀ (by exact_mod_cast hL),mul_comm]
    exact mass_le hμ w L

/-- L₊(K) is the set of words of positive mass. -/
theorem LP_iff : w ∈ LP ↔ ∃ μ ∈ Law FC.Yh, 0 < μ (cyl w) := by
  obtain ⟨⟨μ,hμ,e⟩,up⟩ := proposition_two w
  constructor
  · intro h
    refine ⟨μ,hμ,pos_of_ne_zero fun z => ?_⟩
    have : μ.real (cyl w) = 0 := by rw [measureReal_def,z]; rfl
    change 0 < BD w at h
    change μ.real (cyl w) = BD w at e
    linarith
  · rintro ⟨ν,hν,h⟩
    have := hν.1
    have h1 : 0 < ν.real (cyl w) := ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
    exact h1.trans_le (up ⟨ν,hν,rfl⟩)

/-- The measure centre Z_K. -/
def ZK : Set (ℤ → Bool) := closure (⋃ μ ∈ Law FC.Yh, μ.support)

/-- Z_K is the smallest closed set of full measure for all invariant probabilities on X_K. -/
theorem ZK_least : IsLeast {C | IsClosed C ∧ ∀ μ ∈ Law FC.Yh, μ Cᶜ = 0} ZK := by
  refine ⟨⟨isClosed_closure,fun μ hμ => ?_⟩,fun C ⟨h1,h2⟩ => ?_⟩
  · refine measure_mono_null (compl_subset_compl.2 ?_) (Measure.measure_compl_support (μ := μ))
    exact (subset_iUnion₂ (s := fun (μ : Measure (ℤ → Bool)) (_ : μ ∈ Law FC.Yh) => μ.support)
      μ hμ).trans subset_closure
  · refine closure_minimal (iUnion₂_subset fun μ hμ => ?_) h1
    exact Measure.support_subset_of_isClosed h1 (h2 μ hμ)

/-- The second equality for L₊(K): the factors of the points of Z_K. -/
theorem LP_ZK : w ∈ LP ↔ ∃ x ∈ ZK, ∃ z : ℤ, wd x z w.length = w := by
  rw [LP_iff]
  constructor
  · rintro ⟨μ,hμ,h⟩
    obtain ⟨x,h1,h2⟩ := Measure.nonempty_inter_support_of_pos h
    exact ⟨x,subset_closure (mem_iUnion₂.2 ⟨μ,hμ,h2⟩),0,h1⟩
  · rintro ⟨x,hx,z,h⟩
    have op : IsOpen (zsh z ⁻¹' cyl w) := (clopen_cyl w).2.preimage (OM.continuous_zsh z)
    have mx : x ∈ zsh z ⁻¹' cyl w := by rw [shift_cyl]; exact h
    obtain ⟨y,h1,h2⟩ := mem_closure_iff.1 hx _ op mx
    obtain ⟨μ,hμ,h3⟩ := mem_iUnion₂.1 h2
    refine ⟨μ,hμ,?_⟩
    rw [← shift_all hμ.2.1 z (meas_cyl w)]
    exact Measure.mem_support_iff_forall y |>.1 h3 _ (op.mem_nhds h1)

/-- A point of X_K all of whose factors are in L₊(K). -/
lemma centre_point : ∃ x ∈ FC.Yh, ∀ (z : ℤ) (n : ℕ), wd x z n ∈ LP := by
  obtain ⟨⟨μ,hμ,-⟩,-⟩ := proposition_two []
  have := hμ.1
  have none : ∀ᵐ x ∂μ, ∀ (u : List Bool) (z : ℤ), u ∉ LP → wd x z u.length ≠ u := by
    rw [ae_all_iff]; intro u
    rw [ae_all_iff]; intro z
    by_cases hu : u ∈ LP
    · exact Eventually.of_forall fun _ q => absurd hu q
    rw [ae_iff]
    refine measure_mono_null (t := zsh z ⁻¹' cyl u) (fun x hx => ?_) ?_
    · rw [shift_cyl]; by_contra q; exact hx fun _ => q
    · rw [shift_all hμ.2.1 z (meas_cyl u)]
      by_contra q
      exact hu (LP_iff.2 ⟨μ,hμ,pos_of_ne_zero q⟩)
  have ae : ∀ᵐ x ∂μ, x ∈ FC.Yh := by rw [ae_iff]; exact hμ.2.2
  obtain ⟨x,h1,h2⟩ := (none.and ae).exists
  refine ⟨x,h2,fun z n => ?_⟩
  by_contra q
  exact h1 _ z q (by rw [length_wd])

/-- p₊(n) ≥ n+1 for all n. -/
theorem pp_ge (n : ℕ) : n+1 ≤ pp n := by
  classical
  induction n with
  | zero => exact pp_pos 0
  | succ n ih =>
    refine Nat.succ_le_of_lt (ih.trans_lt ((pp_mono (Nat.le_succ n)).lt_of_ne fun eq => ?_))
    obtain ⟨x,hx,hw⟩ := centre_point
    have maps : ∀ u ∈ wn LP (n+1), u.take n ∈ wn LP n := fun u hu => by
      obtain ⟨h1,h2⟩ := mem_wn.1 hu
      exact mem_wn.2 ⟨by rw [length_take,h1]; omega,
        show 0 < BD _ from lt_of_lt_of_le (show 0 < BD u from h2)
          (BD_infix (take_prefix n u).isInfix)⟩
    have onto : ∀ v ∈ wn LP n, ∃ u ∈ wn LP (n+1), u.take n = v := fun v hv => by
      obtain ⟨h1,h2⟩ := mem_wn.1 hv
      obtain ⟨y,ly,by0,r,t,e,lr⟩ := window (l := 0) (N := n+1) h2 (by omega)
      rw [length_eq_zero_iff.1 lr,nil_append] at e
      exact ⟨y,mem_wn.2 ⟨ly,by0⟩,by rw [e,← h1]; exact take_left⟩
    have inj := Finset.inj_on_of_surj_on_of_card_le (fun u _ => u.take n) maps
      (fun v hv => by obtain ⟨u,h1,h2⟩ := onto v hv; exact ⟨u,h1,h2⟩) eq.ge
    have next (z z' : ℤ) (h : wd x z n = wd x z' n) : wd x (z+1) n = wd x (z'+1) n := by
      have e : wd x z (n+1) = wd x z' (n+1) := by
        refine inj (mem_wn.2 ⟨length_wd _ _ _,hw _ _⟩) (mem_wn.2 ⟨length_wd _ _ _,hw _ _⟩) ?_
        change (wd x z (n+1)).take n = (wd x z' (n+1)).take n
        rw [wd_take _ _ n.le_succ,wd_take _ _ n.le_succ,h]
      have := congrArg (drop 1) e
      rw [Nat.add_comm n 1,wd_drop,wd_drop] at this; exact this
    have later (z z' : ℤ) (h : wd x z n = wd x z' n) (d : ℕ) : wd x (z+d) n = wd x (z'+d) n := by
      induction d with
      | zero => simpa using h
      | succ d ih => push_cast; rw [← add_assoc,← add_assoc]; exact next _ _ ih
    have letter (z z' : ℤ) (h : wd x z n = wd x z' n) : x z = x z' := by
      have e : wd x z (n+1) = wd x z' (n+1) := by
        refine inj (mem_wn.2 ⟨length_wd _ _ _,hw _ _⟩) (mem_wn.2 ⟨length_wd _ _ _,hw _ _⟩) ?_
        change (wd x z (n+1)).take n = (wd x z' (n+1)).take n
        rw [wd_take _ _ n.le_succ,wd_take _ _ n.le_succ,h]
      have := congrArg (take 1) e
      rw [wd_take _ _ (by omega),wd_take _ _ (by omega),wd_one,wd_one] at this
      exact (cons_eq_cons.1 this).1
    obtain ⟨i,j,ij,e⟩ : ∃ i j : ℕ, i < j ∧ wd x i n = wd x j n := by
      obtain ⟨i,-,j,-,ne,e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
        (f := fun i : ℕ => wd x i n) (t := (wn LP n : Set (List Bool)))
        (fun i _ => mem_wn.2 ⟨length_wd _ _ _,hw _ _⟩) (Finset.finite_toSet _)
      rcases lt_or_gt_of_ne ne with h | h
      · exact ⟨i,j,h,e⟩
      · exact ⟨j,i,h,e.symm⟩
    refine FC.no_right_period (j-i) (x := x) ?_ (by omega) i fun z hz => ?_
    · exact FC.InX_of_mem_Yh hx
    · obtain ⟨d,rfl⟩ := Int.le.dest hz
      have := letter _ _ (later i j e d)
      rw [this]; congr 1; push_cast [ij.le]; ring

end Kol.CX
#print axioms Kol.CX.proposition_two
#print axioms Kol.CX.LP_iff
#print axioms Kol.CX.ZK_least
#print axioms Kol.CX.LP_ZK
#print axioms Kol.CX.pp_ge
