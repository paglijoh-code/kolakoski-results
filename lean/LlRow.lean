import LlCut
import KolakoskiCore.FGLim

/-! limit-laws, Section 1.2: prefix limits and row averages of K are laws on X_K, and (1.2). -/
namespace Kol.Ll
open List Set MeasureTheory Filter Topology SymbolicDynamics Kol.TT Kol.TZ Kol.FG Kol.DZ
open scoped ENNReal
open Kol.FS (Band)
open scoped Classical

/-! ### Averages over rows -/

/-- The mean of f over the rows h,…,h+H, for q=(h,H). -/
noncomputable def mn (f : ℕ → ℝ) (q : ℕ × ℕ) : ℝ :=
  (∑ i ∈ Finset.range (q.2+1), f (q.1+i))/(q.2+1 : ℕ)

/-- Any first row, and a number of rows which tends to infinity. -/
def Fl : Filter (ℕ × ℕ) := comap Prod.snd atTop

lemma tend_len (B : ℝ) : Tendsto (fun q : ℕ × ℕ => B/((q.2+1 : ℕ) : ℝ)) Fl (𝓝 0) := by
  have : Tendsto (fun n : ℕ => B/((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
  exact this.comp tendsto_comap

lemma mn_small {f : ℕ → ℝ} (f0 : ∀ r, 0 ≤ f r) (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (mn f) Fl (𝓝 0) := by
  obtain ⟨B,hB⟩ := h.bddAbove_range
  have hB (r : ℕ) : f r ≤ B := hB ⟨r,rfl⟩
  have B0 : 0 ≤ B := (f0 0).trans (hB 0)
  rw [Metric.tendsto_nhds]
  intro e e0
  obtain ⟨R,hR⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (half_pos e0)))
  have t := (tend_len (R*B)).eventually (gt_mem_nhds (half_pos e0))
  filter_upwards [t] with q hq
  have p : (0 : ℝ) < ((q.2+1 : ℕ) : ℝ) := by positivity
  have n0 : 0 ≤ mn f q := div_nonneg (Finset.sum_nonneg fun i _ => f0 _) p.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg n0]
  have s : ∑ i ∈ Finset.range (q.2+1), f (q.1+i) ≤ R*B+(q.2+1 : ℕ)*(e/2) := by
    calc _ ≤ ∑ i ∈ Finset.range (q.2+1), ((if i < R then B else 0)+e/2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with c
          · linarith [hB (q.1+i)]
          · linarith [hR (q.1+i) (by omega)]
      _ = (∑ i ∈ Finset.range (q.2+1), if i < R then B else 0)+(q.2+1 : ℕ)*(e/2) := by
          rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      _ ≤ _ := by
          rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
          have c : ((Finset.range (q.2+1)).filter (· < R)).card ≤ R := by
            refine (Finset.card_le_card (t := Finset.range R) fun i hi => ?_).trans
              (Finset.card_range R).le
            exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
          have : ((((Finset.range (q.2+1)).filter (· < R)).card : ℕ) : ℝ)*B ≤ R*B :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) B0
          linarith
  calc mn f q ≤ (R*B+(q.2+1 : ℕ)*(e/2))/(q.2+1 : ℕ) := div_le_div_of_nonneg_right s p.le
    _ = R*B/(q.2+1 : ℕ)+e/2 := by field_simp
    _ < e := by linarith

/-- The mean of the laws of the rows h,…,h+H. -/
noncomputable def av (q : ℕ × ℕ) : Measure (ℤ → Bool) :=
  ((q.2+1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (q.2+1), rho (q.1+i)

lemma av_real (q : ℕ × ℕ) (S : Set (ℤ → Bool)) :
    (av q).real S = mn (fun r => (rho r).real S) q := by
  rw [av,measureReal_def,smul_apply,sum_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun i _ => measure_ne_top _ _,inv_mul_eq_div]
  rfl

instance (q : ℕ × ℕ) : IsProbabilityMeasure (av q) := ⟨by
  rw [av,smul_apply,sum_apply]
  simp only [measure_univ,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)⟩

noncomputable def avP (q : ℕ × ℕ) : ProbabilityMeasure (ℤ → Bool) := ⟨av q,inferInstance⟩

/-- **(R)**: the row averages, that is the weak limits of means over H consecutive rows, H → ∞. -/
def RA : Set (Measure (ℤ → Bool)) :=
  {μ | ∃ ν : ProbabilityMeasure (ℤ → Bool), (ν : Measure (ℤ → Bool)) = μ ∧ MapClusterPt ν Fl avP}

/-- **(P)**: the prefix limits of K. -/
def PL : Set (Measure (ℤ → Bool)) := BD.V (BD.pad k)

lemma RA_tables {μ : Measure (ℤ → Bool)} (h : μ ∈ RA) : ∃ U : Ultrafilter (ℕ × ℕ),
    (U : Filter (ℕ × ℕ)) ≤ Fl ∧ ∀ S : Set (ℤ → Bool), IsClopen S →
      Tendsto (mn fun r => (rho r).real S) U (𝓝 (μ.real S)) := by
  obtain ⟨ν,rfl,h⟩ := h
  obtain ⟨U,hU,hν⟩ := mapClusterPt_iff_ultrafilter.1 h
  refine ⟨U,hU,fun S hS => ?_⟩
  have := BD.tendsto_real hν hS
  exact this.congr fun q => av_real q S

/-! ### Laws on X_K -/

/-- The points whose window at a of length n is not a factor of K. -/
def bad (a : ℤ) (n : ℕ) : Set (ℤ → Bool) := {x | ¬ ∃ p, wd x a n = seg p (p+n)}

lemma clopen_bad (a : ℤ) (n : ℕ) : IsClopen (bad a n) := by
  have hf : Continuous fun x : ℤ → Bool => (fun i : Fin n => x (a+i)) :=
    continuous_pi fun i => continuous_apply _
  exact (isClopen_discrete {v : Fin n → Bool | ¬ ∃ p, List.ofFn v = seg p (p+n)}).preimage hf

lemma law_of_bad {ν : Measure (ℤ → Bool)} [IsProbabilityMeasure ν]
    (hi : MeasurePreserving (zsh 1) ν ν) (h : ∀ a n, ν.real (bad a n) = 0) : ν ∈ Law FC.Yh := by
  refine ⟨inferInstance,hi,?_⟩
  refine measure_mono_null (t := ⋃ q : ℤ × ℕ, bad q.1 q.2) (fun x hx => ?_)
    (measure_iUnion_null fun q => (measureReal_eq_zero_iff).1 (h q.1 q.2))
  simp only [FC.Yh,mem_compl_iff,Set.mem_ofPred_eq,not_forall] at hx
  obtain ⟨a,n,h⟩ := hx
  exact mem_iUnion.2 ⟨(a,n),h⟩

lemma good {x : ℤ → Bool} (hx : ∀ n : ℕ, x n = k n) {i a : ℤ} (h : 0 ≤ i+a) (n : ℕ) :
    zsh i x ∉ bad a n := by
  intro b
  refine b ⟨(i+a).toNat,?_⟩
  rw [← ofFn_seg,wd]
  congr 1
  funext j
  rw [zsh_apply,← hx]
  congr 1
  push_cast
  rw [Int.toNat_of_nonneg h]; ring

theorem PL_law {μ : Measure (ℤ → Bool)} (h : μ ∈ PL) : μ ∈ Law FC.Yh := by
  have hi := BD.V_inv h
  obtain ⟨ν,rfl,h⟩ := h
  obtain ⟨U,hU,hν⟩ := BD.V_iff.1 (⟨ν,rfl,h⟩ : (ν : Measure (ℤ → Bool)) ∈ BD.V (BD.pad k))
  refine law_of_bad hi fun a n => ?_
  have t := BD.tendsto_real hν (clopen_bad a n)
  have z : Tendsto (fun N : ℕ => (a.natAbs : ℝ)/((N+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique t (squeeze_zero (fun _ => measureReal_nonneg) (fun N => ?_)
    (z.mono_left hU))
  rw [BD.em_real _ _ (clopen_bad a n).isOpen.measurableSet]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
  refine (Finset.card_le_card (t := Finset.range a.natAbs) fun i hi => ?_).trans
    (Finset.card_range _).le
  rw [Finset.mem_range]
  by_contra c
  exact good (BD.pads_pad k) (by omega) n (Finset.mem_filter.1 hi).2

lemma le_u (r : ℕ) : r ≤ u r := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih => have := u_lt_succ r; omega

theorem RA_law {μ : Measure (ℤ → Bool)} (h : μ ∈ RA) : μ ∈ Law FC.Yh := by
  obtain ⟨U,hU,ht⟩ := RA_tables h
  have hp : IsProbabilityMeasure μ := by obtain ⟨ν,rfl,-⟩ := h; infer_instance
  refine law_of_bad ⟨measurable_zsh 1,?_⟩ fun a n => ?_
  · have : IsProbabilityMeasure (μ.map (zsh 1)) :=
      ⟨by rw [Measure.map_apply (measurable_zsh 1) .univ]; simp⟩
    refine TwoSided.ext_of_segCylinder fun a n w => ?_
    have hc := TwoSided.isClopen_segCylinder a w
    have hm := TwoSided.measurableSet_segCylinder a w
    rw [Measure.map_apply (measurable_zsh 1) hm]
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
    have h1 := (ht _ (hc.preimage (OM.continuous_zsh 1))).sub (ht _ hc)
    have hN : Tendsto (fun r => (1 : ℝ)/N r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_N)
    have h2 := (mn_small (fun r => by positivity) hN).mono_left hU
    refine sub_eq_zero.mp (tendsto_nhds_unique h1 (squeeze_zero_norm (fun q => ?_) h2))
    rw [Real.norm_eq_abs,mn,mn,mn,← sub_div,← Finset.sum_sub_distrib,abs_div,
      abs_of_nonneg (show (0 : ℝ) ≤ ((q.2+1 : ℕ) : ℝ) by positivity)]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => rho_shift _ hm)) (by positivity)
  · have z : Tendsto (fun r => (rho r).real (bad a n)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop a.natAbs] with r hr
      symm
      rw [rho_real r (clopen_bad a n).isOpen.measurableSet,Finset.filter_false_of_mem,
        Finset.card_empty]
      · simp
      · intro s hs
        have := (Finset.mem_Ico.1 hs).1
        have := le_u r
        exact good Kz_nat (by omega) n
    exact tendsto_nhds_unique (ht _ (clopen_bad a n))
      ((mn_small (fun r => measureReal_nonneg) z).mono_left hU)

/-! ### (1.2) -/

theorem PL_le {μ : Measure (ℤ → Bool)} (h : μ ∈ PL) : BD.A μ ≤ μ :=
  BD.A_le BL.hE_K (by simp [BL.Dens0]) (BD.pads_pad k) h

/-- Up to an error which tends to 0, N_r/N_{r+1} lies in [1/bp,1/bm]. -/
def Rate (bm bp : ℝ) : Prop := ∃ d : ℕ → ℝ, (∀ r, 0 ≤ d r) ∧ Tendsto d atTop (𝓝 0) ∧
  ∀ r, 1/bp-d r ≤ (N r : ℝ)/N (r+1) ∧ (N r : ℝ)/N (r+1) ≤ 1/bm+d r

lemma N_succ (r : ℕ) : (N (r+1) : ℝ) = P (u (r+1))-P (u r) := by
  rw [N,Nat.cast_sub (u_lt_succ _).le,u_succ (r+1),u_succ r]

theorem rate_of_band {α β C : ℝ} (h : Band α β C) (a0 : 0 < α) (b0 : 0 < β) : Rate α β := by
  have t : Tendsto (fun r => |C| * (1/α+1/β)/N (r+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp tendsto_N).comp (tendsto_add_atTop_nat 1))
  refine ⟨_,fun r => by positivity,t,fun r => ?_⟩
  have b := h (u r) (u (r+1)) (u_lt_succ r).le
  have n := N_real_pos (r+1)
  rw [← N_succ] at b
  have e : ((u (r+1) : ℝ)-u r) = N r := by rw [N,Nat.cast_sub (u_lt_succ r).le]
  rw [e] at b
  have c := le_abs_self C
  have c0 := abs_nonneg C
  have p1 : 0 ≤ |C|/α := by positivity
  have p2 : 0 ≤ |C|/β := by positivity
  constructor
  · rw [le_div_iff₀ n]
    have x : (N (r+1)-|C|)/β ≤ N r := by rw [div_le_iff₀ b0]; linarith [b.2]
    calc _ = (N (r+1)-|C|)/β-|C|/α := by field_simp; ring
      _ ≤ _ := by linarith
  · rw [div_le_iff₀ n]
    have x : (N r : ℝ) ≤ (N (r+1)+|C|)/α := by rw [le_div_iff₀ a0]; linarith [b.1]
    calc _ ≤ (N (r+1)+|C|)/α+|C|/β := by linarith
      _ = _ := by field_simp; ring

lemma rho_step (r : ℕ) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    (rho (r+1)).real (Bs ∩ Dz ⁻¹' S) = (N r : ℝ)/N (r+1)*(rho r).real S := by
  rw [rho_Bs r hS,rho_real r hS]
  have := (N_real_pos r).ne'
  have := (N_real_pos (r+1)).ne'
  field_simp

/-- **(1.2), case (R)**, on clopen sets. -/
lemma RA_clopen {μ : Measure (ℤ → Bool)} (h : μ ∈ RA) {bm bp : ℝ} (hr : Rate bm bp)
    (b1 : 1 ≤ bm) (b2 : 1 ≤ bp) {S : Set (ℤ → Bool)} (hS : IsClopen S) :
    1/bp*μ.real S ≤ μ.real (Bs ∩ Dz ⁻¹' S) ∧ μ.real (Bs ∩ Dz ⁻¹' S) ≤ 1/bm*μ.real S := by
  obtain ⟨U,hU,ht⟩ := RA_tables h
  obtain ⟨d,d0,dt,hd⟩ := hr
  have mS := hS.isOpen.measurableSet
  have cl : IsClopen (Bs ∩ Dz ⁻¹' S) := OM.isClopen_Bs.inter (hS.preimage OM.continuous_Dz)
  have tS := ht S hS
  have tT := ht _ cl
  have td := (mn_small d0 dt).mono_left hU
  have tl := (tend_len 1).mono_left hU
  set f := fun r => (rho r).real S
  set g := fun r => (rho r).real (Bs ∩ Dz ⁻¹' S)
  have f0 (r : ℕ) : 0 ≤ f r := measureReal_nonneg
  have f1 (r : ℕ) : f r ≤ 1 := measureReal_le_one
  have g0 (r : ℕ) : 0 ≤ g r := measureReal_nonneg
  have g1 (r : ℕ) : g r ≤ 1 := measureReal_le_one
  have st (r : ℕ) : 1/bp*f r ≤ g (r+1)+d r ∧ g (r+1) ≤ 1/bm*f r+d r := by
    have e : g (r+1) = (N r : ℝ)/N (r+1)*f r := rho_step r mS
    have x := mul_le_mul_of_nonneg_right (hd r).1 (f0 r)
    have y := mul_le_mul_of_nonneg_right (hd r).2 (f0 r)
    have z := mul_le_mul_of_nonneg_left (f1 r) (d0 r)
    rw [e]
    constructor <;> nlinarith
  have i1 : 0 ≤ 1/bm := by positivity
  have i2 : 1/bp ≤ 1 := (div_le_one (by linarith)).2 b2
  have i3 : 0 ≤ 1/bp := by positivity
  constructor
  · have t := (tT.add td).add tl
    simp only [add_zero] at t
    refine le_of_tendsto_of_tendsto' (tS.const_mul (1/bp)) t fun q => ?_
    have p : (0 : ℝ) < ((q.2+1 : ℕ) : ℝ) := by positivity
    simp only [mn]
    rw [← mul_div_assoc,← add_div,← add_div]
    refine div_le_div_of_nonneg_right ?_ p.le
    rw [Finset.mul_sum,Finset.sum_range_succ,Finset.sum_range_succ' (fun i => g (q.1+i)),
      Finset.sum_range_succ (fun i => d (q.1+i))]
    have a := Finset.sum_le_sum fun i (_ : i ∈ Finset.range q.2) => (st (q.1+i)).1
    rw [Finset.sum_add_distrib] at a
    have b := mul_le_mul i2 (f1 (q.1+q.2)) (f0 _) zero_le_one
    have c := g0 (q.1+0)
    have c' := d0 (q.1+q.2)
    simp only [Nat.add_assoc] at a ⊢
    linarith
  · have t := ((tS.const_mul (1/bm)).add td).add tl
    simp only [add_zero] at t
    refine le_of_tendsto_of_tendsto' tT t fun q => ?_
    have p : (0 : ℝ) < ((q.2+1 : ℕ) : ℝ) := by positivity
    simp only [mn]
    rw [← mul_div_assoc,← add_div,← add_div]
    refine div_le_div_of_nonneg_right ?_ p.le
    rw [Finset.mul_sum,Finset.sum_range_succ (fun i => 1/bm*f (q.1+i)),
      Finset.sum_range_succ' (fun i => g (q.1+i)),Finset.sum_range_succ (fun i => d (q.1+i))]
    have a := Finset.sum_le_sum fun i (_ : i ∈ Finset.range q.2) => (st (q.1+i)).2
    rw [Finset.sum_add_distrib] at a
    have b := mul_nonneg i1 (f0 (q.1+q.2))
    have c := g1 (q.1+0)
    have c' := d0 (q.1+q.2)
    simp only [Nat.add_assoc] at a ⊢
    linarith

lemma A_cyl {μ : Measure (ℤ → Bool)} {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    BD.A μ S = μ (Bs ∩ Dz ⁻¹' S) := by
  rw [BD.A,Measure.map_apply measurable_Dz hS,Measure.restrict_apply (measurable_Dz hS),inter_comm]

/-- **(1.2), case (R).** -/
theorem RA_bounds {μ : Measure (ℤ → Bool)} (h : μ ∈ RA) {bm bp : ℝ} (hr : Rate bm bp)
    (b1 : 1 ≤ bm) (b2 : 1 ≤ bp) (G : Set (ℤ → Bool)) :
    μ.real G/bp ≤ (BD.A μ).real G ∧ (BD.A μ).real G ≤ μ.real G/bm := by
  have hp := (RA_law h).1
  have fA : IsFiniteMeasure (BD.A μ) := ⟨by
    rw [A_cyl .univ]; exact measure_lt_top _ _⟩
  have i1 : 0 ≤ 1/bm := by positivity
  have i2 : 0 ≤ 1/bp := by positivity
  have fin (c : ℝ) : IsFiniteMeasure (ENNReal.ofReal c • μ) := ⟨by
    rw [smul_apply,smul_eq_mul,measure_univ,mul_one]; exact ENNReal.ofReal_lt_top⟩
  have val' (c : ℝ) (c0 : 0 ≤ c) (S : Set (ℤ → Bool)) :
      (ENNReal.ofReal c • μ) S = ENNReal.ofReal (c*μ.real S) := by
    rw [smul_apply,smul_eq_mul,ENNReal.ofReal_mul c0,ofReal_measureReal]
  have rv (S : Set (ℤ → Bool)) (hS : MeasurableSet S) :
      BD.A μ S = ENNReal.ofReal (μ.real (Bs ∩ Dz ⁻¹' S)) := by
    rw [A_cyl hS,ofReal_measureReal]
  have lo : ENNReal.ofReal (1/bp) • μ ≤ BD.A μ := by
    have := fin (1/bp)
    refine TwoSided.le_of_forall_segCylinder_le fun a n w => ?_
    rw [val' _ i2,rv _ (TwoSided.measurableSet_segCylinder a w)]
    exact ENNReal.ofReal_le_ofReal
      (RA_clopen h hr b1 b2 (TwoSided.isClopen_segCylinder a w)).1
  have hi : BD.A μ ≤ ENNReal.ofReal (1/bm) • μ := by
    have := fin (1/bm)
    refine TwoSided.le_of_forall_segCylinder_le fun a n w => ?_
    rw [val' _ i1,rv _ (TwoSided.measurableSet_segCylinder a w)]
    exact ENNReal.ofReal_le_ofReal
      (RA_clopen h hr b1 b2 (TwoSided.isClopen_segCylinder a w)).2
  have x := lo G
  have y := hi G
  rw [val' _ i2,← ofReal_measureReal (μ := BD.A μ),
    ENNReal.ofReal_le_ofReal_iff measureReal_nonneg] at x
  rw [val' _ i1,← ofReal_measureReal (μ := BD.A μ),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg i1 measureReal_nonneg)] at y
  exact ⟨by rwa [div_eq_mul_one_div,mul_comm],by rwa [div_eq_mul_one_div,mul_comm]⟩

end Kol.Ll
#print axioms Kol.Ll.PL_law
#print axioms Kol.Ll.PL_le
#print axioms Kol.Ll.RA_law
#print axioms Kol.Ll.RA_bounds
#print axioms Kol.Ll.rate_of_band
