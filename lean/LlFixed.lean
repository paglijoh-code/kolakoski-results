import LlPerron
import LlSpread

/-! limit-laws, Theorem 4(a): on a cycle with a free step exactly one family of laws is carried to
itself by the lifting maps. -/
namespace Kol.Ll
open List Set MeasureTheory Filter Topology Kol.TT Kol.TZ Kol.FG Kol.DZ
open Kol.OM (MinSub)
open scoped Matrix

variable {Y : Sh BX} {c : Hi BX} {R p : ℕ} {μ ν : Measure (ℤ → Bool)}

/-- A cycle of minimal subsystems. -/
structure Cyc (c : Hi BX) (p : ℕ) : Prop where
  pos : 1 ≤ p
  per : ∀ i, c.1 (i+p) = c.1 i
  min : ∀ i, MinSub (c.1 i).1

lemma Cyc.per' (C : Cyc c p) (k i : ℕ) : c.1 (k*p+i) = c.1 i := by
  induction k with
  | zero => rw [zero_mul,zero_add]
  | succ k ih => rw [show (k+1)*p+i = k*p+i+p by ring,C.per,ih]

/-- A radius which determines the allowed letters at every step. -/
lemma Cyc.det (C : Cyc c p) : ∃ R₀, ∀ R ≥ R₀, ∀ i, Det (c.1 i) (c.1 (i+1)) R := by
  choose r hr using fun i => exists_det (c.2 i) (C.min (i+1))
  refine ⟨(Finset.range p).sup r,fun R hR i => ?_⟩
  have h := hr (i%p) R ((Finset.le_sup (f := r) (Finset.mem_range.2 (Nat.mod_lt _ C.pos))).trans hR)
  have a := C.per' (i/p) (i%p)
  have b := C.per' (i/p) (i%p+1)
  rw [mul_comm,Nat.div_add_mod] at a
  rw [mul_comm,← add_assoc,Nat.div_add_mod] at b
  rwa [a,b]

lemma Cyc.ml_add (C : Cyc c p) (μ : Measure (ℤ → Bool)) (k n : ℕ) :
    ml c μ (k*p+n) = ml c (ml c μ (k*p)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change DZ.lift (c.1 (k*p+(n+1))) (ml c μ (k*p+n)) = DZ.lift (c.1 (n+1)) _
    rw [C.per',ih]

lemma Cyc.back (C : Cyc c p) (hμ : μ ∈ DZ.Law (c.1 0).1) (k : ℕ) :
    ml c μ (k*p) ∈ DZ.Law (c.1 0).1 := by
  have := ml_mem C.min hμ (k*p)
  rwa [show c.1 (k*p) = c.1 0 from C.per' k 0] at this

lemma vv_support (h : μ ∈ DZ.Law Y.1) : Sup {w | ∃ z ∈ Y.1, win R z = w} (vv R μ) := by
  have := h.1
  refine ⟨fun _ => measureReal_nonneg,fun w hw => ?_⟩
  refine (measureReal_eq_zero_iff).2 (measure_mono_null
    (show win R ⁻¹' {w} ⊆ Y.1ᶜ from fun z hz hY => hw ⟨z,hY,hz⟩) h.2.2)

/-- Windows of all radii determine a law. -/
lemma law_ext (a : IsProbabilityMeasure μ) (b : IsProbabilityMeasure ν)
    (h : ∀ᶠ R in atTop, vv R μ = vv R ν) : μ = ν := by
  classical
  obtain ⟨R₀,h⟩ := eventually_atTop.1 h
  refine SymbolicDynamics.TwoSided.ext_of_segCylinder fun a n w => ?_
  refine (measureReal_eq_measureReal_iff).1 ?_
  set R := R₀+a.natAbs+n
  set W : Set (ℤ → Bool) := SymbolicDynamics.TwoSided.segCylinder a w
  have e : W = ⋃ v ∈ Finset.univ.filter (fun v : Wd R => ∃ z ∈ W, win R z = v), win R ⁻¹' {v} := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_iUnion,exists_prop,mem_preimage,
      mem_singleton_iff,exists_eq_right']
    refine ⟨fun k => ⟨z,k,rfl⟩,fun ⟨y,hy,k⟩ => ?_⟩
    have k := Bl_iff.1 (win_eq.1 k)
    change _ = w at hy
    change _ = w
    rw [← hy]
    funext i
    exact (k _ (by omega) (by omega)).symm
  have s (m : Measure (ℤ → Bool)) [IsProbabilityMeasure m] : m.real W =
      ∑ v ∈ Finset.univ.filter (fun v : Wd R => ∃ z ∈ W, win R z = v), vv R m v := by
    conv_lhs => rw [e]
    exact measureReal_biUnion_finset
      (fun v _ v' _ hne => _root_.Disjoint.preimage _ (disjoint_singleton.2 hne))
      (fun v _ => (isClopen_win v).isOpen.measurableSet)
  rw [s μ,s ν,h R (by omega)]

lemma scale_pos (i : ℕ) (μ : Measure (ℤ → Bool)) :
    0 < ∏ j ∈ Finset.range i, ((kf (c.1 (j+1)) : ℝ)*bb (ml c μ j)) :=
  Finset.prod_pos fun _ _ => mul_pos (by exact_mod_cast kf_pos) bb_pos

/-- The iterates of any two laws come together, uniformly in the laws. -/
theorem Cyc.close (C : Cyc c p) {q : ℕ} (hs : DZ.Sym (c.1 (q+1)).1)
    (hR : ∀ i, Det (c.1 i) (c.1 (i+1)) R) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ J, ∀ k ≥ J, ∀ μ ∈ DZ.Law (c.1 0).1, ∀ ν ∈ DZ.Law (c.1 0).1, ∀ w,
      |vv R (ml c μ (k*p)) w-vv R (ml c ν (k*p)) w| ≤ ε := by
  obtain ⟨M,hM⟩ := positive C.min hR hs
  have big : M ≤ M*p := Nat.le_mul_of_pos_right _ C.pos
  set B := (Pm c R (M*p)).map (Nat.cast : ℕ → ℝ)
  set b : ℝ := 1+∑ w, ∑ w', B w w'
  have B0 (w w') : 0 ≤ B w w' := Nat.cast_nonneg _
  have P : Pos B {w | ∃ z ∈ (c.1 0).1, win R z = w} b := by
    refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun w' _ => B0 w w'),
      ?_,fun w w' => ?_⟩
    · rintro _ ⟨z,hz,rfl⟩ _ ⟨y,hy,rfl⟩
      have := hM (M*p) big (C.per' M 0) z hz y hy
      exact Nat.one_le_cast.2 this
    · have a1 := Finset.single_le_sum (fun w' _ => B0 w w') (Finset.mem_univ w')
      have a2 := Finset.single_le_sum (f := fun w => ∑ w', B w w')
        (fun w _ => Finset.sum_nonneg fun w' _ => B0 w w') (Finset.mem_univ w)
      change B w w' ≤ 1+_
      linarith
  have b0 : 0 < b := zero_lt_one.trans_le P.one
  have it (j : ℕ) (μ : Measure (ℤ → Bool)) :
      (fun μ => ml c μ (M*p))^[j] μ = ml c μ ((j*M)*p) := by
    induction j with
    | zero => rw [zero_mul,zero_mul]; rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih,← C.ml_add]
      congr 1; ring
  have key := contract (F := fun μ => ml c μ (M*p)) (f := vv R) P
    (V := DZ.Law (c.1 0).1) (fun μ hμ => C.back hμ M) (fun μ hμ => vv_support hμ)
    (fun μ hμ => by have := hμ.1; exact sum_vv) (fun μ _ => scale_pos (c := c) (M*p) μ)
    (fun μ hμ => vecMul_Pm C.min (fun i _ => hR i) hμ (M*p) le_rfl)
  have lim : Tendsto (fun j : ℕ => (1-1/b)^j*(b^2-1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1-1/b)
      (by rw [sub_nonneg,div_le_one b0]; exact P.one) (by linarith [one_div_pos.2 b0])).mul_const
        (b^2-1)
    rwa [zero_mul] at this
  obtain ⟨j,hj⟩ := (lim.eventually (gt_mem_nhds ε0)).exists
  refine ⟨(j+1)*M,fun k hk μ hμ ν hν w => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := key j (C.back hμ d) (C.back hν d) w
  rw [it,it,← C.ml_add,← C.ml_add,← add_mul] at h
  exact h.trans hj.le

/-- A law with p-fold preimages of all orders is unique. -/
lemma Cyc.only (C : Cyc c p) {q : ℕ} (hs : DZ.Sym (c.1 (q+1)).1)
    (hμ : IsProbabilityMeasure μ) (hν : IsProbabilityMeasure ν)
    (a : ∀ k, ∃ ξ ∈ DZ.Law (c.1 0).1, ml c ξ (k*p) = μ)
    (b : ∀ k, ∃ ξ ∈ DZ.Law (c.1 0).1, ml c ξ (k*p) = ν) : μ = ν := by
  obtain ⟨R₀,h⟩ := C.det
  refine law_ext hμ hν (eventually_atTop.2 ⟨R₀,fun R hR => funext fun w => ?_⟩)
  refine eq_of_abs_sub_le_all fun ε ε0 => ?_
  obtain ⟨J,hJ⟩ := C.close hs (h R hR) ε0
  obtain ⟨x,hx,e⟩ := a J
  obtain ⟨y,hy,f⟩ := b J
  rw [← e,← f]
  exact hJ J le_rfl x hx y hy w

lemma Cyc.fix_iter (C : Cyc c p) (h : ml c μ p = μ) (k : ℕ) : ml c μ (k*p) = μ := by
  induction k with
  | zero => rw [zero_mul]; rfl
  | succ k ih => rw [add_mul,one_mul,C.ml_add,ih,h]

/-- The p-fold lift has a fixed law. -/
theorem Cyc.fixed (C : Cyc c p) {q : ℕ} (hs : DZ.Sym (c.1 (q+1)).1) :
    ∃ ν ∈ DZ.Law (c.1 0).1, ml c ν p = ν := by
  obtain ⟨μ,hμ⟩ := nonempty_law (c.1 0)
  let s (k : ℕ) : ProbabilityMeasure (ℤ → Bool) := ⟨ml c μ (k*p),(C.back hμ k).1⟩
  obtain ⟨ν,hν,lim⟩ := (isClosed_law (c.1 0).2.closed).isCompact.ultrafilter_le_nhds'
    ((hyperfilter ℕ).map s) (show ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), _ from
      Filter.Eventually.of_forall fun k : ℕ => C.back hμ k)
  have lim : Tendsto s (hyperfilter ℕ) (𝓝 ν) := lim
  have hν' : (ν : Measure (ℤ → Bool)) ∈ DZ.Law (c.1 0).1 := hν
  have b1 := C.back hν' 1
  rw [one_mul] at b1
  refine ⟨ν,hν',?_⟩
  obtain ⟨R₀,h⟩ := C.det
  refine law_ext b1.1 hν'.1 (eventually_atTop.2 ⟨R₀,fun R hR => ?_⟩)
  set B := (Pm c R p).map (Nat.cast : ℕ → ℝ)
  have step {ξ : Measure (ℤ → Bool)} (hξ : ξ ∈ DZ.Law (c.1 0).1) :
      0 < ∑ w, (vv R ξ ᵥ* B) w ∧
        vv R (ml c ξ p) = (∑ w, (vv R ξ ᵥ* B) w)⁻¹ • (vv R ξ ᵥ* B) := by
    have e := vecMul_Pm C.min (fun i _ => h R hR i) hξ p le_rfl
    have b1 := C.back hξ 1
    rw [one_mul] at b1
    have := b1.1
    have z := scale_pos (c := c) p ξ
    have t : ∑ w, (vv R ξ ᵥ* B) w = ∏ j ∈ Finset.range p, ((kf (c.1 (j+1)) : ℝ)*bb (ml c ξ j)) := by
      rw [e]
      simp only [Pi.smul_apply,smul_eq_mul]
      rw [← Finset.mul_sum,sum_vv,mul_one]
    rw [t]
    refine ⟨z,?_⟩
    rw [e,smul_smul,inv_mul_cancel₀ z.ne',one_smul]
  have l1 : Tendsto (fun k => vv R (s k : Measure (ℤ → Bool))) (hyperfilter ℕ) (𝓝 (vv R ν)) :=
    ((continuous_vv R).tendsto ν).comp lim
  have cB : Continuous fun v : Wd R → ℝ => v ᵥ* B := continuous_id.matrix_vecMul continuous_const
  have cS : Continuous fun v : Wd R → ℝ => ∑ w, (v ᵥ* B) w :=
    continuous_finsetSum _ fun w _ => (continuous_apply w).comp cB
  have l2 : Tendsto (fun k => vv R (ml c (s k : Measure (ℤ → Bool)) p)) (hyperfilter ℕ)
      (𝓝 (vv R (ml c ν p))) := by
    rw [(step hν').2]
    refine Tendsto.congr (fun k => (step (C.back hμ k)).2.symm) ?_
    exact (((cS.tendsto _).comp l1).inv₀ (step hν').1.ne').smul ((cB.tendsto _).comp l1)
  funext w
  have d := ((tendsto_pi_nhds.1 l2) w).sub ((tendsto_pi_nhds.1 l1) w)
  have z : Tendsto (fun k => vv R (ml c (s k : Measure (ℤ → Bool)) p) w-
      vv R (s k : Measure (ℤ → Bool)) w) (hyperfilter ℕ) (𝓝 0) := by
    refine Tendsto.mono_left ?_ Nat.hyperfilter_le_atTop
    rw [Metric.tendsto_atTop]
    intro ε ε0
    obtain ⟨J,hJ⟩ := C.close hs (h R hR) (half_pos ε0)
    refine ⟨J,fun k hk => ?_⟩
    have b2 := C.back hμ 1
    rw [one_mul] at b2
    have q := hJ k hk _ b2 _ hμ w
    have e : ml c (ml c μ p) (k*p) = ml c (ml c μ (k*p)) p := by
      have a1 := C.ml_add μ 1 (k*p)
      rw [one_mul] at a1
      rw [← a1,← C.ml_add,add_comm]
    rw [e] at q
    rw [Real.dist_eq,sub_zero]
    exact q.trans_lt (half_lt_self ε0)
  exact sub_eq_zero.1 (tendsto_nhds_unique d z)

lemma Cyc.sym_succ (C : Cyc c p) {i : ℕ} (h : DZ.Sym (c.1 i).1) : ∃ q, DZ.Sym (c.1 (q+1)).1 :=
  ⟨i+p-1,by rwa [show i+p-1+1 = i+p by have := C.pos; omega,C.per]⟩

/-- **Theorem 4(a).** On a cycle with a free step exactly one periodic family of laws satisfies
μ_{i+1} = 𝓛_i μ_i. -/
theorem four_a (C : Cyc c p) (free : ∃ i, DZ.Sym (c.1 i).1) :
    ∃! ζ : ℕ → Measure (ℤ → Bool), (∀ i, ζ i ∈ DZ.Law (c.1 i).1) ∧
      (∀ i, ζ (i+1) = DZ.lift (c.1 (i+1)) (ζ i)) ∧ ∀ i, ζ (i+p) = ζ i := by
  obtain ⟨i,hi⟩ := free
  obtain ⟨q,hs⟩ := C.sym_succ hi
  obtain ⟨ν,hν,e⟩ := C.fixed hs
  refine ⟨ml c ν,⟨ml_mem C.min hν,fun _ => rfl,fun i => ?_⟩,fun ζ ⟨h1,h2,h3⟩ => ?_⟩
  · have := C.ml_add ν 1 i
    rw [one_mul,e] at this
    rw [add_comm,this]
  · have z (i : ℕ) : ζ i = ml c (ζ 0) i := by
      induction i with
      | zero => rfl
      | succ i ih => rw [h2,ih]; rfl
    have f : ml c (ζ 0) p = ζ 0 := by rw [← z,← h3 0,zero_add]
    have o : ζ 0 = ν := C.only hs (h1 0).1 hν.1 (fun k => ⟨_,h1 0,C.fix_iter f k⟩)
      (fun k => ⟨_,hν,C.fix_iter e k⟩)
    funext i
    rw [z,o]

end Kol.Ll
#print axioms Kol.Ll.four_a
