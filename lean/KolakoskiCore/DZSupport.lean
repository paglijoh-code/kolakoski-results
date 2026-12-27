import KolakoskiCore.DZWitness

/-!
# dekking-zero-one §10.8: the last clause of Theorem 15

If `λ₊ > 3/2`, there are Palm-fixed laws of every mean `t ∈ (3/2, λ₊)` with full support on `X`,
with countably many ergodic components, and mutually absolutely continuous (`theorem15_support`).
The past of the chain is given by iterated fair expansions.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

/-- A countable mixture of ergodic laws of `MX`. -/
def CErg (μ : Measure (ℤ → Bool)) : Prop := ∃ (ι : Type) (_ : Countable ι) (c : ι → ℝ≥0∞)
  (η : ι → Measure (ℤ → Bool)), (∀ i, η i ∈ MX ∧ Ergodic (zsh 1) (η i)) ∧
    μ = Measure.sum fun i => c i • η i

lemma CErg.of_erg {μ : Measure (ℤ → Bool)} (h : μ ∈ MX) (he : Ergodic (zsh 1) μ) : CErg μ := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => μ, fun _ => ⟨h, he⟩, Measure.ext fun S hS => ?_⟩
  rw [Measure.sum_apply _ hS]; simp

lemma CErg.sum {κ : Type} [Countable κ] {μ : κ → Measure (ℤ → Bool)} (h : ∀ k, CErg (μ k))
    (a : κ → ℝ≥0∞) : CErg (Measure.sum fun k => a k • μ k) := by
  choose ι hι c η h1 h2 using h
  refine ⟨Σ k, ι k, inferInstance, fun p => a p.1 * c p.1 p.2, fun p => η p.1 p.2,
    fun p => h1 _ _, Measure.ext fun S hS => ?_⟩
  rw [Measure.sum_apply _ hS, Measure.sum_apply _ hS,
    ENNReal.tsum_sigma (f := fun k i => ((a k * c k i) • η k i) S)]
  refine tsum_congr fun k => ?_
  rw [smul_apply, smul_eq_mul, h2 k, Measure.sum_apply _ hS, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun i => by simp only [smul_apply, smul_eq_mul, mul_assoc]

lemma CErg.smul {μ : Measure (ℤ → Bool)} (h : CErg μ) (a : ℝ≥0∞) : CErg (a • μ) := by
  have := CErg.sum (κ := Unit) (fun _ => h) fun _ => a
  convert this using 1
  refine Measure.ext fun S hS => ?_
  rw [Measure.sum_apply _ hS]; simp

/-- The fair expansion of `Δ̂η` is `(η + η̄) / η(Bs)`, before normalising. -/
lemma ext0_palm {η : Measure (ℤ → Bool)} (hη : η ∈ MX) :
    ext0 (Palm η) = (η Bs)⁻¹ • (η + η.map cpl) := by
  have hpr := MX.prob hη
  refine Measure.ext fun S hS => ?_
  have hc := measurable_cpl' hS
  have h1 := measurable_zsh 1
  rw [ext0_apply hS, Palm_apply _ (measurable_lf _ hS), Palm_apply _ (measurable_lf _ hS),
    Palm_apply _ ((measurable_lg _ hS).inter (measurableSet_Lt _)),
    Palm_apply _ ((measurable_lg _ hS).inter (measurableSet_Lt _)), smul_apply, add_apply,
    Measure.map_apply measurable_cpl' hS, smul_eq_mul, ← mul_add, ← mul_add, ← mul_add]
  congr 1
  -- the two lifts of `Dz x` are `x` and its complement
  have lft : ∀ x ∈ Xs, x ∈ Bs → ∀ c, lf c (Dz x) = if x 0 = c then x else cpl x := fun x hx hB c => by
    have h0 := mem_Bs_iff.1 hB
    split_ifs with h
    · exact lf_Dz ⟨hx, h0, h⟩
    · have : c = !(x 0) := by cases c <;> cases hh : x 0 <;> simp_all
      rw [this, ← lf_not (Dz_mem_Xs hx h0), lf_Dz ⟨hx, h0, rfl⟩]
  have two : ∀ (A T : Set (ℤ → Bool)), MeasurableSet A → MeasurableSet T → A ⊆ Bs →
      η {x | x ∈ A ∧ (if x 0 = false then x else cpl x) ∈ T} +
        η {x | x ∈ A ∧ (if x 0 = true then x else cpl x) ∈ T} = η (A ∩ T) + η (A ∩ cpl ⁻¹' T) := by
    intro A T hA hT _
    have hL := measurableSet_Lt false
    have hcT := measurable_cpl' hT
    rw [← measure_inter_add_sdiff (A ∩ T) hL, ← measure_inter_add_sdiff (A ∩ cpl ⁻¹' T) hL]
    have e1 : {x | x ∈ A ∧ (if x 0 = false then x else cpl x) ∈ T} =
        ((A ∩ T) ∩ Lt false) ∪ ((A ∩ cpl ⁻¹' T) \ Lt false) := by
      ext x; by_cases h : x 0 = false <;> simp [Lt, h]
    have e2 : {x | x ∈ A ∧ (if x 0 = true then x else cpl x) ∈ T} =
        ((A ∩ cpl ⁻¹' T) ∩ Lt false) ∪ ((A ∩ T) \ Lt false) := by
      ext x; cases h : x 0 <;> simp [Lt, h]
    rw [e1, e2, measure_union (Set.disjoint_left.2 fun x (a : x ∈ _ ∩ Lt false) (b : x ∈ _ \ Lt false) => b.2 a.2)
        ((hA.inter hcT).diff hL),
      measure_union (Set.disjoint_left.2 fun x (a : x ∈ _ ∩ Lt false) (b : x ∈ _ \ Lt false) => b.2 a.2)
        ((hA.inter hT).diff hL)]
    ring
  have a1 : ∀ c, η (Bs ∩ Dz ⁻¹' (lf c ⁻¹' S)) =
      η {x | x ∈ Bs ∧ (if x 0 = c then x else cpl x) ∈ S} := fun c => by
    refine measure_congr ?_
    filter_upwards [ae_Xs hη] with x hx
    refine and_congr_right fun hB => ?_
    change lf c (Dz x) ∈ S ↔ _
    rw [lft x hx hB]
  set D : Set (ℤ → Bool) := Bs ∩ zsh 1 ⁻¹' Bsᶜ with hD
  have hDm : MeasurableSet D := measurableSet_Bs.inter (h1 measurableSet_Bs.compl)
  have dz : ∀ x ∈ Xs, x ∈ Bs → (Dz x 0 = true ↔ zsh 1 x ∈ Bsᶜ) := fun x hx hB => by
    have h0 := mem_Bs_iff.1 hB
    have hN := noTri_of_mem_Xs hx
    have e := rs_succ_eq hN h0 0
    have r1 := isRS_rs hN h0 1
    rw [mem_compl_iff, mem_Bs_iff, isRS_zsh]
    norm_num [rs_zero] at e ⊢
    constructor
    · intro h h2
      rw [h] at e
      have := rs_lt_succ (x := x) hN h0
      obtain ⟨k, hk⟩ := exists_rs_eq hN h0 h2
      have s := strictMono_rs hN h0
      have k1 : (0 : ℤ) < k := s.lt_iff_lt.1 (by rw [rs_zero, ← hk]; norm_num)
      have k2 : k < 1 := s.lt_iff_lt.1 (by rw [← hk, e]; simp [val])
      omega
    · intro h
      by_contra h2
      rw [Bool.not_eq_true] at h2
      rw [h2] at e
      simp only [val] at e
      norm_num at e
      rw [e] at r1; exact h r1
  have a2 : ∀ c, η (Bs ∩ Dz ⁻¹' (lg c ⁻¹' S ∩ Lt true)) =
      η {x | x ∈ D ∧ (if x 0 = c then x else cpl x) ∈ zsh 1 ⁻¹' S} := fun c => by
    refine measure_congr ?_
    filter_upwards [ae_Xs hη] with x hx
    change (x ∈ Bs ∧ zsh 1 (lf c (Dz x)) ∈ S ∧ Dz x 0 = true) ↔ (x ∈ Bs ∧ zsh 1 x ∈ Bsᶜ) ∧ zsh 1 _ ∈ S
    rw [and_assoc]
    refine and_congr_right fun hB => ?_
    rw [lft x hx hB, dz x hx hB, and_comm]
  have a3 : ∀ T, MeasurableSet T → η (D ∩ zsh 1 ⁻¹' T) = η (Bsᶜ ∩ T) := fun T hT => by
    rw [← hη.2.1.measure_preimage (measurableSet_Bs.compl.inter hT).nullMeasurableSet]
    refine measure_congr ?_
    filter_upwards [ae_Xs hη] with x hx
    change ((x ∈ Bs ∧ zsh 1 x ∈ Bsᶜ) ∧ zsh 1 x ∈ T) ↔ (zsh 1 x ∈ Bsᶜ ∧ zsh 1 x ∈ T)
    refine and_congr_left fun _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    by_contra hB
    have hN := noTri_of_mem_Xs hx (-1)
    simp only [Bs, mem_compl_iff, Set.mem_ofPred_eq, not_not, zsh] at h hB
    norm_num at h hN hB
    exact hN hB h
  rw [a1, a1, a2, a2, two _ _ measurableSet_Bs hS subset_rfl, two _ _ hDm (h1 hS) inter_subset_left,
    a3 S hS, show cpl ⁻¹' (zsh 1 ⁻¹' S) = zsh 1 ⁻¹' (cpl ⁻¹' S) from rfl, a3 _ hc,
    ← measure_inter_add_sdiff S measurableSet_Bs, ← measure_inter_add_sdiff (cpl ⁻¹' S) measurableSet_Bs,
    Set.sdiff_eq, Set.sdiff_eq, inter_comm Bs, inter_comm Bs, inter_comm Bsᶜ, inter_comm Bsᶜ]
  ring

lemma ext0_sum {ι : Type} [Countable ι] (c : ι → ℝ≥0∞) (η : ι → Measure (ℤ → Bool)) :
    ext0 (Measure.sum fun i => c i • η i) = Measure.sum fun i => c i • ext0 (η i) := by
  refine Measure.ext fun S hS => ?_
  have hm : ∀ b, MeasurableSet (lg b ⁻¹' S ∩ Lt true) := fun b =>
    (measurable_lg b hS).inter (measurableSet_Lt _)
  rw [ext0_apply hS, Measure.sum_apply _ hS, Measure.sum_apply _ (measurable_lf _ hS),
    Measure.sum_apply _ (measurable_lf _ hS), Measure.sum_apply _ (hm _), Measure.sum_apply _ (hm _),
    ← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine tsum_congr fun i => ?_
  simp only [smul_apply, smul_eq_mul]
  rw [ext0_apply hS]; ring

/-- The fair expansion of a countable mixture of ergodic laws is one. -/
lemma CErg.ext {ν : Measure (ℤ → Bool)} (h : CErg ν) : CErg (FG.ext ν) := by
  obtain ⟨ι, hι, c, η, h1, rfl⟩ := h
  rw [FG.ext, ext0_sum]
  refine (CErg.sum (fun i => ?_) c).smul _
  obtain ⟨ζ, h2, h3, h4⟩ := exists_ergodic_lift (h1 i).1 (h1 i).2
  rw [← h4, ext0_palm h2]
  refine CErg.smul ⟨Bool, inferInstance, fun _ => 1, fun b => cond b ζ (ζ.map cpl), fun b => ?_,
    Measure.ext fun S hS => ?_⟩ _
  · cases b
    · exact ⟨cpl_MX h2, TZ.cpl_ergodic h3⟩
    · exact ⟨h2, h3⟩
  · rw [Measure.sum_apply _ hS]; simp

/-- Every `n`-fold expansion of a `2` has positive probability in the `n`-th fair expansion. -/
lemma ext_word_pos {x : Measure (ℤ → Bool)} (hx : x ∈ MX) (ts : List Bool) :
    FG.ext^[ts.length] x ∈ MX ∧
      FG.ext^[ts.length] x {z | wd z 0 (W true ts).length = W true ts} ≠ 0 := by
  induction ts using List.reverseRecOn with
  | nil =>
    refine ⟨hx, fun h => ?_⟩
    have h2 := (mb_bounds hx).1
    have h1 : freq x = 0 := by
      have h3 : x {z | z 0 = true} = 0 := by
        refine measure_mono_null (fun z hz => ?_) h
        have hz : z 0 = true := hz
        change wd z 0 1 = [true]
        simp [wd, hz]
      rw [freq, measureReal_def, h3]; rfl
    rw [mb, h1] at h2; norm_num at h2
  | append_singleton ts c ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [List.length_append, List.length_singleton, Function.iterate_succ_apply']
    set ν := FG.ext^[ts.length] x
    refine ⟨ext_mem h1, fun h => h2 ?_⟩
    have hW : W true (ts ++ [c]) = E c (W true ts) := Wf_snoc _ _ _
    rw [hW] at h
    set u := W true ts
    have hS : MeasurableSet {z : ℤ → Bool | wd z 0 (E c u).length = E c u} :=
      (isClopen_wd 0 _ (· = E c u)).isOpen.measurableSet
    rw [FG.ext, smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero] at h
    have h3 := h.resolve_left (ext0_univ h1).2
    rw [ext0_apply hS, add_eq_zero, add_eq_zero] at h3
    have h4 : ν (lf c ⁻¹' {z | wd z 0 (E c u).length = E c u}) = 0 := by
      cases c
      · exact h3.1.1
      · exact h3.1.2
    refine measure_mono_null (t := (lf c ⁻¹' {z | wd z 0 (E c u).length = E c u}) ∪ Xsᶜ) ?_
      (measure_union_null h4 h1.2.2)
    intro y hy
    by_cases hX : y ∈ Xs
    · refine .inl ?_
      obtain ⟨q1, q2, q3⟩ := lf_mem hX c
      have e := wd_rs (noTri_of_mem_Xs q1) q2 u.length
      rw [q3, Dz_lf hX, show wd y 0 u.length = u from hy] at e
      have e2 := congrArg List.length e
      rw [length_wd] at e2
      change wd (lf c y) 0 _ = _
      rw [← e2, e]
    · exact .inr hX

/-- **Theorem 15, last clause.** If `λ₊ > 3/2`, there are Palm-fixed laws `m t` of mean `t` for all
`t ∈ (3/2, λ₊)`, positive on every open set that meets `X`, each a countable mixture of ergodic laws,
and mutually absolutely continuous. -/
theorem theorem15_support (_ : 3 / 2 < lamP) : ∃ m : ℝ → Measure (ℤ → Bool),
    ∀ t ∈ Ioo (3 / 2) lamP, m t ∈ MX ∧ Palm (m t) = m t ∧ mb (m t) = t ∧
      (∀ U, IsOpen U → (U ∩ Xs).Nonempty → m t U ≠ 0) ∧ CErg (m t) ∧
      ∀ s ∈ Ioo (3 / 2) lamP, m t ≪ m s := by
  obtain ⟨μ, hμ, hf, hm⟩ := theorem11a.2.1
  obtain ⟨x, h1, h2, h3⟩ := forward hμ hf
  have hL : ∀ ν, ν ∈ MX → FG.ext ν ∈ MX ∧ Palm (FG.ext ν) = ν ∧ mb (FG.ext ν) ≤ 3 / 2 :=
    fun ν hν => ⟨ext_mem hν, Palm_ext hν, (mb_symm (ext_mem hν) (ext_cpl hν)).le⟩
  have key : ∀ t, t ∈ Ioo (3 / 2) lamP → ∃ m ∈ MX, Palm m = m ∧ mb m = t ∧ ∃ (Z : ℝ≥0∞) (w : ℤ → ℝ),
      Z ≠ 0 ∧ (∀ j, 0 < w j) ∧ m = Z • Measure.sum fun j => ENNReal.ofReal (w j) • twoS FG.ext x j :=
    fun t ht => by
      have h0 : 0 < t := by linarith [ht.1]
      obtain ⟨hc, w, hw, hs⟩ := twoS_chain (p := fun ν => ν ∈ MX) hL (fun _ h' => h') h1 ht.1
        (h3 t h0.le (by rw [hm]; exact ht.2))
      obtain ⟨m, a1, a2, a3, Z, a4, -, a5⟩ := chain_law h0 hc hw hs
      exact ⟨m, a1, a2, a3, Z, w, a4, hw.pos h0 hc, a5⟩
  choose! m a1 a2 a3 Z w a4 a5 a6 using key
  have nul : ∀ t ∈ Ioo (3 / 2) lamP, ∀ S, MeasurableSet S →
      (m t S = 0 ↔ ∀ j, twoS FG.ext x j S = 0) := fun t ht S hS => by
    rw [a6 t ht, smul_apply, smul_eq_mul, Measure.sum_apply _ hS, mul_eq_zero,
      or_iff_right (a4 t ht), tsum_eq_zero_iff]
    refine forall_congr' fun j => ?_
    rw [smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right (ENNReal.ofReal_pos.2 (a5 t ht j)).ne']
  refine ⟨m, fun t ht => ⟨a1 t ht, a2 t ht, a3 t ht, fun U hU hne h0 => ?_, ?_, fun s hs => ?_⟩⟩
  · obtain ⟨z, hz, hzX⟩ := hne
    obtain ⟨M, hM⟩ := exists_cylinder (hU.mem_nhds hz)
    obtain ⟨h₀, H⟩ := in_tile_two (mem_Lg_Xs.1 (wd_mem_Lg hzX (-M) (2 * M)))
    obtain ⟨ts, b1, p, q, b2⟩ := H (h₀ + 1) (by omega)
    obtain ⟨c1, c2⟩ := ext_word_pos h1 ts
    refine c2 ?_
    have b3 := (nul t ht U hU.measurableSet).1 h0 (Int.negSucc h₀)
    change FG.ext^[h₀ + 1] x U = 0 at b3
    rw [← b1] at b3
    rw [← (mp_zsh c1 (p.length + M)).measure_preimage hU.measurableSet.nullMeasurableSet] at b3
    refine measure_mono_null (fun y (hy : wd y 0 _ = _) => ?_) b3
    refine hM (wd_ext fun k hk1 hk2 => ?_)
    rw [← b2] at hy
    have e := congrArg (fun l : List Bool => l[p.length + (k + M).toNat]?) hy
    simp only [List.length_append, length_wd] at e
    rw [getElem?_wd _ _ (by omega), List.append_assoc, List.getElem?_append_right (by omega),
      List.getElem?_append_left (by rw [length_wd]; omega), Nat.add_sub_cancel_left,
      getElem?_wd _ _ (by omega)] at e
    have e := Option.some.inj e
    rw [zsh, ← show (-(M : ℤ) + ((k + M).toNat : ℤ)) = k by omega, ← e]
    congr 1; omega
  · rw [a6 t ht]
    refine (CErg.sum (fun j => ?_) _).smul _
    rcases j with n | n
    · refine CErg.of_erg (MX.iterate_palm h1 n) ?_
      change Ergodic (zsh 1) (Palm^[n] x)
      induction n with
      | zero => exact h2
      | succ n ih => rw [Function.iterate_succ_apply']; exact TZ.palm_ergodic (MX.iterate_palm h1 n) ih
    · change CErg (FG.ext^[n + 1] x)
      induction n + 1 with
      | zero => exact .of_erg h1 h2
      | succ n ih => rw [Function.iterate_succ_apply']; exact ih.ext
  · refine Measure.AbsolutelyContinuous.mk fun S hS h => ?_
    exact (nul t ht S hS).2 ((nul s hs S hS).1 h)

end Ray
end DZ
end Kol
