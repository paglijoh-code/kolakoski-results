import LlErg

/-! limit-laws, input (A8): a linearly recurrent subshift of X carries exactly one law, and so does
every member of a cycle without free step. Two occurrences of a word of length n are at least
n/C − 1 apart, since otherwise the subshift had a periodic point. -/
namespace Kol.Ll
open List Set MeasureTheory Filter Topology Kol.TT Kol.TZ Kol.FG Kol.DZ
open Kol.OM (MinSub Lg wd_mem_Lg)
open Kol.DZ.Ray (Law_MX)
open SymbolicDynamics (TwoSided.segCylinder TwoSided.measurableSet_segCylinder
  TwoSided.mem_segCylinder TwoSided.le_of_forall_segCylinder_le)

variable {Y : Sh BX} {c : Hi BX} {p : ℕ} {μ ν : Measure (ℤ → Bool)}

lemma infix_at {u : List Bool} {x : ℤ → Bool} {a : ℤ} {N : ℕ} (h : u <:+: wd x a N) :
    ∃ s : ℕ, s+u.length ≤ N ∧ wd x (a+s) u.length = u := by
  obtain ⟨A,B,e⟩ := h
  have l := congrArg List.length e
  simp only [length_append,length_wd] at l
  refine ⟨A.length,by omega,?_⟩
  rw [← l,wd_add,wd_add] at e
  exact (append_inj (append_inj e (by simp)).1 (by simp)).2.symm

/-- The visits to S before time N cover Y. -/
lemma one_le_visits (hμ : μ ∈ DZ.Law Y.1) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) {N : ℕ}
    (h : ∀ x ∈ Y.1, ∃ j < N, zsh (j : ℤ) x ∈ S) : 1 ≤ N*μ.real S := by
  have := hμ.1
  have full : μ.real Y.1 = 1 := by
    rw [measureReal_def,(prob_compl_eq_zero_iff Y.2.closed.measurableSet).1 hμ.2.2]; rfl
  have sub : Y.1 ⊆ ⋃ j ∈ Finset.range N, zsh (j : ℤ) ⁻¹' S := fun x hx => by
    obtain ⟨j,hj,m⟩ := h x hx
    exact mem_iUnion₂.2 ⟨j,Finset.mem_range.2 hj,m⟩
  rw [← full]
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans_eq ?_)
  rw [Finset.sum_congr rfl fun (j : ℕ) _ =>
    (mp_zsh (Law_MX hμ) (j : ℤ)).measureReal_preimage hS.nullMeasurableSet]
  simp

/-- Visits to S that are far apart are disjoint events. -/
lemma visits_le_one (hμ : μ ∈ DZ.Law Y.1) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) {m : ℕ}
    (h : ∀ x ∈ Y.1, ∀ i j : ℕ, i < j → j < m → zsh (i : ℤ) x ∈ S → zsh (j : ℤ) x ∉ S) :
    m*μ.real S ≤ 1 := by
  have := hμ.1
  have mY := Y.2.closed.measurableSet
  have e (j : ℕ) : μ.real (zsh (j : ℤ) ⁻¹' S ∩ Y.1) = μ.real S := by
    rw [← (mp_zsh (Law_MX hμ) (j : ℤ)).measureReal_preimage hS.nullMeasurableSet]
    exact congrArg ENNReal.toReal (measure_inter_conull hμ.2.2)
  have d : PairwiseDisjoint (Finset.range m : Set ℕ) fun j : ℕ => zsh (j : ℤ) ⁻¹' S ∩ Y.1 := by
    intro i hi j hj ne
    have hi := Finset.mem_range.1 hi
    have hj := Finset.mem_range.1 hj
    refine Set.disjoint_left.2 fun x a b => ?_
    rcases lt_or_gt_of_ne ne with l | l
    · exact h x a.2 i j l hj a.1 b.1
    · exact h x a.2 j i l hi b.1 a.1
  have s := measureReal_biUnion_finset (μ := μ) d fun j _ => ((measurable_zsh _) hS).inter mY
  rw [Finset.sum_congr rfl fun j _ => e j] at s
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at s
  rw [← s]
  exact measureReal_le_one

/-- Close returns of a long word make every point periodic. -/
lemma far {C : ℕ} (H : ∀ l : ℕ, 1 ≤ l → ∀ w ∈ Lg Y.1, w.length = C*l → ∀ u ∈ Lg Y.1,
      u.length = l → u <:+: w) {m n g : ℕ} (le : C*m ≤ n) (g0 : 0 < g) (gm : g < m) {y : ℤ → Bool}
    (hy : y ∈ Y.1) (a : ℤ) (e : ∀ i : ℕ, i < n → y (a+i) = y (a+i+g)) : False := by
  refine SH.no_periodic g y (Y.2.sub hy) g0 (funext fun k => ?_)
  obtain ⟨s,hs,q⟩ := infix_at (H m (by omega) _ (wd_mem_Lg hy a (C*m)) (length_wd _ _ _) _
    (wd_mem_Lg hy k m) (length_wd _ _ _))
  rw [length_wd] at hs q
  have f := congrFun (List.ofFn_inj.1 (show List.ofFn _ = List.ofFn _ from q))
  have f0 := f ⟨0,by omega⟩
  have f1 := f ⟨g,gm⟩
  simp only [Nat.cast_zero,add_zero] at f0 f1
  rw [zsh_apply,← f1,← f0]
  exact (e s (by omega)).symm

/-- Two laws on a linearly recurrent subshift are comparable. -/
theorem compare (h : LR Y.1) : ∃ K : ℕ, ∀ μ ∈ DZ.Law Y.1, ∀ ν ∈ DZ.Law Y.1,
    ν ≤ (K : ENNReal) • μ := by
  obtain ⟨C,C1,H⟩ := h
  refine ⟨2*C^2,fun μ hμ ν hν => ?_⟩
  have := hμ.1
  have := hν.1
  have : IsFiniteMeasure (((2*C^2 : ℕ) : ENNReal) • μ) :=
    Measure.smul_finite μ (ENNReal.natCast_ne_top _)
  refine TwoSided.le_of_forall_segCylinder_le fun a n w => ?_
  set S := TwoSided.segCylinder a w
  have mS : MeasurableSet S := TwoSided.measurableSet_segCylinder a w
  have goal : ν.real S ≤ 2*C^2*μ.real S := by
    have cR : (1 : ℝ) ≤ C := by exact_mod_cast C1
    by_cases em : ∃ z ∈ Y.1, z ∈ S
    swap
    · have : ν S = 0 := measure_mono_null (t := Y.1ᶜ) (fun z a b => em ⟨z,b,a⟩) hν.2.2
      rw [measureReal_def,this]
      positivity
    obtain ⟨z,hz,zS⟩ := em
    have zS := TwoSided.mem_segCylinder.1 zS
    rcases Nat.eq_zero_or_pos n with rfl | n1
    · have : S = univ := eq_univ_of_forall fun x => TwoSided.mem_segCylinder.2 fun i => i.elim0
      rw [this,probReal_univ,probReal_univ]
      nlinarith
    have low : (1 : ℝ) ≤ ((C*n : ℕ) : ℝ)*μ.real S := by
      refine one_le_visits hμ mS fun x hx => ?_
      obtain ⟨s,hs,q⟩ := infix_at (H n n1 _ (wd_mem_Lg hx a (C*n)) (length_wd _ _ _) _
        (wd_mem_Lg hz a n) (length_wd _ _ _))
      rw [length_wd] at hs q
      refine ⟨s,by omega,TwoSided.mem_segCylinder.2 fun i => ?_⟩
      have f := congrFun (List.ofFn_inj.1 (show List.ofFn _ = List.ofFn _ from q)) i
      rw [← zS i,← f,zsh_apply]
      congr 1; ring
    have m0 : 0 ≤ μ.real S := measureReal_nonneg
    push_cast at low
    rcases Nat.lt_or_ge n C with small | big
    · have nC : (n : ℝ) ≤ C := by exact_mod_cast small.le
      have : (C : ℝ)*n*μ.real S ≤ C*C*μ.real S := by gcongr
      have : ν.real S ≤ 1 := measureReal_le_one
      nlinarith [mul_nonneg (sq_nonneg (C : ℝ)) m0]
    · set m := n/C
      have m1 : 1 ≤ m := (Nat.one_le_div_iff (by omega)).2 big
      have le : C*m ≤ n := Nat.mul_div_le n C
      have lt : n < C*(m+1) := Nat.lt_mul_div_succ n (by omega)
      have up : (m : ℝ)*ν.real S ≤ 1 := by
        refine visits_le_one hν mS fun x hx i j ij jm hi hj => ?_
        have hi := TwoSided.mem_segCylinder.1 hi
        have hj := TwoSided.mem_segCylinder.1 hj
        refine far H le (g := j-i) (by omega) (by omega) hx (a+i) fun t ht => ?_
        have u := hi ⟨t,ht⟩
        have v := hj ⟨t,ht⟩
        rw [zsh_apply] at u v
        rw [Nat.cast_sub ij.le]
        refine Eq.trans ?_ ((u.trans v.symm).trans ?_) <;> congr 1 <;> push_cast <;> ring
      have mR : (1 : ℝ) ≤ m := by exact_mod_cast m1
      have nR : (n : ℝ) ≤ 2*C*m := by
        have : n ≤ 2*C*m := by nlinarith
        exact_mod_cast this
      have : (C : ℝ)*n*μ.real S ≤ C*(2*C*m)*μ.real S := by gcongr
      refine le_of_mul_le_mul_left (a := (m : ℝ)) ?_ (by linarith)
      nlinarith
  rw [smul_apply,smul_eq_mul,← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)),ENNReal.toReal_mul,
    ENNReal.toReal_natCast]
  push_cast
  exact goal

/-- **(A8)**, unique ergodicity: a linearly recurrent subshift of X has exactly one law. -/
theorem one_law (h : LR Y.1) : ∃! μ, μ ∈ DZ.Law Y.1 := by
  obtain ⟨K,hK⟩ := compare h
  obtain ⟨μ,hμ⟩ := nonempty_law Y
  have := hμ.1
  obtain ⟨ω,hω⟩ := (comp_er hμ).exists
  have all : ∀ ξ ∈ Er Y, ξ = cK μ ω := fun ξ hξ => by
    have := hξ.1.1
    have := hω.1.1
    exact hω.2.eq_of_absolutelyContinuous hξ.2.toMeasurePreserving
      ((Measure.absolutelyContinuous_of_le (hK _ hω.1 _ hξ.1)).trans
        Measure.smul_absolutelyContinuous)
  exact ⟨cK μ ω,hω.1,fun ν hν => only_law all hν⟩

/-- The members of a cycle without free step are linearly recurrent. -/
theorem Cyc.recurrent (C : Cyc c p) (lock : ∀ i, ¬ DZ.Sym (c.1 i).1) (i : ℕ) : LR (c.1 i).1 := by
  have : NeZero p := ⟨by have := C.pos; omega⟩
  have m (n : ℕ) : c.1 (n % p) = c.1 n := by
    conv_rhs => rw [← Nat.div_add_mod' n p]
    exact (C.per' _ _).symm
  have l := lr_of_no_free (p := p) (fun j => c.1 j.val) (fun j => by
    have e : (j+1).val = (j.val+1) % p := by
      rw [← ZMod.val_natCast]; congr 1; simp
    rw [e,m]
    exact c.2 _) (fun j => C.min _) (fun j => lock _) (i : ZMod p)
  rwa [ZMod.val_natCast,m] at l

/-- On every cycle: if one member has only finitely many ergodic laws, or if no step is free, then
every member has exactly one law. -/
theorem Cyc.one (C : Cyc c p) (h : (∃ i, DZ.Sym (c.1 i).1) → ∃ i, (Er (c.1 i)).Finite) (i : ℕ) :
    ∃! μ, μ ∈ DZ.Law (c.1 i).1 := by
  by_cases free : ∃ i, DZ.Sym (c.1 i).1
  · exact four_b C free (h free) i
  · exact one_law (C.recurrent (not_exists.1 free) i)

end Kol.Ll
#print axioms Kol.Ll.one_law
#print axioms Kol.Ll.Cyc.one
