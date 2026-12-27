import DkBack

/-! dekking-law, §7: inside one component the address of a site determines its letter in the limit.
A maximal inequality for the nested partitions into address cells, and the exponential tail that
allows Maker's theorem. -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool} {η : Law}

/-- Points with the address of `x` to depth `n`. -/
def Ac (n : ℕ) (x : ℤ → Bool) : Set (ℤ → Bool) := {y | addr n y = addr n x}
lemma meas_Ac (n : ℕ) (x : ℤ → Bool) : MeasurableSet (Ac n x) := measurableSet_addr n _
lemma addr_mono {m n : ℕ} (h : m ≤ n) (e : addr n y = addr n x) : addr m y = addr m x := by
  funext i
  exact congrFun e ⟨i,by omega⟩

lemma hasSum_real [IsFiniteMeasure η] {f : ℕ → Set (ℤ → Bool)} (d : Pairwise (Function.onFun Disjoint f))
    (m : ∀ n, MeasurableSet (f n)) : HasSum (fun n => η.real (f n)) (η.real (⋃ n, f n)) := by
  have e := measure_iUnion (μ := η) d m
  have s := ENNReal.hasSum_toReal (f := fun n => η (f n)) (by rw [← e]; exact measure_ne_top _ _)
  rwa [← ENNReal.tsum_toReal_eq fun n => measure_ne_top _ _,← e] at s

/-- Stopping at the first level where an inequality between two masses holds. -/
theorem stop_le [IsFiniteMeasure η] {A B : Set (ℤ → Bool)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {c : ℝ} {P : ∀ n, (Fin n → Fin 3) → Prop}
    (h : ∀ n z, P n z → η.real (A ∩ {x | addr n x = z}) ≤ c*η.real (B ∩ {x | addr n x = z})) :
    η.real (A ∩ {x | ∃ n, P n (addr n x)}) ≤ c*η.real (B ∩ {x | ∃ n, P n (addr n x)}) := by
  classical
  let F : ℕ → Set (ℤ → Bool) := fun n => {x | P n (addr n x) ∧ ∀ m < n, ¬ P m (addr m x)}
  have mP (n : ℕ) : MeasurableSet {x | P n (addr n x)} :=
    (measurable_addr n) (MeasurableSet.of_discrete (s := {z | P n z}))
  have mF (n : ℕ) : MeasurableSet (F n) := by
    have : F n = {x | P n (addr n x)} ∩ ⋂ m, ⋂ (_ : m < n), {x | P m (addr m x)}ᶜ := by
      ext x; simp [F]
    rw [this]
    exact (mP n).inter (.iInter fun m => .iInter fun _ => (mP m).compl)
  have dj : Pairwise (Function.onFun Disjoint F) := by
    intro m n hmn
    refine Set.disjoint_left.2 fun x a b => ?_
    rcases lt_or_gt_of_ne hmn with k | k
    · exact b.2 m k a.1
    · exact a.2 n k b.1
  have U : {x | ∃ n, P n (addr n x)} = ⋃ n, F n := by
    ext x; simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · intro k; exact ⟨Nat.find k,Nat.find_spec k,fun m hm => Nat.find_min k hm⟩
    · rintro ⟨n,k,_⟩; exact ⟨n,k⟩
  have one (n : ℕ) : η.real (A ∩ F n) ≤ c*η.real (B ∩ F n) := by
    rw [← sum_addr_inter (μ := η) n (A ∩ F n),← sum_addr_inter (μ := η) n (B ∩ F n),Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have q (C : Set (ℤ → Bool)) : ({x | addr n x = z} ∩ (C ∩ F n) = ∅) ∨
        ({x | addr n x = z} ∩ (C ∩ F n) = C ∩ {x | addr n x = z} ∧ P n z) := by
      by_cases e : ∃ y, addr n y = z ∧ y ∈ F n
      · obtain ⟨y,rfl,hy⟩ := e
        refine .inr ⟨?_,hy.1⟩
        ext w
        constructor
        · rintro ⟨a,b,_⟩; exact ⟨b,a⟩
        · rintro ⟨a,b⟩
          refine ⟨b,a,?_,fun m hm => ?_⟩
          · rw [show addr n w = addr n y from b]; exact hy.1
          · rw [addr_mono hm.le (show addr n w = addr n y from b)]; exact hy.2 m hm
      · refine .inl (eq_empty_of_forall_notMem fun w hw => e ⟨w,hw.1,hw.2.2⟩)
    rcases q A with a | a
    · rw [a,measureReal_empty]
      rcases q B with b | b
      · rw [b,measureReal_empty,mul_zero]
      · have := h n z b.2
        rw [b.1]; exact measureReal_nonneg.trans this
    · rcases q B with b | b
      · rw [b,measureReal_empty,mul_zero,a.1]
        have t := h n z a.2
        have e : B ∩ {x | addr n x = z} = ∅ ∨ F n ∩ {x | addr n x = z} = ∅ := by
          by_contra! g
          obtain ⟨⟨u,hu⟩,v,hv⟩ := g
          have : u ∈ {x | addr n x = z} ∩ (B ∩ F n) := by
            refine ⟨hu.2,hu.1,?_,fun m hm => ?_⟩
            · rw [show addr n u = z from hu.2]; exact a.2
            · rw [addr_mono hm.le (show addr n u = addr n v from hu.2.trans hv.2.symm)]
              exact hv.1.2 m hm
          rw [b] at this; exact this
        rcases e with e | e
        · rwa [e,measureReal_empty,mul_zero] at t
        · have : A ∩ {x | addr n x = z} = ∅ := by
            rw [← a.1]
            refine eq_empty_of_forall_notMem fun w hw => ?_
            have : w ∈ F n ∩ {x | addr n x = z} := ⟨hw.2.2,hw.1⟩
            rw [e] at this; exact this
          rw [this,measureReal_empty]
      · rw [a.1,b.1]; exact h n z a.2
  rw [U,inter_iUnion,inter_iUnion]
  have dA : Pairwise (Function.onFun Disjoint fun n => A ∩ F n) :=
    fun m n k => (dj k).mono inter_subset_right inter_subset_right
  have dB : Pairwise (Function.onFun Disjoint fun n => B ∩ F n) :=
    fun m n k => (dj k).mono inter_subset_right inter_subset_right
  have sA := hasSum_real (η := η) dA fun n => hA.inter (mF n)
  have sB := hasSum_real (η := η) dB fun n => hB.inter (mF n)
  exact hasSum_le one sA (sB.mul_left c)

/-- The share of the letter of `x` in its address cell. -/
noncomputable def sh (η : Law) (n : ℕ) (x : ℤ → Bool) : ℝ := η.real (at0 (x 0) ∩ Ac n x)/η.real (Ac n x)

lemma sh_nonneg (n : ℕ) (x : ℤ → Bool) : 0 ≤ sh η n x := div_nonneg measureReal_nonneg measureReal_nonneg
lemma sh_le [IsFiniteMeasure η] (n : ℕ) (x : ℤ → Bool) : sh η n x ≤ 1 :=
  div_le_one_of_le₀ (measureReal_mono inter_subset_right) measureReal_nonneg

lemma pos_cells [IsFiniteMeasure η] : ∀ᵐ x ∂η, ∀ n, 0 < η.real (at0 (x 0) ∩ Ac n x) := by
  refine ae_all_iff.2 fun n => ?_
  have : ∀ q : Bool × (Fin n → Fin 3), ∀ᵐ x ∂η, x ∈ cell n q.1 q.2 → 0 < η.real (cell n q.1 q.2) := by
    intro q
    by_cases h : η (cell n q.1 q.2) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x a b using absurd b a
    · exact .of_forall fun x _ => ENNReal.toReal_pos h (measure_ne_top _ _)
  filter_upwards [ae_all_iff.2 this] with x a
  exact a (x 0,addr n x) ⟨rfl,rfl⟩

/-- **The maximal inequality** for the share of the true letter. -/
theorem sh_small [IsProbabilityMeasure η] {s : ℝ} (hs : 0 ≤ s) : η.real {x | ∃ n, sh η n x < s} ≤ 2*s := by
  have k (b : Bool) : η.real (at0 b ∩ {x | ∃ n, η.real (at0 b ∩ {y | addr n y = addr n x})
      ≤ s*η.real (univ ∩ {y | addr n y = addr n x})}) ≤ s := by
    refine (stop_le (η := η) (A := at0 b) (B := univ) (c := s) (meas_at0 b) .univ
      (P := fun n z => η.real (at0 b ∩ {x | addr n x = z}) ≤ s*η.real (univ ∩ {x | addr n x = z}))
      fun n z h => h).trans ?_
    exact mul_le_of_le_one_right hs measureReal_le_one
  have sub : {x | ∃ n, sh η n x < s} ⊆
      (at0 false ∩ {x | ∃ n, η.real (at0 false ∩ {y | addr n y = addr n x})
        ≤ s*η.real (univ ∩ {y | addr n y = addr n x})}) ∪
      (at0 true ∩ {x | ∃ n, η.real (at0 true ∩ {y | addr n y = addr n x})
        ≤ s*η.real (univ ∩ {y | addr n y = addr n x})}) := by
    rintro x ⟨n,h⟩
    have key : η.real (at0 (x 0) ∩ {y | addr n y = addr n x}) ≤ s*η.real (univ ∩ {y | addr n y = addr n x}) := by
      rw [univ_inter]
      by_cases z : η.real {y | addr n y = addr n x} = 0
      · rw [z,mul_zero,← z]; exact measureReal_mono inter_subset_right
      · exact ((div_lt_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm z))).1 h).le
    cases e : x 0 with
    | false => rw [e] at key; exact .inl ⟨e,n,key⟩
    | true => rw [e] at key; exact .inr ⟨e,n,key⟩
  have := (measureReal_mono (μ := η) sub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have a := k false
  have b := k true
  linarith

end Kol.Dk
#print axioms Kol.Dk.sh_small
