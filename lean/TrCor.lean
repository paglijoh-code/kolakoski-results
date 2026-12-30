import TrConf
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! first-conflict, Corollary 5. -/
namespace Kol.Tr
open List Function Filter Topology Kol.Hist Kol.Fr MeasureTheory
variable {i j n s x y : ℕ} {u v w : ℕ × ℕ}

/-- (i): every column has upper density 0. -/
def Ci : Prop := ∀ y, Tendsto (fun X : ℕ => (hit {y} X:ℝ)/X) atTop (𝓝 0)
/-- (ii): no piece except K₂ at cut 1 has a proper descendant of its own type. -/
def Cii : Prop := ∀ i, ∀ u ∈ row i, u ≠ root → ∀ k ≥ 1, ∀ v ∈ desc k u, ty u ≠ ty v
/-- (iv): along some sequence the column of a uniform cut 1 ≤ x ≤ X has a limit law (weak convergence)
with an atomless part. -/
def Civ : Prop := ∃ (X : ℕ → ℕ) (μ ν : Measure (ℕ → Bool)), Tendsto X atTop atTop ∧
  IsProbabilityMeasure μ ∧ (∀ f : (ℕ → Bool) → ℝ, Continuous f →
    Tendsto (fun i => (∑ x ∈ Finset.Icc 1 (X i), f (Col x))/X i) atTop (𝓝 (∫ z, f z ∂μ))) ∧
  ν ≤ μ ∧ (∀ z, ν {z} = 0) ∧ ν ≠ 0

lemma not_Ci {y : ℕ → Bool} {s : ℕ} (hs : 1 ≤ s) (h : ∃ᶠ X : ℕ in atTop, (X:ℝ)/(2*s) ≤ hit {y} X) :
    ¬ Ci := fun c => by
  have s0 : (0:ℝ) < s := by exact_mod_cast hs
  have e := (c y).eventually_lt_const (show (0:ℝ) < 1/(2*s) by positivity)
  obtain ⟨X,a,b,d⟩ := (h.and_eventually (e.and (eventually_ge_atTop 1))).exists
  have X0 : (0:ℝ) < X := by exact_mod_cast d
  rw [div_lt_iff₀ X0] at b
  have : 1/(2*(s:ℝ))*X = X/(2*s) := by ring
  linarith

/-- (iii) implies (i). -/
theorem three_one (h : DC) : Ci := fun y => by
  classical
  have b : ∀ X, hit {y} X ≤ 1 := fun X => Finset.card_le_one.2 fun a ha b hb =>
    h a b ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
  refine squeeze_zero (fun X => by positivity) (fun X => ?_) tendsto_one_div_atTop_nhds_zero_nat
  exact div_le_div_of_nonneg_right (by exact_mod_cast b X) (Nat.cast_nonneg _)

/-- (iii) implies (ii). -/
theorem three_two (h : DC) : Cii := fun _ _ hu ne _ hk _ hv e =>
  (lower_right hu ne hv hk).ne (h _ _ (congrArg Prod.snd e))

/-- A finite set of columns that carries almost all cuts carries almost all of the limit law. -/
lemma limit_share {X : ℕ → ℕ} {μ : Measure (ℕ → Bool)} [IsProbabilityMeasure μ] (hX : Tendsto X atTop atTop)
    (hf : ∀ f : (ℕ → Bool) → ℝ, Continuous f →
      Tendsto (fun i => (∑ x ∈ Finset.Icc 1 (X i), f (Col x))/X i) atTop (𝓝 (∫ z, f z ∂μ)))
    {S : Set (ℕ → Bool)} (hS : S.Finite) {ε : ℝ} (h : ∀ᶠ X : ℕ in atTop, (1-ε)*X ≤ hit S X) :
    1-ε ≤ μ.real S := by
  classical
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨O,SO,oO,hO⟩ := S.exists_isOpen_lt_add (μ := μ) (measure_ne_top μ S)
    (ENNReal.ofReal_pos.2 hδ).ne'
  obtain ⟨U,cU,SU,UO⟩ := exists_clopen_of_closed_subset_open hS.isClosed oO SO
  have mU : μ.real U ≤ μ.real S+δ := by
    have a := (measure_mono UO).trans hO.le
    have b := ENNReal.toReal_mono (by finiteness) a
    rwa [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_ofReal hδ.le] at b
  have t := hf (U.indicator fun _ => 1) (continuous_const.indicator (by
    intro a ha; rw [cU.frontier_eq] at ha; exact ha.elim))
  rw [integral_indicator_const _ cU.isOpen.measurableSet,smul_eq_mul,mul_one] at t
  refine le_trans (ge_of_tendsto t ?_) mU
  filter_upwards [hX.eventually h,hX.eventually (eventually_ge_atTop 1)] with i a b
  have X0 : (0:ℝ) < X i := by exact_mod_cast b
  rw [le_div_iff₀ X0]
  refine a.trans ?_
  unfold hit
  rw [Finset.card_filter,Nat.cast_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases c : Col x ∈ S
  · simp [c,SU c]
  · by_cases c' : Col x ∈ U <;> simp [c,c']

lemma not_Civ (h : ∀ ε : ℝ, 0 < ε → ∃ S : Set (ℕ → Bool), S.Finite ∧ ∀ᶠ X : ℕ in atTop, (1-ε)*X ≤ hit S X) :
    ¬ Civ := by
  rintro ⟨X,μ,ν,hX,pm,hf,le,na,n0⟩
  have fin : IsFiniteMeasure ν := isFiniteMeasure_of_le μ le
  have : NullSingletonClass ν := ⟨na⟩
  have p : 0 < ν.real Set.univ := by
    rw [Measure.real,ENNReal.toReal_pos_iff]
    exact ⟨pos_iff_ne_zero.2 fun e => n0 (Measure.measure_univ_eq_zero.1 e),by finiteness⟩
  obtain ⟨S,hS,g⟩ := h (ν.real Set.univ/2) (by linarith)
  have a := limit_share hX hf hS g
  have b : ν Sᶜ = ν Set.univ := by
    have := measure_add_measure_compl (μ := ν) hS.measurableSet
    rwa [hS.measure_zero,zero_add] at this
  have c : ν.real Set.univ ≤ μ.real Sᶜ := by
    rw [Measure.real,← b]; exact ENNReal.toReal_mono (by finiteness) (le _)
  have e := measureReal_add_measureReal_compl (μ := μ) hS.measurableSet
  rw [probReal_univ] at e
  linarith

/-- first-conflict, Corollary 5: each of (i)–(iv) gives density 1/2. -/
theorem conflict_five (hs : Summable Dl) (h : Ci ∨ Cii ∨ DC ∨ Civ) : Mean 0 := by
  by_contra hd
  have one : ¬ Ci := by
    obtain ⟨y,s,hs,g⟩ := conflict_four_a hs hd
    exact not_Ci hs g
  rcases h with h | h | h | h
  · exact one h
  · obtain ⟨⟨T,fin,hT⟩,g⟩ := conflict_four_b hs hd
    obtain ⟨i,k,u,v,x1,x2,x3,x4,-,x5⟩ := g T fin hT
    exact h i u x1 x2 k x4 v x3 x5
  · exact one (three_one h)
  · obtain ⟨m,-,h1,h2⟩ := six_density hs
    exact not_Civ (fun ε hε => columns' (six_types hs h1 fun e => hd (e ▸ h2)) hε) h

/-- first-conflict, after Corollary 5: each of (i)–(iv) implies that K is not morphic. -/
theorem five_not_morphic (h : Ci ∨ Cii ∨ DC ∨ Civ) : ¬ PL.Morphic k := by
  classical
  intro m
  have fin : (Set.range Col).Finite := Mor.columns_iff.1 m
  have all : ∀ X, hit (Set.range Col) X = X := fun X => by
    unfold hit
    rw [Finset.filter_true_of_mem fun x _ => ⟨x,rfl⟩,Nat.card_Icc,Nat.add_sub_cancel]
  have one : ¬ Ci := by
    obtain ⟨y,s,hs,g⟩ := one_column fin (Eventually.of_forall fun X : ℕ => by
      rw [all]; have := Nat.cast_nonneg (α := ℝ) X; linarith).frequently
    exact not_Ci hs g
  rcases h with h | h | h | h
  · exact one h
  · -- follow the first children from the second piece of row 1
    have ne : ∀ v, Pc v → ∃ w, w ∈ kids v := fun v hv => by
      obtain ⟨w,hw,-⟩ := kids_cover (v := v) (s := P v.1) le_rfl (RO.P_lt_iff.2 hv.lt)
      exact ⟨w,hw⟩
    choose! g hg using ne
    let f : ℕ → ℕ × ℕ := fun t => g^[t] (2,3)
    have st : (2,3) ∈ row 1 := by decide
    have f0 : ∀ t, f t ∈ row (1+t) := fun t => by
      induction t with
      | zero => exact st
      | succ t ih =>
        change g^[t+1] (2,3) ∈ _
        rw [iterate_succ_apply']
        exact Finset.mem_biUnion.2 ⟨_,ih,hg _ (row_pc ih)⟩
    have f1 : ∀ a t, f (a+t) ∈ desc t (f a) := fun a t => by
      induction t with
      | zero => exact Finset.mem_singleton_self _
      | succ t ih =>
        change g^[a+t+1] (2,3) ∈ _
        rw [iterate_succ_apply']
        exact Finset.mem_biUnion.2 ⟨_,ih,hg _ (row_pc (f0 (a+t)))⟩
    have f2 : ∀ t, f t ≠ root := fun t e => by
      have a := f1 0 t
      rw [Nat.zero_add] at a
      have b := (desc_pc (row_pc st) a).2.1
      have c := iter_big (le_refl 2) t
      rw [e] at b
      change P^[t] 2 ≤ 1 at b
      omega
    have ft : (Set.range fun t => ty (f t)).Finite :=
      (words.finite_toSet.prod fin).subset (by
        rintro _ ⟨t,rfl⟩; exact ⟨word_mem (row_pc (f0 t)),⟨_,rfl⟩⟩)
    have : Finite (Set.range fun t => ty (f t)) := ft
    obtain ⟨a,b,ab,e⟩ := Finite.exists_ne_map_eq_of_infinite
      fun t => (⟨ty (f t),t,rfl⟩ : Set.range fun t => ty (f t))
    have e := congrArg Subtype.val e
    dsimp only at e
    rcases lt_or_gt_of_ne ab with l | l
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_lt l
      exact h _ _ (f0 a) (f2 a) (t+1) (by omega) _ (f1 a (t+1)) e
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_lt l
      exact h _ _ (f0 b) (f2 b) (t+1) (by omega) _ (f1 b (t+1)) e.symm
  · exact one (three_one h)
  · refine not_Civ (fun ε hε => ⟨_,fin,Eventually.of_forall fun X => ?_⟩) h
    rw [all]; have := mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) X); linarith

end Kol.Tr
