import HdFour
import CpRule

/-!
# measures/history-density, Theorem 4 (b): one sign function for almost every row

If 𝔟 = 0, then almost every ergodic component of ν has a measurable function f with values in two letters that
changes at every step. `global_lock`: one measurable function does this for ν-almost every row.
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology
open FL
open FG hiding Q
open TT hiding rs
open scoped ENNReal

/-- If 𝔟 = 0, almost every component has a function that changes at every step. -/
lemma comp_lock (hb : bal = 0) : ∀ᵐ ω ∂nu, Cob (Kp ω) neg := by
  have hn : ¬ Ergodic (zsh 1) nu := fun h => by rw [bal_one h] at hb; exact one_ne_zero hb
  have N : Nice fun η => fA false η+fA true η := (nice_A false).add (nice_A true)
  have b := bal_free hn
  rw [hb] at b
  have pos : 0 ≤ᵐ[nu] fun ω => fA false (Kp ω)+fA true (Kp ω) := by
    filter_upwards [kp_good,no_type0 hn] with ω g t
    show (0:ℝ) ≤ fA false (Kp ω)+fA true (Kp ω)
    rw [free_val g t]; split_ifs <;> norm_num
  have z := (integral_eq_zero_iff_of_nonneg_ae pos N.int).1 b.symm
  filter_upwards [kp_good,no_type0 hn,z] with ω g t z
  have z : fA false (Kp ω)+fA true (Kp ω) = 0 := z
  rw [free_val g t] at z
  by_contra no
  rw [ite_eq_right no] at z
  exact one_ne_zero z

/-- The orbit under the twist, from the other sign. -/
lemma tw_flip (y : ℤ → Bool) (s : Bool) (k : ℕ) :
    (Tw neg)^[k] (y,!s) = (((Tw neg)^[k] (y,s)).1,!((Tw neg)^[k] (y,s)).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    simp [Tw,neg]

lemma sg_not (b : Bool) : FL.sg (!b) = -FL.sg b := by cases b <;> simp [FL.sg]

lemma avg_flip (A : Set (ℤ → Bool)) (n : ℕ) (y : ℤ → Bool) :
    birkhoffAverage ℝ (Tw neg) (tst A) n (y,true) = -av neg A n y := by
  have h := fun k => tw_flip y false k
  simp only [Bool.not_false] at h
  simp only [av,birkhoffAverage,birkhoffSum,h,tst,sg_not,neg_mul,Finset.sum_neg_distrib,smul_neg]

/-- The twisted averages change their sign at every step. -/
lemma av_step (A : Set (ℤ → Bool)) {y : ℤ → Bool} {l : ℝ} (h : Tendsto (fun n => av neg A n y) atTop (𝓝 l)) :
    Tendsto (fun n => av neg A n (zsh 1 y)) atTop (𝓝 (-l)) := by
  have b : Bornology.IsBounded (range (tst A)) := by
    refine (Metric.isBounded_closedBall (x := (0:ℝ)) (r := 1)).subset ?_
    rintro _ ⟨p,rfl⟩
    rw [mem_closedBall_zero_iff]; exact tst_le A p
  have t := tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ b (Tw neg) (y,true)
  have e : Tw neg (y,true) = (zsh 1 y,false) := by simp [Tw,neg]
  rw [e] at t
  have q := t.add h.neg
  rw [zero_add] at q
  refine q.congr fun n => ?_
  rw [avg_flip]
  show av neg A n (zsh 1 y)- -av neg A n y+ -av neg A n y = _
  ring

/-- The twisted averages converge for almost every row. -/
lemma av_lim : ∀ᵐ y ∂nu, ∀ A ∈ Alg, ∃ l, Tendsto (fun n => av neg A n y) atTop (𝓝 l) := by
  refine (ae_ball_iff alg_count).2 fun A hA => ?_
  have mA := alg_meas hA
  have hi : Integrable (tst A) (nu.prod coin) :=
    .of_bound (measurable_tst mA).aestronglyMeasurable 1 (.of_forall (tst_le A))
  have b := birk (tw_mp measurable_neg nu_mem.2.1) (measurable_tst mA) hi
  have m : Measurable (Tw neg) := ((measurable_zsh 1).comp measurable_fst).prodMk
      (meas_xor (measurable_neg.comp measurable_fst) measurable_snd)
  have b' : ∀ᵐ p ∂(nu.prod coin), ∃ l, Tendsto (fun n => birkhoffAverage ℝ (Tw neg) (tst A) n p) atTop (𝓝 l) :=
    b.mono fun p h => ⟨_,h⟩
  have c := (null_iff (measurableSet_exists_tendsto
    fun n => measurable_birkhoffAverage m (measurable_tst mA) n).compl).1 b'
  exact c.mono fun y a => not_not.1 (a false)

/-- **One function for ν-almost every row.** -/
theorem global_lock (hb : bal = 0) : Cob nu neg := by
  obtain ⟨e,he⟩ := alg_count.exists_eq_range ⟨_,isSetAlgebra_generateSetAlgebra.empty_mem⟩
  let H : ℕ → (ℤ → Bool) → ℝ := fun i y => limsup (fun n => av neg (e i) n y) atTop
  have eA (i : ℕ) : e i ∈ Alg := by rw [he]; exact mem_range_self i
  have mH (i : ℕ) : Measurable (H i) := .limsup fun n => measurable_av measurable_neg (alg_meas (eA i)) n
  have D : ∀ᵐ y ∂nu, y ∈ Dc neg := by
    refine Dk.ae_comp (p := fun y => y ∈ Dc neg) (measurableSet_Dc measurable_neg) ?_
    filter_upwards [kp_good,comp_lock hb] with ω g c
    have : IsProbabilityMeasure (Kp ω) := g.1.1
    exact dc_one g.2 c
  classical
  let P : Set (ℤ → Bool) := ⋃ i, {y | H i y < 0} ∩ ⋂ j ∈ Finset.range i, {y | H j y = 0}
  have mP : MeasurableSet P := .iUnion fun i => (measurableSet_lt (mH i) measurable_const).inter
    (Finset.measurableSet_biInter _ fun j _ => mH j (measurableSet_singleton 0))
  refine ⟨fun y => decide (y ∈ P),measurable_to_bool (by
    have : (fun y => decide (y ∈ P)) ⁻¹' {true} = P := by ext y; simp
    rw [this]; exact mP),?_⟩
  filter_upwards [D,av_lim] with y d l
  have r (i : ℕ) : H i (zsh 1 y) = -H i y := by
    obtain ⟨a,h⟩ := l _ (eA i)
    show limsup _ _ = -limsup _ _
    rw [h.limsup_eq,(av_step _ h).limsup_eq]
  have ex : ∃ i, H i y ≠ 0 := by
    obtain ⟨A,hA,n⟩ := mem_iUnion₂.1 d
    obtain ⟨i,rfl⟩ : A ∈ range e := by rwa [he] at hA
    refine ⟨i,fun z => n ?_⟩
    obtain ⟨a,h⟩ := l _ (eA i)
    have : a = 0 := h.limsup_eq.symm.trans z
    rwa [this] at h
  have mem (x : ℤ → Bool) : x ∈ P ↔ ∃ i, H i x < 0 ∧ ∀ j < i, H j x = 0 := by
    simp only [P,mem_iUnion,mem_inter_iff,Set.mem_ofPred_eq,mem_iInter,Finset.mem_range]
  have key : (zsh 1 y ∈ P) ↔ ¬ y ∈ P := by
    rw [mem,mem]
    simp only [r,neg_lt_zero,neg_eq_zero]
    have n0 := Nat.find_spec ex
    have n1 : ∀ j < Nat.find ex, H j y = 0 := fun j hj => not_not.1 (Nat.find_min ex hj)
    constructor
    · rintro ⟨i,p,q⟩ ⟨i',p',q'⟩
      rcases lt_trichotomy i i' with c | rfl | c
      · exact p.ne' (q' i c)
      · exact lt_asymm p p'
      · exact p'.ne (q i' c)
    · intro no
      refine ⟨Nat.find ex,lt_of_not_ge fun c => no ⟨Nat.find ex,lt_of_le_of_ne c n0,n1⟩,n1⟩
  show decide _ = (true ^^ decide _)
  by_cases c : y ∈ P <;> simp [c,key]
end Kol.Hd
