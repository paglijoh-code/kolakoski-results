import DkShare
import KolakoskiCore.AddressDilation

/-! dekking-law, Theorem 7.1: the mass of an address cell inside the ergodic component. -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology ProbabilityTheory Finset
open Kol.OM (cpl)
variable {x y : ℤ → Bool} {η : Law}

/-- The mass of the address cell of `x` under η. -/
noncomputable def qq (η : Law) (n : ℕ) (x : ℤ → Bool) : ℝ := η.real (at0 (x 0) ∩ Ac n x)

lemma ac_real (n : ℕ) (x : ℤ → Bool) : η.real (Ac n x) = pm η n (addr n x) := rfl

lemma ac_succ (hη : η ∈ MX) (n : ℕ) (hx : x ∈ Xs) :
    η.real (Ac (n+1) x) = qq (Palm η) n (DD x)/mb (Palm η) := by
  rw [ac_real,addr_succ,pm_succ hη,qm_cons (MX.palm_mem hη)]
  rw [qq,(dig_spec hx).2,Ac,← pl_eq]; rfl

lemma qq_succ (hη : η ∈ MX) (n : ℕ) (hx : x ∈ Xs) (p : 0 < qq η (n+1) x) :
    -Real.log (qq η (n+1) x) = -Real.log (sh η (n+1) x)+Real.log (mb (Palm η))
      -Real.log (qq (Palm η) n (DD x)) := by
  have := MX.prob hη
  have u : 0 < η.real (Ac (n+1) x) := p.trans_le (measureReal_mono inter_subset_right (measure_ne_top _ _))
  have m : 0 < mb (Palm η) := by linarith [(mb_bounds (MX.palm_mem hη)).1]
  have q : 0 < qq (Palm η) n (DD x) := by
    rw [ac_succ hη n hx] at u; exact (div_pos_iff_of_pos_right m).1 u
  have e : sh η (n+1) x = qq η (n+1) x/(qq (Palm η) n (DD x)/mb (Palm η)) := by
    rw [← ac_succ hη n hx]; rfl
  rw [e,Real.log_div p.ne' (div_pos q m).ne',Real.log_div q.ne' m.ne']; ring

/-! ### Transfer along the derivative -/
lemma dd_ac (hη : η ∈ MX) : η.map DD ≪ Palm η := by
  have := MX.prob hη
  have := MX.prob (MX.palm_mem hη)
  refine Measure.AbsolutelyContinuous.mk fun s hs h => ?_
  have a := DD_le hη hs
  rw [(measureReal_eq_zero_iff).2 h,mul_zero] at a
  rw [Measure.map_apply measurable_DD hs]
  exact (measureReal_eq_zero_iff).1 (le_antisymm a measureReal_nonneg)
lemma dd_ae (hη : η ∈ MX) {p : (ℤ → Bool) → Prop} (h : ∀ᵐ y ∂Palm η, p y) : ∀ᵐ x ∂η, p (DD x) :=
  ae_of_ae_map measurable_DD.aemeasurable ((dd_ac hη).ae_le h)
lemma dd_iter (i : ℕ) : ∀ {η : Law}, η ∈ MX → ∀ {p : (ℤ → Bool) → Prop}, (∀ᵐ y ∂Palm^[i] η, p y) →
    ∀ᵐ x ∂η, p (DD^[i] x) := by
  induction i with
  | zero => intro η _ p h; exact h
  | succ i ih =>
    intro η hη p h
    exact dd_ae hη (p := fun y => p (DD^[i] y)) (ih (MX.palm_mem hη) h)

/-- What holds along the orbit of a typical site of a component. -/
def Good (x : ℤ → Bool) : Prop := ∀ i, DD^[i] x ∈ Xs ∧ Gd (Kp (DD^[i] x)) ∧
  Kp (DD^[i+1] x) = Palm (Kp (DD^[i] x)) ∧ ∀ n, 0 < qq (Kp (DD^[i] x)) n (DD^[i] x)

/-- **Lemma 7.3(a)** and positivity of all the cells, along the whole orbit. -/
theorem good_ae : ∀ᵐ ω ∂nu, ∀ᵐ x ∂Kp ω, Good x := by
  have a : ∀ i, ∀ᵐ ω ∂nu, ∀ᵐ y ∂Palm^[i] (Kp ω), Kp y = Palm^[i] (Kp ω) := fun i =>
    kp_iter (p := fun η => ∀ᵐ y ∂η, Kp y = η) kp_self i
  filter_upwards [ae_all_iff.2 a,kp_good] with ω a g
  have b : ∀ i, ∀ᵐ x ∂Kp ω, Kp (DD^[i] x) = Palm^[i] (Kp ω) := fun i =>
    dd_iter i g.1 (p := fun y => Kp y = Palm^[i] (Kp ω)) (a i)
  have c : ∀ i, ∀ᵐ x ∂Kp ω, DD^[i] x ∈ Xs := fun i => dd_iter i g.1 (ae_Xs (g.iter i).1)
  have d : ∀ i, ∀ᵐ x ∂Kp ω, ∀ n, 0 < qq (Palm^[i] (Kp ω)) n (DD^[i] x) := fun i => by
    have := MX.prob (g.iter i).1
    exact dd_iter i g.1 (p := fun y => ∀ n, 0 < qq (Palm^[i] (Kp ω)) n y) pos_cells
  filter_upwards [ae_all_iff.2 b,ae_all_iff.2 c,ae_all_iff.2 d] with x b c d i
  refine ⟨c i,?_,?_,?_⟩
  · rw [b i]; exact g.iter i
  · rw [b (i+1),b i,Function.iterate_succ_apply']
  · rw [b i]; exact d i

lemma Good.next (h : Good x) : Good (DD x) := fun i => h (i+1)

/-- The loss at level `j+1`. -/
noncomputable def ls (j : ℕ) (x : ℤ → Bool) : ℝ := -Real.log (sh (Kp x) (j+1) x)

/-- The mass of a cell is a product along the orbit. -/
theorem qq_sum (h : ℕ) : ∀ {x : ℤ → Bool}, Good x → -Real.log (qq (Kp x) h x) =
    (∑ i ∈ range h, ls (h-1-i) (DD^[i] x)+∑ i ∈ range h, Real.log (mk (DD^[i] (DD x))))
      -Real.log (qq (Kp (DD^[h] x)) 0 (DD^[h] x)) := by
  induction h with
  | zero => intro x _; simp
  | succ h ih =>
    intro x g
    have g0 : x ∈ Xs ∧ Gd (Kp x) ∧ Kp (DD x) = Palm (Kp x) ∧ ∀ n, 0 < qq (Kp x) n x := g 0
    rw [qq_succ g0.2.1.1 h g0.1 (g0.2.2.2 _),show Palm (Kp x) = Kp (DD x) from g0.2.2.1.symm,
      sub_eq_add_neg,ih g.next,sum_range_succ' _ h,sum_range_succ' _ h]
    have e : ∀ i ∈ range h, ls (h+1-1-(i+1)) (DD^[i+1] x) = ls (h-1-i) (DD^[i] (DD x)) := fun i _ => by
      rw [show h+1-1-(i+1) = h-1-i by omega]; rfl
    rw [sum_congr rfl e]
    change _ = (∑ i ∈ range h, ls (h-1-i) (DD^[i] (DD x))+ls h x+
      (∑ i ∈ range h, Real.log (mk (DD^[i] (DD (DD x))))+Real.log (mk (DD x))))
      -Real.log (qq (Kp (DD^[h] (DD x))) 0 (DD^[h] (DD x)))
    unfold ls mk; ring

lemma qq_zero (g : Gd η) (x : ℤ → Bool) : 1/3 ≤ qq η 0 x := by
  have := MX.prob g.1
  have b := mb_bounds g.1
  have f := freq_add g.1
  have m : mb η = 1+freq η := rfl
  have e : qq η 0 x = η.real {y | y 0 = x 0} := by
    unfold qq; congr 1; ext y
    exact ⟨fun h => h.1,fun h => ⟨h,Subsingleton.elim _ _⟩⟩
  rw [e]
  cases x 0 with
  | false => linarith
  | true => change 1/3 ≤ freq η; linarith

/-! ### Measurability -/
lemma meas_kp (E : Set (ℤ → Bool)) (hE : MeasurableSet E) : Measurable fun x => (Kp x).real E :=
  ((Measure.measurable_coe hE).comp measurable_Kp).ennreal_toReal

lemma meas_cells {F : Bool × (Fin n → Fin 3) → (ℤ → Bool) → ℝ} (h : ∀ q, Measurable (F q)) :
    Measurable fun x => F (x 0,addr n x) x := by
  have m : Measurable fun x : ℤ → Bool => (x 0,addr n x) :=
    (measurable_pi_apply (0:ℤ)).prodMk (measurable_addr n)
  have := (measurable_from_prod_countable_left (f := fun p : (ℤ → Bool) × (Bool × (Fin n → Fin 3)) => F p.2 p.1) h).comp
    (measurable_id.prodMk m)
  exact this
lemma measurable_qq (n : ℕ) : Measurable fun x => qq (Kp x) n x :=
  meas_cells (n := n) (F := fun q x => (Kp x).real (cell n q.1 q.2)) fun _ => meas_kp _ (meas_cell n _ _)
lemma measurable_sh (n : ℕ) : Measurable fun x => sh (Kp x) n x :=
  (measurable_qq n).div (meas_cells (n := n) (F := fun q x => (Kp x).real {y | addr n y = q.2})
    fun _ => meas_kp _ (measurableSet_addr n _))
lemma measurable_ls (j : ℕ) : Measurable (ls j) := (measurable_sh (j+1)).log.neg

end Kol.Dk
#print axioms Kol.Dk.qq_sum
#print axioms Kol.Dk.good_ae
