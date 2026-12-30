import MtStep

/-!
# structure/matched-counts, §3: formula (6) and Lemma 4

`Qm la et g v m` is 2^m Σ λ[vx]η[g(vx)], summed over the strings x of m bits; so R_m is the case of
the empty string v.
-/

namespace Kol.Mt
open List hiding cons
open Set MeasureTheory Filter Topology
open Kol.Dk (Sw Sw_ofFn Sw_congr Sw_mono Sw_add Sw_mul Sw_nonneg Sw_end Sw_one Sw_snoc)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s : Ω → List Bool → Bool} {b : ℕ}

/-- 2^m Σ λ[vx]η[g(vx)] over the strings x of m bits. -/
noncomputable def Qm (la et : List Bool → ℝ) (g : List Bool → Bool) (v : List Bool) (m : ℕ) : ℝ :=
  2^m*Sw m fun x => la (v++x)*et (ap g (v++x))

/-- λ[v0]-λ[v1]. -/
def dl (la : List Bool → ℝ) (v : List Bool) : ℝ := la (v++[false])-la (v++[true])

/-- The mass of v is the sum of the masses of its children, for |v| < n. -/
def Add (n : ℕ) (la : List Bool → ℝ) : Prop :=
  ∀ v : List Bool, v.length < n → la (v++[false])+la (v++[true]) = la v

/-- The coefficient of a sign in the step from m to m+1. -/
noncomputable def cf (la et : List Bool → ℝ) (g : List Bool → Bool) (v : List Bool) (m : ℕ)
    (x : List Bool) : ℝ := 2^m*(dl la (v++x)*dl et (ap g (v++x)))

lemma Qm_zero (la et : List Bool → ℝ) (g : List Bool → Bool) (v : List Bool) :
    Qm la et g v 0 = la v*et (ap g v) := by simp [Qm,Sw]

/-- The two children of a pair. -/
lemma pair_step {n : ℕ} {la et : List Bool → ℝ} (hl : Add n la) (he : Add n et)
    (g : List Bool → Bool) {w : List Bool} (hw : w.length < n) :
    2*(la (w++[true])*et (ap g (w++[true]))+la (w++[false])*et (ap g (w++[false]))) =
      la w*et (ap g w)+dl la w*dl et (ap g w)*ei (g w) := by
  have a := hl w hw
  have b := he (ap g w) (by simpa using hw)
  rw [ap_snoc,ap_snoc,← a,← b,dl,dl]
  cases g w <;> simp [ei] <;> ring

/-- **(6)**. -/
theorem Qm_succ {n : ℕ} {la et : List Bool → ℝ} (hl : Add n la) (he : Add n et)
    (g : List Bool → Bool) (v : List Bool) (m : ℕ) (h : v.length+m < n) :
    Qm la et g v (m+1) = Qm la et g v m+
      ∑ i : Fin m → Bool, cf la et g v m (List.ofFn i)*ei (g (v++List.ofFn i)) := by
  have e : Sw m (fun x => cf la et g v m x*ei (g (v++x))) =
      ∑ i : Fin m → Bool, cf la et g v m (List.ofFn i)*ei (g (v++List.ofFn i)) := Sw_ofFn _ _
  rw [← e,Qm,Qm,Sw_end,← Sw_add,← Sw_mul,← Sw_mul,← Sw_add]
  refine Sw_congr _ fun x hx => ?_
  have := pair_step hl he g (w := v++x) (by rw [List.length_append,hx]; exact h)
  rw [← List.append_assoc,← List.append_assoc,cf,pow_succ]
  linear_combination 2^m*this

omit [MeasurableSpace Ω] in
lemma Dp_ap (v : List Bool) : Dp s v.length fun ω => ap (s ω) v := fun ω ω' q => by
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [q _ (by rw [List.length_take]; omega)]
omit [MeasurableSpace Ω] in
lemma Dp_ap' {v : List Bool} {j : ℕ} (h : v.length ≤ j) (F : List Bool → ℝ) :
    Dp s j fun ω => F (ap (s ω) v) := ((Dp_ap v).mono h).comp F
omit [MeasurableSpace Ω] in
lemma Dp_Qm (la et : List Bool → ℝ) (v : List Bool) (m : ℕ) :
    Dp s (v.length+m) fun ω => Qm la et (s ω) v m := fun ω ω' q => by
  show 2^m*_ = 2^m*_
  congr 1
  exact Sw_congr _ fun x hx => congrArg (_ * ·) (Dp_ap' (by simp [hx]) et ω ω' q)
omit [MeasurableSpace Ω] in
lemma Dp_cf (la et : List Bool → ℝ) (v : List Bool) {m : ℕ} {x : List Bool} (hx : x.length = m) :
    Dp s (v.length+m) fun ω => cf la et (s ω) v m x :=
  Dp_ap' (by simp [hx]) fun w => 2^m*(dl la (v++x)*dl et w)

/-- g(v) is uniform on the strings of its length. -/
theorem uniform (h : Sgn b μ s) (v : List Bool) (F : List Bool → ℝ) :
    ∫ ω, F (ap (s ω) v) ∂μ = Sw v.length F/2^v.length := by
  induction v using List.reverseRecOn generalizing F with
  | nil => simp [ap_nil,Sw]
  | append_singleton v i ih =>
    have e : ∀ ω, F (ap (s ω) (v++[i])) =
        (F (ap (s ω) v++[true])+F (ap (s ω) v++[false]))/2+
        (ei i*(F (ap (s ω) v++[false])-F (ap (s ω) v++[true]))/2)*ei (s ω v) := fun ω => by
      rw [ap_snoc]; cases i <;> cases s ω v <;> simp [ei] <;> ring
    simp_rw [e]
    have d1 : Dp s (v.length+1) fun ω => (F (ap (s ω) v++[true])+F (ap (s ω) v++[false]))/2 :=
      Dp_ap' (Nat.le_succ _) fun w => (F (w++[true])+F (w++[false]))/2
    have d2 : Dp s v.length fun ω => ei i*(F (ap (s ω) v++[false])-F (ap (s ω) v++[true]))/2 :=
      Dp_ap' le_rfl fun w => ei i*(F (w++[false])-F (w++[true]))/2
    rw [integral_add (d1.int h) (((d2.mono (Nat.le_succ _)).comp₂ (Dp_ei v) (· * ·)).int h),
      mean_zero h v d2,ih fun w => (F (w++[true])+F (w++[false]))/2,add_zero,List.length_append,
      List.length_singleton,Sw_end,← Sw_add]
    have : (Sw v.length fun w => (F (w++[true])+F (w++[false]))/2) =
        1/2*Sw v.length fun w => F (w++[true])+F (w++[false]) := by
      rw [← Sw_mul]; exact Sw_congr _ fun w _ => by ring
    rw [this,pow_succ]; field_simp

lemma ofFn_inj (v : List Bool) (m : ℕ) :
    Function.Injective fun i : Fin m → Bool => v++List.ofFn i := fun _ _ h =>
  List.ofFn_injective (List.append_cancel_left h)

lemma abs_dl {n : ℕ} {la : List Bool → ℝ} (h : Add n la) (h0 : ∀ v, 0 ≤ la v) {v : List Bool}
    (hv : v.length < n) : dl la v^2 ≤ la v^2 := by
  have := h v hv
  rw [dl,← this]
  nlinarith [h0 (v++[false]),h0 (v++[true]),mul_nonneg (h0 (v++[false])) (h0 (v++[true]))]

lemma Add.total {n : ℕ} {la : List Bool → ℝ} (h : Add n la) : ∀ j ≤ n, Sw j la = la []
  | 0,_ => rfl
  | j+1,hj => by
    rw [Sw_end,← Sw_add,← h.total j (by omega)]
    exact Sw_congr _ fun v hv => by rw [add_comm]; exact h v (by omega)

/-- **Lemma 4**. -/
theorem lemma_four (h : Sgn b μ s) {n : ℕ} {la et : List Bool → ℝ} (hl : Add n la) (he : Add n et)
    (l0 : ∀ v, 0 ≤ la v) (e0 : ∀ v, 0 ≤ et v) (l1 : la [] = 1) (e1 : et [] = 1) {M M' : ℕ → ℝ}
    (hM : ∀ v : List Bool, v.length < n → la v ≤ M v.length)
    (hM' : ∀ v : List Bool, v.length < n → et v ≤ M' v.length) (k : ℕ) :
    ∀ m, k ≤ m → m ≤ n → ∫ ω, (Qm la et (s ω) [] m-Qm la et (s ω) [] k)^2 ∂μ ≤
      2^b*∑ j ∈ Finset.Ico k m, 2^j*(M j*M' j) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _; simp
  | succ m hm ih =>
    intro hmn
    have ih := ih (by omega)
    set D : Ω → ℝ := fun ω => ∑ i : Fin m → Bool,
      cf la et (s ω) [] m (List.ofFn i)*ei (s ω ([]++List.ofFn i)) with hD
    set A : Ω → ℝ := fun ω => Qm la et (s ω) [] m-Qm la et (s ω) [] k with hA
    have dA : Dp s m A := by
      have a := Dp_Qm (s := s) la et [] m
      have c := (Dp_Qm (s := s) la et [] k).mono (show ([]:List Bool).length+k ≤ [].length+m by omega)
      have := a.comp₂ c (· - ·)
      simpa using this
    have L : ∀ i : Fin m → Bool, ([]++List.ofFn i).length = m := fun i => by simp
    have dc : ∀ i : Fin m → Bool, Dp s m fun ω => cf la et (s ω) [] m (List.ofFn i) := fun i => by
      have := Dp_cf (s := s) la et [] (m := m) (x := List.ofFn i) (by simp)
      simpa using this
    have dD : Dp s (m+1) D := Dp.sum _ fun i _ => ((dc i).mono (Nat.le_succ m)).comp₂
      (by have := Dp_ei (s := s) ([]++List.ofFn i); rwa [L] at this) (· * ·)
    have e : ∀ ω, (Qm la et (s ω) [] (m+1)-Qm la et (s ω) [] k)^2 = A ω^2+2*(A ω*D ω)+1*D ω^2 :=
      fun ω => by
        rw [Qm_succ hl he (s ω) [] m (by simpa using hmn)]
        show (_+D ω-_)^2 = _
        rw [hA]; ring
    simp_rw [e]
    have i1 : Integrable (fun ω => A ω^2) μ := (dA.comp (·^2)).int h
    have i2 : Integrable (fun ω => 2*(A ω*D ω)) μ :=
      ((dA.mono (Nat.le_succ m)).comp₂ dD fun x y => 2*(x*y)).int h
    have i3 : Integrable (fun ω => 1*D ω^2) μ := (dD.comp fun x => 1*x^2).int h
    have z : ∫ ω, 2*(A ω*D ω) ∂μ = 0 := by
      rw [integral_const_mul,lin_zero h L dc dA,mul_zero]
    have i12 : Integrable (fun ω => A ω^2+2*(A ω*D ω)) μ := i1.add i2
    rw [integral_add i12 i3,integral_add i1 i2,z,add_zero,Finset.sum_Ico_succ_top hm,mul_add]
    refine add_le_add ih ((quad h (ofFn_inj [] m) L dc (Dp.const 1) fun _ => zero_le_one).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    simp_rw [one_mul]
    -- the mean of the squares
    have q : ∀ (ω : Ω) (i : Fin m → Bool), cf la et (s ω) [] m (List.ofFn i)^2 ≤
        (4^m*la (List.ofFn i)^2)*et (ap (s ω) (List.ofFn i))^2 := fun ω i => by
      have a := abs_dl hl l0 (v := List.ofFn i) (by simp; omega)
      have c := abs_dl he e0 (v := ap (s ω) (List.ofFn i)) (by simp; omega)
      rw [cf,List.nil_append,mul_pow,mul_pow,← pow_mul,mul_comm m 2,pow_mul,mul_assoc]
      norm_num only
      exact mul_le_mul_of_nonneg_left (mul_le_mul a c (sq_nonneg _) (sq_nonneg _)) (by positivity)
    have de : ∀ i : Fin m → Bool, Dp s m fun ω =>
        (4^m*la (List.ofFn i)^2)*et (ap (s ω) (List.ofFn i))^2 := fun i =>
      Dp_ap' (by simp) fun w => (4^m*la (List.ofFn i)^2)*et w^2
    have sq_le : ∀ {f : List Bool → ℝ} {N : ℕ → ℝ}, Add n f → (∀ v, 0 ≤ f v) → f [] = 1 →
        (∀ v : List Bool, v.length < n → f v ≤ N v.length) →
        Sw m (fun v => f v^2) ≤ N m := fun {f N} a c d q => by
      calc _ ≤ Sw m fun v => N m*f v := Sw_mono _ fun v hv => by
            have := q v (by omega); rw [hv] at this; nlinarith [c v]
        _ = N m := by rw [Sw_mul,a.total m (by omega),d,mul_one]
    have n0 : ∀ {f : List Bool → ℝ}, 0 ≤ Sw m fun v => f v^2 := Sw_nonneg (fun _ => sq_nonneg _) m
    calc _ ≤ ∫ ω, ∑ i : Fin m → Bool,
          (4^m*la (List.ofFn i)^2)*et (ap (s ω) (List.ofFn i))^2 ∂μ :=
          integral_mono ((Dp.sum _ fun i _ => (dc i).comp (·^2)).int h)
            ((Dp.sum _ fun i _ => de i).int h) fun ω => Finset.sum_le_sum fun i _ => q ω i
      _ = ∑ i : Fin m → Bool, (4^m*la (List.ofFn i)^2)*(Sw m (fun w => et w^2)/2^m) := by
          rw [integral_finsetSum _ fun i _ => (de i).int h]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul]
          have := uniform h (List.ofFn i) fun w => et w^2
          rw [List.length_ofFn] at this
          rw [this]
      _ = 2^m*(Sw m (fun w => la w^2)*Sw m fun w => et w^2) := by
          rw [← Finset.sum_mul,← Finset.mul_sum,← Sw_ofFn m fun w => la w^2,
            show (4:ℝ)^m = 2^m*2^m by rw [← mul_pow]; norm_num]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (sq_le hl l0 l1 hM) (sq_le he e0 e1 hM') n0
          (n0.trans (sq_le hl l0 l1 hM))) (by positivity)

#print axioms uniform
#print axioms lemma_four
end Kol.Mt
