import KolakoskiCore.DZFairMeas

/-!
# `structure/two-decays`, §6: trees of masses

A string (a; y₀, y₁, …) is a sequence v of Booleans: v 0 = true means a = 2, and v (i+1) is the digit y_i.
`IsTree U F` is the notion of a tree of masses. `TL`, `TQ`, `tb`, `td`, `tp` are L_t, the mean under Q_t,
β_t, δ_t and p_t. `exists_masses` makes a probability from the conditional probabilities of the digits;
`int_step` integrates out the last digit.
-/
namespace Kol.Td
open MeasureTheory Finset
open Kol.DZ.Ray (Cy exw mem_Cy measurableSet_Cy exists_law exw_apply)

/-- f depends on the first n entries only. -/
def Loc (n : ℕ) (f : (ℕ → Bool) → ℝ) : Prop := ∀ v w, (∀ i < n, v i = w i) → f v = f w

/-- U is a tree of masses with the functions F_t. -/
structure IsTree (U : Measure (ℕ → Bool)) (F : ℕ → (ℕ → Bool) → ℝ) : Prop where
  prob : IsProbabilityMeasure U
  loc : ∀ t, Loc (t+1) (F t)
  zero : ∀ v, F 0 v = if v 0 then 1 else -1
  bound : ∀ t v, |F t v| ≤ 1
  sib : ∀ t v w, (∀ i < t+1, v i = w i) → v (t+1) ≠ w (t+1) → F (t+1) v = -F (t+1) w

/-- L_t. -/
noncomputable def TL (F : ℕ → (ℕ → Bool) → ℝ) : ℕ → (ℕ → Bool) → ℝ
  | 0 => fun _ => 1
  | t+1 => fun v => TL F t v*((3+F t v)/2)
/-- The mean of f under Q_t. -/
noncomputable def TQ (U : Measure (ℕ → Bool)) (F : ℕ → (ℕ → Bool) → ℝ) (t : ℕ) (f : (ℕ → Bool) → ℝ) : ℝ :=
  (∫ v, TL F t v*f v ∂U)/∫ v, TL F t v ∂U
/-- β_t. -/
noncomputable def tb (U : Measure (ℕ → Bool)) (F : ℕ → (ℕ → Bool) → ℝ) (t : ℕ) : ℝ := TQ U F t (F t)
/-- δ_t. -/
noncomputable def td (U : Measure (ℕ → Bool)) (F : ℕ → (ℕ → Bool) → ℝ) (t : ℕ) : ℝ :=
  TQ U F t fun v => |F t v-tb U F t|
/-- p_t: the sum of the squares of the masses of the strings with t digits. -/
noncomputable def tp (U : Measure (ℕ → Bool)) (t : ℕ) : ℝ := ∑ w : Fin (t+1) → Bool, (U.real (Cy (t+1) (exw w)))^2

variable {U : Measure (ℕ → Bool)} {F : ℕ → (ℕ → Bool) → ℝ} {f h : (ℕ → Bool) → ℝ} {n m : ℕ}

lemma Loc.mono (hf : Loc n f) (l : n ≤ m) : Loc m f := fun v w e => hf v w fun i hi => e i (hi.trans_le l)

lemma Loc.mul (hf : Loc n f) (hh : Loc n h) : Loc n fun v => f v*h v := fun v w e => by
  change f v*h v = f w*h w; rw [hf v w e,hh v w e]

lemma TL_loc (hF : ∀ t, Loc (t+1) (F t)) : ∀ t, Loc (t+1) (TL F t)
  | 0 => fun _ _ _ => rfl
  | t+1 => fun v w e => by
    change TL F t v*((3+F t v)/2) = TL F t w*((3+F t w)/2)
    rw [TL_loc hF t v w fun i hi => e i (by omega),hF t v w fun i hi => e i (by omega)]

/-- A function of n entries is a finite sum over cylinders. -/
lemma loc_eq (hf : Loc n f) (v : ℕ → Bool) :
    f v = ∑ w : Fin n → Bool, (Cy n (exw w)).indicator (fun _ => f (exw w)) v := by
  classical
  have key (w : Fin n → Bool) : v ∈ Cy n (exw w) ↔ w = fun i : Fin n => v i := by
    rw [mem_Cy]
    constructor
    · intro e; funext i; rw [← exw_apply w i]; exact (e i i.2).symm
    · rintro rfl i hi; exact (exw_apply (fun i : Fin n => v i) ⟨i,hi⟩).symm
  rw [sum_eq_single fun i : Fin n => v i]
  · rw [Set.indicator_of_mem ((key _).2 rfl)]
    exact hf _ _ fun i hi => (exw_apply (fun i : Fin n => v i) ⟨i,hi⟩).symm
  · intro w _ hw; exact Set.indicator_of_notMem (fun h => hw ((key w).1 h)) _
  · exact fun h => absurd (mem_univ _) h

lemma loc_int [IsFiniteMeasure U] (hf : Loc n f) : Integrable f U := by
  rw [show f = fun v => ∑ w : Fin n → Bool, (Cy n (exw w)).indicator (fun _ => f (exw w)) v from
    funext (loc_eq hf)]
  exact integrable_finsetSum _ fun w _ => (integrable_const _).indicator (measurableSet_Cy _ _)

lemma int_loc [IsFiniteMeasure U] (hf : Loc n f) :
    ∫ v, f v ∂U = ∑ w : Fin n → Bool, U.real (Cy n (exw w))*f (exw w) := by
  rw [show f = fun v => ∑ w : Fin n → Bool, (Cy n (exw w)).indicator (fun _ => f (exw w)) v from
    funext (loc_eq hf),integral_finsetSum _ fun w _ => (integrable_const _).indicator (measurableSet_Cy _ _)]
  refine sum_congr rfl fun w _ => ?_
  rw [integral_indicator_const _ (measurableSet_Cy _ _),smul_eq_mul]
  exact congrArg (U.real (Cy n (exw w))*·) (loc_eq hf (exw w))

/-- (3.1) for a tree. -/
theorem tree_step (h : IsTree U F) (t : ℕ) (f : (ℕ → Bool) → ℝ) :
    TQ U F (t+1) f = TQ U F t (fun v => (3+F t v)*f v)/(3+tb U F t) := by
  have := h.prob
  have p (t : ℕ) (v : ℕ → Bool) : 1 ≤ TL F t v := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      have := abs_le.1 (h.bound t v)
      exact one_le_mul_of_one_le_of_one_le ih (by linarith [this.1])
  have i1 (t : ℕ) : Integrable (TL F t) U := loc_int (TL_loc h.loc t)
  have p0 : 0 < ∫ v, TL F t v ∂U := by
    have := integral_mono (integrable_const (1:ℝ)) (i1 t) (p t)
    rw [integral_const,probReal_univ,one_smul] at this
    linarith
  have i2 : Integrable (fun v => TL F t v*F t v) U := loc_int ((TL_loc h.loc t).mul (h.loc t))
  have e1 : ∫ v, TL F (t+1) v ∂U = (3*(∫ v, TL F t v ∂U)+∫ v, TL F t v*F t v ∂U)/2 := by
    rw [← integral_const_mul,← integral_add ((i1 t).const_mul 3) i2,← integral_div]
    exact integral_congr_ae (.of_forall fun v => by simp only [TL]; ring)
  have e2 : ∫ v, TL F (t+1) v*f v ∂U = (∫ v, TL F t v*((3+F t v)*f v) ∂U)/2 := by
    rw [← integral_div]
    exact integral_congr_ae (.of_forall fun v => by simp only [TL]; ring)
  have q0 : 0 < ∫ v, TL F (t+1) v ∂U := by
    have := integral_mono (integrable_const (1:ℝ)) (i1 (t+1)) (p (t+1))
    rw [integral_const,probReal_univ,one_smul] at this
    linarith
  unfold tb TQ
  rw [e2]; rw [e1] at q0 ⊢
  generalize (∫ v, TL F t v ∂U) = a at *
  generalize (∫ v, TL F t v*F t v ∂U) = b at *
  have : 3*a+b ≠ 0 := by intro e; rw [e] at q0; norm_num at q0
  have h3 : 3+b/a ≠ 0 := by
    intro e; apply this; field_simp at e; linarith
  field_simp

/-! ### Masses from conditional probabilities -/

variable {p : ℕ → (ℕ → Bool) → ℝ}

/-- The mass of the first n entries of v; p i v is the probability of `true` at place i. -/
def ma (p : ℕ → (ℕ → Bool) → ℝ) : ℕ → (ℕ → Bool) → ℝ
  | 0 => fun _ => 1
  | n+1 => fun v => ma p n v*if v n then p n v else 1-p n v

lemma ma_loc (hp : ∀ n, Loc n (p n)) : ∀ n, Loc n (ma p n)
  | 0 => fun _ _ _ => rfl
  | n+1 => fun v w e => by
    change ma p n v*(if v n then p n v else 1-p n v) = ma p n w*if w n then p n w else 1-p n w
    rw [ma_loc hp n v w fun i hi => e i (by omega),hp n v w fun i hi => e i (by omega),e n (by omega)]

lemma ma_nonneg (h0 : ∀ n v, 0 ≤ p n v) (h1 : ∀ n v, p n v ≤ 1) : ∀ n v, 0 ≤ ma p n v
  | 0, _ => zero_le_one
  | n+1, v => mul_nonneg (ma_nonneg h0 h1 n v) (by split_ifs; exacts [h0 n v,by linarith [h1 n v]])

theorem exists_masses (hp : ∀ n, Loc n (p n)) (h0 : ∀ n v, 0 ≤ p n v) (h1 : ∀ n v, p n v ≤ 1) :
    ∃ U : Measure (ℕ → Bool), IsProbabilityMeasure U ∧ ∀ n v, U.real (Cy n v) = ma p n v := by
  have nn := ma_nonneg h0 h1
  obtain ⟨U,hU,h⟩ := exists_law (fun n v => ⟨ma p n v,nn n v⟩) (fun n v w e => Subtype.ext (ma_loc hp n v w e))
    (fun _ => rfl) (fun n v v₀ v₁ e0 e1 f0 f1 => Subtype.ext (by
      change ma p n v₀*(if v₀ n then p n v₀ else 1-p n v₀)+ma p n v₁*(if v₁ n then p n v₁ else 1-p n v₁) = ma p n v
      rw [f0,f1,ma_loc hp n v₀ v e0,ma_loc hp n v₁ v e1,hp n v₀ v e0,hp n v₁ v e1]
      simp only [Bool.false_eq_true,ite_false,ite_true]; ring))
  exact ⟨U,hU,fun n v => by rw [measureReal_def,h]; rfl⟩

/-- Integrating out entry n. -/
theorem int_step [IsFiniteMeasure U] (hp : ∀ n, Loc n (p n)) (hU : ∀ n v, U.real (Cy n v) = ma p n v)
    (hf : Loc (n+1) f) : ∫ v, f v ∂U =
      ∫ v, (p n v*f (Function.update v n true)+(1-p n v)*f (Function.update v n false)) ∂U := by
  have l2 : Loc n fun v => p n v*f (Function.update v n true)+(1-p n v)*f (Function.update v n false) := by
    intro v w e
    have h (b : Bool) : f (Function.update v n b) = f (Function.update w n b) := hf _ _ fun i hi => by
      rcases eq_or_ne i n with rfl | hn
      · simp
      · rw [Function.update_of_ne hn,Function.update_of_ne hn]; exact e i (by omega)
    dsimp only
    rw [hp n v w e,h,h]
  rw [int_loc hf,int_loc l2,← (Fin.snocEquiv fun _ : Fin (n+1) => Bool).sum_comp,Fintype.sum_prod_type,
    Fintype.sum_bool,← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  have h (b : Bool) : ∀ i < n+1, exw (Fin.snoc w b : Fin (n+1) → Bool) i = Function.update (exw w) n b i := by
    intro i hi
    have e := exw_apply (Fin.snoc w b : Fin (n+1) → Bool) ⟨i,hi⟩
    change exw _ i = _ at e
    rw [e]
    rcases eq_or_ne i n with rfl | hn
    · rw [Function.update_self]; exact Fin.snoc_last (α := fun _ => Bool) b w
    · rw [Function.update_of_ne hn]
      exact (Fin.snoc_castSucc (α := fun _ => Bool) b w ⟨i,by omega⟩).trans (exw_apply w ⟨i,by omega⟩).symm
  have g (b : Bool) : U.real (Cy (n+1) (exw (Fin.snoc w b : Fin (n+1) → Bool)))*f (exw (Fin.snoc w b : Fin (n+1) → Bool)) =
      U.real (Cy n (exw w))*((if b then p n (exw w) else 1-p n (exw w))*f (Function.update (exw w) n b)) := by
    rw [hf _ _ (h b),hU,hU,ma_loc hp (n+1) _ _ (h b)]
    change ma p n (Function.update (exw w) n b)*(if Function.update (exw w) n b n then _ else _)*_ = _
    have q : ∀ i < n, Function.update (exw w) n b i = exw w i := fun i hi => Function.update_of_ne (by omega) _ _
    rw [ma_loc hp n _ _ q,hp n _ _ q,Function.update_self]; ring
  change U.real (Cy (n+1) (exw (Fin.snoc w true : Fin (n+1) → Bool)))*f (exw (Fin.snoc w true : Fin (n+1) → Bool))+
    U.real (Cy (n+1) (exw (Fin.snoc w false : Fin (n+1) → Bool)))*f (exw (Fin.snoc w false : Fin (n+1) → Bool)) = _
  rw [g,g]; simp only [Bool.false_eq_true,ite_false,ite_true]; ring

/-- A bound for all masses bounds p_t. -/
lemma tp_le [IsProbabilityMeasure U] {t : ℕ} {C : ℝ} (h : ∀ v, U.real (Cy (t+1) v) ≤ C) : tp U t ≤ C := by
  have e := int_loc (U := U) (n := t+1) (f := fun _ => 1) fun _ _ _ => rfl
  rw [integral_const,probReal_univ,one_smul] at e
  simp only [mul_one] at e
  calc tp U t ≤ ∑ w : Fin (t+1) → Bool, C*U.real (Cy (t+1) (exw w)) := sum_le_sum fun w _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (h _) measureReal_nonneg
    _ = C := by rw [← mul_sum,← e,mul_one]

end Kol.Td
