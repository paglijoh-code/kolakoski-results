import TdTree

/-!
# `structure/two-decays`, §6: the tree of Proposition 3

`Par` has the parameters m, η, ℓ and the masses x_t of the strings X_t. `kd` is the kind of a string: the letter 1
(A), X_t (X), waiting strings below E_j (W j), and coin strings with the letter 2 (C). `law` gives the exact
law of the kind and of F_t under Q_t. All of it is proved for any x_t with the bounds in `Good`.
-/
namespace Kol.Td
open MeasureTheory Finset
open Kol.DZ.Ray (Cy exw)

/-- The parameters. -/
structure Par where
  m : ℝ
  η : ℝ
  l : ℕ
  x : ℕ → ℝ

/-- The kinds of strings. -/
inductive Kd
  | A
  | X
  | W (j : ℕ)
  | C

namespace Par
variable (D : Par) {t j n : ℕ} {G : ℝ}

/-- c = m/(3-m). -/
noncomputable def c : ℝ := D.m/(3-D.m)
/-- E_j still waits at height t. -/
def lv (t j : ℕ) : Prop := 2 ≤ j ∧ t ≤ D.l*j
instance : Decidable (D.lv t j) := by unfold lv; infer_instance
/-- The indices of the waiting strings at height t; E₁ is one of them at height 1. -/
def J : ℕ → Finset ℕ
  | 0 => ∅
  | t+1 => insert (t+1) ((J t).filter (D.lv (t+1)))
/-- The mass of E_j. -/
noncomputable def e (j : ℕ) : ℝ := if j = 1 then (1+D.m)/(3-D.m)-D.x 1 else (1+2*D.c)*D.x (j-1)-D.x j
/-- The mass y_t of the coin strings. -/
noncomputable def y (t : ℕ) : ℝ := 1-D.x t-∑ j ∈ D.J t, D.e j
/-- u_t. -/
noncomputable def u (t : ℕ) : ℝ := D.x t/D.y t
/-- v_t. -/
noncomputable def v (t : ℕ) : ℝ := D.m*(1+2*D.u t)/(1-2*D.η*D.u t)

/-- The bounds that the construction uses. -/
structure Good (G : ℝ) : Prop where
  m0 : 0 < D.m
  m1 : D.m ≤ 1/100
  h0 : 0 < D.η
  h1 : D.η ≤ 1/5
  l2 : 2 ≤ D.l
  x0 : ∀ t, 0 < D.x t
  xa : ∀ t, D.x (t+1) ≤ D.x t
  x1 : D.x 1 < 1/5
  low : ∀ t, 1 ≤ t → D.x t ≤ D.y t
  up : ∀ t, 1 ≤ t → D.y t ≤ G*D.x t

/-! ### The strings -/

/-- The kind of a child at height t+1. -/
def nx (t : ℕ) : Kd → Bool → Kd
  | .A, true => .X
  | .A, false => .W 1
  | .X, true => .X
  | .X, false => .W (t+1)
  | .W j, _ => if D.lv (t+1) j then .W j else .C
  | .C, _ => .C
/-- The kind at height t. -/
def kd : ℕ → (ℕ → Bool) → Kd
  | 0 => fun w => if w 0 then .C else .A
  | t+1 => fun w => D.nx t (kd t w) (w (t+1))
/-- The value of the child with digit 1 at height t+1. -/
noncomputable def vl (t : ℕ) : Kd → ℝ
  | .A => D.m
  | .X => D.m
  | .W j => if D.lv (t+1) j then D.m else D.v (t+1)
  | .C => D.v (t+1)
/-- The probability of that child. -/
noncomputable def pr (t : ℕ) : Kd → ℝ
  | .A => D.x 1*(3-D.m)/(1+D.m)
  | .X => D.x (t+1)/((1+2*D.c)*D.x t)
  | .W j => if D.lv (t+1) j then 0 else D.η*D.u (t+1)
  | .C => D.η*D.u (t+1)
/-- The functions F_t. -/
noncomputable def F : ℕ → (ℕ → Bool) → ℝ
  | 0 => fun w => if w 0 then 1 else -1
  | t+1 => fun w => (if w (t+1) then 1 else -1)*D.vl t (D.kd t w)
/-- The conditional probabilities of the letters and digits. -/
noncomputable def p : ℕ → (ℕ → Bool) → ℝ
  | 0 => fun _ => (1-D.m)/2
  | t+1 => fun w => D.pr t (D.kd t w)

lemma kd_loc : ∀ t, ∀ v w : ℕ → Bool, (∀ i < t+1, v i = w i) → D.kd t v = D.kd t w
  | 0 => fun v w h => by simp only [kd,h 0 (by omega)]
  | t+1 => fun v w h => by
    change D.nx t _ _ = D.nx t _ _
    rw [kd_loc t v w fun i hi => h i (by omega),h (t+1) (by omega)]

lemma p_loc : ∀ n, Loc n (D.p n)
  | 0 => fun _ _ _ => rfl
  | t+1 => fun v w h => by change D.pr t _ = D.pr t _; rw [D.kd_loc t v w h]

lemma F_loc : ∀ t, Loc (t+1) (D.F t)
  | 0 => fun v w h => by simp only [F,h 0 (by omega)]
  | t+1 => fun v w h => by
    change _*D.vl t _ = _*D.vl t _
    rw [D.kd_loc t v w fun i hi => h i (by omega),h (t+1) (by omega)]

variable {D}

lemma Good.c0 (h : D.Good G) : 0 < D.c := div_pos h.m0 (by linarith [h.m1])
lemma Good.c_eq (h : D.Good G) : D.c*(3-D.m) = D.m := div_mul_cancel₀ _ (by linarith [h.m1])
lemma Good.y0 (h : D.Good G) (ht : 1 ≤ t) : 0 < D.y t := (h.x0 t).trans_le (h.low t ht)
lemma Good.u0 (h : D.Good G) (ht : 1 ≤ t) : 0 < D.u t := div_pos (h.x0 t) (h.y0 ht)
lemma Good.u1 (h : D.Good G) (ht : 1 ≤ t) : D.u t ≤ 1 := (div_le_one (h.y0 ht)).2 (h.low t ht)
lemma Good.uy (h : D.Good G) (ht : 1 ≤ t) : D.u t*D.y t = D.x t := div_mul_cancel₀ _ (h.y0 ht).ne'
lemma Good.hu (h : D.Good G) (ht : 1 ≤ t) : D.η*D.u t ≤ 1/5 := by
  have := mul_le_mul h.h1 (h.u1 ht) (h.u0 ht).le (by norm_num); linarith
lemma Good.hu0 (h : D.Good G) (ht : 1 ≤ t) : 0 < D.η*D.u t := mul_pos h.h0 (h.u0 ht)
lemma Good.v_eq (h : D.Good G) (ht : 1 ≤ t) : D.v t*(1-2*(D.η*D.u t)) = D.m*(1+2*D.u t) := by
  have := h.hu ht
  unfold v; rw [← mul_assoc 2]
  exact div_mul_cancel₀ _ (by linarith)
lemma Good.v_low (h : D.Good G) (ht : 1 ≤ t) : D.m*(1+2*D.u t) ≤ D.v t := by
  have a := h.hu ht
  have b := h.hu0 ht
  unfold v
  rw [le_div_iff₀ (by linarith)]
  have := mul_nonneg (mul_nonneg h.m0.le (by linarith [h.u0 ht] : 0 ≤ 1+2*D.u t)) b.le
  linarith
lemma Good.v_up (h : D.Good G) (ht : 1 ≤ t) : D.v t ≤ 5*D.m := by
  have a := h.hu ht
  unfold v
  rw [div_le_iff₀ (by linarith)]
  have b := mul_le_mul_of_nonneg_left (h.u1 ht) h.m0.le
  have := mul_le_mul_of_nonneg_left a h.m0.le
  linarith
lemma Good.vm (h : D.Good G) (ht : 1 ≤ t) : D.m ≤ D.v t := by
  have := mul_pos h.m0 (h.u0 ht); linarith [h.v_low ht]

lemma Good.vl_abs (h : D.Good G) (k : Kd) : 0 < D.vl t k ∧ D.vl t k ≤ 5*D.m := by
  have a := h.v_up (t := t+1) (by omega)
  have b := h.vm (t := t+1) (by omega)
  have := h.m0
  cases k <;> simp only [vl] <;> (try split_ifs) <;> constructor <;> linarith

lemma Good.pr_mem (h : D.Good G) (k : Kd) : 0 ≤ D.pr t k ∧ D.pr t k ≤ 1 := by
  have a := h.hu (t := t+1) (by omega)
  have b := h.hu0 (t := t+1) (by omega)
  have m0 := h.m0
  have m1 := h.m1
  have x1 := h.x1
  have x0 := h.x0 1
  have c0 := h.c0
  cases k with
  | A =>
    refine ⟨div_nonneg (mul_nonneg x0.le (by linarith)) (by linarith),?_⟩
    simp only [pr]; rw [div_le_one (by linarith)]
    have := mul_le_mul x1.le (show 3-D.m ≤ 3 by linarith) (by linarith) (by norm_num)
    linarith
  | X =>
    have x2 := h.x0 t
    refine ⟨div_nonneg (h.x0 _).le (by positivity),?_⟩
    simp only [pr]; rw [div_le_one (by positivity)]
    have := h.xa t
    have := mul_pos c0 x2
    linarith
  | W j => simp only [pr]; split_ifs <;> constructor <;> linarith
  | C => simp only [pr]; constructor <;> linarith

lemma Good.p_mem (h : D.Good G) : ∀ n v, 0 ≤ D.p n v ∧ D.p n v ≤ 1
  | 0, _ => by have := h.m0; have := h.m1; simp only [p]; constructor <;> linarith
  | _+1, _ => h.pr_mem _

/-- F has the properties of a tree of masses, with |F_t| ≤ 5m for t ≥ 1. -/
lemma Good.F_abs (h : D.Good G) (t : ℕ) (w : ℕ → Bool) : |D.F (t+1) w| ≤ 5*D.m := by
  have := h.vl_abs (t := t) (D.kd t w)
  change |_*D.vl t _| ≤ _
  rw [abs_mul,abs_of_pos this.1]
  split_ifs <;> simp only [abs_neg,abs_one,one_mul] <;> exact this.2

lemma Good.tree (h : D.Good G) {U : Measure (ℕ → Bool)} (hU : IsProbabilityMeasure U) : IsTree U D.F where
  prob := hU
  loc := D.F_loc
  zero _ := rfl
  bound t w := by
    cases t with
    | zero => simp only [F]; split_ifs <;> simp
    | succ t => have := h.F_abs t w; have := h.m1; linarith
  sib t v w e d := by
    change _*D.vl t _ = -(_*D.vl t _)
    rw [D.kd_loc t v w e]
    cases hv : v (t+1) <;> cases hw : w (t+1) <;> simp_all

/-! ### The law of the kind and of F_t -/

/-- The mean of g over the two children in a coin string. -/
noncomputable def cn (D : Par) (t : ℕ) (g : Kd → ℝ → ℝ) : ℝ :=
  D.η*D.u t*g .C (D.v t)+(1-D.η*D.u t)*g .C (-D.v t)
/-- The mean of g under Q_t. -/
noncomputable def La (D : Par) (t : ℕ) (g : Kd → ℝ → ℝ) : ℝ :=
  D.x t*g .X D.m+∑ j ∈ D.J t, D.e j*g (.W j) (-D.m)+D.y t*D.cn t g
/-- One step backwards. -/
noncomputable def bk (D : Par) (t : ℕ) (g : Kd → ℝ → ℝ) (k : Kd) (f : ℝ) : ℝ :=
  (3+f)/2*(D.pr t k*g (D.nx t k true) (D.vl t k)+(1-D.pr t k)*g (D.nx t k false) (-D.vl t k))

lemma J_mem : ∀ t, ∀ j ∈ D.J t, 1 ≤ j ∧ j ≤ t
  | 0, j, h => absurd h (notMem_empty j)
  | t+1, j, h => by
    rcases mem_insert.1 h with rfl | h
    · omega
    · have := J_mem t j (mem_filter.1 h).1; omega

lemma y_succ (ht : 1 ≤ t) : D.y (t+1) =
    D.y t-2*D.c*D.x t+∑ j ∈ (D.J t).filter fun j => ¬D.lv (t+1) j, D.e j := by
  have h1 := sum_filter_add_sum_filter_not (D.J t) (D.lv (t+1)) D.e
  have h2 : t+1 ∉ (D.J t).filter (D.lv (t+1)) := fun h => by have := J_mem t _ (mem_filter.1 h).1; omega
  have h3 : D.e (t+1) = (1+2*D.c)*D.x t-D.x (t+1) := by
    unfold e; rw [ite_eq_right (by omega),Nat.add_sub_cancel]
  unfold y
  rw [J,sum_insert h2,h3,← h1]; ring

lemma Good.La_step (h : D.Good G) (ht : 1 ≤ t) (g : Kd → ℝ → ℝ) :
    D.La t (D.bk t g) = (3-D.m)/2*D.La (t+1) g := by
  have h2 : t+1 ∉ (D.J t).filter (D.lv (t+1)) := fun h => by have := J_mem t _ (mem_filter.1 h).1; omega
  have h3 : D.e (t+1) = (1+2*D.c)*D.x t-D.x (t+1) := by
    unfold e; rw [ite_eq_right (by omega),Nat.add_sub_cancel]
  have xt := h.x0 t
  have c0 := h.c0
  have ce := h.c_eq
  have tX : D.x t*D.bk t g .X D.m = (3-D.m)/2*(D.x (t+1)*g .X D.m+D.e (t+1)*g (.W (t+1)) (-D.m)) := by
    have q : D.x t*((3+D.m)/2) = (3-D.m)/2*((1+2*D.c)*D.x t) := by linear_combination (-D.x t)*ce
    have q0 : (1+2*D.c)*D.x t ≠ 0 := by positivity
    simp only [bk,pr,nx,vl]
    rw [h3,← mul_assoc,q]
    field_simp
  have tW (j : ℕ) : D.e j*D.bk t g (.W j) (-D.m) = (3-D.m)/2*
      (if D.lv (t+1) j then D.e j*g (.W j) (-D.m) else D.e j*D.cn (t+1) g) := by
    by_cases q : D.lv (t+1) j
    · simp only [bk,pr,nx,vl,ite_eq_left q]; ring
    · simp only [bk,pr,nx,vl,ite_eq_right q,cn]; ring
  have tC : D.y t*D.cn t (D.bk t g) = (3-D.m)/2*((D.y t-2*D.c*D.x t)*D.cn (t+1) g) := by
    have a := h.v_eq ht
    have b := h.uy ht
    simp only [cn,bk,pr,nx,vl]
    generalize g .C (D.v (t+1)) = g1
    generalize g .C (-D.v (t+1)) = g2
    linear_combination (-(D.y t/2)*(D.η*D.u (t+1)*g1+(1-D.η*D.u (t+1))*g2))*a-
      D.m*(D.η*D.u (t+1)*g1+(1-D.η*D.u (t+1))*g2)*b+
      D.x t*(D.η*D.u (t+1)*g1+(1-D.η*D.u (t+1))*g2)*ce
  unfold La
  rw [tX,tC,sum_congr rfl fun j _ => tW j,← mul_sum,sum_ite,y_succ ht,J,sum_insert h2,← sum_mul]
  ring

lemma y_one : D.y 1 = 1-(1+D.m)/(3-D.m) := by
  have : D.J 1 = {1} := by simp [J]
  unfold y; rw [this,sum_singleton]; unfold e; rw [ite_eq_left rfl]; ring

lemma Good.La_one (h : D.Good G) (g : Kd → ℝ → ℝ) :
    (1-D.m)/2*D.bk 0 g .C 1+(1+D.m)/2*D.bk 0 g .A (-1) = (3-D.m)/2*D.La 1 g := by
  have j1 : D.J 1 = {1} := by simp [J]
  have e1 : D.e 1 = (1+D.m)/(3-D.m)-D.x 1 := ite_eq_left rfl
  have m0 := h.m0
  have q1 : 3-D.m ≠ 0 := by linarith [h.m1]
  have q2 : 1+D.m ≠ 0 := by linarith
  unfold La
  rw [y_one,j1,sum_singleton,e1]
  simp only [bk,pr,nx,vl,cn,Nat.zero_add]
  field_simp
  ring

/-- The exact law. -/
theorem Good.law (h : D.Good G) {U : Measure (ℕ → Bool)} (hP : IsProbabilityMeasure U)
    (hU : ∀ n v, U.real (Cy n v) = ma D.p n v) : ∀ t (g : Kd → ℝ → ℝ),
      ∫ w, TL D.F (t+1) w*g (D.kd (t+1) w) (D.F (t+1) w) ∂U = ((3-D.m)/2)^(t+1)*D.La (t+1) g := by
  have lo (t : ℕ) (g : Kd → ℝ → ℝ) : Loc (t+1) fun w => TL D.F t w*g (D.kd t w) (D.F t w) := fun v w e => by
    dsimp only; rw [TL_loc D.F_loc t v w e,D.kd_loc t v w e,D.F_loc t v w e]
  have st (t : ℕ) (g : Kd → ℝ → ℝ) : ∫ w, TL D.F (t+1) w*g (D.kd (t+1) w) (D.F (t+1) w) ∂U =
      ∫ w, TL D.F t w*D.bk t g (D.kd t w) (D.F t w) ∂U := by
    rw [int_step D.p_loc hU (lo (t+1) g)]
    refine integral_congr_ae (.of_forall fun w => ?_)
    have q (b : Bool) : ∀ i < t+1, Function.update w (t+1) b i = w i := fun i hi => Function.update_of_ne (by omega) _ _
    have k (b : Bool) : D.kd (t+1) (Function.update w (t+1) b) = D.nx t (D.kd t w) b := by
      change D.nx t _ _ = _; rw [D.kd_loc t _ _ (q b),Function.update_self]
    have f (b : Bool) : D.F (t+1) (Function.update w (t+1) b) = (if b then 1 else -1)*D.vl t (D.kd t w) := by
      change _*D.vl t _ = _; rw [D.kd_loc t _ _ (q b),Function.update_self]
    have l (b : Bool) : TL D.F (t+1) (Function.update w (t+1) b) = TL D.F t w*((3+D.F t w)/2) := by
      change TL D.F t _*((3+D.F t _)/2) = _; rw [TL_loc D.F_loc t _ _ (q b),D.F_loc t _ _ (q b)]
    dsimp only
    rw [k,k,f,f,l,l]
    change D.pr t (D.kd t w)*_+(1-D.pr t (D.kd t w))*_ = _
    simp only [bk,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_one_mul]; ring
  intro t
  induction t with
  | zero =>
    intro g
    rw [st,int_step D.p_loc hU (lo 0 _)]
    simp only [p,kd,F,TL,Function.update_self,ite_true,Bool.false_eq_true,ite_false,one_mul]
    rw [integral_const,probReal_univ,one_smul,Nat.zero_add,pow_one]
    have := h.La_one g
    linarith
  | succ t ih => intro g; rw [st,ih,h.La_step (by omega)]; ring

end Par
end Kol.Td
