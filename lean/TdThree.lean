import TdMass

/-!
# `structure/two-decays`, §6: bias, errors, decay and the size of y_t

`beta`, `delta`: β_t = -m and δ_t = 2x_t(2m+η(v_t+m)). `decay`: the masses of all strings decay
exponentially. `good`: the bounds x_t ≤ y_t ≤ 9ℓx_t for the choice of x_t in the note.
-/
namespace Kol.Td
open MeasureTheory Finset
open Kol.DZ.Ray (Cy exw)
namespace Par
variable {D : Par} {t j n : ℕ} {G r : ℝ} {U : Measure (ℕ → Bool)}

/-! ### Bias and errors -/

lemma Good.mean (h : D.Good G) (hP : IsProbabilityMeasure U) (hU : ∀ n v, U.real (Cy n v) = ma D.p n v)
    (g : Kd → ℝ → ℝ) : TQ U D.F (t+1) (fun w => g (D.kd (t+1) w) (D.F (t+1) w)) = D.La (t+1) g := by
  have m1 := h.m1
  have a := h.law hP hU t fun _ _ => 1
  simp only [mul_one] at a
  have b : D.La (t+1) (fun _ _ => 1) = 1 := by
    unfold La cn y; simp only [mul_one]; ring
  unfold TQ
  rw [h.law hP hU,a,b,mul_one]
  exact mul_div_cancel_left₀ _ (pow_pos (by linarith) _).ne'

lemma Good.beta (h : D.Good G) (hP : IsProbabilityMeasure U) (hU : ∀ n v, U.real (Cy n v) = ma D.p n v) :
    ∀ t, tb U D.F t = -D.m
  | 0 => by
    have e : ∫ w, D.F 0 w ∂U = -D.m := by
      rw [int_step D.p_loc hU (D.F_loc 0)]
      simp only [p,F,Function.update_self,ite_true,Bool.false_eq_true,ite_false]
      rw [integral_const,probReal_univ,one_smul]; ring
    unfold tb TQ
    simp only [TL,one_mul]
    rw [e,integral_const,probReal_univ,one_smul,div_one]
  | t+1 => by
    have a := h.v_eq (t := t+1) (by omega)
    have b := h.uy (t := t+1) (by omega)
    refine (h.mean hP hU fun _ f => f).trans ?_
    have e : D.x (t+1)+∑ j ∈ D.J (t+1), D.e j+D.y (t+1) = 1 := by unfold y; ring
    unfold La cn
    rw [← sum_mul]
    linear_combination (-D.m)*e-D.y (t+1)*a-2*D.m*b

lemma Good.delta (h : D.Good G) (hP : IsProbabilityMeasure U) (hU : ∀ n v, U.real (Cy n v) = ma D.p n v) (t : ℕ) :
    td U D.F (t+1) = 2*D.x (t+1)*(2*D.m+D.η*(D.v (t+1)+D.m)) := by
  have a := h.v_eq (t := t+1) (by omega)
  have b := h.uy (t := t+1) (by omega)
  have c := h.vm (t := t+1) (by omega)
  have m0 := h.m0
  unfold td
  rw [h.beta hP hU]
  refine (h.mean hP hU fun _ f => |f-(-D.m)|).trans ?_
  have e : ∑ j ∈ D.J (t+1), D.e j*|(-D.m)-(-D.m)| = 0 := sum_eq_zero fun _ _ => by simp
  unfold La cn
  beta_reduce
  rw [e,abs_of_pos (by linarith),abs_of_nonneg (show 0 ≤ D.v (t+1)-(-D.m) by linarith),
    abs_of_nonpos (show -D.v (t+1)-(-D.m) ≤ 0 by linarith)]
  linear_combination D.y (t+1)*a+(2*D.m+2*D.η*(D.v (t+1)+D.m))*b

lemma Good.delta_low (h : D.Good G) (hP : IsProbabilityMeasure U) (hU : ∀ n v, U.real (Cy n v) = ma D.p n v)
    (t : ℕ) : 4*D.m*D.x (t+1) ≤ td U D.F (t+1) := by
  rw [h.delta hP hU]
  have := mul_nonneg (h.x0 (t+1)).le (mul_nonneg h.h0.le
    (show 0 ≤ D.v (t+1)+D.m by linarith [h.vm (t := t+1) (by omega),h.m0]))
  linarith

lemma Good.delta_up (h : D.Good G) (hP : IsProbabilityMeasure U) (hU : ∀ n v, U.real (Cy n v) = ma D.p n v)
    (t : ℕ) : td U D.F (t+1) ≤ 4*D.m*D.x (t+1)*(1+3*D.η) := by
  rw [h.delta hP hU]
  have := mul_le_mul_of_nonneg_left (h.v_up (t := t+1) (by omega)) (mul_nonneg (h.x0 (t+1)).le h.h0.le)
  linarith

/-! ### Large errors on both sides -/

/-- The mass under Q_t of the strings with property A of F_t. -/
noncomputable def _root_.Kol.Td.qm (U : Measure (ℕ → Bool)) (F : ℕ → (ℕ → Bool) → ℝ) (t : ℕ) (A : ℝ → Prop)
    [DecidablePred A] : ℝ := TQ U F t fun w => if A (F t w) then 1 else 0

lemma Good.e0 (h : D.Good G) (hj : 1 ≤ j) : 0 ≤ D.e j := by
  have m0 := h.m0
  have m1 := h.m1
  unfold e
  split_ifs with q
  · have : 1/5 ≤ (1+D.m)/(3-D.m) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    linarith [h.x1]
  · have := h.xa (j-1)
    rw [Nat.sub_add_cancel hj] at this
    have := mul_pos h.c0 (h.x0 (j-1)); linarith

lemma Good.right (h : D.Good G) (hP : IsProbabilityMeasure U) (hU : ∀ n v, U.real (Cy n v) = ma D.p n v)
    (t : ℕ) {ε : ℝ} (hε : ε ≤ 2*D.m) :
    D.x (t+1) ≤ Kol.Td.qm U D.F (t+1) fun f => ε ≤ -1*(tb U D.F (t+1)-f) := by
  classical
  unfold Kol.Td.qm
  rw [h.beta hP hU]
  refine le_of_le_of_eq ?_ (h.mean hP hU fun _ f => if ε ≤ -1*(-D.m-f) then 1 else 0).symm
  have a := h.hu (t := t+1) (by omega)
  have b := h.hu0 (t := t+1) (by omega)
  have c := h.y0 (t := t+1) (by omega)
  have i (f : ℝ) : (0:ℝ) ≤ if ε ≤ -1*(-D.m-f) then 1 else 0 := by split_ifs <;> norm_num
  unfold La cn
  beta_reduce
  rw [ite_eq_left (show ε ≤ -1*(-D.m-D.m) by linarith)]
  have s1 : 0 ≤ ∑ j ∈ D.J (t+1), D.e j*(if ε ≤ -1*(-D.m-(-D.m)) then 1 else 0) :=
    sum_nonneg fun j hj => mul_nonneg (h.e0 (J_mem _ j hj).1) (i _)
  have s2 := mul_nonneg c.le (add_nonneg (mul_nonneg b.le (i (D.v (t+1))))
    (mul_nonneg (show 0 ≤ 1-D.η*D.u (t+1) by linarith) (i (-D.v (t+1)))))
  linarith

lemma Good.left (h : D.Good G) (hP : IsProbabilityMeasure U) (hU : ∀ n v, U.real (Cy n v) = ma D.p n v)
    (hG : 0 < G) (t : ℕ) {ε : ℝ} (hε : ε ≤ 2*D.m/G) :
    0.8*D.x (t+1) ≤ Kol.Td.qm U D.F (t+1) fun f => ε ≤ 1*(tb U D.F (t+1)-f) := by
  classical
  unfold Kol.Td.qm
  rw [h.beta hP hU]
  refine le_of_le_of_eq ?_ (h.mean hP hU fun _ f => if ε ≤ 1*(-D.m-f) then 1 else 0).symm
  have a := h.hu (t := t+1) (by omega)
  have b := h.hu0 (t := t+1) (by omega)
  have c := h.y0 (t := t+1) (by omega)
  have i (f : ℝ) : (0:ℝ) ≤ if ε ≤ 1*(-D.m-f) then 1 else 0 := by split_ifs <;> norm_num
  have ul : 1/G ≤ D.u (t+1) := by
    unfold u; rw [div_le_div_iff₀ hG c]; linarith [h.up (t+1) (by omega)]
  have g : ε ≤ 1*(-D.m-(-D.v (t+1))) := by
    have := h.v_low (t := t+1) (by omega)
    have := mul_le_mul_of_nonneg_left ul (show 0 ≤ 2*D.m by linarith [h.m0])
    have e : 2*D.m*(1/G) = 2*D.m/G := by ring
    linarith
  unfold La cn
  beta_reduce
  rw [ite_eq_left g]
  have s0 := mul_nonneg (h.x0 (t+1)).le (i D.m)
  have s1 : 0 ≤ ∑ j ∈ D.J (t+1), D.e j*(if ε ≤ 1*(-D.m-(-D.m)) then 1 else 0) :=
    sum_nonneg fun j hj => mul_nonneg (h.e0 (J_mem _ j hj).1) (i _)
  have s2 := mul_nonneg c.le (mul_nonneg b.le (i (D.v (t+1))))
  have s3 := mul_le_mul_of_nonneg_left a c.le
  have s4 := h.low (t+1) (by omega)
  linarith

/-! ### Only X has F_t = m for all t ≥ 1 -/

lemma Good.only (h : D.Good G) {w : ℕ → Bool} (hw : ∀ t, D.F (t+1) w = D.m) : w = fun i => decide (1 ≤ i) := by
  have m0 := h.m0
  have on (t : ℕ) : w (t+1) = true := by
    by_contra q
    have a := hw t
    change (if w (t+1) then 1 else -1)*D.vl t _ = _ at a
    rw [ite_eq_right q] at a
    linarith [(h.vl_abs (t := t) (D.kd t w)).1]
  have z : w 0 = false := by
    by_contra q
    have a := hw 0
    change (if w 1 then 1 else -1)*D.vl 0 (if w 0 then .C else .A) = _ at a
    rw [ite_eq_left (on 0),ite_eq_left (by simpa using q)] at a
    simp only [vl] at a
    linarith [h.v_low (t := 1) le_rfl,mul_pos m0 (h.u0 (t := 1) le_rfl)]
  funext i
  cases i with
  | zero => rw [z]; rfl
  | succ i => rw [on]; simp

lemma X_val (t : ℕ) : D.F (t+1) (fun i => decide (1 ≤ i)) = D.m := by
  have k : ∀ t, D.kd t (fun i => decide (1 ≤ i)) = if t = 0 then .A else .X := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change D.nx t (D.kd t _) (decide (1 ≤ t+1)) = _
      rw [ih]; cases t <;> simp [nx]
  change (if decide (1 ≤ t+1) then 1 else -1)*D.vl t _ = _
  rw [k]; cases t <;> simp [vl]

/-! ### Decay -/

/-- The bound for the mass of a string of each kind. -/
def Iv (D : Par) (r : ℝ) (t : ℕ) (M : ℝ) : Kd → Prop
  | .A => False
  | .X => M ≤ Real.exp (r*D.l-r*D.l*t)
  | .W j => M ≤ Real.exp (2*(r*D.l)-r*D.l*j) ∧ t ≤ D.l*j
  | .C => M ≤ Real.exp (2*(r*D.l)-r*t)

lemma Good.inv (h : D.Good G) (hG : 1 ≤ G) (r0 : 0 ≤ r) (r1 : Real.exp (r*D.l) ≤ 1+2*D.c) (r2 : r ≤ D.η/G)
    (w : ℕ → Bool) : ∀ t, D.Iv r (t+1) (ma D.p (t+2) w) (D.kd (t+1) w) := by
  have nn := ma_nonneg (fun n v => (h.p_mem n v).1) fun n v => (h.p_mem n v).2
  have l2 := h.l2
  have l1 : (1:ℝ) ≤ D.l := by exact_mod_cast (show 1 ≤ D.l by omega)
  have ra : r ≤ r*D.l := le_mul_of_one_le_right r0 l1
  have fac (n : ℕ) : (0:ℝ) ≤ (if w n then D.p n w else 1-D.p n w) ∧ (if w n then D.p n w else 1-D.p n w) ≤ 1 := by
    have := h.p_mem n w
    split_ifs <;> constructor <;> linarith
  have eg : D.η/G ≤ 1/5 := (div_le_self h.h0.le hG).trans h.h1
  have coin (t : ℕ) (k : Kd) (hk : D.pr t k = D.η*D.u (t+1)) (b : Bool) :
      (if b then D.pr t k else 1-D.pr t k) ≤ Real.exp (-r) := by
    have a := h.hu (t := t+1) (by omega)
    have c := h.y0 (t := t+1) (by omega)
    have ul : 1/G ≤ D.u (t+1) := by
      unfold u; rw [div_le_div_iff₀ (by linarith) c]; linarith [h.up (t+1) (by omega)]
    have := mul_le_mul_of_nonneg_left ul h.h0.le
    have e : D.η*(1/G) = D.η/G := by ring
    have := Real.add_one_le_exp (-r)
    rw [hk]
    split_ifs <;> linarith
  have mu {a b x y : ℝ} (h1 : a ≤ Real.exp x) (h2 : b ≤ Real.exp y) (b0 : 0 ≤ b) : a*b ≤ Real.exp (x+y) := by
    rw [Real.exp_add]; exact mul_le_mul h1 h2 b0 (Real.exp_pos _).le
  intro t
  induction t with
  | zero =>
    have le1 : ma D.p 2 w ≤ 1 := by
      change 1*_*_ ≤ (1:ℝ)
      rw [one_mul]; exact (mul_le_of_le_one_right (fac 0).1 (fac 1).2).trans (fac 0).2
    have e : D.kd 1 w = D.nx 0 (if w 0 then .C else .A) (w 1) := rfl
    rw [e]
    have ex {z : ℝ} (hz : 0 ≤ z) : ma D.p 2 w ≤ Real.exp z := le1.trans (Real.one_le_exp hz)
    cases w 0 <;> cases w 1 <;> simp only [nx,Iv,ite_true,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.cast_one,mul_one]
    · exact ⟨ex (by linarith),by omega⟩
    · exact ex (by linarith)
    · exact ex (by linarith)
    · exact ex (by linarith)
  | succ t ih =>
    have e : D.kd (t+1+1) w = D.nx (t+1) (D.kd (t+1) w) (w (t+1+1)) := rfl
    have e2 : ma D.p (t+1+2) w = ma D.p (t+2) w*(if w (t+1+1) then D.pr (t+1) (D.kd (t+1) w) else 1-D.pr (t+1) (D.kd (t+1) w)) := rfl
    have f : (0:ℝ) ≤ (if w (t+1+1) then D.pr (t+1) (D.kd (t+1) w) else 1-D.pr (t+1) (D.kd (t+1) w)) ∧
        (if w (t+1+1) then D.pr (t+1) (D.kd (t+1) w) else 1-D.pr (t+1) (D.kd (t+1) w)) ≤ 1 := fac (t+1+1)
    have m0 := nn (t+2) w
    rw [e,e2]
    generalize D.kd (t+1) w = k at *
    generalize w (t+1+1) = b at *
    generalize ma D.p (t+2) w = M at *
    cases k with
    | A => exact ih.elim
    | X =>
      cases b with
      | true =>
        simp only [ite_true,nx,Iv,pr] at *
        have q : D.x (t+1+1)/((1+2*D.c)*D.x (t+1)) ≤ Real.exp (-(r*D.l)) := by
          have c0 := h.c0
          have x0 := h.x0 (t+1)
          rw [div_le_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_left r1 (Real.exp_pos (-(r*D.l))).le
          rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at this
          have := mul_le_mul_of_nonneg_right this x0.le
          have := h.xa (t+1)
          linarith
        refine (mu ih q f.1).trans_eq ?_
        congr 1; push_cast; ring
      | false =>
        simp only [Bool.false_eq_true,ite_false,nx,Iv] at *
        refine ⟨(mul_le_of_le_one_right m0 f.2).trans (ih.trans_eq ?_),Nat.le_mul_of_pos_left _ (by omega)⟩
        congr 1; push_cast; ring
    | W j =>
      obtain ⟨i1,i2⟩ := ih
      by_cases q : D.lv (t+1+1) j
      · simp only [nx,ite_eq_left q,Iv]
        exact ⟨(mul_le_of_le_one_right m0 f.2).trans i1,q.2⟩
      · have c := coin (t+1) (.W j) (by simp only [pr,ite_eq_right q]) b
        simp only [nx,ite_eq_right q,Iv]
        refine (mu i1 c f.1).trans (Real.exp_le_exp.2 ?_)
        have : ((t+1:ℕ):ℝ) ≤ D.l*j := by exact_mod_cast i2
        have := mul_le_mul_of_nonneg_left this r0
        push_cast at *; linarith
    | C =>
      have c := coin (t+1) .C rfl b
      simp only [nx,Iv] at *
      refine (mu ih c f.1).trans_eq ?_
      congr 1; push_cast; ring

theorem Good.decay (h : D.Good G) (hG : 1 ≤ G) (r0 : 0 ≤ r) (r1 : Real.exp (r*D.l) ≤ 1+2*D.c) (r2 : r ≤ D.η/G)
    (hP : IsProbabilityMeasure U) (hU : ∀ n v, U.real (Cy n v) = ma D.p n v) (t : ℕ) :
    tp U t ≤ Real.exp (2*(r*D.l))*Real.exp (-r*t) := by
  have l2 := h.l2
  have l1 : (1:ℝ) ≤ D.l := by exact_mod_cast (show 1 ≤ D.l by omega)
  have ra : r ≤ r*D.l := le_mul_of_one_le_right r0 l1
  refine tp_le fun v => ?_
  rw [← Real.exp_add]
  cases t with
  | zero =>
    refine (measureReal_le_one).trans (Real.one_le_exp ?_)
    simp only [Nat.cast_zero,mul_zero,add_zero]; linarith
  | succ t =>
    rw [hU]
    have i := h.inv hG r0 r1 r2 v t
    generalize D.kd (t+1) v = k at *
    have tr : r*((t+1:ℕ):ℝ) ≤ r*D.l*((t+1:ℕ):ℝ) := mul_le_mul_of_nonneg_right ra (Nat.cast_nonneg _)
    cases k with
    | A => exact i.elim
    | X => exact i.trans (Real.exp_le_exp.2 (by linarith))
    | W j =>
      refine i.1.trans (Real.exp_le_exp.2 ?_)
      have : ((t+1:ℕ):ℝ) ≤ D.l*j := by exact_mod_cast i.2
      have := mul_le_mul_of_nonneg_left this r0
      linarith
    | C => exact i.trans_eq (by congr 1; ring)

/-! ### The choice of x_t -/

lemma mem_J (hl : 2 ≤ D.l) : ∀ t j, j ∈ D.J (t+2) ↔ 2 ≤ j ∧ j ≤ t+2 ∧ t+2 ≤ D.l*j
  | 0, j => by
    have : D.J 1 = {1} := by simp [J]
    rw [J,this,mem_insert,mem_filter,mem_singleton]
    unfold lv
    constructor
    · rintro (rfl | ⟨rfl,h,-⟩)
      · exact ⟨le_rfl,le_rfl,by omega⟩
      · omega
    · rintro ⟨h1,h2,-⟩; left; omega
  | t+1, j => by
    rw [show t+1+2 = t+2+1 by ring,J,mem_insert,mem_filter,mem_J hl t j]
    unfold lv
    constructor
    · rintro (rfl | ⟨⟨h1,h2,-⟩,-,h3⟩)
      · exact ⟨by omega,le_rfl,Nat.le_mul_of_pos_left _ (by omega)⟩
      · exact ⟨h1,by omega,h3⟩
    · rintro ⟨h1,h2,h3⟩
      rcases Nat.lt_or_ge j (t+2+1) with q | q
      · exact .inr ⟨⟨h1,by omega,by omega⟩,h1,h3⟩
      · exact .inl (by omega)

lemma J_eq (hl : 2 ≤ D.l) (ht : 2 ≤ t) : ∃ a, 1 ≤ a ∧ a < t ∧ t ≤ D.l*(a+1) ∧ D.l*a ≤ t+D.l ∧ D.J t = Ioc a t := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hex : ∃ j, 2 ≤ j ∧ s+2 ≤ D.l*j := ⟨s+2,by omega,Nat.le_mul_of_pos_left _ (by omega)⟩
  classical
  obtain ⟨b1,b2⟩ := Nat.find_spec hex
  have b3 := fun j (hj : j < Nat.find hex) => Nat.find_min hex hj
  have b4 : Nat.find hex ≤ s+2 := Nat.find_min' hex ⟨by omega,Nat.le_mul_of_pos_left _ (by omega)⟩
  generalize Nat.find hex = b at *
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ b by omega)
  refine ⟨a,by omega,by omega,b2,?_,?_⟩
  · rcases Nat.lt_or_ge a 2 with q | q
    · obtain rfl : a = 1 := by omega
      omega
    · have := b3 a (by omega)
      have : ¬s+2 ≤ D.l*a := fun h => this ⟨q,h⟩
      omega
  · ext j
    rw [mem_J hl,mem_Ioc]
    constructor
    · rintro ⟨h1,h2,h3⟩
      refine ⟨?_,h2⟩
      by_contra q
      exact b3 j (by omega) ⟨h1,h3⟩
    · rintro ⟨h1,h2⟩
      exact ⟨by omega,h2,b2.trans (Nat.mul_le_mul_left _ h1)⟩

lemma e_sum {a : ℕ} (ha : 1 ≤ a) (h : a ≤ t) :
    ∑ j ∈ Ioc a t, D.e j = D.x a-D.x t+2*D.c*∑ i ∈ Ico a t, D.x i := by
  induction t, h using Nat.le_induction with
  | base => simp
  | succ t h ih =>
    rw [sum_Ioc_succ_top (by omega),sum_Ico_succ_top h,ih]
    unfold e; rw [ite_eq_right (by omega),Nat.add_sub_cancel]; ring

/-- The parameters of the note: x_t = M/(t+d), M = 1/(2c·log ℓ), d = 4/c. -/
noncomputable def of (m η : ℝ) (l : ℕ) : Par :=
  ⟨m,η,l,fun t => 1/(2*(m/(3-m))*Real.log l)/(t+4/(m/(3-m)))⟩

lemma log_up {d : ℝ} (hd : 0 < d) {a : ℕ} (h : a ≤ t) : Real.log ((t+d)/(a+d)) ≤ ∑ i ∈ Ico a t, 1/((i:ℝ)+d) := by
  induction t, h using Nat.le_induction with
  | base => rw [div_self (by positivity)]; simp
  | succ t h ih =>
    rw [sum_Ico_succ_top h]
    have p1 : 0 < (t:ℝ)+d := by positivity
    have p2 : 0 < (a:ℝ)+d := by positivity
    have e : (((t+1:ℕ):ℝ)+d)/(a+d) = (t+d)/(a+d)*(1+1/(t+d)) := by push_cast; field_simp; ring
    rw [e,Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < 1+1/((t:ℝ)+d) by positivity)
    linarith

lemma log_low {d : ℝ} (hd : 1 < d) {a : ℕ} (h : a ≤ t) :
    ∑ i ∈ Ico a t, 1/((i:ℝ)+d) ≤ Real.log ((t+d-1)/(a+d-1)) := by
  have p (i : ℕ) : 0 < (i:ℝ)+d-1 := by have : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith
  induction t, h using Nat.le_induction with
  | base => rw [div_self (p a).ne']; simp
  | succ t h ih =>
    rw [sum_Ico_succ_top h]
    have p1 := p t
    have p2 := p a
    have p3 : 0 < (t:ℝ)+d := by linarith
    have e : (((t+1:ℕ):ℝ)+d-1)/(a+d-1) = (t+d-1)/(a+d-1)*((t+d)/(t+d-1)) := by
      push_cast; field_simp; ring
    rw [e,Real.log_mul (by positivity) (by positivity)]
    have := Real.one_sub_inv_le_log_of_pos (show 0 < ((t:ℝ)+d)/(t+d-1) by positivity)
    have e2 : 1-(((t:ℝ)+d)/(t+d-1))⁻¹ = 1/(t+d) := by rw [inv_div]; field_simp; ring
    linarith

/-- The bounds for y_t. -/
theorem good {m η : ℝ} {l : ℕ} (m0 : 0 < m) (m1 : m ≤ 1/100) (h0 : 0 < η) (h1 : η ≤ 1/5) (l2 : 2 ≤ l) :
    (of m η l).Good (9*l) := by
  set D := of m η l with hD
  set c := m/(3-m) with hc
  have c0 : 0 < c := div_pos m0 (by linarith)
  have c1 : c ≤ 1/100 := by rw [hc,div_le_iff₀ (by linarith)]; linarith
  have l2' : (2:ℝ) ≤ l := by exact_mod_cast l2
  have L0 : 0.69 < Real.log l := (by linarith [Real.log_two_gt_d9] : (0.69:ℝ) < Real.log 2).trans_le
    (Real.log_le_log (by norm_num) l2')
  have L1 : Real.log l ≤ l := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < l by linarith)]
  set L := Real.log l
  have L0' : 0 < L := by linarith
  set d := 4/c with hd
  have cd : c*d = 4 := by rw [hd]; field_simp
  have d4 : 400 ≤ d := by rw [hd,le_div_iff₀ c0]; linarith
  set M := 1/(2*c*L) with hM
  have M0 : 0 < M := by positivity
  have cM : 2*c*M = 1/L := by rw [hM]; field_simp
  have xe (t : ℕ) : D.x t = M/(t+d) := rfl
  have x0 (t : ℕ) : 0 < D.x t := by rw [xe]; positivity
  have xa (t : ℕ) : D.x (t+1) ≤ D.x t := by
    rw [xe,xe]; exact div_le_div_of_nonneg_left M0.le (by positivity) (by push_cast; linarith)
  have x1e : D.x 1*(2*L*(c+4)) = 1 := by
    rw [xe,hM,Nat.cast_one,← cd]; field_simp
  have x1 : D.x 1 < 1/5 := by
    by_contra q
    have a : 5 < 2*L*(c+4) := by have := mul_pos L0' c0; linarith
    have := mul_le_mul (not_lt.1 q) a.le (by norm_num) (x0 1).le
    have := mul_lt_mul_of_pos_left a (x0 1)
    linarith [not_lt.1 q]
  have dc : D.c = c := rfl
  -- y_t for t ≥ 2
  have big (t : ℕ) (ht : 2 ≤ t) : D.x t ≤ D.y t ∧ D.y t ≤ 9*l*D.x t := by
    obtain ⟨a,a1,a2,a3,a4,a5⟩ := J_eq (D := D) l2 ht
    change t ≤ l*(a+1) at a3
    change l*a ≤ t+l at a4
    have a1' : (1:ℝ) ≤ a := by exact_mod_cast a1
    have a3' : (t:ℝ) ≤ l*(a+1) := by exact_mod_cast a3
    have a4' : (l:ℝ)*a ≤ t+l := by exact_mod_cast a4
    have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
    have ye : D.y t = 1-D.x a-1/L*∑ i ∈ Ico a t, 1/((i:ℝ)+d) := by
      have : 2*c*∑ i ∈ Ico a t, D.x i = 1/L*∑ i ∈ Ico a t, 1/((i:ℝ)+d) := by
        rw [mul_sum,mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [xe,← cM]; ring
      unfold y
      rw [a5,e_sum a1 a2.le,dc,this]; ring
    have LL : 1/L*L = 1 := by field_simp
    have iL : 0 < 1/L := by positivity
    have q1 : 0 < (a:ℝ)+d-1 := by linarith
    have q2 : 0 < (t:ℝ)+d := by linarith
    have q3 : 0 < (a:ℝ)+d := by linarith
    constructor
    · have s1 := log_low (show 1 < d by linarith) a2.le
      have s2 : Real.log ((t+d-1)/(a+d-1)) ≤ Real.log ((l*(a+1)+d-1)/(a+d-1)) := by
        refine Real.log_le_log (div_pos (by linarith) q1) ?_
        exact div_le_div_of_nonneg_right (by linarith) q1.le
      have q4 : 0 < (l:ℝ)*(a+1)+d-1 := by have : 0 < (l:ℝ)*(a+1) := by positivity
                                          linarith
      have s3 := Real.one_sub_inv_le_log_of_pos (show 0 < l*((a:ℝ)+d-1)/(l*(a+1)+d-1) by positivity)
      have s4 : Real.log (l*((a:ℝ)+d-1)/(l*(a+1)+d-1)) = L-Real.log ((l*(a+1)+d-1)/(a+d-1)) := by
        rw [Real.log_div (by positivity) q4.ne',Real.log_mul (by positivity) q1.ne',Real.log_div q4.ne' q1.ne']; ring
      have s5 : 1-(l*((a:ℝ)+d-1)/(l*(a+1)+d-1))⁻¹ = ((l-1)*d-2*l+1)/(l*(a+d-1)) := by
        rw [inv_div]; field_simp; ring
      have s6 : 1/L*(((l-1)*d-2*l+1)/(l*(a+d-1))) ≤ D.y t+D.x a := by
        have := mul_le_mul_of_nonneg_left (show ((l-1)*d-2*l+1)/(l*(a+d-1)) ≤ L-∑ i ∈ Ico a t, 1/((i:ℝ)+d) by linarith)
          iL.le
        rw [ye]; linarith
      have s7 : 2*(M/(a+d-1)) ≤ 1/L*(((l-1)*d-2*l+1)/(l*(a+d-1))) := by
        have e : 1/L*(((l-1)*d-2*l+1)/(l*(a+d-1))) = M/(a+d-1)*((2*(c*d)*(l-1)-4*c*l+2*c)/l) := by
          rw [← cM]; field_simp; ring
        rw [e,cd,mul_comm 2]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [le_div_iff₀ (by linarith)]
        have := mul_le_mul_of_nonneg_right c1 (show (0:ℝ) ≤ l by linarith)
        linarith
      have s8 : D.x a ≤ M/(a+d-1) := by
        rw [xe]; exact div_le_div_of_nonneg_left M0.le q1 (by linarith)
      have s9 : D.x t ≤ M/(a+d-1) := by
        have : (a:ℝ) ≤ t := by exact_mod_cast a2.le
        rw [xe]; exact div_le_div_of_nonneg_left M0.le q1 (by linarith)
      linarith
    · have s1 := log_up (show 0 < d by linarith) a2.le
      have s2 := Real.log_le_sub_one_of_pos (show 0 < l*((a:ℝ)+d)/(t+d) by positivity)
      have s3 : Real.log (l*((a:ℝ)+d)/(t+d)) = L-Real.log ((t+d)/(a+d)) := by
        rw [Real.log_div (by positivity) q2.ne',Real.log_mul (by positivity) q3.ne',Real.log_div q2.ne' q3.ne']; ring
      have s4 := mul_le_mul_of_nonneg_left (show L-∑ i ∈ Ico a t, 1/((i:ℝ)+d) ≤ l*((a:ℝ)+d)/(t+d)-1 by linarith) iL.le
      have s5 : 1/L*(l*((a:ℝ)+d)/(t+d)-1) ≤ 9*l*D.x t := by
        have e : l*((a:ℝ)+d)/(t+d)-1 = (l*a+l*d-t-d)/(t+d) := by field_simp; ring
        have e2 : 9*l*D.x t = 9*l*M/(t+d) := by rw [xe]; ring
        rw [e,e2,← cM,← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ q2.le
        have g1 := mul_le_mul_of_nonneg_left (show l*(a:ℝ)+l*d-t-d ≤ l+l*d by linarith) (show 0 ≤ 2*c*M by positivity)
        have g2 : 2*c*M*(l+l*d) = l*M*(2*c+2*(c*d)) := by ring
        rw [cd] at g2
        have g3 := mul_le_mul_of_nonneg_left (show 2*c+2*4 ≤ 9 by linarith) (show 0 ≤ l*M by positivity)
        linarith
      have := x0 a
      rw [ye]; linarith
  -- y_1
  have y1 : D.y 1 = 1-(1+m)/(3-m) := y_one
  have r1 : (1+m)/(3-m) ≤ 1/2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have r2 : 0 < (1+m)/(3-m) := div_pos (by linarith) (by linarith)
  have z1 : 1 ≤ 9*l*D.x 1 := by
    have a : 2*L*(c+4) ≤ 9*l := by
      have := mul_le_mul_of_nonneg_left (show c+4 ≤ 4.5 by linarith) (show 0 ≤ 2*L by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left a (x0 1).le
    linarith
  exact
    { m0 := m0, m1 := m1, h0 := h0, h1 := h1, l2 := l2, x0 := x0, xa := xa, x1 := x1
      low := fun t ht => by
        rcases Nat.lt_or_ge t 2 with q | q
        · obtain rfl : t = 1 := by omega
          rw [y1]; linarith
        · exact (big t q).1
      up := fun t ht => by
        rcases Nat.lt_or_ge t 2 with q | q
        · obtain rfl : t = 1 := by omega
          rw [y1]; linarith
        · exact (big t q).2 }

end Par
end Kol.Td
