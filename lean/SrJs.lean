import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Two probability vectors P, Q with weights l, 1−l: the entropy of the mixture minus the mixture of
the entropies, its bounds by the total variation distance, and its terms (short-returns, (5.7),
(5.8)). -/
namespace Kol.Sr
open Real
variable {ι : Type*} {s : Finset ι} {P Q M : ι → ℝ} {l p q : ℝ}

/-- The log-sum inequality. -/
lemma lsum (hP : ∀ v ∈ s, 0 ≤ P v) (hM : ∀ v ∈ s, 0 ≤ M v) (h0 : ∀ v ∈ s, M v = 0 → P v = 0) :
    (∑ v ∈ s, P v)*log ((∑ v ∈ s, P v)/∑ v ∈ s, M v) ≤ ∑ v ∈ s, P v*log (P v/M v) := by
  set A := ∑ v ∈ s, P v
  set B := ∑ v ∈ s, M v
  rcases (Finset.sum_nonneg hP).eq_or_lt with a | a
  · have z := (Finset.sum_eq_zero_iff_of_nonneg hP).1 a.symm
    have : A = 0 := a.symm
    rw [this,zero_mul,Finset.sum_eq_zero fun v hv => by rw [z v hv,zero_mul]]
  have a : 0 < A := a
  have b : 0 < B := by
    refine (Finset.sum_nonneg hM).lt_of_ne fun e => a.ne' ?_
    have z := (Finset.sum_eq_zero_iff_of_nonneg hM).1 e.symm
    exact Finset.sum_eq_zero fun v hv => h0 v hv (z v hv)
  have r : 0 < A/B := div_pos a b
  have k : ∀ v ∈ s, P v*log (A/B)+(P v-A/B*M v) ≤ P v*log (P v/M v) := fun v hv => by
    rcases (hP v hv).eq_or_lt with c | c
    · rw [← c]; have := mul_nonneg r.le (hM v hv); simpa using this
    have d : 0 < M v := (hM v hv).lt_of_ne fun e => c.ne' (h0 v hv e.symm)
    have e := log_le_sub_one_of_pos (div_pos (mul_pos r d) c)
    rw [log_div (mul_pos r d).ne' c.ne',log_mul r.ne' d.ne'] at e
    rw [log_div c.ne' d.ne']
    have f := mul_le_mul_of_nonneg_left e c.le
    have g : P v*(A/B*M v/P v-1) = A/B*M v-P v := by field_simp
    rw [g] at f; linarith
  have t := Finset.sum_le_sum k
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum] at t
  have : A/B*B = A := div_mul_cancel₀ _ b.ne'
  change A*log (A/B)+(A-A/B*B) ≤ _ at t
  linarith

/-- One term of the difference of the entropies. -/
noncomputable def JT (l p q : ℝ) : ℝ :=
  negMulLog (l*p+(1-l)*q)-l*negMulLog p-(1-l)*negMulLog q

lemma mlog {x m : ℝ} (hm : m ≠ 0) : x*log (x/m) = x*log x-x*log m := by
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  · rw [log_div h hm]; ring

lemma JT_eq (l0 : 0 < l) (l1 : l < 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    JT l p q = l*(p*log (p/(l*p+(1-l)*q)))+(1-l)*(q*log (q/(l*p+(1-l)*q))) := by
  have a := mul_nonneg l0.le hp
  have b := mul_nonneg (sub_pos.2 l1).le hq
  rcases eq_or_ne (l*p+(1-l)*q) 0 with m | m
  · have p0 : p = 0 := by
      have : l*p = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left l0.ne'
    have q0 : q = 0 := by
      have : (1-l)*q = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (sub_pos.2 l1).ne'
    simp [JT,p0,q0]
  · rw [mlog m,mlog m,JT,negMulLog,negMulLog,negMulLog]; ring

lemma JT_nonneg (l0 : 0 < l) (l1 : l < 1) (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ JT l p q := by
  have := concaveOn_negMulLog.2 (x := p) (y := q) hp hq l0.le (sub_pos.2 l1).le (by ring)
  simp only [smul_eq_mul] at this
  unfold JT; linarith

lemma JT_left : JT l p 0 = l*p*-log l := by
  rw [JT,mul_zero,add_zero,negMulLog_mul,negMulLog_zero,negMulLog]; ring
lemma JT_right : JT l 0 q = (1-l)*q*-log (1-l) := by
  rw [JT,mul_zero,zero_add,negMulLog_mul,negMulLog_zero,negMulLog]; ring

/-- Knowing the type leaves at most one bit. -/
lemma JT_two (l0 : 0 < l) (l1 : l < 1) (hp : 0 < p) (hq : 0 < q) :
    l*p*(-log l-log 2)+(1-l)*q*(-log (1-l)-log 2) ≤ JT l p q := by
  have k0 := sub_pos.2 l1
  have a := mul_pos l0 hp
  have b := mul_pos k0 hq
  have m : 0 < l*p+(1-l)*q := by linarith
  have t := lsum (s := Finset.univ) (P := ![l*p,(1-l)*q])
    (M := fun _ : Fin 2 => (l*p+(1-l)*q)/2) (by intro v _; fin_cases v <;> [exact a.le; exact b.le])
    (fun _ _ => by linarith) (fun _ _ h => by linarith)
  rw [Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two] at t
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,add_halves] at t
  rw [div_self m.ne',log_one,mul_zero,log_div a.ne' (by linarith),log_div b.ne' (by linarith),
    log_div m.ne' two_ne_zero,log_mul l0.ne' hp.ne',log_mul k0.ne' hq.ne'] at t
  rw [JT_eq l0 l1 hp.le hq.le,log_div hp.ne' m.ne',log_div hq.ne' m.ne']
  linarith

lemma JT_up (l0 : 0 < l) (l1 : l < 1) (hq : 0 ≤ q) (h : q ≤ p) : JT l p q ≤ (p-q)*(l*-log l) := by
  have k0 := sub_pos.2 l1
  have hp := hq.trans h
  rcases eq_or_ne p 0 with p0 | p0
  · have q0 : q = 0 := le_antisymm (h.trans p0.le) hq
    simp [JT,p0,q0]
  have pp : 0 < p := hp.lt_of_ne p0.symm
  have m : 0 < l*p+(1-l)*q := by have := mul_pos l0 pp; have := mul_nonneg k0.le hq; linarith
  have b : q*log (q/(l*p+(1-l)*q)) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos hq (log_nonpos (div_nonneg hq m.le) ((div_le_one m).2 ?_))
    nlinarith
  have t := lsum (s := Finset.univ) (P := ![q,p-q]) (M := ![q,l*(p-q)])
    (by intro v _; fin_cases v <;> [exact hq; exact sub_nonneg.2 h])
    (by intro v _; fin_cases v <;> [exact hq; exact mul_nonneg l0.le (sub_nonneg.2 h)])
    (by
      intro v _; fin_cases v
      · exact id
      · exact fun e => (mul_eq_zero.1 e).resolve_left l0.ne')
  rw [Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two] at t
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at t
  have c1 : q*log (q/q) = 0 := by
    rcases eq_or_ne q 0 with z | z
    · rw [z,zero_mul]
    · rw [div_self z,log_one,mul_zero]
  have c2 : (p-q)*log ((p-q)/(l*(p-q))) = (p-q)*-log l := by
    rcases eq_or_ne (p-q) 0 with z | z
    · rw [z,zero_mul,zero_mul]
    · rw [div_mul_cancel_right₀ z,log_inv]
  rw [c1,c2,show q+(p-q) = p by ring,show q+l*(p-q) = l*p+(1-l)*q by ring] at t
  rw [JT_eq l0 l1 hp hq]
  have := mul_le_mul_of_nonneg_left t l0.le
  have := mul_nonpos_of_nonneg_of_nonpos k0.le b
  linarith

lemma JT_symm : JT l p q = JT (1-l) q p := by
  rw [JT,JT,sub_sub_cancel,add_comm (l*p)]; ring

/-- Half the L¹ distance is the excess on the set where P is the larger one. -/
lemma tv_eq (h : ∑ v ∈ s, P v = ∑ v ∈ s, Q v) [DecidablePred fun v => Q v ≤ P v] :
    (∑ v ∈ s, |P v-Q v|)/2 = ∑ v ∈ s with Q v ≤ P v, (P v-Q v) ∧
    (∑ v ∈ s, |P v-Q v|)/2 = ∑ v ∈ s with ¬ Q v ≤ P v, (Q v-P v) := by
  have a := Finset.sum_filter_add_sum_filter_not s (fun v => Q v ≤ P v) fun v => |P v-Q v|
  have b := Finset.sum_filter_add_sum_filter_not s (fun v => Q v ≤ P v) fun v => P v-Q v
  have z : ∑ v ∈ s, (P v-Q v) = 0 := by rw [Finset.sum_sub_distrib,h,sub_self]
  rw [z] at b
  have c : ∑ v ∈ s with Q v ≤ P v, |P v-Q v| = ∑ v ∈ s with Q v ≤ P v, (P v-Q v) :=
    Finset.sum_congr rfl fun v hv => abs_of_nonneg (sub_nonneg.2 (Finset.mem_filter.1 hv).2)
  have d : ∑ v ∈ s with ¬ Q v ≤ P v, |P v-Q v| = -∑ v ∈ s with ¬ Q v ≤ P v, (P v-Q v) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v hv =>
      abs_of_neg (sub_neg.2 (not_le.1 (Finset.mem_filter.1 hv).2))
  have e : ∑ v ∈ s with ¬ Q v ≤ P v, (Q v-P v) = -∑ v ∈ s with ¬ Q v ≤ P v, (P v-Q v) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  rw [c,d] at a
  constructor <;> linarith

/-- The upper bound: at most one bit for each unit of distance. -/
theorem js_up (l0 : 0 < l) (l1 : l < 1) (hP : ∀ v ∈ s, 0 ≤ P v) (hQ : ∀ v ∈ s, 0 ≤ Q v)
    (h : ∑ v ∈ s, P v = ∑ v ∈ s, Q v) :
    ∑ v ∈ s, JT l (P v) (Q v) ≤ (∑ v ∈ s, |P v-Q v|)/2*log 2 := by
  classical
  obtain ⟨a,b⟩ := tv_eq h
  have t0 : 0 ≤ (∑ v ∈ s, |P v-Q v|)/2 := by have := Finset.sum_nonneg fun v (_ : v ∈ s) => abs_nonneg (P v-Q v); linarith
  have c : ∑ v ∈ s with Q v ≤ P v, JT l (P v) (Q v) ≤ (∑ v ∈ s, |P v-Q v|)/2*(l*-log l) := by
    rw [a,Finset.sum_mul]
    refine Finset.sum_le_sum fun v hv => ?_
    obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hv
    exact JT_up l0 l1 (hQ v h1) h2
  have d : ∑ v ∈ s with ¬ Q v ≤ P v, JT l (P v) (Q v) ≤ (∑ v ∈ s, |P v-Q v|)/2*((1-l)*-log (1-l)) := by
    rw [b,Finset.sum_mul]
    refine Finset.sum_le_sum fun v hv => ?_
    obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hv
    rw [JT_symm]
    exact JT_up (sub_pos.2 l1) (by linarith) (hP v h1) (not_le.1 h2).le
  rw [← Finset.sum_filter_add_sum_filter_not s (fun v => Q v ≤ P v)]
  have e := mul_le_mul_of_nonneg_left (binEntropy_le_log_two (p := l)) t0
  rw [binEntropy,log_inv,log_inv] at e
  linarith

/-- h(x)+2x² is concave: Pinsker's inequality for two points. -/
lemma conc : ConcaveOn ℝ (Set.Icc 0 1) fun x : ℝ => binEntropy x+2*x^2 := by
  have i : interior (Set.Icc (0:ℝ) 1) = Set.Ioo 0 1 := interior_Icc
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
    (f' := fun x => log (1-x)-log x+4*x) (f'' := fun x => -1/(1-x)-x⁻¹+4) (by fun_prop) ?_ ?_ ?_
  · intro x hx; rw [i] at hx
    have := (hasDerivAt_binEntropy hx.1.ne' hx.2.ne).add (((hasDerivAt_id x).pow 2).const_mul 2)
    refine (this.congr_deriv ?_).hasDerivWithinAt
    simp; ring
  · intro x hx; rw [i] at hx
    have a := ((hasDerivAt_id x).const_sub 1).log (sub_pos.2 hx.2).ne'
    exact ((a.sub (hasDerivAt_log hx.1.ne')).add ((hasDerivAt_id x).const_mul 4)).congr_deriv (by simp) |>.hasDerivWithinAt
  · intro x hx; rw [i] at hx
    have a := hx.1
    have b := sub_pos.2 hx.2
    have : -1/(1-x)-x⁻¹+4 = -(2*x-1)^2/(x*(1-x)) := by field_simp; ring
    rw [this]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (2*x-1)]) (mul_pos a b).le

/-- The lower bound: Pinsker's inequality for the two vectors and their mixture. -/
theorem js_low (l0 : 0 < l) (l1 : l < 1) (hP : ∀ v ∈ s, 0 ≤ P v) (hQ : ∀ v ∈ s, 0 ≤ Q v)
    (hP1 : ∑ v ∈ s, P v = 1) (hQ1 : ∑ v ∈ s, Q v = 1) :
    2*(l*(1-l)*((∑ v ∈ s, |P v-Q v|)/2)^2) ≤ ∑ v ∈ s, JT l (P v) (Q v) := by
  classical
  have k0 := sub_pos.2 l1
  have g (r : Finset ι) (hr : r ⊆ s) : JT l (∑ v ∈ r, P v) (∑ v ∈ r, Q v) ≤ ∑ v ∈ r, JT l (P v) (Q v) := by
    have p0 : ∀ v ∈ r, 0 ≤ P v := fun v hv => hP v (hr hv)
    have q0 : ∀ v ∈ r, 0 ≤ Q v := fun v hv => hQ v (hr hv)
    have m0 : ∀ v ∈ r, 0 ≤ l*P v+(1-l)*Q v := fun v hv =>
      add_nonneg (mul_nonneg l0.le (p0 v hv)) (mul_nonneg k0.le (q0 v hv))
    have a := lsum p0 m0 fun v hv e => by
      have := mul_nonneg l0.le (p0 v hv)
      have := mul_nonneg k0.le (q0 v hv)
      exact (mul_eq_zero.1 (show l*P v = 0 by linarith)).resolve_left l0.ne'
    have b := lsum q0 m0 fun v hv e => by
      have := mul_nonneg l0.le (p0 v hv)
      have := mul_nonneg k0.le (q0 v hv)
      exact (mul_eq_zero.1 (show (1-l)*Q v = 0 by linarith)).resolve_left k0.ne'
    rw [JT_eq l0 l1 (Finset.sum_nonneg p0) (Finset.sum_nonneg q0),
      Finset.sum_congr rfl fun v hv => JT_eq l0 l1 (p0 v hv) (q0 v hv),Finset.sum_add_distrib,
      ← Finset.mul_sum,← Finset.mul_sum]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at a b
    exact add_le_add (mul_le_mul_of_nonneg_left a l0.le) (mul_le_mul_of_nonneg_left b k0.le)
  let A := s.filter fun v => Q v ≤ P v
  let B := s.filter fun v => ¬ Q v ≤ P v
  have t := (tv_eq (hP1.trans hQ1.symm)).1
  rw [Finset.sum_sub_distrib] at t
  have pA := Finset.sum_filter_add_sum_filter_not s (fun v => Q v ≤ P v) P
  have qA := Finset.sum_filter_add_sum_filter_not s (fun v => Q v ≤ P v) Q
  have a := g A (Finset.filter_subset _ _)
  have b := g B (Finset.filter_subset _ _)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun v => Q v ≤ P v) fun v => JT l (P v) (Q v),t]
  have p1 : ∑ v ∈ B, P v = 1-∑ v ∈ A, P v := by rw [← hP1,← pA]; ring
  have q1 : ∑ v ∈ B, Q v = 1-∑ v ∈ A, Q v := by rw [← hQ1,← qA]; ring
  rw [p1,q1] at b
  change 2*(l*(1-l)*(∑ v ∈ A, P v-∑ v ∈ A, Q v)^2) ≤ _
  refine le_trans ?_ (add_le_add a b)
  have pn : 0 ≤ ∑ v ∈ B, P v := Finset.sum_nonneg fun v hv => hP v (Finset.mem_filter.1 hv).1
  have qn : 0 ≤ ∑ v ∈ B, Q v := Finset.sum_nonneg fun v hv => hQ v (Finset.mem_filter.1 hv).1
  have pn' : 0 ≤ ∑ v ∈ A, P v := Finset.sum_nonneg fun v hv => hP v (Finset.mem_filter.1 hv).1
  have qn' : 0 ≤ ∑ v ∈ A, Q v := Finset.sum_nonneg fun v hv => hQ v (Finset.mem_filter.1 hv).1
  rw [p1] at pn; rw [q1] at qn
  generalize ∑ v ∈ A, P v = p at *
  generalize ∑ v ∈ A, Q v = q at *
  have c := conc.2 (x := p) (y := q) ⟨pn',by linarith⟩ ⟨qn',by linarith⟩ l0.le k0.le (by ring)
  simp only [smul_eq_mul,binEntropy_eq_negMulLog_add_negMulLog_one_sub] at c
  have e : l*(1-p)+(1-l)*(1-q) = 1-(l*p+(1-l)*q) := by ring
  rw [JT,JT,e]
  linarith [show l*(2*p^2)+(1-l)*(2*q^2)-2*(l*p+(1-l)*q)^2 = 2*(l*(1-l)*(p-q)^2) by ring]

end Kol.Sr
#print axioms Kol.Sr.js_low
#print axioms Kol.Sr.js_up
