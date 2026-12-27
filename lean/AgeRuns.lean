import AgeExact

namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m : ℕ}

def f (x : ℕ) := P x - 2

lemma padGap (h : a ≤ b) : (b-a)+(b-a)/3+right a ≤ left b+2 := by
  have := P_growth h
  have m := P_mono h
  unfold left right
  omega

lemma gapWords :
    seg 5 6 = [true] ∧ left 6 ≤ right 5 ∧
    seg 5 8 = [true,false,true] ∧
    seg (right 5) (left 8) = [true,false,true] ∧
    seg (right^[2] 5) (left^[2] 8) = [false,true,false] ∧
    seg (right^[3] 5) (left^[3] 8) = [false,false] ∧
    left^[4] 8 ≤ right^[4] 5 := by decide

lemma backward {x : ℕ} (hx : 5 < x) (m : phs (n+1) 5 = phs (n+1) x)
    (h : k (x-1) = false) :
    phs n 5 = phs n (f x) ∧ k (f x) = true ∧ k (f x-1) = k (x-2) := by
  rw [phs_succ,phs_succ,List.cons.injEq] at m
  have odd : x.bodd = true := m.1.symm
  have z := le_P x
  have last : k (P x-1) = false := by rw [SQ.k_pred_P (by omega),odd]; rfl
  have r : k (f x) = true := by
    have t := prev_double x (by omega)
    rw [h,last] at t
    unfold f
    cases e : k (P x-2) <;> simp_all
  have px : P x = P (x-1)+1 := by
    have step := SQ.P_step (x-1)
    rw [show x-1+1 = x by omega,h] at step
    exact (step.resolve_right (by simp)).2
  refine ⟨?_,r,?_⟩
  · apply (Dek.phs_step_iff (show k 5 = k (f x) by rw [r]; decide)).mp
    rw [show f x+1 = P x-1 by unfold f; omega]
    apply (Dek.phs_step_iff (show k (5+1) = k (P x-1) by rw [last]; decide)).mp
    rw [show P x-1+1 = P x by omega]
    exact m.2
  · have t := prev_double (x-1) (by omega)
    rw [show x-1-1 = x-2 by omega,show P (x-1)-2 = f x-1 by unfold f; omega,
        show P (x-1)-1 = f x by unfold f; omega,r] at t
    exact Bool.eq_iff_iff.mpr t.symm

theorem source (p : Shift n 5 8 d) :
    ∃ x, 5 < x ∧ phs (n+1) 5 = phs (n+1) x ∧ 5+d = f x ∧
      k (x-1) = false ∧ k (f x) = true ∧ k (f x-1) = k (x-2) ∧
      (k 8 = k (8+d) ↔ k x = true) := by
  obtain ⟨v,t,g,_⟩ := decode p (by decide : 1 ≤ 5) le_rfl (by decide) (by decide)
  let x := 5+v
  have hx : 5 < x := Nat.lt_add_of_pos_right t.pos
  change P x = 7+d at g
  have h : k (x-1) = false := by
    have q := prev_double x (by omega)
    rw [show P x-2 = 5+d by omega,show P x-1 = 6+d by omega,
      ← p.letter (x := 5) (by decide) (by decide),← p.letter (x := 6) (by decide) (by decide)] at q
    exact Bool.eq_false_iff.mpr (fun l => (by decide : k 5 ≠ k 6) (q.mp l))
  have z := backward hx t.bits h
  refine ⟨x,hx,t.bits,by unfold f; omega,h,z.2.1,z.2.2,?_⟩
  rw [SQ.run_len,show P x+1 = 8+d by omega,g,← p.letter (x := 7) (by decide) (by decide),
      show k 7 = k 8 by decide,eq_comm]

theorem doubleSource (p : Shift n 5 13 d) :
    ∃ x, 5 < x ∧ phs (n+2) 5 = phs (n+2) x ∧
      k (x-2) = false ∧ k (x-1) = false ∧ k (x-3) = true ∧
      phs (n+1) 5 = phs (n+1) (f x) ∧ f (f x) = P (P x)-5 ∧ P (P x)-5 = 5+d ∧
      seg (P x-3) (P x) = [false,true,false] ∧
      seg (5+d) (P (P x)) = [true,false,true,true,false] := by
  obtain ⟨v,t,l,r⟩ := decode p (by decide : 1 ≤ 4) (by decide : 4 ≤ 8) (by decide) (by decide)
  obtain ⟨w,q,_,g⟩ := decode t (by decide : 1 ≤ 3) (by decide : 3 ≤ 5) (by decide) (by decide)
  let x := 5+w
  have hx : 5 < x := Nat.lt_add_of_pos_right q.pos
  have m : phs (n+2) 5 = phs (n+2) x := (q.inner (by decide : 3 ≤ 5) le_rfl le_rfl).bits
  have a : k (x-2) = false := by
    rw [show x-2 = 3+w by unfold x; omega,← q.letter (by decide) (by decide)]; decide
  have b : k (x-1) = false := by
    rw [show x-1 = 4+w by unfold x; omega,← q.letter (by decide) (by decide)]; decide
  have c := no_111 (x-3)
  rw [show x-3+1 = x-2 by omega,show x-3+2 = x-1 by omega,a,b] at c
  change P x = 7+v at g
  have pf : P (7+v) = 10+d := by
    have h1 := P_eq_add (by decide : 4 ≤ 7)
    have h2 := P_eq_add (show 4+v ≤ 7+v by omega)
    rw [← (t.inner le_rfl (by decide : 4 ≤ 7) (by decide)).eq] at h2
    rw [l] at h2
    have : P 7 = 10 := by decide
    omega
  have ps : P (5+v) = 7+d := by
    have h1 := P_eq_add (by decide : 4 ≤ 5)
    have h2 := P_eq_add (show 4+v ≤ 5+v by omega)
    rw [← (t.inner le_rfl (by decide : 4 ≤ 5) (by decide)).eq,l] at h2
    have : P 5 = 7 := by decide
    omega
  refine ⟨x,hx,m,a,b,c.resolve_right (by decide),(backward hx m b).1,?_,?_,?_,?_⟩
  · rw [show f x = 5+v by unfold f; omega]
    unfold f
    rw [g,pf,ps]; omega
  · rw [g,pf]; omega
  · rw [show P x-3 = 4+v by omega,g,← (t.inner le_rfl (by decide : 4 ≤ 7) (by decide)).eq]
    decide
  · rw [g,pf,← (p.inner le_rfl (by decide : 5 ≤ 10) (by decide)).eq]
    decide

theorem cutTwoRun {x : ℕ} (hx : 2 < x) (m : phs (n+2) 2 = phs (n+2) x) :
    (P x).bodd = true ∧ k (P x-1) = true ∧
    phs n 5 = phs n (P (P x)) ∧ k (P (P x)-2) = false ∧ k (P (P x)-1) = false := by
  simp only [phs_succ,List.cons.injEq] at m
  have odd : (P x).bodd = true := m.2.1.symm
  have px := le_P x
  have last : k (P x-1) = true := by rw [SQ.k_pred_P (by omega),← m.1]; rfl
  have eq := (prev_double (P x) (by omega)).mp last
  have b : k (P (P x)-1) = false := by rw [SQ.k_pred_P (by omega),odd]; rfl
  exact ⟨odd,last,m.2.2,eq.trans b,b⟩

#print axioms cutTwoRun
#print axioms doubleSource
#print axioms source
end Kol.Ages
