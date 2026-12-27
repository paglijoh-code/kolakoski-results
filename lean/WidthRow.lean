import StripBranch

/-! If the labelled cuts of one row recur within an earlier row, all later
rows reduce to finitely many earlier rows. -/
namespace Kol.Strips
open Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z h g u v k t : ℕ}

def Row (i x : ℕ) := Kol.u i ≤ x ∧ x < Kol.u (i+1)
def Covers (i j : ℕ) := ∀ x, Row i x → ∃ y, Row j y ∧ Kol.k x = Kol.k y ∧ Tie x y

lemma rowAt (h : 2 ≤ x) : ∃ i, Row i x := by
  have mono := strictMono_nat_of_lt_succ u_lt_succ
  have t : ∃ i, x < Kol.u i := ⟨x+1,(Nat.lt_succ_self _).trans_le (mono.id_le _)⟩
  have r := Nat.find_spec t
  generalize e : Nat.find t = n at r
  cases n with
  | zero => exact (h.not_gt r).elim
  | succ n => exact ⟨n,le_of_not_gt (Nat.find_min t (show n < Nat.find t by omega)),r⟩

lemma nextTie (h : Tie x y) : x.bodd = y.bodd ∧ Tie (P x) (P y) := by
  have step (n : ℕ) := h (n+1)
  simp only [phs_succ,List.cons.injEq] at step
  exact ⟨(step 0).1,fun i => (step i).2⟩

lemma childRow (p : Row i x) : Row (i+1) (P x) := by
  unfold Row
  rw [u_succ (i+1),u_succ i]
  exact ⟨P_mono p.1,BDK.P_lt (by simpa only [u_succ i] using p.2)⟩

lemma childTwo (p : Row i x) (h : Kol.k x = true) : Row (i+1) (P x+1) := by
  refine ⟨(childRow p).1.trans (Nat.le_succ _),?_⟩
  have t := P_mono (show x+1 ≤ Kol.u (i+1) from p.2)
  rw [P_succ,h,show val true = 2 by decide] at t
  rw [u_succ (i+1)]
  omega

lemma Covers.next (s : Covers i j) : Covers (i+1) (j+1) := by
  intro x h
  unfold Row at h
  rw [u_succ (i+1),u_succ i] at h
  let z := BDK.J x
  have p : P z ≤ x ∧ x < P (z+1) := BDK.J_spec _
  have r : Row i z := ⟨BDK.le_J h.1,RO.P_lt_iff.mp (by simpa only [u_succ i] using p.1.trans_lt h.2)⟩
  obtain ⟨y,q,c,t⟩ := s z r
  obtain ⟨b,w⟩ := nextTie t
  have f : Kol.k (P z) = Kol.k (P y) := by rw [k_P,k_P,b]
  by_cases e : P z = x
  · rw [← e]; exact ⟨P y,childRow q,f,w⟩
  have k2 : Kol.k z = true := by rcases SQ.P_step z with g|g <;> first | exact g.1 | omega
  have t2 := c.symm.trans k2
  have l := BDK.P_step z
  rw [show x = P z+1 by omega]
  exact ⟨P y+1,childTwo q t2,by rw [k_P_succ k2,k_P_succ t2,b],
    fun n => (Dek.phs_step_iff f).mpr (w n)⟩

theorem finiteFromRows (lt : j < i) (p : Covers i j) : ¬ InfiniteMarks := by
  have step (n : ℕ) : Covers (i+n) (j+n) := by
    induction n with
    | zero => exact p
    | succ n ih => exact ih.next
  have reduceRow (n x : ℕ) (h : Row n x) : ∃ y < Kol.u i, mark x = mark y := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      by_cases b : n < i
      · exact ⟨x,h.2.trans_le ((strictMono_nat_of_lt_succ u_lt_succ).monotone b),rfl⟩
      have q := step (n-i)
      rw [Nat.add_sub_of_le (by omega)] at q
      obtain ⟨y,r,_,e⟩ := q x h
      obtain ⟨z,l,t⟩ := ih (j+(n-i)) (by omega) y r
      exact ⟨z,l,(show mark x = mark y from funext e).trans t⟩
  have sub : Set.range mark ⊆ mark '' (Set.Iio (Kol.u i)) := by
    rintro _ ⟨x,rfl⟩
    by_cases b : 2 ≤ x
    · obtain ⟨n,h⟩ := rowAt b
      obtain ⟨y,l,e⟩ := reduceRow n x h
      exact ⟨y,l,e.symm⟩
    exact ⟨x,lt_of_lt_of_le (by omega : x < 2) (le_P_iter i 2),rfl⟩
  have z := ((Set.finite_Iio _).image mark).subset sub
  exact fun inf => @not_finite _ inf z.to_subtype

#print axioms finiteFromRows
end Kol.Strips
