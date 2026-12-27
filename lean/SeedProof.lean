import SeedHit
import SeedTable
import ReturnPads

namespace Kol.Seeds
open Kol.Dek Kol.ReturnPads

def Later (x : ℕ) := ∃ a b d, (a = 9 ∧ b = 9 ∨ a = 10 ∧ b = 11 ∨ a = 11 ∧ b = 12) ∧
  x ≤ a + d ∧ Shift 8 a b d

lemma growth (x : ℕ) (hx : 2 ≤ x) : x < P x := by
  induction x, hx using Nat.le_induction with
  | base => rw [P_two]; decide
  | succ x _ ih => have := MR.P_lt_succ' x; omega

lemma from_target (x : ℕ) (hx : 13 ≤ x) (h : phs 9 x ∈ targets 9 false) : Later x := by
  have hp := growth x (by omega)
  have hl : k (P x - 1) = !x.bodd := by
    rw [MR.k_P_pred (by omega)]
    cases x with
    | zero => omega
    | succ x => simp [Nat.bodd_succ]
  have right (hr : x.bodd = true) (he : phs 8 (P x) = phs 8 11) : Later x := by
    refine ⟨11,12,P x-11,Or.inr (Or.inr ⟨rfl,rfl⟩),by omega,?_⟩
    constructor
    · omega
    · rw [show 11 + (P x-11) = P x by omega,show 12 + (P x-11) = P x+1 by omega,
        seg_single, seg_single,k_P,hr,small.2.2.2]
    · rw [show 11 + (P x-11) = P x by omega, he]
  have left (a : ℕ) (ha : a = 10 ∨ a = 11) (hb : x.bodd = false)
      (he : phs 8 (P x) = phs 8 (a+1)) : Later x := by
    have hk : k a = k (P x - 1) := by
      rw [hl,hb]; rcases ha with rfl|rfl
      · exact small.2.2.1
      · exact small.2.2.2
    refine ⟨a,a+1,P x-1-a,by omega,by omega,?_⟩
    constructor
    · omega
    · rw [show a+1+(P x-1-a) = (a+(P x-1-a))+1 by omega, seg_single,seg_single,
        show a+(P x-1-a) = P x-1 by omega,hk]
    · rw [show a+(P x-1-a) = P x-1 by omega, ← phs_step_iff hk,
        Nat.sub_add_cancel (by omega), he]
  simp only [targets, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h|h|h
  · refine ⟨9,9,x-9,Or.inl ⟨rfl,rfl⟩,by omega,?_⟩
    constructor
    · omega
    · rw [seg_self,seg_self]
    · rw [show 9+(x-9) = x by omega]; exact ((phs_add_iff 1 8 9 x).mp h).1.symm
  · rw [phs_succ, phs_succ 8 8, small.2.1, List.cons.injEq] at h
    exact left 11 (by decide) h.1 h.2
  · rw [phs_succ, List.cons.injEq] at h
    exact left 10 (by decide) h.1 h.2
  · rw [phs_succ, List.cons.injEq] at h
    exact right h.1 h.2

lemma descend (j x : ℕ) (hx : 13 ≤ x) (h : Hit 9 false j x) : Later x := by
  induction j generalizing x with
  | zero => exact from_target x hx h
  | succ j ih =>
    have := growth x (by omega)
    rw [Hit] at h
    rcases h with h|h|h|h
    · exact ih x hx h
    all_goals
      obtain ⟨a,b,d,s,l,t⟩ := ih _ (by omega) h
      exact ⟨a,b,d,s,by omega,t⟩

theorem finite_consequence (x : ℕ) (hx : 13 ≤ x) : Later x :=
  descend 14 x hx (forward_hit x (by omega))

#print axioms finite_consequence
end Kol.Seeds
