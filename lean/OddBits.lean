import OddStep

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

def Agree (n : ℕ) (s t : ℕ → Bool) := ∀ i < n, s i = t i

lemma seqStep (x i : ℕ) : seq x (i+1) = seq (child x) i :=
  by rw [seq,Function.iterate_succ_apply]; rfl

lemma children (p : Source x) (r : Source y) (e : choice x = choice y) (q : ℕ) :
    phs q (child x) = phs q (child y) ↔ phs q (P x) = phs q (P y) := by
  obtain ⟨u,v,w,_⟩ := shape p
  obtain ⟨a,b,c,_⟩ := shape r
  have l := p.pos
  have g := r.pos
  have := le_P x
  have := le_P y
  unfold child
  rw [e]
  split
  · have t := Dek.phs_step_iff (m := q) (u.trans a.symm)
    rw [show left x+1 = P x by unfold left; omega,show left y+1 = P y by unfold left; omega] at t
    exact t.symm
  exact (Dek.phs_step_iff (w.trans c.symm)).trans (Dek.phs_step_iff (v.trans b.symm))

theorem prefixBits (p : Source x) (r : Source y) (n : ℕ) :
    Agree n (seq x) (seq y) ↔ phs (n+1) x = phs (n+1) y := by
  induction n generalizing x y with
  | zero => simp [Agree,p.1,r.1,phs]
  | succ n ih =>
    rw [phs_succ (n+1) x,phs_succ (n+1) y,List.cons.injEq,p.1,r.1]
    constructor
    · intro h
      have e : choice x = choice y := h 0 (by omega)
      refine ⟨rfl,(children p r e _).mp ((ih (childSource p) (childSource r)).mp ?_)⟩
      intro i l
      rw [← seqStep,← seqStep]
      exact h _ (by omega)
    rintro ⟨_,h⟩ i l
    have e : choice x = choice y := by
      rw [phs_succ n (P x),phs_succ n (P y)] at h
      exact (List.cons.inj h).1
    cases i with
    | zero => exact e
    | succ i =>
      rw [seqStep,seqStep]
      exact (ih (childSource p) (childSource r)).mpr ((children p r e _).mpr h) i (by omega)

def Limit (s : ℕ → Bool) := ∀ n N, ∃ x ≥ N, Source x ∧ Agree n s (seq x)

theorem realized (p : Source x) : Limit (seq x) ↔ Strong x (x+1) := by
  constructor
  · intro h q N
    obtain ⟨y,l,r,a⟩ := h q (x+N+1)
    have b := (prefixBits p r q).mp a
    refine ⟨y-x,by omega,by omega,?_,?_⟩
    · rw [show x+1+(y-x) = y+1 by omega,Nat.add_sub_of_le (by omega : x ≤ y),
        seg_single,seg_single,p.2,r.2]
    · rw [Nat.add_sub_of_le (by omega : x ≤ y)]
      exact truncBits (by omega) b
  intro h n N
  obtain ⟨d,l,t⟩ := h (n+1) N
  have e := t.bits
  rw [phs_succ,phs_succ,List.cons.injEq] at e
  have r : Source (x+d) := ⟨e.1.symm.trans p.1,(t.letter le_rfl (by omega)).symm.trans p.2⟩
  exact ⟨x+d,by omega,r,(prefixBits p r n).mpr t.bits⟩

lemma fixed : seq 2 = fun _ => true := by
  funext i
  induction i with
  | zero => decide
  | succ i ih => rw [seqStep]; exact ih

theorem allLeft : Limit (fun _ => true) ↔ Hrec := by
  rw [← fixed,realized (by unfold Source; decide : Source 2)]
  exact ⟨fun h => forwardSiteThree.mp h.forward,
    fun h => allTail (recurrence.mp h) le_rfl (by decide)⟩

#print axioms prefixBits
#print axioms allLeft
end Kol.OddChoice
