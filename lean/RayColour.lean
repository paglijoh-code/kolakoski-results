import RayStrip

/-! Finite colours. Depth budgets add when two classes are joined. -/
namespace Kol.Strips
open Finset
variable {A : ℕ → Prop} {m n h b : ℕ}

lemma binaryColour (p : Tree h (m+n) A) (f : ℕ → Prop) :
    Tree h m (fun i => A i ∧ f i) ∨ Tree h n (fun i => A i ∧ ¬ f i) := by
  classical
  induction m generalizing A with
  | zero =>
    rw [Nat.zero_add] at p
    by_cases e : ∃ i, A i ∧ f i
    · exact Or.inl e
    exact Or.inr (p.mono (fun i q => ⟨q,fun r => e ⟨i,q,r⟩⟩))
  | succ m ih =>
    rw [Nat.succ_add,Tree] at p
    obtain ⟨i,l,w,t⟩ := p
    by_cases e : Tree h n (fun j => A j ∧ ¬ f j)
    · exact Or.inr e
    left
    rw [Tree]
    refine ⟨i,l,w,?_⟩
    intro c
    rcases ih (t c) with a|b
    · exact a.mono (fun _ q => ⟨⟨q.1.1,q.2⟩,q.1.2⟩)
    exact (e (b.mono (fun _ q => ⟨q.1.1,q.2⟩))).elim

lemma monoColour {α : Type} (s : Finset α) (f : ℕ → α) (t : ∀ i, A i → f i ∈ s)
    (p : Tree h (b*s.card) A) : ∃ c, Tree h b (fun i => A i ∧ f i = c) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    obtain ⟨i,q⟩ := p.witness
    exact (notMem_empty (f i) (t i q)).elim
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha,Nat.mul_succ,Nat.add_comm] at p
    rcases binaryColour p (fun i => f i = a) with l|r
    · exact ⟨a,l⟩
    obtain ⟨c,q⟩ := ih (fun i e => (mem_insert.mp (t i e.1)).resolve_left e.2) r
    exact ⟨c,q.mono (fun _ e => ⟨e.1.1,e.2⟩)⟩

theorem coloured (inf : InfiniteMarks) (b : ℕ) (α : Type) [Finite α] :
    ∃ H B, ∀ a ≥ B, ∀ f : ℕ → α, ∃ c, Tree H b (fun i => Band a i ∧ f i = c) := by
  classical
  let _ := Fintype.ofFinite α
  obtain ⟨H,B,p⟩ := Rays.everyStrip inf (b*(univ : Finset α).card)
  exact ⟨H,B,fun a h f => monoColour univ f (fun _ _ => mem_univ _) (p a h)⟩

theorem ordered : Ordered := by
  intro inf b hb
  obtain ⟨H,B,p⟩ := coloured inf b (Fin 11 × Bool)
  refine ⟨H,B,?_⟩
  intro a ha f
  obtain ⟨c,t⟩ := p a ha (fun i => (f i,decide (i = P a)))
  obtain ⟨x,y,l,r,ne⟩ := t.two hb
  have z : c.2 = false := by
    have u := congrArg Prod.snd l.2
    have v := congrArg Prod.snd r.2
    by_contra! h
    simp [Bool.eq_true_of_not_eq_false h] at u v
    exact ne (u.trans v.symm)
  refine ⟨c.1,t.mono ?_⟩
  rintro i ⟨⟨lo,hi⟩,eq⟩
  have e := congrArg Prod.snd eq
  simp [z] at e
  exact ⟨lo,lt_of_le_of_ne hi e,congrArg Prod.fst eq⟩

theorem fullBranching (w : WholeStrip) : Rich := richness ordered w

#print axioms ordered
#print axioms fullBranching
end Kol.Strips
