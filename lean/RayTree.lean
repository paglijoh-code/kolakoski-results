import RayCluster

namespace Kol.Rays
open Kol.Strips Kol.Seeds Filter
variable {x y z : Ray} {C F K : Set Ray} {m n h b : ℕ}
variable {U : Ultrafilter ℕ} {A : ℕ → ℕ → Prop}

lemma higher {T : ℕ → Prop} (p : Tree h b T) (l : h ≤ n) : Tree n b T := by
  induction b generalizing T with
  | zero => exact p
  | succ b ih =>
    rw [Strips.Tree] at p ⊢
    obtain ⟨i,q,w,t⟩ := p
    exact ⟨i,by omega,w,fun c => ih (t c)⟩

lemma append (p : Realized x) (i : ℕ) : ∃ c, x (i+1) = child c (x i) := by
  obtain ⟨j,h⟩ := p (i+1)
  rw [← h _ le_rfl,← h i (by omega)]
  exact ⟨_,snoc i j⟩

lemma forkAt (p : Realized x) (q : Realized y) (ne : x ≠ y) :
    ∃ i w, ∀ c, x (i+1) = child c w ∨ y (i+1) = child c w := by
  classical
  have diff : ∃ i, x i ≠ y i := by
    by_contra! e
    exact ne (funext e)
  have bad := Nat.find_spec diff
  generalize h : Nat.find diff = k at bad
  cases k with
  | zero =>
    obtain ⟨j,l⟩ := p 0
    obtain ⟨k,r⟩ := q 0
    apply (bad _).elim
    rw [← l _ le_rfl,← r _ le_rfl]
    simp [mark,phs]
  | succ i =>
    have eq := not_not.mp (Nat.find_min diff (show i < Nat.find diff by omega))
    obtain ⟨a,e⟩ := append p i
    obtain ⟨b,f⟩ := append q i
    rw [← eq] at f
    have d : a ≠ b := by intro t; rw [e,t,f] at bad; contradiction
    refine ⟨i,x i,?_⟩
    intro c
    rcases (show ∀ a b c : Bool, a ≠ b → a = c ∨ b = c by decide) a b c d with h|h
    · exact Or.inl (by rw [e,h])
    · exact Or.inr (by rw [f,h])

def Limit (U : Ultrafilter ℕ) (A : ℕ → ℕ → Prop) : Set Ray :=
  {z | ∀ n, ∀ᶠ j in U, ∃ x, A j x ∧ Near n (mark x) z}

def Support (U : Ultrafilter ℕ) (A : ℕ → ℕ → Prop) (b : ℕ) (z : Ray) :=
  ∀ n, ∃ H, ∀ᶠ j in U, Tree H b (fun x => A j x ∧ Near n (mark x) z)

lemma splitSupport (p : Large C) (s : ∀ x ∈ C, Support U A b x) (t : z ∈ Acc C) :
    Support U A (b+1) z := by
  intro n
  obtain ⟨x,l,_,f⟩ := occurs t n Set.finite_empty
  obtain ⟨y,r,d,g⟩ := occurs t n (Set.finite_singleton x)
  obtain ⟨i,w,choice⟩ := forkAt (p.2.2 _ l) (p.2.2 _ r) (Ne.symm d)
  obtain ⟨u,a⟩ := s _ l (n+i+1)
  obtain ⟨v,e⟩ := s _ r (n+i+1)
  refine ⟨u+v+i+1,?_⟩
  filter_upwards [a,e] with j a1 a2
  rw [Strips.Tree]
  refine ⟨i,by omega,w,?_⟩
  intro c
  rcases choice c with eq|eq
  · apply higher _ (show u ≤ u+v+i+1 by omega)
    exact a1.mono (fun m h => ⟨⟨h.1,(h.2.down (by omega)).trans f⟩,
      (h.2 (i+1) (by omega)).trans eq⟩)
  · apply higher _ (show v ≤ u+v+i+1 by omega)
    exact a2.mono (fun m h => ⟨⟨h.1,(h.2.down (by omega)).trans g⟩,
      (h.2 (i+1) (by omega)).trans eq⟩)

theorem trees (p : Large C) (sub : C ⊆ Limit U A) (b : ℕ) :
    ∃ H, ∀ᶠ j in U, Tree H b (A j) := by
  have aux (k : ℕ) : ∃ D, Large D ∧ ∀ z ∈ D, Support U A k z := by
    induction k with
    | zero => exact ⟨C,p,fun x h n => ⟨n,sub h n⟩⟩
    | succ k ih =>
      obtain ⟨D,l,r⟩ := ih
      obtain ⟨E,h,t⟩ := derivative l
      exact ⟨E,h,fun _ e => splitSupport l r (t e)⟩
  obtain ⟨D,l,r⟩ := aux b
  obtain ⟨x,h⟩ := l.1.nonempty
  obtain ⟨H,t⟩ := r x h 0
  exact ⟨H,t.mono fun _ q => q.mono (fun _ e => e.1)⟩

#print axioms trees
end Kol.Rays
