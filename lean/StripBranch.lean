import StripTree

/-! The strip-returns application of the ordered-tree theorem. -/
namespace Kol.Strips
open Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z h g u v k t : ℕ}

def Ordered := InfiniteMarks → ∀ b > 0, ∃ H B, ∀ a ≥ B, ∀ color : ℕ → Fin 11,
    ∃ c, Tree H b (fun x => a ≤ x ∧ x < P a ∧ color x = c)

def Rich := ∀ b > 0, ∃ H, ∀ k ≥ H, Tree H b (fun x => phs k x ∈ branches k)

def tailColor (a x : ℕ) : Fin 11 := ⟨if P a-x ≤ 10 then P a-x else 0,by split <;> omega⟩

lemma uniqueColor (hx : x < P a) (hy : y < P a) (eq : tailColor a x = tailColor a y)
    (ne : x ≠ y) : (tailColor a x).val = 0 := by
  have e := congrArg Fin.val eq
  unfold tailColor at e ⊢
  simp only at e ⊢
  split_ifs at * <;> omega

theorem richness (ordered : Ordered) (w : WholeStrip) : Rich := by
  intro b hb
  obtain ⟨H,B,p⟩ := ordered (infinite w) b hb
  refine ⟨H,?_⟩
  intro k _
  obtain ⟨a,ha,r⟩ := branchStrip w k B
  obtain ⟨c,q⟩ := p a ha (tailColor a)
  obtain ⟨x,y,l,t,ne⟩ := q.two hb
  have h := uniqueColor l.2.1 t.2.1 (l.2.2.trans t.2.2.symm) ne
  rw [l.2.2] at h
  apply q.mono
  rintro z ⟨lo,hi,e⟩
  rw [← e] at h
  unfold tailColor at h
  simp only at h
  exact r z lo (by split at h <;> omega)

theorem divergence (p : Rich) :
    ∀ M : ℕ, ∃ H, ∀ k ≥ H, M < count (k+1)-count k := by
  intro M
  obtain ⟨H,r⟩ := p (M+1) (by omega)
  refine ⟨H,?_⟩
  intro k hk
  rw [count_step]
  exact lt_of_lt_of_le ((Nat.lt_succ_self _).trans (Nat.lt_two_pow_self (n := M+1)))
    ((r k hk).size hk _ (fun _ h => h))

theorem rigidity (ordered : Ordered)
    (low : ∃ M : ℕ, ∀ H, ∃ k ≥ H, count (k+1)-count k ≤ M) :
    ∃ B, ∀ a ≥ B, ∀ d > 0, seg a (P a) = seg (a+d) (P a+d) → mark a = mark (a+d) := by
  by_contra! w
  obtain ⟨M,t⟩ := low
  obtain ⟨H,h⟩ := divergence (richness ordered w) M
  obtain ⟨k,l,r⟩ := t H
  exact (h k l).not_ge r

#print axioms richness
#print axioms divergence
#print axioms rigidity
end Kol.Strips
