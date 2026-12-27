import RankPair

namespace Kol.Strips
open Kol.OM Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b x y u v i j m n q t L A : ℕ}

def Uniform (q : ℕ) := ∃ A n, ∀ x u : ℕ, A ≤ x → x+n ≤ u → InB q (seg x u)
def Frequent (m : ℕ) := ∀ A, ∃ x u : ℕ, A ≤ x ∧ x ≤ u ∧ InB m (seg x u)
def Cap (A m : ℕ) := ∀ x u : ℕ, A ≤ x → x ≤ u → ¬ InB (m+1) (seg x u)

lemma baseRank : Uniform 0 := by
  refine ⟨0,3,?_⟩
  intro x u _ l
  have h := FC.no3 x
  rw [← seg_append (show x ≤ x+3 by omega) l]
  have g : InB 0 (seg x (x+3)) := by
    rw [InB,seg_cons (by omega),seg_cons (by omega),seg_single]
    revert h
    cases k x <;> cases k (x+1) <;> cases k (x+2) <;> simp
  simpa using g.append [] (seg (x+3) u)

lemma Uniform.frequent (p : Uniform q) : Frequent q := by
  obtain ⟨B,n,l⟩ := p
  intro A
  exact ⟨A+B,A+B+n,by omega,by omega,l _ _ (by omega) le_rfl⟩

lemma topRank (f : ℕ → Prop) (z : f 0) (e : ∃ k, ¬ f k) :
    ∃ m, f m ∧ ¬ f (m+1) := by
  classical
  have h := Nat.find_spec e
  have pos : 0 < Nat.find e := by
    by_contra! l
    rw [show Nat.find e = 0 by omega] at h
    contradiction
  exact ⟨Nat.find e-1,Classical.byContradiction fun g => (Nat.find_min e (by omega)) g,
    by rwa [Nat.sub_add_cancel pos]⟩

theorem extrema {w : List Bool} (s : DB.Smooth w)
    (o : ¬ ∃ a, seg a (a+w.length) = w) :
    ∃ m q A, Frequent m ∧ Cap A m ∧ Uniform q ∧ ¬ Uniform (q+1) := by
  obtain ⟨h,y,p⟩ := misses_of_omitted s o
  have bound : ¬ Frequent (2^h-1) := by
    intro f
    obtain ⟨x,u,_,l,g⟩ := f 0
    exact rank_le p x (u-x) (by rwa [Nat.add_sub_of_le l])
  obtain ⟨m,f,g⟩ := topRank Frequent baseRank.frequent ⟨_,bound⟩
  obtain ⟨q,r,t⟩ := topRank Uniform baseRank ⟨_,fun z => g z.frequent⟩
  unfold Frequent at g
  push Not at g
  obtain ⟨A,b⟩ := g
  exact ⟨m,q,A,f,b,r,t⟩

def Excluded (A m i : ℕ) := ∀ b x u y v, Pair A b x u y v → Split x y i → ¬ InB m (seg x u)

lemma Pair.extend (p : Pair a b x u y v) (l : A ≤ a) (r : b ≤ n) : Pair A n x u y v :=
  ⟨l.trans p.lo,p.len,p.gap,p.pos,p.endLen,p.hi.trans r,p.same⟩

theorem uniformSide (c : Cap A m) : Excluded A m 1 ∨ Excluded A m 0 := by
  by_cases e : Excluded A m 1
  · exact .inl e
  unfold Excluded at e
  push Not at e
  obtain ⟨b,x,u,y,v,p,s,l⟩ := e
  right
  intro d z g w h r t k
  exact c A (b+d) le_rfl (p.lo.trans (p.len.trans (p.gap.trans
    (p.endLen.trans (p.hi.trans (by omega)))))) (raiseRank
      (p.extend le_rfl (Nat.le_add_right b d)) (r.extend le_rfl (Nat.le_add_left d b)) s t l k)

#print axioms extrema
#print axioms uniformSide
end Kol.Strips
