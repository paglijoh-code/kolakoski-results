import RankLevels

namespace Kol.Strips
open Kol.OM Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b x y u v i j m n q t L A : ℕ}

def ReturnsAt (A m : ℕ) : Set (Bool × Bool) :=
  {r | ∃ x y L : ℕ, A ≤ x ∧ x < y ∧ seg x (x+L) = seg y (y+L) ∧
    InB m (seg x (x+L)) ∧ r = dv (seg x y)}

theorem commonLine (c : Cap A m) :
    (∀ r ∈ ReturnsAt A m, (r.1 ^^ r.2) = false) ∨
    (∀ r ∈ ReturnsAt A m, r.1 = false) ∨ (∀ r ∈ ReturnsAt A m, r.2 = false) := by
  apply exists_functional
  rintro _ ⟨x,y,l,p,s,e,h,rfl⟩ _ ⟨u,v,k,d,t,f,g,rfl⟩ ind
  let b := y+l+v+k
  have a : y+l ≤ b := by unfold b; omega
  have j : v+k ≤ b := by unfold b; omega
  apply c A b le_rfl (by omega)
  rw [InB]
  refine ⟨_,x-A,y-A,_,u-A,v-A,by omega,by omega,h,g,
    inside p (by omega) (by omega),?_,inside d (by omega) (by omega),?_,?_⟩
  · rw [e]; exact inside (by omega) (by omega) a
  · rw [f]; exact inside (by omega) (by omega) j
  · rwa [portion p s.le (by omega),portion d t.le (by omega)]

lemma Uniform.down (p : Uniform q) (h : m ≤ q) : Uniform m := by
  obtain ⟨a,n,f⟩ := p
  exact ⟨a,n,fun x u b l => InB.mono h (f x u b l)⟩

theorem rankConsequence {w : List Bool} (s : DB.Smooth w)
    (o : ¬ ∃ a, seg a (a+w.length) = w) (inf : InfiniteMarks) :
    ∃ m q A, Frequent m ∧ Cap A m ∧ IsGreatest {r | Uniform r} q ∧ q < m ∧
      ∃ i ≤ 1, Excluded A m i ∧ Windows m q i := by
  obtain ⟨m,q,A,f,c,r,t⟩ := extrema s o
  have g : IsGreatest {r | Uniform r} q := by
    refine ⟨r,?_⟩
    intro k (h : Uniform k)
    by_contra! bad
    exact t (h.down bad)
  obtain ⟨i,l,e⟩ : ∃ i ≤ 1, Excluded A m i := by
    rcases uniformSide c with h|h
    · exact ⟨1,le_rfl,h⟩
    · exact ⟨0,by decide,h⟩
  have z := windows inf e l r
  exact ⟨m,q,A,f,c,g,strictRank c z,i,l,e,z⟩

#print axioms commonLine
#print axioms rankConsequence
end Kol.Strips
