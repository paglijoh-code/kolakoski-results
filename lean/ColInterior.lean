import ColSupply
import ColSeeds

namespace Kol.Columns

/-- In place of the quantitative smooth-word bound we may spend 85 levels
to produce the first seed directly in the image of the starting block. -/
lemma stay {a h x : ℕ} (rs : Word) (i : Inside a h x x) :
    Inside a (h+rs.length) (cut rs x) (cut rs x) := by
  induction rs generalizing h x with
  | nil => exact i
  | cons b rs ih =>
    rw [List.length_cons,show h+(rs.length+1) = h+1+rs.length by omega,cut]
    cases b
    · exact ih i.image
    · exact ih (i.pad.sub (by simp; omega) le_rfl le_rfl)

lemma initial (a : ℕ) : ∃ u v, Inside a 85 u v ∧ seg u v = seedWord 12 := by
  have i : Inside a 0 (a+3) (a+3) := ⟨le_rfl,le_rfl,by change a+3+3 ≤ a+D; unfold D; omega⟩
  obtain ⟨rs,l,h⟩ := lemma5 (phs 85 (a+3)) (length_phs _ _)
  have p := stay rs i
  rw [l] at p
  have e : phs 12 (cut rs (a+3)) = ones 12 := by rw [← actual,l]; exact h
  exact makeSeed 12 p e

lemma deep (f : Fourteen) (g : Sixteen) (a : ℕ) :
    Block (fun y => phs 16 y = bits4) 130 a := by
  obtain ⟨u,v,i,e⟩ := initial a
  obtain ⟨j,b,x,k,p⟩ := f.real i e
  change phs 14 x = ones 14 at p
  obtain ⟨l,r,m,w⟩ := makeSeed 14 k p
  obtain ⟨n,c,z,o,t⟩ := g.real m w
  obtain ⟨lo,_,hi⟩ := o
  exact ⟨85+j+14+n,by omega,z,by omega,by omega,t⟩

lemma deeper (f : Fourteen) (g : Sixteen) (a : ℕ) (l : 4 < a) :
    Block joint 133 a := by
  obtain ⟨h,u,y,r,t,e⟩ := deep f g a
  have strict : StrictMono P := by
    intro i j hij
    have := Ages.expand (le_of_lt hij)
    omega
  have m := strict.iterate 3
  refine ⟨3+h,by omega,P^[3] y,?_,?_,site15 ((l.trans_le (le_P_iter h a)).trans r) e⟩
  · rw [Function.iterate_add_apply]; exact m r
  · rw [Function.iterate_add_apply]; exact m t

#print axioms deep
end Kol.Columns
