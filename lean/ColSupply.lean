import ColPad
namespace Kol.Columns
open Filter

/-- Only the B component of Theorem A(b) is needed. -/
def Supply12 := ∀ w : Word, DB.Smooth w → 256869295 ≤ w.length → seedWord 12 <:+: w
abbrev Fourteen := Covers (ones 14) 14 1 (seedWord 12)
abbrev Sixteen := Covers bits4 13 2 (seedWord 14)

lemma start (s : Supply12) (a : ℕ) :
    ∃ u v, Inside a 0 u v ∧ seg u v = seedWord 12 := by
  let x := a+3
  let y := x+256869295
  obtain ⟨p,q,e⟩ := s (seg x y) (DB.smooth_seg _ _) (by rw [length_seg]; unfold y; omega)
  let u := x+p.length
  let v := u+(seedWord 12).length
  have len := congrArg List.length e
  simp only [List.length_append,length_seg] at len
  have b : x ≤ u := by unfold u; omega
  have c : u ≤ v := by unfold v; omega
  have d : v ≤ y := by unfold v u y at *; omega
  refine ⟨u,v,⟨b,c,?_⟩,?_⟩
  · change v+3 ≤ a+D
    unfold D y x at *
    omega
  rw [← seg_append b (c.trans d),← seg_append c d] at e
  have t := congrArg (fun w : Word => (w.drop p.length).take (seedWord 12).length) e
  have l : (seg x u).length = p.length := by rw [length_seg]; unfold u; omega
  have r : (seg u v).length = (seedWord 12).length := by rw [length_seg]; unfold v; omega
  simp only [List.append_assoc] at t
  simpa [← l,← r] using t.symm

theorem supply (s : Supply12) (f : Fourteen) (g : Sixteen) (a : ℕ) :
    Block (fun y => phs 16 y = bits4) 45 a := by
  obtain ⟨u,v,i,e⟩ := start s a
  obtain ⟨j,b,x,k,p⟩ := f.real i e
  change phs 14 x = ones 14 at p
  obtain ⟨l,r,m,w⟩ := makeSeed 14 k p
  obtain ⟨n,c,z,o,t⟩ := g.real m w
  obtain ⟨lo,_,hi⟩ := o
  exact ⟨0+j+14+n,by omega,z,by omega,by omega,t⟩

theorem count16 (s : Supply12) (f : Fourteen) (g : Sixteen) (x : ℕ) :
    (P x-x)/D ≤ ((Finset.Ioo x (P^[45] x)).filter (fun y => phs 16 y = bits4)).card :=
  countBlocks (fun a _ => supply s f g a)

theorem lower16 (s : Supply12) (f : Fourteen) (g : Sixteen) :
    (1.34/10^19 : ℝ) < density (fun y => phs 16 y = bits4) :=
  crude (Eventually.of_forall (supply s f g))

theorem improved {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂)
    (s : Supply12) (f : Fourteen) (g : Sixteen) :
    (2.31 / 10^17 : ℝ) < density (fun y => phs 16 y = bits4) ∧
    (1.499975-1 : ℝ)/(D*1.500025^48) ≤ @density joint (Classical.decPred _) :=
  sharp h₁ h₂ (Eventually.of_forall (supply s f g))

#print axioms count16
#print axioms lower16
#print axioms improved
end Kol.Columns
