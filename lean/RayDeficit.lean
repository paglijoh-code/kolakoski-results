import RayFew

namespace Kol.Rays
open Kol.Strips Kol.Seeds Finset
variable {C : Set Ray} {G b L H : ℕ} {x : Ray}

def AtWord (w : Word) : Set Ray :=
  {z | ∀ n B, ∃ y ≥ B, seg y (y+w.length) = w ∧ Near n (mark y) z}

theorem deficient (w : Word) (G b : ℕ) :
    ∃ S : Finset Ray, S.card ≤ 2^(G+b) ∧
      ∀ x ∈ AtWord w, Few (AtWord w) G b x → x ∈ S := by
  let K := {x ∈ AtWord w | Few (AtWord w) G b x}
  have real (x : Ray) (l : x ∈ K) : Realized x := by
    intro n
    obtain ⟨y,_,_,q⟩ := l.1 n 0
    exact ⟨y,q⟩
  have low (x : Ray) (l : x ∈ K) : Few K 0 (G+b) x := by
    intro T t
    apply forget l.2 T
    intro i e
    obtain ⟨y,h,u,v⟩ := (t i e).2
    exact ⟨Nat.zero_le _,y,h.1,u,v⟩
  obtain ⟨S,c,p⟩ := budget K real _ low
  exact ⟨S,c,fun z h q => p _ ⟨h,q⟩⟩

def LateAt (a i : ℕ) (w : Word) := ∀ B, ∃ y ≥ B, a < y ∧ seg y (y+w.length) = w ∧ Split a y i

def Deficit (a G H b : ℕ) (w : Word) := ∀ T : Finset ℕ,
    (∀ i ∈ T, G ≤ i ∧ i ≤ H ∧ LateAt a i w) → T.card ≤ b

lemma limitFew (w : Word)
    (p : ∀ n, ∃ a H, n ≤ H ∧ Near n (mark a) x ∧ Deficit a G H b w) :
    Few (AtWord w) G b x := by
  intro T t
  obtain ⟨a,H,l,h,q⟩ := p (T.sup id + 1)
  apply q T
  intro i hi
  have u : i ≤ T.sup id := le_sup (f := id) hi
  obtain ⟨g,y,r,e,d⟩ := t i hi
  refine ⟨g,by omega,?_⟩
  intro B
  obtain ⟨z,v,k,j⟩ := r (i+1) (B+a+1)
  refine ⟨z,by omega,by omega,k,(h i (by omega)).trans (e.trans (j _ (by omega)).symm),?_⟩
  intro s
  exact d (((h _ (by omega)).symm.trans s).trans (j _ le_rfl))

#print axioms deficient
#print axioms limitFew
end Kol.Rays
