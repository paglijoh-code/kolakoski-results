import OddFinite

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

open Kol.Strips Kol.Rays
open Kol.OddChoice

lemma finiteImage {α β : Type} {A : Set ℕ} {f : ℕ → α} {g : ℕ → β}
    (p : (f '' A).Finite) (e : ∀ x ∈ A, ∀ y ∈ A, f x = f y → g x = g y) :
    (g '' A).Finite := by
  have u : ∀ a ∈ f '' A, ∃ i ∈ A, f i = a := fun _ h => h
  choose! t h using u
  apply (p.image (g ∘ t)).subset
  rintro _ ⟨x,l,rfl⟩
  have z : f x ∈ f '' A := ⟨x,l,rfl⟩
  exact ⟨_,z,e _ (h _ z).1 x l (h _ z).2⟩

lemma same (p : Source x) (r : Source y) : seq x = seq y ↔ mark x = mark y := by
  constructor
  · intro e
    funext i
    exact truncBits (Nat.le_succ i) ((prefixBits p r i).mp (by rw [e]; exact fun _ _ => rfl))
  intro h
  funext i
  exact (prefixBits p r (i+1)).mpr (congrFun h _) i (by omega)

lemma actualFinite (p : {s | OddChoice.Limit s}.Finite) : (seq '' {x | Source x}).Finite := by
  obtain ⟨N,t⟩ := lateActual p
  apply (p.union ((Set.finite_Iio N).image seq)).subset
  rintro _ ⟨x,l,rfl⟩
  rcases lt_or_ge x N with h|h
  · exact Or.inr ⟨x,h,rfl⟩
  exact Or.inl (t _ h l)

lemma columnFinite (p : {s | OddChoice.Limit s}.Finite) : (Set.range mark).Finite := by
  classical
  have t := finiteImage (g := mark) (actualFinite p) (fun _ l _ r => (same l r).mp)
  let E := t.toFinset
  apply (reach E 5).finite_toSet.subset
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,l,h,r⟩ := everySix x
  have u : mark y ∈ E := t.mem_toFinset.mpr ⟨y,r,rfl⟩
  by_contra no
  obtain ⟨n,w⟩ := Rays.isolated (reach E 5).finite_toSet no
  obtain ⟨z,m,g⟩ := localize (E := E) (x := y) (y := x) ⟨_,u,Near.refl n _⟩ h (by omega)
  exact w n le_rfl z m g

lemma limitFinite (p : (Set.range mark).Finite) : {s | OddChoice.Limit s}.Finite := by
  have t := finiteImage (g := seq) (A := {x | Source x})
    (p.subset (Set.image_subset_range _ _)) (fun _ l _ r => (same l r).mpr)
  apply t.subset
  intro s h
  by_contra no
  obtain ⟨n,r⟩ := OddChoice.distinguish _ (t.insert s)
  obtain ⟨x,_,l,e⟩ := (show OddChoice.Limit s from h) n 0
  have m : seq x ∈ seq '' {x | Source x} := ⟨x,l,rfl⟩
  exact no ((r s (Set.mem_insert _ _) _ (Set.mem_insert_of_mem _ m) e).symm ▸ m)

theorem finite_iff : {s | OddChoice.Limit s}.Finite ↔ (Set.range mark).Finite :=
  ⟨columnFinite,limitFinite⟩

#print axioms finite_iff
end Kol.OddChoice
