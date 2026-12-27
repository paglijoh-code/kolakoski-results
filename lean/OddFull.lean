import OddLimit
import KolakoskiCore.TileEmbed

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

open Kol.Seeds

abbrev Block (n : ℕ) := List.Vector Bool n
def choices (n x : ℕ) : Block n := ⟨List.ofFn (fun i : Fin n => seq x i.val),by simp⟩
def bits (n x : ℕ) : Block n := ⟨phs n (P x),length_phs _ _⟩

lemma link (p : Source x) (r : Source y) (n : ℕ) :
    choices n x = choices n y ↔ bits n x = bits n y := by
  have e : choices n x = choices n y ↔ Agree n (seq x) (seq y) := by
    constructor
    · intro h i l
      have z := congrArg (fun w : Block n => w.get ⟨i,l⟩) h
      simpa [choices,List.Vector.get] using! z
    intro h
    apply Subtype.ext
    exact congrArg List.ofFn (funext fun i : Fin n => h i i.isLt)
  rw [e,prefixBits p r,phs_succ n x,phs_succ n y,p.1,r.1,List.cons.injEq,eq_self,true_and]
  exact ⟨fun t => Subtype.ext t,fun t => congrArg Subtype.val t⟩

lemma transfer {f g : ℕ → Block n} (p : ∀ x y, Source x → Source y → (f x = f y ↔ g x = g y))
    (u : ∀ v, ∃ x ≥ N, Source x ∧ f x = v) : ∀ v, ∃ x ≥ N, Source x ∧ g x = v := by
  choose a l r t using u
  have inj : Function.Injective (fun v => g (a v)) := by
    intro v w e
    exact (t v).symm.trans (((p _ _ (r v) (r w)).mpr e).trans (t w))
  intro v
  obtain ⟨w,h⟩ := Finite.surjective_of_injective inj v
  exact ⟨_,l w,r w,h⟩

def Full := ∀ s : Codes, Limit s
def Every := ∀ (n N : ℕ) (v : Block n), ∃ x ≥ N, Source x ∧ bits n x = v

theorem exhaust : Full ↔ Every := by
  constructor
  · intro h n N
    apply transfer (f := choices n) (fun _ _ p r => link p r n)
    intro v
    let s : Codes := fun i => if l : i < n then v.get ⟨i,l⟩ else false
    obtain ⟨x,l,p,g⟩ := h s n N
    refine ⟨x,l,p,?_⟩
    apply List.Vector.ext
    intro i
    have t := g i i.isLt
    simpa [s,choices,List.Vector.get] using! t.symm
  intro h s n N
  let v : Block n := ⟨List.ofFn (fun i : Fin n => s i),by simp⟩
  obtain ⟨x,l,p,e⟩ := transfer (g := choices n) (fun _ _ p r => (link p r n).symm) (h n N) v
  refine ⟨x,l,p,?_⟩
  intro i t
  have z := congrArg (fun w : Block n => w.get ⟨i,t⟩) e
  simpa [choices,v,List.Vector.get] using! z.symm

theorem fromDekking (h : Universal) : Full := by
  apply exhaust.mpr
  intro n N v
  have sm : DB.Smooth [true] := by
    have e : seg 1 2 = [true] := by decide
    rw [← e]; exact DB.smooth_seg _ _
  obtain ⟨x,l,w,t⟩ := Breaks.prescribe h (false :: v.val) [true] sm N
  rw [List.length_cons,v.property,phs_succ,List.cons.injEq] at t
  rw [List.length_singleton,seg_single] at w
  exact ⟨x,l,⟨t.1,(List.cons.inj w).1⟩,Subtype.ext t.2⟩

#print axioms exhaust
#print axioms fromDekking
end Kol.OddChoice
