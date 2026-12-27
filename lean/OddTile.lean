import OddFull

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

open Kol.Seeds List

lemma contains (c : Bool) (ts : Word) : ∃ t A B : Word,
    W true (false::t) = A ++ W c ts ++ B := by
  have e (v : Word) : W true (false::false::v) = W false v ++ W true (Bf [false] v) :=
    Wf_append [false] [true] v
  cases c
  · exact ⟨false::ts,[],_,e ts⟩
  refine ⟨false::Binvf [false] ts,W false (Binvf [false] ts),[],?_⟩
  rw [e,Bf_Binvf,List.append_nil]

theorem toDekking (h : Full) : Universal := by
  intro w hw
  obtain ⟨c,ts,A,B,e,_,_⟩ := OM.tile_embedding w hw 0
  obtain ⟨t,U,V,g⟩ := contains c ts
  obtain ⟨x,_,p,r⟩ := exhaust.mp h t.length 0 ⟨t,rfl⟩
  have f : phs t.length (P x) = t := congrArg Subtype.val r
  have a := Wf_seg (t.length+1) (Nat.le_succ x)
  rw [seg_single,p.2,phs_succ t.length x,p.1,f,← W,g,e] at a
  have b : U ++ (A ++ w ++ B) ++ V = (U ++ A) ++ w ++ (B ++ V) := by simp
  rw [b] at a
  let y := P^[t.length+1] x
  let z := P^[t.length+1] (x+1)
  change (U ++ A) ++ w ++ (B ++ V) = seg y z at a
  have l := congrArg List.length a
  rw [length_append,length_append,length_seg] at l
  have yz : y ≤ z := P_iter_mono _ (Nat.le_succ x)
  refine ⟨y+(U++A).length,?_⟩
  rw [← PL.seg_take (b := z) (by omega),← PL.seg_drop,← a,append_assoc,drop_left,take_left]

theorem full_iff : Full ↔ Universal := ⟨toDekking,fromDekking⟩

#print axioms full_iff
end Kol.OddChoice
