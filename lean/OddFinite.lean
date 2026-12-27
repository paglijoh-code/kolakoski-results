import OddSix
import RayLocal

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

variable {s t : Codes}

lemma distinguish (F : Set Codes) (p : F.Finite) :
    ∃ n, ∀ x ∈ F, ∀ y ∈ F, Agree n x y → x = y := by
  obtain ⟨n,h⟩ := Rays.threshold (p.prod p) (fun z m => Agree m z.1 z.2 → z.1 = z.2) (by
    rintro ⟨x,y⟩ _
    by_cases e : x = y
    · exact ⟨0,fun _ _ _ => e⟩
    obtain ⟨j,d⟩ := Function.ne_iff.mp e
    exact ⟨j+1,fun _ l t => (d (t j l)).elim⟩)
  exact ⟨n,fun x l y r => h n le_rfl (x,y) ⟨l,r⟩⟩

lemma allowedPrefix (n : ℕ) : ∃ N, ∀ x ≥ N, Source x → ∃ s, Limit s ∧ Agree n (seq x) s := by
  classical
  obtain ⟨N,t⟩ := Strips.repeatKey (fun x => (decide (Source x),choices n x))
  refine ⟨N,?_⟩
  intro x l p
  let w := (choices n x).val
  have e : w.length = n := (choices n x).property
  have g (j : Fin w.length) : w.get j = seq x j.val := by
    rw [List.get_eq_getElem]
    simp [w,choices]
  have u : ∀ B, ∃ y ≥ B, Source y ∧ ∀ j : Fin w.length, seq y j.val = w.get j := by
    intro B
    obtain ⟨y,h,b⟩ := t x l B
    obtain ⟨f,r⟩ := Prod.mk.inj b
    have q : Source y := by simpa [p] using f
    refine ⟨y,h,q,fun j => ?_⟩
    rw [g]
    have z := congrArg (fun u : Block n => u.get ⟨j.val,by rw [← e]; exact j.isLt⟩) r
    simpa [choices,List.Vector.get] using! z
  obtain ⟨s,m,d⟩ := extendPrefix u
  exact ⟨s,m,fun i h => (g ⟨i,by omega⟩).symm.trans (d _).symm⟩

theorem lateActual (p : {s | Limit s}.Finite) : ∃ N, ∀ x ≥ N, Source x → Limit (seq x) := by
  obtain ⟨n,h⟩ := distinguish _ p
  obtain ⟨N,t⟩ := allowedPrefix (n+1)
  have all (i x : ℕ) (l : N+3 ≤ x) (r : Source x) (s : Codes)
      (m : Limit s) (a : Agree (n+1) (seq x) s) : seq x i = s i := by
    induction i generalizing x s with
    | zero => exact a 0 (by omega)
    | succ i ih =>
      have := childGrow (show 3 ≤ x by omega)
      obtain ⟨u,v,g⟩ := t (child x) (by omega) (childSource r)
      have eq : u = shift s := by
        apply h _ v _ (shifted m)
        intro j hj
        rw [← g j (by omega),← seqStep]
        exact a _ (by omega)
      subst u
      rw [seqStep]
      exact ih _ (by omega) (childSource r) _ v g
  refine ⟨N+3,?_⟩
  intro x l r
  obtain ⟨s,m,a⟩ := t x (by omega) r
  rwa [show seq x = s from funext fun i => all i x l r s m a]

#print axioms lateActual
end Kol.OddChoice
