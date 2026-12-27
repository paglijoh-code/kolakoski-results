import ColLift
namespace Kol.Columns.Balance

lemma lastEdge {G : Edges} {b : Bool} {s : Word}
    (h : live (lift G) ((!b)::Bf [b] s)) : G s b := by
  obtain ⟨t,a,e,p⟩ := h.1
  cases t with
  | nil => exact False.elim e
  | cons c t =>
    rw [crossOne,List.cons.injEq,Bool.not_inj_iff] at p
    obtain ⟨rfl,p⟩ := p
    have inj : Function.Injective (Bf [c]) := Function.LeftInverse.injective (Binvf_Bf [c])
    cases a with
    | false =>
      have eq : t = s := inj p
      exact eq ▸ e.1
    | true =>
      have eq : Bf [c] t = s := inj p
      exact eq ▸ e.2 rfl

lemma firstRound (G : Edges) (s : Word) (a : Bool) :
    trim (lift G) s a ↔ live (lift G) s ∧ live (lift G) (Bf [a] s) := by
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨u,v⟩ := h
  obtain ⟨d,e⟩ := u.2
  cases s with
  | nil => exact False.elim e
  | cons b s =>
    refine ⟨e.1,?_⟩
    rintro rfl
    rw [crossOne] at v
    exact lastEdge v

/-- Vertices retained after a positive number of rounds. -/
def kept (G : Edges) (r : ℕ) (s : Word) := live (trim^[r] (lift G)) s

theorem b2 (G : Edges) (r : ℕ) (s : Word) (a : Bool) :
    liftTrim (r+1) G s a ↔ kept G r s ∧ kept G r (Bf [a] s) := by
  induction r generalizing s a with
  | zero => exact firstRound G s a
  | succ r ih =>
    have e : liftTrim (r+1+1) G = trim (liftTrim (r+1) G) :=
      Function.iterate_succ_apply' _ _ _
    rw [e]
    refine ⟨fun h => h.2,fun h => ⟨(ih s a).mpr ?_,h⟩⟩
    have prev (t : Word) (v : kept G (r+1) t) : kept G r t := by
      obtain ⟨d,p⟩ := v.2
      exact ((ih t d).mp p).1
    exact ⟨prev _ h.1,prev _ h.2⟩

#print axioms b2
end Kol.Columns.Balance
