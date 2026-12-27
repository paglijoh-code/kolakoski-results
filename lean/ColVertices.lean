import ColGraph

namespace Kol.Columns.Balance

abbrev Vertices := Word → Prop
def induced (V : Vertices) : Edges := fun s a => V s ∧ V (Bf [a] s)

lemma incoming (G : Edges) (s : Word) (b : Bool) :
    live (lift G) (b::s) ↔ G s b ∧ G (Binvf [!b] s) (!b) := by
  constructor
  · intro h
    obtain ⟨a,e⟩ := h.2
    exact ⟨e.1,lastEdge (by rw [Bool.not_not,Bf_Binvf]; exact h)⟩
  · rintro ⟨out,prev⟩
    refine ⟨⟨(!b)::Binvf [!b] s,false,⟨prev,by simp⟩,?_⟩,false,⟨out,by simp⟩⟩
    simp [Bf_Binvf]

/-- The first synchronous deletion differs from subsequent ones because a
two-step edge in the lift must visit an allowed intermediate vertex. -/
def first (V : Vertices) : Vertices
  | [] => False
  | b::s => V s ∧ V (Bf [b] s) ∧ V (Binvf [!b] s)

def prune (V : Vertices) : Vertices := fun s =>
  V s ∧ (∃ a, V (Bf [a] s)) ∧ ∃ b, V (Binvf [b] s)

lemma initialLive (V : Vertices) : live (lift (induced V)) = first V := by
  funext s
  apply propext
  cases s with
  | nil =>
    exact ⟨fun h => by obtain ⟨a,e⟩ := h.2; exact e,fun h => False.elim h⟩
  | cons b s =>
    rw [incoming,first]
    simp only [induced,Bf_Binvf]
    tauto

lemma laterLive (V : Vertices) : live (induced V) = prune V := by
  funext s
  apply propext
  constructor
  · rintro ⟨⟨t,a,⟨p,_⟩,rfl⟩,b,q,r⟩
    exact ⟨q,⟨b,r⟩,a,by rwa [Binvf_Bf]⟩
  · rintro ⟨p,⟨b,q⟩,a,r⟩
    exact ⟨⟨Binvf [a] s,a,⟨r,by rwa [Bf_Binvf]⟩,Bf_Binvf _ _⟩,b,p,q⟩

lemma asVertices (G : Edges) (r : ℕ) : liftTrim (r+1) G = induced (kept G r) := by
  funext s a
  exact propext (b2 G r s a)

theorem vertexLevel (V : Vertices) (r : ℕ) :
    liftTrim (r+1) (induced V) = induced (prune^[r] (first V)) := by
  rw [asVertices]
  apply congrArg induced
  induction r with
  | zero => exact initialLive V
  | succ r ih =>
    change live (liftTrim (r+1) (induced V)) = _
    rw [asVertices,laterLive,ih,Function.iterate_succ_apply']

#print axioms vertexLevel
end Kol.Columns.Balance
