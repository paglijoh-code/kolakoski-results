import ColDescent
import ColGraph

namespace Kol.Columns.Balance
open Kol.DB List

def vert (n : ℕ) (s : Word) := s.length = n ∧ s ≠ ones n
abbrev vertex := vert 12
def edgesAt (n : ℕ) : Edges := fun s a => vert n s ∧ vert n (Bf [a] s)
abbrev base := edgesAt 12

lemma pathOfCuts {n : ℕ} {s w : Word} (h : ∀ u v : Word, w = u ++ v → vert n (Bf u s)) :
    route (edgesAt n) w s := by
  induction w generalizing s with
  | nil => trivial
  | cons a w ih =>
    have init := h [] (a::w) rfl
    have step := h [a] w rfl
    refine ⟨⟨?_,step⟩,ih ?_⟩
    · simpa only [Bf_nil_left] using init
    · intro u v hv
      rw [← Bf_append]
      exact h ([a] ++ u) v (by simp [hv])

lemma avoid (n : ℕ) {w : Word} (hw : Smooth w) (no : ¬ seedWord n <:+: w) :
    ∃ s, route (edgesAt n) (inner^[n] w) s := by
  by_cases e : inner^[n] w = []
  · rw [e]; exact ⟨[],trivial⟩
  obtain ⟨s,l,hs,h⟩ := descend n hw e
  refine ⟨s,pathOfCuts ?_⟩
  intro u v eq
  refine ⟨by rw [Bf_length,hs],?_⟩
  intro bad
  obtain ⟨y,ey,f⟩ := h u v eq
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := f bad
  have ep := congrArg List.reverse hp
  rw [reverse_append,reverse_reverse] at ep
  apply no
  refine ⟨p.reverse,q,?_⟩
  rw [ey,← ep,← hq]
  simp [seedWord,append_assoc]

#print axioms avoid
end Kol.Columns.Balance
