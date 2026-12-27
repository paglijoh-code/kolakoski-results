import ColBounds
import ColRowProof

namespace Kol.Columns.Balance
open Kol.DB

/-- An allowed edge from s has prescribed endpoint Bf [a] s. -/
abbrev Edges := Word → Bool → Prop

def route (G : Edges) : Word → Word → Prop
  | [], _ => True
  | a::w, s => G s a ∧ route G w (Bf [a] s)

def live (G : Edges) (s : Word) : Prop :=
  (∃ t a, G t a ∧ Bf [a] t = s) ∧ (∃ b, G s b)

def trim (G : Edges) : Edges := fun s a => G s a ∧ live G s ∧ live G (Bf [a] s)

lemma strip {G : Edges} {s : Word} {a b : Bool} {w : Word}
    (h : route G (a::(w ++ [b])) s) :
    route (trim G) w (Bf [a] s) := by
  induction w generalizing a s with
  | nil => trivial
  | cons c w ih =>
    have h₁ : G s a := h.1
    have h₂ : G (Bf [a] s) c := h.2.1
    have out : ∃ d, G (Bf [c] (Bf [a] s)) d := by
      cases w with
      | nil => exact ⟨b,h.2.2.1⟩
      | cons d _ => exact ⟨d,h.2.2.1⟩
    exact ⟨⟨h₂,⟨⟨s,a,h₁,rfl⟩,c,h₂⟩,⟨⟨_,c,h₂,rfl⟩,out⟩⟩,ih h.2⟩

def bounded (G : Edges) (n : ℕ) := ∀ {w s : Word}, Smooth w → route G w s → w.length ≤ n

lemma loseTwo {G : Edges} {n : ℕ} (h : bounded (trim G) n) : bounded G (n+2) := by
  intro w s hw p
  cases w with
  | nil => simp
  | cons a w =>
    cases w using List.reverseRecOn with
    | nil => simp
    | append_singleton v b =>
      have hv : Smooth v := smooth_infix ⟨[a],[b],rfl⟩ hw
      have := h hv (strip p)
      simp only [List.length_cons,List.length_append,List.length_nil]
      omega

lemma roundsLoss {G : Edges} {n r : ℕ} (h : bounded (trim^[r] G) n) :
    bounded G (n+2*r) := by
  induction r generalizing G with
  | zero => exact h
  | succ r ih =>
    rw [Function.iterate_succ_apply] at h
    rw [show n+2*(r+1) = n+2*r+2 by omega]
    exact loseTwo (ih h)

end Kol.Columns.Balance
