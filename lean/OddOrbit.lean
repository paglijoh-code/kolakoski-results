import OddNine
import RayLate

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

def TestAt (S : ℕ → Prop) := ∃ q₀, ∀ q ≥ q₀, ∀ x, S x →
  Late q (child x) (child x+1) → Triple q x

def OnOrbit (x : ℕ) := ∃ j, child^[j] 8 = x

lemma siteCutoff (q : ℕ) : ∃ M, ∀ x ≥ M, Late q x (x+1) := by
  obtain ⟨M,t⟩ := Strips.repeatWords q 1
  refine ⟨M,?_⟩
  intro x h N
  obtain ⟨y,l,e,g⟩ := t x h (x+N+1)
  refine ⟨y-x,by omega,by omega,?_,?_⟩
  · rw [show x+1+(y-x) = y+1 by omega,Nat.add_sub_of_le (by omega : x ≤ y),g]
  · rw [Nat.add_sub_of_le (by omega : x ≤ y),e]

theorem orbitSufficient (t : TestAt OnOrbit) : Strong 8 9 := by
  obtain ⟨q,u⟩ := t
  obtain ⟨M,p⟩ := siteCutoff q
  have step (n : ℕ) : ∀ i, M ≤ i+n → Late (q+n) (child^[i] 8) (child^[i] 8+1) := by
    induction n with
    | zero =>
      intro i h
      have l := (orbit i).2
      exact p _ (by omega)
    | succ n ih =>
      intro i h
      apply inverse (q := q+n) (orbit i).1.2.2
      apply u _ (by omega) _ ⟨i,rfl⟩
      have g := ih (i+1) (by omega)
      rw [Function.iterate_succ_apply'] at g
      exact g
  intro r
  exact (step (M+r) 0 (by omega)).down (by omega)

theorem orbitTest : (TestAt Allowed ↔ Strong 8 9) ∧ (TestAt OnOrbit ↔ Strong 8 9) := by
  have all (h : Strong 8 9) : TestAt Allowed :=
    ⟨1,fun q _ _ p _ => joint p.2.2 (sources h p) q⟩
  have sub (h : TestAt Allowed) : TestAt OnOrbit := by
    obtain ⟨q,p⟩ := h
    exact ⟨q,fun n l _ ⟨i,e⟩ => p n l _ (e ▸ (orbit i).1)⟩
  exact ⟨⟨orbitSufficient ∘ sub,all⟩,⟨orbitSufficient,sub ∘ all⟩⟩

#print axioms orbitTest
end Kol.OddChoice
