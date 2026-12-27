import OddOrbit

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

open Filter
abbrev Codes := ℕ → Bool
def shift (s : Codes) : Codes := fun i => s (i+1)

lemma laterChild (p : Source x) (l : 3 ≤ x) (n : ℕ) :
    Source (child^[n] x) ∧ x+n ≤ child^[n] x := by
  induction n with
  | zero => exact ⟨p,le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have r := ih.2
    have := childGrow (show 3 ≤ child^[n] x by omega)
    exact ⟨childSource ih.1,by omega⟩

lemma shifted {s : Codes} (p : Limit s) : Limit (shift s) := by
  intro n N
  obtain ⟨x,l,h,u⟩ := p (n+1) (N+3)
  have := childGrow (show 3 ≤ x by omega)
  refine ⟨child x,by omega,childSource h,?_⟩
  intro i t
  rw [← seqStep]
  exact u _ (by omega)

lemma offset (x i j : ℕ) : seq x (i+j) = seq (child^[i] x) j := by
  rw [seq,Nat.add_comm,Function.iterate_add_apply]; rfl

def Avoid (F : Finset (List Bool)) (s : Codes) :=
  ∀ w ∈ F, ∀ i, ∃ j : Fin w.length, s (i+j.val) ≠ w.get j

def FiniteType := ∃ F : Finset (List Bool), ∀ s : Codes, Limit s ↔ Avoid F s

lemma extendPrefix {w : List Bool}
    (p : ∀ N, ∃ x ≥ N, Source x ∧ ∀ j : Fin w.length, seq x j.val = w.get j) :
    ∃ s : Codes, Limit s ∧ ∀ j : Fin w.length, s j.val = w.get j := by
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  choose f l t e using p
  have fixed (i : ℕ) : ∃ b, ∀ᶠ n in U, seq (f n) i = b := by
    apply Ultrafilter.eventually_exists_iff.mp
    exact Eventually.of_forall (fun _ => ⟨_,rfl⟩)
  choose s q using fixed
  refine ⟨s,?_,?_⟩
  · intro n N
    have a : ∀ᶠ r in U, N ≤ r := (eventually_ge_atTop N).filter_mono hU
    have b : ∀ᶠ r in U, ∀ i : Fin n, seq (f r) i.val = s i.val :=
      eventually_all.mpr (fun i => q _)
    obtain ⟨r,h,g⟩ := (a.and b).exists
    exact ⟨f r,h.trans (l r),t r,fun i v => (g ⟨i,v⟩).symm⟩
  intro j
  obtain ⟨r,h⟩ := (q j.val).exists
  exact h.symm.trans (e r j)

theorem finiteSources (p : FiniteType) : ∃ N, ∀ x ≥ N, Source x → Strong x (x+1) := by
  classical
  obtain ⟨F,h⟩ := p
  have bound (w) (hw : w ∈ F) : ∃ B, ∀ x ≥ B, Source x →
      ∃ j : Fin w.length, seq x j.val ≠ w.get j := by
    by_contra! bad
    obtain ⟨s,l,e⟩ := extendPrefix (w := w) bad
    obtain ⟨j,t⟩ := (h s).mp l w hw 0
    rw [Nat.zero_add,e] at t
    contradiction
  choose! b t using bound
  refine ⟨F.sup b+3,?_⟩
  intro x l r
  apply (realized r).mp
  apply (h _).mpr
  intro w hw i
  obtain ⟨u,v⟩ := laterChild r (by omega) i
  obtain ⟨j,d⟩ := t w hw _ ((Finset.le_sup (f := b) hw).trans (by omega)) u
  exact ⟨j,by rw [offset]; exact d⟩

#print axioms finiteSources
end Kol.OddChoice
