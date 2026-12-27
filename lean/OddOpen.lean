import OddTable

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

open Filter
variable {s t u : Codes} {c : Bool}

def put (c : Bool) (s : Codes) : Codes
  | 0 => c
  | i+1 => s i

lemma Agree.symm (p : Agree n s t) : Agree n t s := fun i h => (p i h).symm
lemma Agree.trans (p : Agree n s t) (q : Agree n t u) : Agree n s u :=
  fun i h => (p i h).trans (q i h)
lemma Agree.down (p : Agree n s t) (l : i ≤ n) : Agree i s t := fun _ h => p _ (by omega)
lemma Agree.put (p : Agree n s t) (c : Bool) : Agree (n+1) (OddChoice.put c s) (OddChoice.put c t) := by
  intro i l
  cases i with
  | zero => rfl
  | succ i => exact p i (by omega)

def RelOpen := ∀ c s, Limit s → Limit (put c s) →
  ∃ n, ∀ t, Limit t → Agree n s t → Limit (put c t)
def Local (n : ℕ) := ∀ c s t, Limit s → Limit t → Agree n s t → Limit (put c s) → Limit (put c t)

lemma closed (h : ∀ n, ∃ t, Limit t ∧ Agree n s t) : Limit s := by
  intro n N
  obtain ⟨t,l,g⟩ := h n
  obtain ⟨x,u,p,r⟩ := l n N
  exact ⟨x,u,p,g.trans r⟩

lemma compact (U : Ultrafilter ℕ) (f : ℕ → Codes) :
    ∃ s, ∀ n, ∀ᶠ i in U, Agree n s (f i) := by
  have fixed (j : ℕ) : ∃ b, ∀ᶠ i in U, f i j = b := by
    apply Ultrafilter.eventually_exists_iff.mp
    exact Eventually.of_forall (fun _ => ⟨_,rfl⟩)
  choose s q using fixed
  refine ⟨s,?_⟩
  intro n
  have h : ∀ᶠ i in U, ∀ j : Fin n, f i j.val = s j.val := eventually_all.mpr (fun _ => q _)
  exact h.mono fun _ p j l => (p ⟨j,l⟩).symm

theorem common (h : RelOpen) : ∃ n, Local n := by
  by_contra! e
  unfold Local at e
  push Not at e
  choose b s t r l a p q using e
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have late (n : ℕ) : ∀ᶠ i in U, n ≤ i := (eventually_ge_atTop n).filter_mono hU
  obtain ⟨z,g⟩ := compact U s
  obtain ⟨c,m⟩ : ∃ c, ∀ᶠ i in U, b i = c := by
    apply Ultrafilter.eventually_exists_iff.mp
    exact Eventually.of_forall (fun _ => ⟨_,rfl⟩)
  have rz : Limit z := closed (fun n => by
    obtain ⟨i,u⟩ := (g n).exists
    exact ⟨_,r i,u⟩)
  have cz : Limit (put c z) := closed (fun n => by
    obtain ⟨i,u,v⟩ := (m.and (g n)).exists
    exact ⟨put c (s i),by rw [← u]; exact p i,(v.put c).down (by omega)⟩)
  obtain ⟨n,d⟩ := h c z rz cz
  obtain ⟨i,u,v,w⟩ := (m.and ((g n).and (late n))).exists
  exact q i (by rw [u]; exact d _ (l i) (v.trans ((a i).down w)))

#print axioms common
end Kol.OddChoice
