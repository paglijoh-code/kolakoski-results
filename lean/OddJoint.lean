import OddContext

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

open Kol.Strips Filter
abbrev History := Rays.Ray
variable {s t : Codes} {u v : History}

def Joint (s : Codes) (u : History) := ∀ n N, ∃ x ≥ N, Source x ∧
    Agree n s (seq x) ∧ Rays.Near (n+1) u (mark x)

def Approaches (u : History) (T : ℕ → Prop) :=
  ∀ n N, ∃ x ≥ N, Source x ∧ T x ∧ Rays.Near n u (mark x)

def Hist (u : History) := Approaches u (fun _ => True)

lemma byCode (p : Limit s) : ∃ u, Joint s u := by
  choose f l r t using fun n => p n n
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨z,g⟩ := Rays.select U (fun j => mark (f j)) (fun j n => ⟨f j,Rays.Near.refl _ _⟩)
  refine ⟨z,?_⟩
  intro n N
  have a : ∀ᶠ j in U, n+N ≤ j := (eventually_ge_atTop _).filter_mono hU
  obtain ⟨j,b,d⟩ := (a.and (g (n+1))).exists
  exact ⟨f j,(show N ≤ j by omega).trans (l j),r j,(t j).down (by omega),d.symm⟩

lemma byHist (p : Hist u) : ∃ s, Joint s u := by
  choose f l r _ t using fun n => p (n+1) n
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨s,g⟩ := compact U (fun j => seq (f j))
  refine ⟨s,?_⟩
  intro n N
  have a : ∀ᶠ j in U, n+N ≤ j := (eventually_ge_atTop _).filter_mono hU
  obtain ⟨j,b,d⟩ := (a.and (g n)).exists
  exact ⟨f j,(show N ≤ j by omega).trans (l j),r j,d,(t j).down (by omega)⟩

lemma Joint.hist (p : Joint s u) : Hist u := by
  intro n N
  obtain ⟨x,l,h,_,e⟩ := p n N
  exact ⟨x,l,h,trivial,e.down (by omega)⟩

lemma Joint.lim (p : Joint s u) : Limit s := by
  intro n N
  obtain ⟨x,l,h,e,_⟩ := p n N
  exact ⟨x,l,h,e⟩

lemma Joint.actual (p : Joint s u) (r : Source x) (n : ℕ) :
    Agree n s (seq x) ↔ Rays.Near (n+1) u (mark x) := by
  obtain ⟨y,_,l,a,b⟩ := p n 0
  constructor
  · intro h
    exact b.trans (Rays.markNear ((prefixBits l r n).mp (a.symm.trans h)))
  intro h
  exact a.trans ((prefixBits l r n).mpr ((b.symm.trans h) _ le_rfl))

lemma Joint.compare (p : Joint s u) (r : Joint t v) (n : ℕ) :
    Agree n s t ↔ Rays.Near (n+1) u v := by
  obtain ⟨x,_,l,a,b⟩ := r n 0
  exact ⟨fun h => ((p.actual l n).mp (h.trans a)).trans b.symm,
    fun h => ((p.actual l n).mpr (h.trans b)).trans a.symm⟩

lemma Joint.adjacent (p : Joint s u) (c : Bool) :
    Approaches u (Context c) ↔ Limit (put c s) := by
  rw [← admits]
  constructor
  · intro h n N
    obtain ⟨x,l,r,t,e⟩ := h (n+1) N
    exact ⟨x,l,r,t,(p.actual r n).mpr e⟩
  intro h n N
  obtain ⟨x,l,r,t,e⟩ := h n N
  exact ⟨x,l,r,t,((p.actual r n).mp e).down (by omega)⟩

#print axioms Joint.compare
#print axioms Joint.adjacent
end Kol.OddChoice
