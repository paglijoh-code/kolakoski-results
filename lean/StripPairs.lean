import StripSplit

namespace Kol.Strips
open Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z h g u v k t : ℕ}

lemma fitsLate (s : a = 3 ∨ a = 5) (k : ℕ) :
    ∃ B, ∀ x ≥ B, InBand a x (x+k) := by
  have ha : 3 ≤ a := by omega
  have gain (i : ℕ) : L a (i+1+1)+i ≤ R a 0 (i+1) := by
    induction i with
    | zero => exact (seedBands s).2.1 1 le_rfl
    | succ i ih =>
      rw [Ls a (i+1+1),Rs]
      have t := expand (show L a (i+1+1) ≤ R a 0 (i+1) by omega)
      unfold left right; omega
  refine ⟨L a (k+1),?_⟩
  intro x hx
  have := LL ha (k+1)
  obtain ⟨i,l,r⟩ := bracket ha (show a ≤ x by omega)
  have h : k+1 ≤ i := by
    by_contra! e
    have := Lmono ha (show i+1 ≤ k+1 by omega)
    omega
  have q := gain (i-1)
  rw [Nat.sub_add_cancel (by omega)] at q
  exact ⟨by omega,i,l,by omega⟩

def PairCopies (m k t : ℕ) := ∃ x y, Split x y t ∧ seg x (x+k) = seg y (y+k) ∧
    ∃ B : ℕ, ∀ b ≥ B, ∃ N : ℕ, (b:ℝ)^exponent m ≤ (N:ℝ) ∧
      ∃ f, Placed (fun j : Fin 2 => if j = 0 then x else y)
        (fun j => (if j = 0 then x else y)+k) b N f

theorem pairs (s : a = 3 ∨ a = 5) (inf : InfiniteMarks) (p : Lists a m) (k t : ℕ) :
    PairCopies m k t := by
  obtain ⟨B,h⟩ := fitsLate s k
  obtain ⟨x,y,l,r,q,w⟩ := lateSplit inf B t k
  refine ⟨x,y,q,w,p 2 _ _ ?_⟩
  intro j
  split
  · exact h x l
  · exact h y r

theorem exactReturns (s : a = 3 ∨ a = 5) (ax : a < x) (tie : Tie a x) :
    ∃ m > 0, 0 < exponent m ∧ Abundant a m ∧ Lists a m ∧
      (InfiniteMarks → ∀ k t : ℕ, PairCopies m k t) := by
  obtain ⟨m,hm,e,q⟩ := abundant s ax tie
  have h := lists s ax tie q
  exact ⟨m,hm,e,q,h,fun inf => pairs s inf h⟩

theorem external (p : Lists a m) (q : InBand a x y) (f : ℕ → Word)
    (e : phs t x = f t) (ne : phs (t+1) x ≠ f (t+1)) :
    ∃ B, ∀ b ≥ B, ∃ d, Box x y b (P b) d ∧ phs t (x+d) = f t ∧
      phs (t+1) (x+d) ≠ f (t+1) := by
  obtain ⟨B,h⟩ := p 1 (fun _ => x) (fun _ => y) (fun _ => q)
  refine ⟨B+1,?_⟩
  intro b hb
  obtain ⟨N,g,u,w⟩ := h b (by omega)
  have pos : 0 < b := by omega
  have npos : 0 < N := by
    have l : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) g
    exact_mod_cast l
  have r := w.1 0 npos 0
  exact ⟨_,r,((r.1 t).bits.symm.trans e),fun z => ne (((r.1 (t+1)).bits).trans z)⟩

#print axioms exactReturns
#print axioms external
end Kol.Strips
