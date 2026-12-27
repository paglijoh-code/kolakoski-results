import SimEnds

/-! simultaneous-losses: the statements of the note. -/
namespace Kol.Pairs
open List Function
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {B : ℕ} {w m : List Bool}

/-- Supply at site 3 would give every recurrent record deep copies. -/
lemma not_supply (hr : Recur w m) (no : ¬ Deep w m) : ¬ Supply 3 3 := by
  intro A
  refine no fun D N => ?_
  obtain ⟨Z,hZ⟩ := all_late A (w.length+2*D)
  obtain ⟨x,l,r⟩ := hr (N+Z+D)
  exact ⟨x,by omega,by omega,r,hZ _ _ (by omega) (by omega) (by omega)⟩

/-- Arbitrarily late placements, at arbitrarily large even r, with all the stated losses. -/
theorem two_losses (R : Rows Strong B) (hr : Recur w m) (no : ¬ Deep w m) (K : ℕ) :
    ∃ u ≥ K, ∃ s ≥ K, Both u (2*s) := by
  have A := not_supply hr no
  obtain ⟨M,G⟩ := good A sup_strong R
  obtain ⟨u,lu,s,ls,t⟩ := turns G A R hr no K
  exact ⟨u,lu,s,ls,t.both G A R⟩

/-- The marked form: at the same placements, the pairs across the ends are minimal losses at
precision r, and at r+1 every interior cut and every site of the gap stops recurring. -/
theorem marked_losses (R : Rows Strong B) (hr : Recur w m) (no : ¬ Deep w m) (K : ℕ) :
    ∃ u ≥ K, ∃ s ≥ K, Both u (2*s) ∧ Far (2*s) u (u+4) ∧
      (¬ Far (2*s) (u-1) (u+1) ∧ Far (2*s) (u-1) u ∧ Far (2*s) u (u+1)) ∧
      (¬ Far (2*s) (u+3) (u+5) ∧ Far (2*s) (u+3) (u+4) ∧ Far (2*s) (u+4) (u+5)) ∧
      (∀ i, 1 ≤ i → i ≤ 3 → ¬ Far (2*s+1) (u+i) (u+i) ∧
        ∃ c d, left^[2*s+1] (u+i) ≤ c ∧ d ≤ right^[2*s+1] (u+i) ∧ Loss c d) ∧
      ∀ i < 4, ¬ Far (2*s+1) (u+i) (u+i+1) := by
  have A := not_supply hr no
  obtain ⟨M,G⟩ := good A sup_strong R
  obtain ⟨u,lu,s,ls,t⟩ := turns G A R hr no K
  exact ⟨u,lu,s,ls,t.both G A R,t.far,(t.pairs G A R).1,(t.pairs G A R).2,
    fun i i1 i3 => ⟨t.bare G A R i1 i3,t.next_age G A R i1 i3⟩,fun i h => t.site G A R h⟩

/-- The sufficient test for deep copies of every recurrent record. -/
theorem one_test (R : Rows Strong B) (N : ℕ) (test : ∀ u r, N ≤ left^[r] u → N ≤ r → Even r →
      seg u (u+4) = [false,true,true,false] →
      (∀ s, 2*s+1 < r → (right^[2*s+1] u).bodd = (right^[2*s] u).bodd) →
      Far 0 (left^[r] u) (right^[r] (u+4)) →
      ¬ Far 0 (left^[r] u-1) (right^[r] (u+4)) → ¬ Far 0 (left^[r] u) (right^[r] (u+4)+1) →
      Far 1 (left^[r] u) (right^[r] (u+4))) : ∀ w m, Recur w m → Deep w m := by
  intro w m hr
  by_contra no
  obtain ⟨u,lu,s,ls,t⟩ := two_losses R hr no (N+5)
  have a5 := left_iter_ge (show 3 ≤ u by omega) (2*s)
  have wd := t.wide
  obtain ⟨Y,hY⟩ := t.copies
  have f := test u (2*s) (by omega) (by omega) (even_two_mul s) t.word (fun s _ => t.paired s)
    t.recur (fun f => ?_) fun f => ?_
  · obtain ⟨y,l,p⟩ := f Y
    refine (hY y l ⟨p.word,rfl⟩).2.2 ?_
    have b := p.bits
    change [_] = [_] at b
    exact (List.cons.inj b).1
  · obtain ⟨y,l,p⟩ := f Y
    have p' := p.sub (x := left^[2*s] u) (z := right^[2*s] (u+4)) (by omega) (by omega) le_rfl
    have l0 := p.letter (x := left^[2*s] u-1) le_rfl (by omega)
    rw [show y+(left^[2*s] u-(left^[2*s] u-1)) = y+1 by omega] at p'
    refine (hY (y+1) (by omega) p').1 ?_
    rwa [Nat.sub_self,Nat.add_zero] at l0
  · obtain ⟨y,l,p⟩ := f Y
    have p' := p.sub (x := left^[2*s] u) (z := right^[2*s] (u+4)) le_rfl (by omega) (by omega)
    rw [Nat.sub_self,Nat.add_zero] at p'
    exact (hY y l p').2.1 (p.letter (by omega) (by omega))

/-- No length locks parity. -/
theorem no_lock (R : Rows Strong B) (hr : Recur w m) (no : ¬ Deep w m) (h : ℕ) : ¬ PL.Lock h := by
  intro lk
  obtain ⟨u,_,s,ls,t⟩ := two_losses R hr no h
  have wd := t.wide
  obtain ⟨Y,hY⟩ := t.copies
  obtain ⟨y,l,p⟩ := t.recur Y
  refine (hY y l p).2.2 (lk _ _ ?_)
  have q := (p.sub (x := left^[2*s] u) (z := left^[2*s] u+h) le_rfl (by omega) (by omega)).word
  rwa [Nat.sub_self,Nat.add_zero,Nat.add_sub_cancel_left] at q

/-- The tail from site 3 does not recur. -/
theorem no_tail (hr : Recur w m) (no : ¬ Deep w m) : ¬ TailRec :=
  fun h => not_supply hr no (tail_three h)

#print axioms two_losses
#print axioms marked_losses
#print axioms one_test
#print axioms no_lock
#print axioms no_tail
end Kol.Pairs
