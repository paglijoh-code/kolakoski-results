import AgeAlign

namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m : ℕ}

def Pair (n a b d e : ℕ) := Shift 0 (left^[n] 5) (right^[n] 5) d ∧
    Shift 0 (left^[n] a) (right^[n] b) e ∧ Contact n a b d e

def Close (n j d e : ℕ) := Shift 0 (left^[n] 5) (right^[n] 5) d ∧
    Shift 0 (left^[n+j] 5) (right^[n+j] 5) e ∧
    Contact n (left^[j] 5) (right^[j] 5) d e

lemma adjacent : Close n 1 d e ↔ Pair n 6 8 d e := by
  unfold Close
  rw [Function.iterate_add_apply,Function.iterate_add_apply]
  rfl

lemma skipped : Close n 2 d e ↔ Pair n 8 13 d e := by
  unfold Close
  rw [Function.iterate_add_apply,Function.iterate_add_apply]
  rfl

lemma common (hn : 17 ≤ n) (ha : 5 ≤ a) (ab : a ≤ b) (h : a ≤ 8)
    (s : Shift 0 (left^[n] 5) (right^[n] 5) d)
    (t : Shift 0 (left^[n] a) (right^[n] b) d) : Pair n a b d d := by
  have aux (x y : ℕ) (l : left^[n] x ≤ right^[n] y) :
      ((left^[n] x+d:ℕ):ℝ) < ((right^[n] y+d:ℕ):ℝ)+(4/3:ℝ)^n :=
    lt_add_of_le_of_pos (by exact_mod_cast Nat.add_le_add_right l d) (by positivity)
  refine ⟨s,t,aux a 5 ?_,aux 5 b (iter_order (by omega) n)⟩
  have base : left^[4] 8 ≤ right^[4] 5 := by decide
  rw [show n = n-4+4 by omega,Function.iterate_add_apply,Function.iterate_add_apply]
  exact iter_order ((lm.iterate 4 h).trans base) _

lemma adj (hn : 17 ≤ n) (c : Close n 1 d e) :
    d = e ∧ Shift 0 (left^[n] 5) (right^[n] 8) d ∧
    ∃ u, Shift n 5 8 u ∧ left^[n] 5+d = left^[n] (5+u) ∧
      right^[n] 8+d = right^[n] (8+u) := by
  obtain ⟨s,t,g⟩ := adjacent.mp c
  simpa only [Nat.zero_add] using join hn (by decide) (by decide) (by decide) s t g

lemma skip (hn : 17 ≤ n) (c : Close n 2 d e) :
    d = e ∧ Shift 0 (left^[n] 5) (right^[n] 13) d ∧ Copy n 5 13 := by
  obtain ⟨s,t,g⟩ := skipped.mp c
  obtain ⟨eq,h,u,p,_⟩ := join hn (by decide) (by decide) (by decide) s t g
  rw [Nat.zero_add] at p
  exact ⟨eq,h,u,p⟩

lemma middle (hn : 17 ≤ n) (c : Close n 2 d e) : Close n 1 d d := by
  have q := (skip hn c).2.1
  exact adjacent.mpr (common hn (by decide) (by decide) (by decide) c.1
    (q.inner (lm.iterate n (by decide)) (iter_order (by decide) n) (rm.iterate n (by decide))))

lemma addLeft (s : Shift n (a+1) b d) (ab : a+1 ≤ b) (h : k a = k (a+d)) :
    Shift n a b d := by
  refine ⟨s.pos,?_,(Dek.phs_step_iff h).mp ?_⟩
  · rw [← seg_append (Nat.le_succ a) ab,← seg_append (Nat.le_succ (a+d)) (by omega),
      seg_single,seg_single,h,Nat.succ_eq_add_one,Nat.succ_eq_add_one,show a+d+1 = a+1+d by omega,s.eq]
  · rw [show a+d+1 = a+1+d by omega,s.bits]

lemma addRight (s : Shift n a b d) (ab : a ≤ b) (h : k b = k (b+d)) :
    Shift n a (b+1) d := by
  refine ⟨s.pos,?_,s.bits⟩
  rw [← seg_append ab (Nat.le_succ b),show b+1+d = b+d+1 by omega,
    ← seg_append (show a+d ≤ b+d by omega) (Nat.le_succ _),seg_single,seg_single,h,s.eq]

#print axioms middle
end Kol.Ages
