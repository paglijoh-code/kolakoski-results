import OddBits

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

def Triple (q x : ℕ) := if choice x then Late q (left x) (P x+2)
  else Late q (P x) (P x+3)

lemma inverse (p : Source x) (t : Triple q x) : Late (q+1) x (x+1) := by
  apply Late.doubleBack p.2
  unfold Triple at t
  split at t
  · exact t.sub (by unfold left; omega) (by omega) le_rfl
  exact t.sub le_rfl (by omega) (by omega)

lemma joint (p : Source x) (h : Strong x (x+1)) (q : ℕ) : Triple q x := by
  have s := h.pad (by have := p.pos; omega) (by omega)
  rw [show right (x+1) = P x+3 by unfold right; rw [(run p.2).2]] at s
  unfold Triple
  split
  · exact (s.sub le_rfl (by unfold left; omega) (by omega)) q
  exact (s.sub (by unfold left; omega) (by omega) le_rfl) q

lemma after (h : Strong 8 9) (l : 16 ≤ x) : Strong x (x+1) := by
  have w : Strong 11 15 := h.pad (by decide) (by decide)
  have v : Strong 16 24 := w.pad (by decide) (by decide)
  have step (n : ℕ) : Strong (L 16 n) (R 16 8 n) ∧ L 16 (n+1) ≤ R 16 8 n := by
    induction n with
    | zero => exact ⟨v,by decide⟩
    | succ n ih =>
      rw [Ls 16 n,Rs,Ls 16 (n+1),Ls 16 n]
      have u := LL (by decide : 3 ≤ 16) n
      have r := P_mono ih.2
      rw [Ls] at r
      exact ⟨ih.1.pad (by omega) (LR _ _ _),by unfold left right at *; omega⟩
  obtain ⟨n,u,r⟩ := bracket (by decide : 3 ≤ 16) l
  exact (step n).1.sub u (by omega) (r.trans_le (step n).2)

theorem sources (h : Strong 8 9) (p : Allowed x) : Strong x (x+1) := by
  by_cases l : 16 ≤ x
  · exact after h l
  have w : Strong 11 15 := h.pad (by decide) (by decide)
  have a := p.1
  interval_cases x <;> first | exact h | exact w.sub (by decide) (by decide) (by decide) |
    exfalso; revert p; unfold Allowed Source; decide

#print axioms sources
#print axioms inverse
end Kol.OddChoice
