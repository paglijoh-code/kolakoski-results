import EndSix

namespace Kol.EndsTest
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages
variable {a b c d e i j x y z r q n m N : ℕ}

lemma combine (p : Shift q a b d) (s : Shift q (a+d) (b+d) e) : Shift q a b (d+e) :=
  ⟨by have := p.pos; omega,by rw [p.eq,s.eq,Nat.add_assoc,Nat.add_assoc],
    by rw [p.bits,s.bits,Nat.add_assoc]⟩

lemma escalate (p : Copy q a b)
    (h : ∀ d, Shift q a b d → Copy q (a+d) (b+d)) : Late q a b := by
  intro N
  induction N with
  | zero =>
    obtain ⟨d,s⟩ := p
    exact ⟨d,Nat.zero_le _,s⟩
  | succ N ih =>
    obtain ⟨d,l,s⟩ := ih
    obtain ⟨e,t⟩ := h _ s
    exact ⟨d+e,by have := t.pos; omega,combine s t⟩

lemma supplySub (p : Supply a b) (l : a ≤ x) (h : x ≤ y) (r : y ≤ b) : Supply x y := by
  intro q
  obtain ⟨d,t⟩ := p q
  exact ⟨d,t.inner l h r⟩

lemma sitesForward (p : Supply 5 6) (h : 5 ≤ x) : Supply x (x+1) := by
  have step (n : ℕ) : Supply (L 5 n) (R 5 1 n) ∧ L 5 (n+1) ≤ R 5 1 n := by
    induction n with
    | zero => exact ⟨p,by decide⟩
    | succ n ih =>
      rw [Ls 5 n,Rs,Ls 5 (n+1),Ls 5 n]
      have u := LL (by decide : 3 ≤ 5) n
      have v := P_mono ih.2
      rw [Ls] at v
      exact ⟨supply_pad (by omega) (LR _ _ _) ih.1,by unfold left right at *; omega⟩
  obtain ⟨n,l,r⟩ := bracket (by decide : 3 ≤ 5) h
  exact supplySub (step n).1 l (by omega) (r.trans_le (step n).2)

theorem sites (p : Supply 5 6) (h : 5 ≤ x) : Strong x (x+1) := by
  intro q
  apply escalate (sitesForward p h q)
  intro d _
  rw [show x+1+d = x+d+1 by omega]
  exact sitesForward p (by omega) q

lemma fromFour (p : Supply 4 4) : B 4 := by
  have h : Supply 5 7 := supply_pad (by decide) le_rfl p
  exact fourOfSix (sites (supplySub h le_rfl (by decide) (by decide)) le_rfl)

lemma allPairs (p : B 4) (l : 5 ≤ x) : Strong x (x+2) := by
  have t := (sixOfFour p).forward
  by_cases d : Double x
  · obtain ⟨i,rfl,h⟩ := parent d
    have r : 5 ≤ i := by
      by_contra! b
      interval_cases i <;> first | exact (by decide : ¬ 5 ≤ P _) l | revert h; decide
    have z := (sites t r).pad (by omega) (by omega)
    have v := (run h).2
    exact z.sub (by unfold left; omega) (by omega) (by unfold right; omega)
  · obtain ⟨i,e⟩ := (RO.bd_iff (show 1 ≤ x+1 by omega)).mpr d
    have b : 4 ≤ i := FC.P_le_iff.mp (by rw [e,show P 4 = 6 by decide]; omega)
    have u : B i := by
      rcases b.eq_or_lt with rfl|g
      · exact p
      exact (sites t g).sub le_rfl le_rfl (by omega)
    have v := Strong.pad u (by omega) le_rfl
    rwa [show left i = x by unfold left; omega,show right i = x+2 by unfold right; omega] at v

#print axioms sites
#print axioms allPairs
end Kol.EndsTest
