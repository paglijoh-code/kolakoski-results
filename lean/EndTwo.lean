import EndFour

namespace Kol.EndsTest
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages
variable {a b c d e i j x y z r q n m N : ℕ}

lemma liftTwo (s : Copy (q+n) 2 2) : ∃ d ≥ n, Shift q 2 (R 2 0 n) d := by
  induction n generalizing q with
  | zero =>
    obtain ⟨d,h⟩ := s
    exact ⟨d,Nat.zero_le _,h⟩
  | succ n ih =>
    rw [show q+n.succ = q+1+n by omega] at s
    obtain ⟨d,l,h⟩ := ih s
    obtain ⟨e,_,p,t⟩ := padOne (by decide) ((le_P_iter n 2).trans (center 2 0 n).2) h
    have u := left_grows (show 3 ≤ 2+d by have := h.pos; omega)
    rw [show left 2 = 2 by decide] at p t
    rw [Rs]
    exact ⟨e,by omega,p⟩

theorem forwardTwo : Supply 2 2 ↔ B 2 := by
  refine ⟨fun p q n => ?_,fun p => Strong.forward p⟩
  obtain ⟨d,l,t⟩ := liftTwo (q := q) (n := n) (p _)
  exact ⟨d,l,t.inner le_rfl le_rfl ((le_P_iter n 2).trans (center 2 0 n).2)⟩

lemma endsTwo (n : ℕ) : 2+n ≤ R 2 0 n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Rs]
    unfold right
    have := le_P (R 2 0 n)
    omega

lemma allTail (p : B 2) (l : 2 ≤ a) (r : a ≤ b) : Strong a b := by
  have h (n) : Strong 2 (R 2 0 n) := by
    induction n with
    | zero => exact p
    | succ n ih =>
      rw [Rs]
      exact ih.pad (by decide) (by have := endsTwo n; omega)
  exact (h b).sub l r (by have := endsTwo b; omega)

def Hforward := ∀ n, ∃ d > 0, seg 2 (2+n) = seg (2+d) (2+d+n)
def Hrec := ∀ n N, ∃ d ≥ N, seg 2 (2+n) = seg (2+d) (2+d+n)

lemma prefixBack (p : Hforward) : Supply 2 2 := by
  have t (n q) : Copy q 2 (R 2 0 n) → Copy (q+n) 2 2 := by
    induction n generalizing q with
    | zero => exact id
    | succ n ih =>
      intro s
      rw [Rs] at s
      rw [show q+n.succ = q+1+n by omega]
      exact ih _ (decode_pad (by decide : 1 ≤ 2) (by have := endsTwo n; omega) s)
  intro n
  obtain ⟨d,l,e⟩ := p (R 2 0 n-2)
  have := endsTwo n
  rw [show 2+(R 2 0 n-2) = R 2 0 n by omega,show 2+d+(R 2 0 n-2) = R 2 0 n+d by omega] at e
  simpa using t n 0 ⟨d,l,e,by simp [phs]⟩

theorem recurrence : Hrec ↔ B 2 := by
  constructor
  · intro p
    exact forwardTwo.mp (prefixBack (fun n => p n 1))
  intro p n N
  obtain ⟨d,h,s⟩ := allTail p le_rfl (Nat.le_add_right 2 n) 0 N
  exact ⟨d,h,by rw [show 2+d+n = 2+n+d by omega,s.eq]⟩

lemma doubleTwo (h : Strong 3 5) : B 2 := by
  intro q
  have p : Late q (P 2) (P 2+2) := h q
  exact ((Late.doubleBack (by decide : k 2 = true) p).sub le_rfl le_rfl (by decide)).down (by omega)

theorem three : J 3 ↔ B 2 := by
  refine ⟨fun p => ?_,fun p => ⟨1,le_rfl,fun q _ _ h _ _ => allTail p (by omega) (by omega) q⟩⟩
  have b := four.mp (p.down (by decide))
  have z := (sixOfFour (threeFour b)).sub le_rfl le_rfl (by decide)
  exact doubleTwo (Test.pair p le_rfl b z)

#print axioms three
#print axioms recurrence
end Kol.EndsTest
