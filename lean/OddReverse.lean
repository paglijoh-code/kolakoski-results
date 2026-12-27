import OddWidth

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

lemma reverseStep (l : z ≤ a) (r : 2 ≤ b) (o : a.bodd = true)
    (p : (seg z a).reverse = seg 2 b) :
    (seg (P z) (right a)).reverse = seg 2 (P b) := by
  have h := bodd_sub l
  rw [o] at h
  have e : (z.bodd ^^ !(seg z a).length.bodd) = false := by
    rw [length_seg]
    revert h
    cases z.bodd <;> cases (a-z).bodd <;> decide
  have g := P_mono r
  rw [show P 2 = 3 by decide] at g
  rw [right,seg_snoc (P_mono l),List.reverse_append,List.reverse_singleton,k_P,o,
    ← E_seg l,E_reverse,e,p,show false = Nat.bodd 2 by decide,E_seg r,
    seg_cons (show 2 < P b by omega)]
  rfl

theorem reverseLong (p : Protected N) (h : RecGap 1) (m L : ℕ) :
    ∃ x z b, L ≤ z ∧ z ≤ x ∧ 2+m ≤ b ∧ (seg z x).reverse = seg 2 b := by
  obtain ⟨n,g,t⟩ := predecessors p h
  have step (j : ℕ) : ∃ B, ∀ x ≥ B, Gap x (x+n) →
      ∃ z b, L ≤ z ∧ z ≤ x ∧ 2+j ≤ b ∧ (seg z x).reverse = seg 2 b := by
    induction j with
    | zero =>
      exact ⟨L,fun x l _ => ⟨x,2,l,le_rfl,le_rfl,by simp [seg_self]⟩⟩
    | succ j ih =>
      obtain ⟨M,v⟩ := ih
      obtain ⟨B,u⟩ := t M
      refine ⟨B,?_⟩
      intro x l r
      obtain ⟨a,k,q,o,rfl⟩ := u x l r
      obtain ⟨z,b,i,y,w,e⟩ := v a k q
      have grow := PR.P_gt (show 2 ≤ b by omega)
      exact ⟨P z,P b,i.trans (le_P _),(P_mono y).trans (Nat.le_succ _),by omega,
        reverseStep y (by omega) o e⟩
  obtain ⟨B,r⟩ := step m
  obtain ⟨x,l,v⟩ := g B
  exact ⟨x,r x l v⟩

#print axioms reverseLong
end Kol.OddChoice
