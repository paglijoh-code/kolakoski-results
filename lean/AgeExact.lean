import AgeGraph

/-! The translation is fixed before the precision is quantified. -/
namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m : ℕ}

def Whole (a b d : ℕ) := ∀ m, Shift m a b d

lemma decodeWhole (s : Whole i j d) (ha : 1 ≤ a) (ab : a ≤ b)
    (lo : i < P a) (hi : P b < j) :
    ∃ e, Whole a b e ∧ P (a+e) = P a+d ∧ P (b+e) = P b+d := by
  obtain ⟨e,_,l,r⟩ := decode (s 0) ha ab lo hi
  refine ⟨e,?_,l,r⟩
  intro m
  obtain ⟨v,t,_,g⟩ := decode (s m) ha ab lo hi
  have mono : StrictMono P := fun _ _ h => RO.P_lt_iff.mpr h
  have z := mono.injective (r.trans g.symm)
  have : v = e := by omega
  subst v
  exact ⟨t.pos,t.eq,truncBits (Nat.le_succ _) t.bits⟩

lemma pullWhole (ha : 3 ≤ a) (ab : a ≤ b)
    (s : Whole (left^[n] a) (right^[n] b) d) :
    ∃ e, Whole a b e ∧ left^[n] a+d = left^[n] (a+e) ∧
      right^[n] b+d = right^[n] (b+e) := by
  obtain ⟨e,_,l,r⟩ := pull ha ab (s 0)
  refine ⟨e,?_,l,r⟩
  intro m
  obtain ⟨v,t,_,g⟩ := pull ha ab (s m)
  have mono : StrictMono right := fun _ _ h => Nat.succ_lt_succ (RO.P_lt_iff.mpr h)
  have z := (mono.iterate n).injective (r.symm.trans g)
  have : v = e := by omega
  subst v
  exact ⟨t.pos,t.eq,truncBits (by omega) t.bits⟩

lemma liftWhole (ha : 3 ≤ a) (ab : a ≤ b) (s : Whole a b d) (n : ℕ) :
    ∃ e, Whole (left^[n] a) (right^[n] b) e ∧
      right^[n] b+e = right^[n] (b+d) ∧
      ∀ x, a ≤ x → x ≤ b → left^[n] x+e = left^[n] (x+d) := by
  obtain ⟨e,_,r,l⟩ := lift ha ab (s (0+n))
  refine ⟨e,?_,r,l⟩
  intro m
  obtain ⟨v,t,g,_⟩ := lift ha ab (s (m+n))
  rwa [show e = v by omega]

theorem joinWhole (hn : 17 ≤ n) (ha : 5 < a) (ab : a ≤ b) (hb : b ≤ 40)
    (s : Whole (left^[n] 5) (right^[n] 5) d)
    (t : Whole (left^[n] a) (right^[n] b) e)
    (c : Contact n a b d e) :
    d = e ∧ Whole (left^[n] 5) (right^[n] b) d ∧
    ∃ u, Whole 5 b u ∧ left^[n] 5+d = left^[n] (5+u) ∧
      right^[n] b+d = right^[n] (b+u) := by
  have q := fun m => join hn ha ab hb (s m) (t m) c
  have z : Whole (left^[n] 5) (right^[n] b) d := fun m => (q m).2.1
  exact ⟨(q 0).1,z,pullWhole (by decide) (by omega) z⟩

theorem tailTest : (∀ N, ∃ n ≥ N, ∃ d e, Close n 2 d e) ↔
    Universal ∨ TailTwo.ExactTwo := by
  rw [← test2,← TailTwo.finite_iff,TailTwo.alternatives]

#print axioms decodeWhole
#print axioms liftWhole
#print axioms joinWhole
#print axioms tailTest
end Kol.Ages
