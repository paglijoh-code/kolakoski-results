import AgeLetters

namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m : ℕ}

def GoodR (n d : ℕ) := k (right^[n] 5) = k (right^[n] 5+d)
def GoodL (n d : ℕ) := k (left^[n] 5-1) = k (left^[n] 5+d-1)

lemma recover3 (hn : 17 ≤ n) (c : Close n 1 d e) (r : GoodR (n+1) e) :
    Copy (n+2) 3 3 := by
  obtain ⟨eq,_,u,p,_,g⟩ := adj hn c
  subst e
  change k (right^[n] 8) = k (right^[n] 8+d) at r
  rw [g] at r
  have h := addRight p (by decide) ((ends (by decide) (by decide) p).2.mp r)
  have q : Copy (n+1) 4 6 := decode_pad (by decide) (by decide) (extend_right ⟨u,h⟩)
  exact decode_pad (by decide) le_rfl q

lemma eleven (p : Shift n 3 5 d) : Copy (n+1) 2 2 := by
  have h := no_111 (2+d)
  rw [show 2+d+1 = 3+d by omega,show 2+d+2 = 4+d by omega,
      ← p.letter (x := 3) (by decide) (by decide),← p.letter (x := 4) (by decide) (by decide)] at h
  have l : k 2 = k (2+d) := by
    rw [show k 3 = false by decide,show k 4 = false by decide] at h
    rw [show k 2 = true by decide]
    exact (h.resolve_right (by decide)).symm
  have q := addLeft (a := 2) p (by decide) l
  obtain ⟨u,t,_⟩ := decode q (by decide : 1 ≤ 2) le_rfl (by decide) (by decide)
  exact ⟨u,t⟩

lemma recoverLeft (hn : 17 ≤ n) (c : Close n 1 d e) (l : GoodL n d) :
    Copy (n+2) 2 2 := by
  obtain ⟨_,_,u,p,g,_⟩ := adj hn c
  unfold GoodL at l
  rw [g] at l
  have h := (ends (by decide) (by decide) p).1.mp l
  have q := addLeft (a := 4) p (by decide) (by rw [show 4+u = 5+u-1 by omega]; exact h)
  obtain ⟨v,t,_⟩ := decode q (by decide : 1 ≤ 3) (by decide : 3 ≤ 5) (by decide) (by decide)
  exact eleven t

lemma recover2 (hn : 17 ≤ n) (c : Close n 2 d e) : Copy (n+3) 2 2 := by
  obtain ⟨u,s⟩ := (skip hn c).2.2
  obtain ⟨v,t,_⟩ := decode s (by decide : 1 ≤ 4) (by decide : 4 ≤ 8) (by decide) (by decide)
  obtain ⟨w,p,_⟩ := decode t (by decide : 1 ≤ 3) (by decide : 3 ≤ 5) (by decide) (by decide)
  exact eleven p

lemma padCopy (ha : 2 ≤ a) (ab : a ≤ b) (h : Copy (n+1) a b) :
    Copy n (left a) (right b) := by
  obtain ⟨d,s⟩ := h
  obtain ⟨e,t,_⟩ := one ha ab s
  exact ⟨e,t⟩

lemma make3 (hn : 17 ≤ n) (p : Copy (n+2) 3 3) :
    ∃ d, Close n 1 d d ∧ GoodR (n+1) d := by
  have q : Copy (n+1) 4 6 := padCopy (by decide) le_rfl p
  obtain ⟨u,h⟩ : Copy n 5 10 := padCopy (by decide) (by decide) q
  rw [← Nat.zero_add n] at h
  obtain ⟨d,t,_,_⟩ := lift (by decide) (by decide) h
  refine ⟨d,adjacent.mpr (common hn (by decide) (by decide) (by decide)
    (t.inner le_rfl (iter_order le_rfl n) (rm.iterate n (by decide)))
    (t.inner (lm.iterate n (by decide)) (iter_order (by decide) n) (rm.iterate n (by decide)))),?_⟩
  have mono : StrictMono right := fun x y h => Nat.succ_lt_succ (RO.P_lt_iff.mpr h)
  exact t.letter (iter_order (by decide : 5 ≤ 8) n) (mono.iterate n (by decide))

lemma make2 (hn : 17 ≤ n) (p : Copy (n+4) 2 2) : ∃ d, Close n 2 d d := by
  have q : Copy (n+3) 2 4 := padCopy (by decide) le_rfl p
  have r : Copy (n+2) 2 7 := padCopy (by decide) (by decide) q
  have s : Copy (n+1) 2 11 := padCopy (by decide) (by decide) r
  obtain ⟨u,h⟩ := padCopy (by decide) (by decide) s
  have z : Shift (0+n) 5 13 u := by
    rw [Nat.zero_add]
    exact h.inner (by decide) (by decide) (by decide)
  obtain ⟨d,t,_,_⟩ := lift (by decide) (by decide) z
  exact ⟨d,skipped.mpr (common hn (by decide) (by decide) (by decide)
    (t.inner le_rfl (iter_order le_rfl n) (rm.iterate n (by decide)))
    (t.inner (lm.iterate n (by decide)) (iter_order (by decide) n) le_rfl))⟩

#print axioms recover3
#print axioms recover2
#print axioms recoverLeft
#print axioms make3
#print axioms make2
end Kol.Ages
