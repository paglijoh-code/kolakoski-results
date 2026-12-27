import AgeEleven

/-! Pair tests with one fixed translation for every precision. -/
namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z : ℕ}
variable {h g u v : ℕ}

def ExactPair (n j d : ℕ) :=
    Whole (left^[n] 5) (right^[n] 5) d ∧
    Whole (left^[n+j] 5) (right^[n+j] 5) d ∧ Close n j d d

lemma padWhole (ha : 2 ≤ a) (ab : a ≤ b) (s : Whole a b d) :
    ∃ e, Whole (left a) (right b) e ∧ P b+e = P (b+d) ∧ P a+e = P (a+d) := by
  obtain ⟨e,_,l,r,_⟩ := one ha ab (s (0+1))
  have pos := le_P a
  have pos' := le_P (a+d)
  unfold left at l
  unfold right at r
  refine ⟨e,?_,by omega,by omega⟩
  intro n
  obtain ⟨v,t,_,g,_⟩ := one ha ab (s (n+1))
  unfold right at g
  rwa [show e = v by omega]

lemma earlierTwo (p : Whole 3 5 d) : ∃ u, Whole 2 2 u := by
  have h := no_111 (2+d)
  rw [show 2+d+1 = 3+d by omega,show 2+d+2 = 4+d by omega,
      ← (p 0).letter (x := 3) (by decide) (by decide),
      ← (p 0).letter (x := 4) (by decide) (by decide),
      show k 3 = false by decide,show k 4 = false by decide] at h
  have l : k 2 = k (2+d) := (h.resolve_right (by decide)).symm
  have w : Whole 2 5 d := fun n => addLeft (a := 2) (p n) (by decide) l
  obtain ⟨u,t,_⟩ := decodeWhole w (by decide : 1 ≤ 2) le_rfl (by decide) (by decide)
  exact ⟨u,t⟩

lemma closeThree (hn : 17 ≤ n) (p : Whole 5 10 u) :
    ∃ d, ExactPair n 1 d ∧ GoodR (n+1) d := by
  obtain ⟨d,w,_⟩ := liftWhole (by decide) (by decide) p n
  have s : Whole (left^[n] 5) (right^[n] 5) d :=
    fun i => (w i).inner le_rfl (iter_order le_rfl n) (rm.iterate n (by decide))
  have t : Whole (left^[n] 6) (right^[n] 8) d :=
    fun i => (w i).inner (lm.iterate n (by decide)) (iter_order (by decide) n)
      (rm.iterate n (by decide))
  have mono : StrictMono right := fun _ _ h => Nat.succ_lt_succ (RO.P_lt_iff.mpr h)
  exact ⟨d,⟨s,t,adjacent.mpr (common hn (by decide) (by decide) (by decide) (s 0) (t 0))⟩,
    (w 0).letter (iter_order (by decide : 5 ≤ 8) n) (mono.iterate n (by decide))⟩

theorem wholeThree (hn : 17 ≤ n) :
    (∃ u, Whole 3 3 u) ↔ ∃ d, ExactPair n 1 d ∧ GoodR (n+1) d := by
  constructor
  · rintro ⟨u,p⟩
    obtain ⟨v,t,_⟩ := padWhole (by decide) le_rfl p
    obtain ⟨e,z,_⟩ := padWhole (by decide : 2 ≤ 4) (by decide : 4 ≤ 6) t
    exact closeThree hn z
  · rintro ⟨d,⟨s,t,c⟩,r⟩
    obtain ⟨_,_,u,w,_,g⟩ := joinWhole (a := 6) (b := 8) hn (by decide)
      (by decide) (by decide) s t (adjacent.mp c).2.2
    change k (right^[n] 8) = k (right^[n] 8+d) at r
    rw [g] at r
    have b := (ends (by decide) (by decide) (w n)).2.mp r
    have q : Whole 5 9 u := fun m => addRight (w m) (by decide) b
    have l := no_222 (7+u)
    rw [show 7+u+1 = 8+u by omega,show 7+u+2 = 9+u by omega,
        ← (q 0).letter (x := 7) (by decide) (by decide),
        ← (q 0).letter (x := 8) (by decide) (by decide),
        show k 7 = true by decide,show k 8 = true by decide] at l
    have last : k 9 = k (9+u) := (l.resolve_left (by decide) |>.resolve_left (by decide)).symm
    have z : Whole 5 10 u := fun m => addRight (q m) (by decide) last
    obtain ⟨v,f,_⟩ := decodeWhole z (by decide : 1 ≤ 4) (by decide : 4 ≤ 6) (by decide) (by decide)
    obtain ⟨e,j,_⟩ := decodeWhole f (by decide : 1 ≤ 3) le_rfl (by decide) (by decide)
    exact ⟨e,j⟩

theorem wholeTwo (hn : 17 ≤ n) : (∃ u, Whole 2 2 u) ↔ ∃ d, ExactPair n 2 d := by
  constructor
  · rintro ⟨u,p⟩
    obtain ⟨v,t,_⟩ := padWhole (by decide) le_rfl p
    obtain ⟨e,z,_⟩ := padWhole (by decide : 2 ≤ 2) (by decide : 2 ≤ 4) t
    obtain ⟨f,q,_⟩ := padWhole (by decide : 2 ≤ 2) (by decide : 2 ≤ 7) z
    obtain ⟨g,r,_⟩ := padWhole (by decide : 2 ≤ 2) (by decide : 2 ≤ 11) q
    have w : Whole 5 13 g := fun i => (r i).inner (by decide) (by decide) (by decide)
    obtain ⟨d,j,_⟩ := liftWhole (by decide) (by decide) w n
    have s : Whole (left^[n] 5) (right^[n] 5) d :=
      fun i => (j i).inner le_rfl (iter_order le_rfl n) (rm.iterate n (by decide))
    have h : Whole (left^[n] 8) (right^[n] 13) d :=
      fun i => (j i).inner (lm.iterate n (by decide)) (iter_order (by decide) n) le_rfl
    exact ⟨d,s,h,skipped.mpr (common hn (by decide) (by decide) (by decide) (s 0) (h 0))⟩
  · rintro ⟨d,s,t,c⟩
    obtain ⟨_,_,u,w,_⟩ := joinWhole (a := 8) (b := 13) hn (by decide)
      (by decide) (by decide) s t (skipped.mp c).2.2
    obtain ⟨v,f,_⟩ := decodeWhole w (by decide : 1 ≤ 4) (by decide : 4 ≤ 8) (by decide) (by decide)
    obtain ⟨e,j,_⟩ := decodeWhole f (by decide : 1 ≤ 3) (by decide : 3 ≤ 5) (by decide) (by decide)
    exact earlierTwo j

#print axioms wholeThree
#print axioms wholeTwo
end Kol.Ages
