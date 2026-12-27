import AgeGap

namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m : ℕ}

def Contact (n a b d e : ℕ) :=
  ((left^[n] a+e : ℕ):ℝ) < ((right^[n] 5+d : ℕ):ℝ)+(4/3:ℝ)^n ∧
  ((left^[n] 5+d : ℕ):ℝ) < ((right^[n] b+e : ℕ):ℝ)+(4/3:ℝ)^n

theorem join (hn : 17 ≤ n) (ha : 5 < a) (ab : a ≤ b) (hb : b ≤ 40)
    (s : Shift m (left^[n] 5) (right^[n] 5) d)
    (t : Shift m (left^[n] a) (right^[n] b) e)
    (c : Contact n a b d e) :
    d = e ∧ Shift m (left^[n] 5) (right^[n] b) d ∧
    ∃ u, Shift (m+n) 5 b u ∧ left^[n] 5+d = left^[n] (5+u) ∧
      right^[n] b+d = right^[n] (b+u) := by
  obtain ⟨u,p,l,r⟩ := pull (by decide) le_rfl s
  obtain ⟨v,q,f,g⟩ := pull (by omega) ab t
  unfold Contact at c
  rw [l,r,f,g] at c
  have lo : a+v ≤ 5+u+8 := by
    by_contra! h
    linarith [c.1,gap (show 5+u+9 ≤ a+v by omega) n]
  have hi : 5+u ≤ b+v+8 := by
    by_contra! h
    linarith [c.2,gap (show b+v+9 ≤ 5+u by omega) n]
  have x := truncBits (show 17 ≤ m+n by omega) p.bits.symm
  have lt : 5+u < a+v := by
    by_contra! h
    let z := min (5+u-v) b
    have az : a ≤ z := by unfold z; omega
    have zb : z ≤ b := min_le_right _ _
    have y := truncBits (show 17 ≤ m+n by omega) (q.inner az le_rfl zb).bits.symm
    have bad := Bridge.short_segment (by omega) (by decide) (by unfold z; omega)
      (by unfold z; omega) y x
    omega
  have y := truncBits (show 17 ≤ m+n by omega) q.bits.symm
  obtain ⟨eq,w,_⟩ := Bridge.aligned ha (Bridge.first_grid (by decide) (by omega))
    (Bridge.first_grid (by omega) (by decide)) x y (by omega) (by omega)
  have : v = u := by omega
  subst v
  have jn : Shift (m+n) 5 b u := by
    refine ⟨p.pos,?_,p.bits⟩
    rw [← seg_append ha.le ab,← seg_append (show 5+u ≤ a+u by omega)
      (show a+u ≤ b+u by omega),w,q.eq]
  obtain ⟨z,hz,_,h⟩ := lift (by decide) (by omega) jn
  have dz := h 5 le_rfl (by omega)
  have ez := h a ha.le ab
  have : d = z := by omega
  subst z
  exact ⟨by omega,hz,u,jn,l,by rw [show d=e by omega,g]⟩

#print axioms join
end Kol.Ages
