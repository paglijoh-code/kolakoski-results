import AgeWindows

/-! Track the actual cuts in the converse constructions. -/
namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z : ℕ}
variable {h g u v : ℕ}

def AtCut (n x d : ℕ) := left^[n] 5+d = left^[n] x

lemma parent (s : Shift (n+2) 3 3 d) :
    5 < P (3+d) ∧ phs (n+1) 5 = phs (n+1) (P (3+d)) ∧
    k (P (3+d)-1) = false ∧ k (P (3+d)) = true ∧ (3+d).bodd = true := by
  have pos := s.pos
  have h := s.bits
  rw [phs_succ (n+1) 3,phs_succ (n+1) (3+d),List.cons.injEq] at h
  have odd : (3+d).bodd = true := h.1.symm
  have lt := RO.P_lt_iff.mpr (show 3 < 3+d by omega)
  exact ⟨lt,h.2,by rw [SQ.k_pred_P (by omega),odd]; rfl,by rw [k_P,odd],odd⟩

lemma fromCut (hn : 17 ≤ n) (hx : 5 < x) (p : phs (n+1) 5 = phs (n+1) x)
    (l : k (x-1) = false) :
    ∃ e, Close n 1 e e ∧ AtCut n (f x) e ∧ AtCut (n+1) x e ∧
      (GoodR (n+1) e ↔ k x = true) := by
  let d := x-5
  have eq : 5+d = x := Nat.add_sub_of_le hx.le
  have s : Shift (n+1) 5 5 d :=
    ⟨by omega,by simp [seg_self],by rw [eq,p]⟩
  have q := addLeft (a := 4) s (by decide)
    (by rw [show 4+d = x-1 by omega,l]; decide)
  obtain ⟨u,w,_,b1,_⟩ := one (by decide) (by decide) q
  have t : Shift n 5 8 u := w
  change 8+u = P (5+d)+1 at b1
  rw [eq] at b1
  have fx : 5+u = f x := by unfold f; omega
  have ox : 6+u = left x := by unfold left; omega
  have z := t
  rw [← Nat.zero_add n] at z
  obtain ⟨e,j,r,h⟩ := lift (by decide) (by decide) z
  have y := h 5 le_rfl (by decide)
  have old := h 6 (by decide) (by decide)
  rw [fx] at y
  rw [ox] at old
  refine ⟨e,adjacent.mpr (common hn (by decide) (by decide) (by decide)
    (j.inner le_rfl (iter_order le_rfl n) (rm.iterate n (by decide)))
    (j.inner (lm.iterate n (by decide)) (iter_order (by decide) n) le_rfl)),y,old,?_⟩
  change k (right^[n] 8) = k (right^[n] 8+e) ↔ _
  rw [r,(ends (by decide) (by decide) t).2,SQ.run_len,← b1]
  have z7 := t.letter (x := 7) (by decide) (by decide)
  rw [show P x = 7+u by omega,← z7,show k 7 = k 8 by decide,eq_comm]

theorem parentPair (hn : 17 ≤ n) (s : Shift (n+2) 3 3 d) :
    ∃ e, Close n 1 e e ∧ AtCut n (f (P (3+d))) e ∧
      AtCut (n+1) (P (3+d)) e ∧ GoodR (n+1) e := by
  obtain ⟨hx,p,l,r,_⟩ := parent s
  obtain ⟨e,c,y,z,b⟩ := fromCut hn hx p l
  exact ⟨e,c,y,z,b.mpr r⟩

theorem grandPair (hn : 17 ≤ n) (s : Shift (n+4) 2 2 d) :
    let x := P (P (2+d))
    ∃ e, Close n 2 e e ∧ AtCut n (f (f x)) e ∧ AtCut (n+1) (f x) e ∧ AtCut (n+2) x e := by
  let x := P (P (2+d))
  have lt : 2 < 2+d := Nat.lt_add_of_pos_right s.pos
  have hx : 5 < x := RO.P_lt_iff.mpr (RO.P_lt_iff.mpr lt)
  obtain ⟨_,_,p,l,r⟩ := cutTwoRun (n := n+2) lt s.bits
  obtain ⟨e,c,z,t,_⟩ := fromCut (show 17 ≤ n+1 by omega) hx p r
  obtain ⟨q,_,u⟩ := backward hx p r
  have hfx : 5 < f x := by
    have w : 7 < P x := RO.P_lt_iff.mpr hx
    unfold f; omega
  obtain ⟨v,b,y,j,_⟩ := fromCut hn hfx q (u.trans l)
  have ev : v = e := by unfold AtCut at z j; omega
  subst v
  exact ⟨e,skipped.mpr (common hn (by decide) (by decide) (by decide) b.1 c.2.1),y,z,t⟩

#print axioms parentPair
#print axioms grandPair
end Kol.Ages
