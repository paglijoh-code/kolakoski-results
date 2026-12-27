import BridgeRows

/-! Exact-ages short failure test, starting from either endpoint. -/
namespace Kol.Bridge
open Kol.Seeds Kol.ReturnPads

def Checked (n r i j : ℕ) := ∀ w : Word, w.length ≤ r → clean w →
  (walk n w (phs n i) = phs n j ↔ i ≤ j ∧ w = seg i j)

variable {n r i j x y : ℕ}

lemma first_grid (a : i ≤ 40) (b : j ≤ 40) : Checked 17 10 i j := small a b
lemma second_grid (p : (i,j) ∈ ordered failures) : Checked 17 12 i j := row_sound row2 p
lemma third_grid (p : (i,j) ∈ ordered images) : Checked 14 10 i j := row_sound row3 p

lemma link (t : Checked n r i j) (a : phs n x = phs n i) (b : phs n y = phs n j)
    (l : x ≤ y) (u : y ≤ x+r) : i ≤ j ∧ seg x y = seg i j :=
  (t (seg x y) (by rw [length_seg]; omega) (actual_clean x y)).mp
    (by rw [← a,← b,on_seg _ _ _ l])

theorem aligned (h : i < j) (a : Checked n r i j) (b : Checked n r j i)
    (p : phs n x = phs n i) (q : phs n y = phs n j) (l : x ≤ y+r) (u : y ≤ x+r) :
    y+i = x+j ∧ seg x y = seg i j ∧ ∀ m, phs m x = phs m i ↔ phs m y = phs m j := by
  have xy : x < y := by
    by_contra! e
    exact h.not_ge (link b q p e l).1
  have w := (link a p q xy.le u).2
  have z := congrArg List.length w
  rw [length_seg,length_seg] at z
  refine ⟨by omega,w,fun m => ?_⟩
  rw [← Bf_seg m xy.le,← Bf_seg m h.le,w]
  exact ⟨fun e => by rw [e],fun e => by simpa only [Binvf_Bf] using congrArg (Binvf (seg i j)) e⟩

def Nearby (s : Bool) (n r i j : ℕ) := ∀ m : ℕ, ∃ x y, (if s then j < y else i < x) ∧
  x ≤ y+r ∧ y ≤ x+r ∧ phs (if s then n else m) x = phs (if s then n else m) i ∧
    phs (if s then m else n) y = phs (if s then m else n) j

theorem joint (h : i < j) (width : j ≤ i+r) (a : Checked n r i j) (b : Checked n r j i)
    (s : Bool) : Supply i j ↔ Nearby s n r i j := by
  have cut {m k x y : ℕ} (l : k ≤ m) (p : phs m x = phs m y) : phs k x = phs k y := by
    simpa only [take_phs l] using congrArg (List.take k) p
  constructor
  · intro t m
    obtain ⟨d,e⟩ := t (n+m)
    have z := (e.inner h.le le_rfl le_rfl).bits.symm
    have := e.pos
    refine ⟨i+d,j+d,by split <;> omega,by omega,by omega,cut ?_ e.bits.symm,cut ?_ z⟩ <;>
      split <;> omega
  · intro t m
    obtain ⟨x,y,l,u,v,p,q⟩ := t (n+m)
    have px := cut (show n ≤ (if s then n else n+m) by split <;> omega) p
    have py := cut (show n ≤ (if s then n+m else n) by split <;> omega) q
    obtain ⟨eq,w,f⟩ := aligned h a b px py u v
    have e : phs (n+m) x = phs (n+m) i := by
      cases s
      · exact p
      · exact (f _).mpr q
    have ix : i < x := by split at l <;> omega
    exact ⟨x-i,by omega,by rw [Nat.add_sub_of_le ix.le,show j+(x-i) = y by omega,w],
      by rw [Nat.add_sub_of_le ix.le]; exact (cut (by omega) e).symm⟩

theorem distinct : (words 10).Nodup ∧ (words 12).Nodup ∧ grid.Nodup ∧
    (ordered failures).Nodup ∧ (ordered images).Nodup := by native_decide

#print axioms joint
#print axioms distinct
end Kol.Bridge
