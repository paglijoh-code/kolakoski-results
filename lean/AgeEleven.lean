import AgeGcd

/-! Independent check of age eleven, without a reversal assumption. -/
namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z : ℕ}
variable {h g u v : ℕ}

theorem extra : right^[11] 12 = 1270 ∧
    ((List.range 8).all fun j =>
      march (Bridge.bits 17 (j+4)) 274 996 (Bridge.bits 17 996)) = true := by native_decide

theorem firstEleven (ha : 4 ≤ a) (hd : d ≤ 1) (gr : Growing a d)
    (pos : 1 ≤ i) (small : i ≤ 11) (l : L a i ≤ y) (r : y ≤ R a d i) :
    phs 17 y ≠ phs 17 a := by
  have b := (classification ha hd).mp gr
  have p := LL (show 3 ≤ a by omega) i
  by_cases h : y ≤ 995
  · exact fresh17 ha (by omega) (by omega) h
  have t := List.all_eq_true.mp extra.2 (a-4) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel ha,Bridge.bits_eq] at t
  have q : R a d i ≤ right^[11] 12 :=
    (rm.iterate i (show a+d ≤ 12 by omega)).trans (rightMono 12 small)
  rw [extra.1] at q
  exact reach t (by omega) (by omega)

theorem twelve (ha : 4 ≤ a) (hd : d ≤ 1) (unique : Unique a d) (gr : Growing a d)
    (pos : ∃ i > 0, HasAge a d i) (gcd : AgeGcd a d g) : 12 ≤ g := by
  obtain ⟨gp,⟨y,p⟩,_⟩ := allAges (by omega) unique gr pos gcd
  by_contra! h
  exact firstEleven ha hd gr gp (by omega) p.lo (by have := p.hi; omega) (p.bits 17).symm

#print axioms twelve
end Kol.Ages
