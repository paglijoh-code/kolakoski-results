import CycThreeTab

/-! different-means, Theorem 2: the checks of the table, by the kernel. -/
namespace Kol.Cy.Three
open Dat

instance : NeZero 116 := ⟨by decide⟩

theorem len : ∀ x : Fin 116, if d.big x.val then (d.D.get x.val).1.length = d.a ∧
    (d.D.get x.val).2.length = d.t else (d.D.get x.val).1.length = 1 := by decide +kernel

theorem letter : ∀ x : Fin 116, ∀ y ∈ d.U x++d.T x, d.big y.val = d.hb.get x.val := by
  decide +kernel

theorem phase : ∀ x : Fin 116, ∀ y ∈ d.U x++d.T x,
    d.ph.get y.val = (d.ph.get x.val+1) % d.c := by decide +kernel

theorem last : ∀ x : Fin 116, d.big x.val = true → (d.T x).getLast? = (d.U x).getLast? := by
  decide +kernel

theorem round : ∀ x : Fin 116, ∀ v ∈ (d.T x).getLast?, ∀ w ∈ (d.T x).head?, d.R v w := by
  decide +kernel

theorem joint : ∀ x : Fin 116, ∀ y ∈ wd 116 (d.adj.get x.val), ∀ v ∈ (d.U x).getLast?,
    ∀ w ∈ (d.U y).head?, d.R v w := by decide +kernel

theorem alt : ∀ x : Fin 116, ∀ y ∈ wd 116 (d.adj.get x.val),
    d.hb.get x.val ≠ d.hb.get y.val := by decide +kernel

theorem seed : ∀ i < d.c, d.ph.get (z 116 d i).val = i ∧
    (d.U (z 116 d i)).head? = some (z 116 d (i+1)) := by decide +kernel

theorem ident : ∀ x : Fin 116, Three.ids.get x.val = 2^x.val := by decide +kernel

theorem sup : ∀ x : Fin 116, ∀ i ∈ Three.su.get x.val, ∃ y ∈ d.U x, y.val = i := by decide +kernel

theorem all : reach 116 d Three.su 15 Three.ids = true := by decide +kernel

theorem cls : okq 116 89 d Three.q Three.cl = true := by decide +kernel

theorem cph : ∀ x : Fin 116, Three.cp.get (Three.cl.get x.val) = d.ph.get x.val := by
  decide +kernel

theorem sml : small 89 17 (Nat.pow 2 80) 15 Three.q = true := by decide +kernel

theorem ord : both (Nat.pow 2 80) 15 Three.q (fun N Z =>
    lo 89 17 (Nat.pow 2 80) Three.cp 1 V V1 N Z && (up 89 17 (Nat.pow 2 80) Three.cp 0 V V1 N Z &&
    (lo 89 17 (Nat.pow 2 80) Three.cp 0 [1] [2] N Z &&
    up 89 17 (Nat.pow 2 80) Three.cp 2 [1] [2] N Z))) = true := by decide +kernel

/-- The first symbol of the image. -/
def fst (x : Fin 116) : Fin 116 := (d.U x).headD 0

theorem head : ∀ x : Fin 116, (d.U x).head? = some (fst x) := by decide +kernel

/-- f^[k] as a recursion. -/
def itf : Nat → Fin 116 → Fin 116
  | 0, x => x
  | k+1, x => itf k (fst x)

theorem fper : ∀ x : Fin 116, itf 11 x = itf 8 x := by decide +kernel

/-- The columns before and after the run below a letter b agree. -/
theorem ret : ∀ x : Fin 116, d.big x.val = true → ∀ y ∈ wd 116 (d.adj.get x.val), ∀ k : Fin 11,
    d.big (itf (k.val+2) x).val = d.big (itf (k.val+2) y).val := by decide +kernel

/-- After 45 steps, for u = 0: the bounds of the shares, in units of 1/10⁷. -/
theorem val : both 0 45 Three.q (fun N Z => decide (∀ c : Fin 89,
    (Three.cp.get c.val = 0 → Nat.blt (Nat.mul 4799055 (N.get c.val)) (Nat.mul (Z.get c.val) 10000000) = true ∧
      Nat.blt (Nat.mul (Z.get c.val) 10000000) (Nat.mul 4799065 (N.get c.val)) = true) ∧
    (Three.cp.get c.val = 1 → Nat.blt (Nat.mul 4771475 (N.get c.val)) (Nat.mul (Z.get c.val) 10000000) = true ∧
      Nat.blt (Nat.mul (Z.get c.val) 10000000) (Nat.mul 4771485 (N.get c.val)) = true) ∧
    (Three.cp.get c.val = 2 → Nat.blt (Nat.mul 5220095 (N.get c.val)) (Nat.mul (Z.get c.val) 10000000) = true ∧
      Nat.blt (Nat.mul (Z.get c.val) 10000000) (Nat.mul 5220105 (N.get c.val)) = true))) = true := by
  decide +kernel

#print axioms val
#print axioms all
#print axioms ord
end Kol.Cy.Three
