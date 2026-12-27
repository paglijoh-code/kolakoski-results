import HitTurn

namespace Kol.HitPaths
open Kol.Ages Kol.Strips Kol.ReturnGaps Kol.Seeds
variable {a b c d e x y z h n : ℕ}


abbrev F := ZMod 2
abbrev Edge := Word × Bool
def edge (p x : ℕ) : Edge := (phs p x,k x)
def tile (e : Edge) := Wf [e.2] e.1
def len (e : Edge) : F := (tile e).length
def mass (e : Edge) : F := valsum (tile e)
def cost (e : Edge) : F := valsum (E false (tile e))
def bit (p x : ℕ) : F := P^[p] x

lemma castParity (n : ℕ) : (n : F) = (n.bodd.toNat : F) := by
  rw [← ZMod.natCast_mod n 2,Nat.mod_two_of_bodd]

lemma parityEq : (x : F) = (y : F) ↔ x.bodd = y.bodd := by
  rw [castParity x,castParity y]
  cases x.bodd <;> cases y.bodd <;> decide

lemma compSum (w : Word) (t : Bool) :
    valsum (E t w) + valsum (E (!t) w) = 3*valsum w := by
  induction w generalizing t with
  | nil => rfl
  | cons c w ih =>
    have h := ih (!t)
    have a : valsum (List.replicate (val c) t) + valsum (List.replicate (val c) (!t)) =
        3*val c := by cases c <;> cases t <;> decide
    have v : valsum (c::w) = val c + valsum w := by simp [valsum]
    rw [E,E,valsum_append,valsum_append,v]
    omega

lemma sumBit (w : Word) (x : ℕ) : (valsum (E x.bodd w) : F) =
    (valsum (E false w) : F) + x * (valsum w : F) := by
  have p := congrArg (Nat.cast : ℕ → F) (compSum w false)
  push_cast at p
  rw [castParity x]
  cases x.bodd
  · simp
  change (valsum (E false w) : F) + valsum (E true w) = 3 * (valsum w : F) at p
  rw [show (3 : F) = 1 by decide,one_mul] at p
  simp only [Bool.toNat_true,Nat.cast_one,one_mul]
  generalize (valsum (E false w) : F) = a at *
  generalize (valsum (E true w) : F) = b at *
  rw [← p]
  exact (show ∀ a b : F, b = a+(a+b) by decide) a b

lemma tileEq (p x : ℕ) : tile (edge p x) = seg (P^[p] x) (P^[p] (x+1)) := by
  unfold tile edge
  exact (congrArg (fun w => Wf w (phs p x)) (seg_single x).symm).trans
    (Wf_seg p (Nat.le_succ x))

theorem action (p x : ℕ) :
    bit p (x+1) = bit p x + len (edge p x) ∧
    bit (p+1) (x+1) = bit (p+1) x + mass (edge p x) ∧
    bit (p+2) (x+1) = bit (p+2) x + cost (edge p x) + bit p x * mass (edge p x) := by
  have l := P_iter_mono p (Nat.le_succ x)
  have eq := P_eq_add l
  have f := P_eq_add (P_mono l)
  rw [← E_seg l] at f
  unfold bit len mass cost
  rw [tileEq,length_seg]
  simp only [Function.iterate_succ_apply']
  refine ⟨?_,?_,?_⟩
  · rw [← Nat.cast_add,Nat.add_sub_of_le l]
  · rw [eq,Nat.cast_add]
  · rw [f,Nat.cast_add,sumBit,add_assoc]

#print axioms action
end Kol.HitPaths
