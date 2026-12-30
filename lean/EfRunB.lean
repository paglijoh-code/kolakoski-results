import EfProg
import FrNative

/-! early-forks, §8: the runs r_t and the count of strings, with the columns of `FrNative`. -/
namespace Kol.Efn

/-- t, f_t, J_t, r_t. -/
structure Cut where
  t : Nat
  f : Nat
  j : Nat
  r : Nat

def cutRows : List Cut := [⟨1,2,1,1⟩,⟨2,4,2,1⟩,⟨3,3,2,1⟩,⟨4,14,5,2⟩,⟨5,11,4,1⟩,⟨6,25,6,1⟩,⟨7,27,6,1⟩,⟨8,64,8,2⟩,
  ⟨9,99,9,4⟩,⟨10,70,9,2⟩,⟨11,61,8,1⟩,⟨12,146,10,2⟩,⟨13,98,9,1⟩,⟨14,595,14,5⟩,⟨15,396,13,2⟩,⟨16,265,12,1⟩,
  ⟨17,1256,16,3⟩,⟨18,839,15,1⟩,⟨19,1320,16,1⟩,⟨20,4521,19,1⟩,⟨21,5737,19,1⟩,⟨22,6934,20,1⟩,⟨23,15311,22,1⟩,
  ⟨24,32475,24,5⟩,⟨25,31377,24,3⟩,⟨26,26316,23,2⟩,⟨27,36345,24,2⟩,⟨28,24228,23,1⟩,⟨29,64899,25,2⟩,
  ⟨30,48821,25,1⟩]

/-- The first t digits of the columns of the cuts x, …, x+n-1; l is the list of all cuts from 0 on. -/
def part (l : List Nat) (t x n : Nat) : List Nat := ((l.drop x).take n).map fun e => e/2^(36-t)

def cutTest (M : Nat) : Bool :=
  match Frn.kbytes M with
  | none => false
  | some a =>
    let l := (Frn.go (Frn.tab 20) a M 0 0 []).reverse
    Nat.beq (cn (firsts (part l 20 0 8743)) 0 0) 8726 &&
      cutRows.all fun w => Nat.ble w.f M && Nat.ble w.t 35 &&
        Nat.beq (cr (w.f-1) (firsts (part l w.t 1 (w.f-1))) 0 false 0) w.r

theorem run_cut : cutTest 64900 = true := by native_decide
end Kol.Efn
#print axioms Kol.Efn.run_cut
