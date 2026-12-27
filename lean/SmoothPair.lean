import SmoothNative

/-! Two bounded searches sharing a single read-only transition table. -/
namespace Kol.Serial
open Kol.DS

@[noinline] def both (a b : Task UInt64) : Bool :=
  a.get != 0 && b.get != 0

def passedPair (depth k : Nat) : Bool :=
  let T := table 1 (dn 10000) (up 10000) depth
  let work := Task.spawn fun _ => batch T (2^18) (UInt64.ofNat (k * 2^18)) 1
  let second := Task.spawn fun _ => batch T (2^18) (UInt64.ofNat ((k+1) * 2^18)) 1
  both work second

theorem pair_sound (k : Nat) (h : passedPair 26 k = true) :
    chunk26 k ≠ 0 ∧ chunk26 (k+1) ≠ 0 := by
  simp only [passedPair, both, Bool.and_eq_true, bne_iff_ne] at h
  exact h

#print axioms pair_sound
end Kol.Serial
