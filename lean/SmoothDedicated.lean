import SmoothPair

/-! Fixed two-way split independent of Lean's elaborator thread pool. -/
namespace Kol.Serial
open Kol.DS

def dual (depth k : Nat) : Bool :=
  let T := table 1 (dn 10000) (up 10000) depth
  let spawnAt := fun j => Task.spawn
    (fun _ => batch T (2^18) (UInt64.ofNat (j * 2^18)) 1) Task.Priority.dedicated
  both (spawnAt k) (spawnAt (k+1))

theorem dual_sound (k : Nat) (h : dual 26 k = true) :
    chunk26 k ≠ 0 ∧ chunk26 (k+1) ≠ 0 := by
  simp only [dual, both, Bool.and_eq_true, bne_iff_ne] at h
  exact h

#print axioms dual_sound
end Kol.Serial
