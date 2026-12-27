import KolakoskiCore.DensityBound

/-! relaxed-reading-loop: the explicit streams, checked in the kernel. -/
namespace Kol.Loop
open List Kol.DB

/-- Letters from decimal digits. -/
def dig (n : ℕ) : List Bool := (Nat.toDigits 10 n).map (· == '2')

/-- The read stream, 87 letters. -/
def R : List Bool := dig 1221121221 ++ dig 2211211221 ++ dig 2112122112 ++ dig 1121221221 ++
  dig 1212212112 ++ dig 112 ++ dig 2122112 ++ dig 12212 ++ dig 112 ++ dig 2122112122 ++ dig 122112112
/-- The written stream, 131 letters. -/
def Y : List Bool := dig 122112122122112 ++ dig 112212112122112 ++ dig 112122122112122 ++
  dig 121121122122112 ++ dig 122122112112122 ++ dig 1211 ++ dig 22122112122 ++ dig 12211211 ++
  dig 2122 ++ dig 1121122121121122 ++ dig 1221121221211
def V : List Bool := dig 212211212212 ++ dig 112 ++ dig 2122112122 ++ dig 122112112
/-- The omitted word. -/
def W : List Bool := dig 2212212

/-- The letter at site j (from 1), none before the origin. -/
def at' (S : List Bool) (j i : ℕ) : Option Bool := if i < j then S[j-1-i]? else none
/-- The last n letters ending at j, padded, and the parity of j. -/
def lab (n : ℕ) (S : List Bool) (j : ℕ) : Bool × List (Option Bool) :=
  (j.bodd,(range n).map (at' S j))
/-- The seven-letter label L(S,j). -/
abbrev L := lab 7
/-- The expansion of the first i letters read; the first run is a 1. -/
def out (i : ℕ) : List Bool := E false (R.take i)

/-- The multiset of the credits of sites a+1, …, b of the written stream. -/
def cred (a b : ℕ) : Multiset (Bool × List (Option Bool)) :=
  ↑((range (b-a)).map fun j => L Y (a+1+j))
def deb (a b : ℕ) : Multiset (Bool × List (Option Bool)) :=
  ↑((range (b-a)).map fun j => L R (a+1+j))
/-- The inventory after i reads: credits written minus tokens consumed. -/
def inv (i : ℕ) : Multiset (Bool × List (Option Bool)) := cred 2 (out i).length-deb 2 i

/-- The written stream is the expansion of the read stream, and the stated lengths. -/
theorem written : out 87 = Y ∧ R.length = 87 ∧ Y.length = 131 ∧ R.drop 53 = V ∧ V.length = 34 ∧
    (out 2).length = 3 ∧ (out 53).length = 79 ∧ (out 65).length = 98 ∧
    R.take 2 = [false,true] ∧ Y.take 3 = [false,true,true] ∧ R.take 65 = Y.take 65 := by
  decide +kernel

/-- Every read finds its token among the sites already written, and no token is used twice. -/
theorem access : ∀ i ∈ range 85, L R (i+3) ∈ inv (i+2) := by decide +kernel

end Kol.Loop
