import KolakoskiCore.SmoothHull
import KolakoskiCore.Reversal
import KolakoskiCore.FiniteChanges

/-! Executable checks for the notes smooth-hull (§1) and reversal-obstruction. The
finite-changes counts are theorems in `FiniteChanges.lean` (kernel-checked). -/

namespace Kol
namespace SH

def allBlk : List Blk :=
  [false, true].flatMap fun q => [false, true].flatMap fun u => [false, true].map fun s => (q, u, s)

/-- All admissible block lists of length n + 1. -/
def admGen : ℕ → List (List Blk)
  | 0 => allBlk.map ([·])
  | n + 1 => (admGen n).flatMap fun d =>
      match d.getLast? with
      | some (q, u, s) => [false, true].map fun q' => d ++ [(q', !u, if q then s else !s)]
      | none => []

#guard (admGen 4).all fun d => decide (Adm d)
#guard (admGen 3).length == 8 * 2 ^ 3

/-- Signed count of 1212 (+1) and 2121 (−1) windows `w[i..i+3]` with `lo ≤ i+1` and `i+2 < hi`. -/
def Jmid (w : List Bool) (lo hi : ℕ) : ℤ :=
  ((List.range (w.length - 3)).filter fun i => lo ≤ i + 1 && i + 2 < hi).foldl (fun acc i =>
    let x := (w.drop i).take 4
    acc + (if x == [false, true, false, true] then 1 else if x == [true, false, true, false] then -1 else 0)) 0

/-- Occurrences lying entirely inside w. -/
def Jocc (w : List Bool) : ℤ := Jmid w 0 w.length

-- The data form of J is the word count: for admissible data with one flank block on each side,
-- the signed count of windows whose middle letters lie in the middle blocks equals `Jd` of the
-- middle blocks. Checked for z and for Iz, all admissible lists of 3..8 blocks.
#guard (List.range 6).all fun n => (admGen (n + 2)).all fun e =>
  [e, I e].all fun f =>
    let midf := (f.drop 1).dropLast
    let lo := (blk f.head!).length
    Jmid (word f) lo (lo + (word midf).length) == Jd midf

-- (1.1) with J counted on the word Iz (windows whose middle letters lie in the middle blocks),
-- and the J^{phys} bound 4 (all windows inside Iz of the middle blocks).
#guard (List.range 6).all fun n => (admGen (n + 2)).all fun e =>
  let mid := (e.drop 1).dropLast
  let f := I e
  let lo := (blk f.head!).length
  let hi := lo + (word (I mid)).length
  D (word mid) - Jmid (word f) lo hi == sg mid.head!.2.2 - sg e.getLast!.2.2 &&
  decide (|D (word mid) - Jocc (word (I mid))| ≤ 4)

-- Z = IK begins 21221221121221211211.
#guard (Z 12).take 20 == FC.w "21221221121221211211"

-- (1.3) on the actual word Z, m ≤ 150: |S(P²(m)) − J(Z[1, L_m])| ≤ 1 (the bound proved for the
-- data form is 2, the note's bound 4; the observed maximum is 1).
#guard (List.range 151).all fun m => decide (|S (P (P m)) - Jocc (Z m)| ≤ 1)
#guard (List.range 151).any fun m => |S (P (P m)) - Jocc (Z m)| == 1

-- (1.2) numerically, as a cross-check of the proof's encoding.
#guard (List.range 60).all fun m => (Z m).length + P (P m) == 3 * (3 * m / 2)

-- Remark 1.7: (112122)^∞ has J = 1/6 (one 1212, no 2121 per period 6).
#guard let c := FC.w "112122"; Jocc (c ++ c.take 3) == 1

end SH

namespace RO
-- (R1), (R2) on K, and the expansion step of (c) on all even words of length ≤ 10.
#guard (List.range 200).all fun c => k (P c) == c.bodd && k (P (c + 1) - 1) == c.bodd
#guard (List.range 6).all fun h => (allLists (2 * h)).all fun w =>
  [false, true].all fun b => E b w.reverse == comp (E b w).reverse
end RO
end Kol
