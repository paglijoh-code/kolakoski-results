import KolakoskiCore.Defs

/-!
# Executable checks of every statement, all types up to depth 8

Each `#guard` fails the build if the statement is false for some type of depth `≤ 8`
(statement 2 is checked with constituents of depth `≤ 8`, statement 6 with `m + 2 ≤ 8`).
These were run before any proof was written.
-/

namespace Kol.Check

/-- All `(c, ts)` with `ts.length = n`. -/
def types (n : ℕ) : List (Bool × List Bool) :=
  [false, true].flatMap fun c => (allLists n).map fun ts => (c, ts)

def upTo (N : ℕ) (p : ℕ → Bool) : Bool := (List.range (N + 1)).all p

-- (1) B is a bijection on depth-n phases (length-preserving, two-sided inverse), J an involution.
#guard upTo 8 fun n => (types n).all fun (c, ts) =>
  (B c ts).length == n && Binv c (B c ts) == ts && B c (Binv c ts) == ts && J (J ts) == ts
-- B as a permutation of all depth-n types: the image list has no duplicates and full size.
#guard upTo 8 fun n => ((allLists (n + 1)).map Bty).Nodup ∧
  ((allLists (n + 1)).map Bty).length = 2 ^ (n + 1)
-- (2) first split, eq. (5)
#guard upTo 8 fun n => (types n).all fun (c, ts) =>
  W false (c :: ts) == W c ts && W true (c :: ts) == W c ts ++ W c (B c ts)
-- (3) 2 L_{i+1} = 3 L_i + d_i
#guard upTo 8 fun n => (types n).all fun (c, ts) => [false, true].all fun t =>
  2 * ((W c (ts ++ [t])).length : ℤ) == 3 * (W c ts).length + d (W c ts)
-- (4) W_i(J(B y)) = reverse (W_i(y))
#guard upTo 8 fun n => (types n).all fun (c, ts) => W c (J (B c ts)) == (W c ts).reverse
-- (5) three parents: each depth-n type is a constituent exactly 3 times among depth-(n+1) types,
-- namely of 1y, 2y, 2B⁻¹y
#guard upTo 8 fun n => (allLists (n + 1)).all fun x =>
  ((allLists (n + 2)).flatMap constituents).count x == 3
#guard upTo 8 fun n => (allLists (n + 1)).all fun x => (allLists (n + 2)).all fun z =>
  decide (x ∈ constituents z) == (z == false :: x || z == true :: x || z == true :: Btyinv x)
-- (6) last-two-lift formula, times 2
#guard upTo 6 fun m => (types m).all fun (c, ts) => [false, true].all fun a =>
  [false, true].all fun b =>
  2 * d (W c (ts ++ [a, b])) ==
    eps b * (3 * oddInd (W c (ts ++ [a])).length + eps a * H (W c ts))

/-- Number of instances checked per statement. -/
def counts : List ℕ :=
  [ (List.range 9).foldl (fun s n => s + (types n).length) 0,
    (List.range 7).foldl (fun s n => s + 4 * (types n).length) 0 ]

#eval counts

end Kol.Check
