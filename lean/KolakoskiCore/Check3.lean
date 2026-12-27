import KolakoskiCore.Crossing

/-! Executable checks for the crossing permutations and the key graph. -/

namespace Kol

/-- Least `m ≥ 1` with `(g c)^[m] t = t`, searched up to `bound`. -/
def gPeriod (c : Bool) (t : List Bool) (bound : ℕ) : ℕ :=
  ((List.range bound).map (· + 1)).find? (fun m => (g c)^[m] t == t) |>.getD 0

-- The recursion `g_c(i,t) = (1−i, g_{1+i}^c t)` on all strings of length ≤ 8.
#guard (List.range 9).all fun h => (allLists h).all fun t => [false, true].all fun c =>
  [false, true].all fun i => g c (i :: t) == (!i) :: (g i)^[val c] t

-- Sections: `T = g₁⁻¹g₂` and `g₁²`, length ≤ 8.
#guard (List.range 9).all fun h => (allLists h).all fun t => [false, true].all fun i =>
  ginv false (g true (i :: t)) == i :: g i t && g false (g false (i :: t)) == i :: g (!i) (g i t)


-- Orbit period is sharp: the longest g_c-orbit on h bits, over both letters, is exactly
-- 2^⌈h/2⌉ (h ≤ 9; the h ≤ 12 values were also checked off-build).
#guard (List.range 10).all fun h =>
  (([false, true].flatMap fun c => (allLists h).map fun t => gPeriod c t (2 ^ h + 1)).foldl max 0)
    == 2 ^ ((h + 1) / 2)

/-- Keys reachable from `y` by `T`, `O` and their inverses (breadth-first, `fuel` rounds). -/
def reach (y : List Bool) (fuel : ℕ) : List (List Bool) :=
  let inv : List Bool → List (List Bool) := fun z => match z with
    | [] => []
    | c :: t => [c :: ginv c t, (!c) :: ginv (!c) t]
  (List.range fuel).foldl (fun S _ =>
    (S ++ S.flatMap (fun z => [Tk z, Ok z] ++ inv z)).dedup) [y]

-- The key graph is connected on keys of length n + 1 for n ≤ 7.
#guard (List.range 8).all fun n =>
  (reach (List.replicate (n + 1) false) (2 ^ (n + 2))).length == 2 ^ (n + 1)

-- Identities (1) on the cut interval [7, 160) at depth n = 4, for every key y.
#guard
  let n := 4; let a := 7; let b := 160
  (allLists (n + 1)).all fun y =>
    Fc n a b y == Zc n a b (Tk y) &&
    ((Sc n a b y : ℤ) + Zc n a b y == Sc n a b (Ok y) + Fc n a b (Ok y) + eta n a b y) &&
    Cc n (P a) (P b) y == Sc n a b y + Fc n a b y + Zc n a b y

#guard
  let n := 4; let a := 7; let b := 160
  ((allLists (n + 1)).map fun y => |eta n a b y|).sum ≤ 2

end Kol
