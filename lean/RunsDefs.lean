/-! column-match-runs: the least size of a component after n lifts. Only Init. -/
namespace Kol.Runs

/-- Expansion from colour c, with the first letter of the next run. -/
def ex : Bool → List Bool → List Bool
  | c, [] => [c]
  | c, true :: w => c :: c :: ex (!c) w
  | c, false :: w => c :: ex (!c) w
/-- One lift of a common word, with one letter more on each side. -/
def pad (c : Bool) (w : List Bool) : List Bool := (!c) :: ex c w
/-- The least number of vertices after n lifts of w, over all colours. -/
def low : Nat → List Bool → Nat
  | 0, w => w.length+1
  | n+1, w => min (low n (pad false w)) (low n (pad true w))
def table : List Nat :=
  [1,3,6,10,16,25,38,58,88,133,200,301,452,679,1019,1528,2291]

end Kol.Runs
