/-!
# structure/unique-or-repeated, Lemma 6: the finite computation

`par δ u`: the words that can stand above an occurrence of the word u whose first letter has the digit δ
(0: a run of length 1; 1, 2: the first or second letter of a run of length 2), up to the parent of the last
letter. The letter 1 is `false`, 2 is `true`.
-/

namespace Kol.Uq

/-- Words above u, if u starts at the start of a run. -/
def pr : List Bool → List (List Bool)
  | [] => []
  | [_] => [[false],[true]]
  | [a,b] => if a = b then [[true]] else (pr [b]).map (false :: ·)
  | a::b::c::t => if a = b then (if a = c then [] else (pr (c::t)).map (true :: ·))
      else (pr (b::c::t)).map (false :: ·)

/-- Words above u, if its first letter is the last letter of its run. -/
def pq (l : Bool) : List Bool → List (List Bool)
  | [] => []
  | [_] => [[l]]
  | a::b::t => if a = b then [] else (pr (b::t)).map (l :: ·)

def par : Fin 3 → List Bool → List (List Bool)
  | 0, u => pq false u
  | 1, [_] => [[true]]
  | 1, u => (pr u).filter (fun p => p.head? == some true)
  | 2, u => pq true u

/-- `Bc d u`: 2·3^d times the probability that u stands at site 0 and lies in the d-cell of site 0. -/
def Bc : Nat → List Bool → Nat
  | 0, u => if u.length = 1 then 1 else 0
  | d+1, u => if u.length = 1 then 3^(d+1) else
      ((par 0 u).map (Bc d)).sum+((par 1 u).map (Bc d)).sum+((par 2 u).map (Bc d)).sum

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

/-- The relations of the counts at depth 7, 8, 9, for the words of length n. The number for exactly d is
`Bc d u - 3 * Bc (d-1) u`. -/
def good (n : Nat) : Bool := (words n).all fun u =>
  let z := Bc 6 u; let a := Bc 7 u; let b := Bc 8 u; let c := Bc 9 u
  (c+2*a+9*a == 3*b+3*b+6*z) && (3*z ≤ a) && (2*a+3*a ≤ b+6*z) && (b+9*z ≤ 3*a+3*a)

theorem good_one : good 1 = true := by decide +kernel
theorem good_two : good 2 = true := by decide +kernel
theorem good_three : good 3 = true := by decide +kernel
theorem good_four : good 4 = true := by decide +kernel
theorem good_five : good 5 = true := by decide +kernel
theorem good_six : good 6 = true := by decide +kernel
theorem good_seven : good 7 = true := by decide +kernel
theorem good_eight : good 8 = true := by decide +kernel

end Kol.Uq
