import Std

namespace Kol.Columns

/-- Low bit first, matching the indexing in check.py. -/
def code : List Bool → Nat
  | [] => 0
  | b::w => 2*code w + b.toNat

def crossAt (a : Array Nat) (i : Nat) : Nat :=
  let c := i%2
  let j := i/2
  let b := j%2
  let k := a[j]?.getD 0
  let l := if c == 0 then k else a[2*k+b]?.getD 0
  2*l + (1-b)

def tab : Nat → Array Nat
  | 0 => #[0,0]
  | n+1 =>
    let a := tab n
    Array.ofFn fun i : Fin (2^(n+2)) => crossAt a i.val

def unite (a r : Array Nat) (i : Nat) :=
  (r[i/2]?.getD 0) ||| (r[a[i]?.getD 0]?.getD 0)

def masks (n : Nat) : Nat → Array Nat
  | 0 => Array.ofFn fun i : Fin (2^n) => 1 <<< i.val
  | d+1 =>
    let a := tab (n+d)
    let r := masks n d
    Array.ofFn fun i : Fin (2^(n+d+1)) => unite a r i.val

def checkSix := (masks 6 16).all (· == 18446744073709551615)

end Kol.Columns
