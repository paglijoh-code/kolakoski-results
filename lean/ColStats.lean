import ColNative
namespace Kol.Columns

def pop (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pop b n + (b.testBit n).toNat

def minimumAt (d s : Nat) : Bool :=
  let r := masks 6 d
  let counts := Array.ofFn fun i : Fin (2^(6+d)) => pop (r[i.val]?.getD 0) 64
  counts.all (fun k => s ≤ k) && counts.any (· == s)

def minima : List Nat := [2,3,5,7,10,13,19,25,33,37,45,53,57,62,62,64]

def auditMin := (List.range 16).all fun i => minimumAt (i+1) (minima[i]?.getD 0)

end Kol.Columns
