import ColFast
namespace Kol.Columns

def stretchRow (b : Bool) : List Bool → List Bool
  | [] => [b]
  | c::cs => List.replicate (if c then 2 else 1) b ++ stretchRow (!b) cs

def row (p : List Bool) := p.foldl (fun w b => stretchRow b w) []

def fronts : Nat → List (List Bool)
  | 0 => [[]]
  | m+1 => (fronts m).flatMap fun u => [false::u,true::u]

def scan (a : Array Nat) (r : Array Bool) : List Bool → Nat → Bool
  | [], i => r[i]?.getD false
  | c::cs, i => (r[i]?.getD false) || scan a r cs (a[2*i+c.toNat]?.getD 0)

def sweep (n t d p m : Nat) : Bool :=
  let r := hits n t d
  let a := tab (n+d)
  let rows := (fronts m).map fun u => row (List.replicate p true ++ u)
  (Array.ofFn fun i : Fin (2^(n+d)) =>
    rows.all fun w => scan a r w i.val).all id

end Kol.Columns
