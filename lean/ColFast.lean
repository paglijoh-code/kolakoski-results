import ColNative
namespace Kol.Columns

/-- One target. Array entries have the same indices as the masks. -/
def hits (n t : Nat) : Nat → Array Bool
  | 0 => Array.ofFn fun i : Fin (2^n) => i.val == t
  | d+1 =>
    let r := hits n t d
    let a := tab (n+d)
    Array.ofFn fun i : Fin (2^(n+d+1)) =>
      (r[i.val/2]?.getD false) || (r[a[i.val]?.getD 0]?.getD false)

/-- Compute higher levels on demand to avoid exponential table storage. -/
def up (a : Array Nat) : Nat → Nat → Nat
  | 0, i => a[i]?.getD 0
  | k+1, i =>
    let b := (i/2)%2
    let j := up a k (i/2)
    let l := if i%2 == 0 then j else up a k (2*j+b)
    2*l + (1-b)

def findHit (a : Array Nat) (r : Array Bool) : Nat → Nat → Bool
  | 0, i => r[i]?.getD false
  | k+1, i => findHit a r k (i/2) || findHit a r k (up a k i)

/-- A successful suffix supplies all extensions by leading sigma moves.
Otherwise descend both branches, testing only the new R option. -/
def both (a : Array Nat) (r : Array Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | m+1, k, i =>
    (findHit a r k (up a k (2*i)) || both a r m (k+1) (2*i)) &&
    (findHit a r k (up a k (2*i+1)) || both a r m (k+1) (2*i+1))

def verify (n t d m : Nat) : Bool :=
  let r := hits n t d
  let a := tab (n+d)
  (Array.ofFn fun i : Fin (2^(n+d)) =>
    (r[i.val]?.getD false) || both a r m 0 i.val).all id

end Kol.Columns
