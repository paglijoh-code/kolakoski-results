import ColPerm
import ColRow

namespace Kol.Columns.Packed

/-- Store the destination prefix above an eight-bit permutation index. -/
@[inline] def pack (i g : Nat) := 256*i + g
@[inline] def dst (z : Nat) := z/256
@[inline] def perm (z : Nat) := z%256

def grow (a : A) (i : Nat) :=
  let b := i/2%2
  let u := get a (i/2)
  if i%2 == 0 then pack (2*dst u+(1-b)) (perm u)
  else
    let v := get a (2*dst u+b)
    pack (2*dst v+(1-b)) (mul (perm u) (perm v))

def transitions : Nat → A
  | 0 => #[1,2]
  | n+1 =>
    let a := transitions n
    arr (2^(n+2)) (grow a)

def combine (a r : A) (i : Nat) :=
  let u := get a i
  get r (i/2) ||| pull (perm u) (get r (dst u))

def marked (t z : Nat) : Nat → A
  | 0 => arr 256 fun i => if i == t then 1 <<< z else 0
  | d+1 =>
    let r := marked t z d
    let a := transitions (8+d)
    arr (2^(8+d+1)) (combine a r)

def full : Nat := 4294967295

def visit (a r : A) : List Bool → Nat → Nat → Nat → Bool
  | [], i, g, seen => (seen ||| pull g (get r i)) == full
  | c::cs, i, g, seen =>
    let s := seen ||| pull g (get r i)
    if s == full then true
    else
      let u := get a (2*i+c.toNat)
      visit a r cs (dst u) (mul g (perm u)) s

def chunk (t z d p start len : Nat) :=
  let r := marked t z d
  let a := transitions (8+d)
  let v := row (List.replicate p true)
  (Array.ofFn fun i : Fin len => visit a r v (start+i.val) 0 0).all id

def halfRun (t j : Nat) := chunk (t%256) (t/256) 17 12 (j*16777216) 16777216

end Kol.Columns.Packed
