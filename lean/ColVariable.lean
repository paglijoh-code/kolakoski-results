import ColPack

namespace Kol.Columns.Packed

/-- Three extra preimages on the final five digits. The first two put
a digit at the front, removing the last. The third complements all digits. -/
def change (c j : Nat) := if c < 2 then c + 2*(j%16) else 31-j

def makePart (c k x : Nat) : Nat := Id.run do
  let mut m := 0
  for j in [:32] do
    let v := change c j
    if v/8 == k && x.testBit (v%8) then m := m ||| (1 <<< j)
  return m

def parts := arr 3072 fun i => makePart (i/1024) (i/256%4) (i%256)
@[inline] def part (c k x : Nat) := get parts (1024*c + 256*k + x)
@[inline] def remap (c m : Nat) :=
  part c 0 (octet m 0) ||| part c 1 (octet m 1) |||
  part c 2 (octet m 2) ||| part c 3 (octet m 3)

def remapCheck :=
  (List.range 3).all fun c => (List.range 4).all fun k =>
    (List.range 256).all fun x => (List.range 32).all fun j =>
      (part c k x).testBit j == (change c j / 8 == k && x.testBit (change c j % 8))

def advance (n : Nat) (a r : A) (i : Nat) :=
  let v := get a (2*n-1-i)
  combine a r i ||| remap (i/n) (get r (i%n)) |||
    remap 2 (pull (perm v) (remap 2 (get r (n-1-dst v))))

def flexible (q t z : Nat) : Nat → A
  | 0 => arr (2^q) fun i => if i == t then 1 <<< z else 0
  | d+1 =>
    let r := flexible q t z d
    let a := transitions (q+d)
    arr (2^(q+d+1)) (advance (2^(q+d)) a r)

def traceRow (a r : A) : List Bool → Nat → Nat → Nat → Nat
  | [], i, g, seen => seen ||| pull g (get r i)
  | c::cs, i, g, seen =>
    let s := seen ||| pull g (get r i)
    if s == full then full
    else
      let u := get a (2*i+c.toNat)
      traceRow a r cs (dst u) (mul g (perm u)) s

def digits : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, i => (i%2 == 1) :: digits n (i/2)

def expandRow (c : Bool) : List Bool → List Bool
  | [] => []
  | b::bs => List.replicate (if b then 2 else 1) c ++ expandRow (!c) bs

def extra (a r : A) (n : Nat) : Nat → List Bool → List Bool → Bool
  | 0, _, _ => false
  | e+1, v, w =>
    let u := expandRow (w.headD false) v
    let x := w.tail
    let m := traceRow a r u (code (x.take n)) 0 0
    m.testBit (code ((x.drop n).take 5)) || extra a r n e u x

def coversAt (a r : A) (n e : Nat) (v : List Bool) (i : Nat) :=
  let m := traceRow a r v i 0 0
  m == full || (List.range 32).all fun j =>
    m.testBit j || (fronts e).all fun u => extra a r n e v (digits n i ++ digits 5 j ++ u)

def source (p : Nat) :=
  (row (List.replicate p false)).reverse ++ row (List.replicate p true)

def stage (q t z d e p start len : Nat) :=
  let r := flexible q t z d
  let a := transitions (q+d)
  let v := source p
  (Array.ofFn fun i : Fin len => coversAt a r (q+d) e v (start+i.val)).all id

end Kol.Columns.Packed
