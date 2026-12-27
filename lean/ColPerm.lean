import ColNative

namespace Kol.Columns.Packed

abbrev A := Array Nat

@[inline] def get (a : A) (i : Nat) := a[i]?.getD 0

def arr (n : Nat) (f : Nat → Nat) := Array.ofFn fun i : Fin n => f i.val

def product (a b : A) := arr 32 fun i => get b (get a i)

def gen (c : Nat) := arr 32 fun i => get (tab 5) (2*i+c)

/-- Candidates only. The checks below verify every composition and lookup. -/
def bank : Array A := Id.run do
  let mut r := #[arr 32 id,gen 0,gen 1]
  for i in [:256] do
    let u := r[i]?.getD #[]
    for c in [:2] do
      let v := product u (gen c)
      unless r.contains v do r := r.push v
  return r

def perms := arr 8192 fun i => get (bank[i/32]?.getD #[]) (i%32)
@[inline] def act (g x : Nat) := get perms (32*g+x)

def mults := arr 65536 fun i =>
  bank.idxOf (product (bank[i/256]?.getD #[]) (bank[i%256]?.getD #[]))

@[inline] def mul (g h : Nat) := get mults (256*g+h)

/-- Expand one byte of a success mask into its preimage. -/
def makeByte (g k x : Nat) : Nat := Id.run do
  let mut m := 0
  for j in [:32] do
    let v := act g j
    if v/8 == k && x.testBit (v%8) then m := m ||| (1 <<< j)
  return m

def bytes := arr (256*1024) fun i => makeByte (i/1024) (i/256%4) (i%256)
@[inline] def piece (g k x : Nat) := get bytes (1024*g+256*k+x)
@[inline] def octet (m k : Nat) := (m >>> (8*k)) % 256
@[inline] def pull (g m : Nat) :=
  piece g 0 (octet m 0) ||| piece g 1 (octet m 1) |||
  piece g 2 (octet m 2) ||| piece g 3 (octet m 3)

def groupCheck :=
  (List.range 32).all (fun x =>
    act 0 x == x && act 1 x == get (tab 5) (2*x) && act 2 x == get (tab 5) (2*x+1)) &&
  (List.range 256).all fun g =>
    (List.range 32).all (fun x => act g x < 32) &&
    (List.range 256).all fun h =>
      decide (mul g h < 256) &&
      (List.range 32).all fun x => act (mul g h) x == act h (act g x)

def byteCheck :=
  (List.range 256).all fun g => (List.range 4).all fun k =>
    (List.range 256).all fun x => (List.range 32).all fun j =>
      (piece g k x).testBit j == (act g j / 8 == k && x.testBit (act g j % 8))

end Kol.Columns.Packed
