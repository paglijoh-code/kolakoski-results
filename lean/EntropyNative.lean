/-!
# The verified search for `entropy/entropy-bound`, Lemma 1: the program

No imports, so that it can be compiled to native code on its own. Correctness is proved in
`KolakoskiCore/EntropySearch.lean`; the run is in the separate library `EntropyRun`.

Words are lists of letters (`false` = 1, `true` = 2). A column of `d` phase bits is a natural number
below `2 ^ d`, lowest bit first. A label is `2 · column + letter`.
-/

namespace Kol.EN

/-- Run-length expansion with first letter `a`. -/
def ex : Bool → List Bool → List Bool
  | _, [] => []
  | a, false :: w => a :: ex (!a) w
  | a, true :: w => a :: a :: ex (!a) w

/-- `n` expansions with the phases read off the bits of `z`, lowest first. -/
def tile : Nat → Nat → List Bool → List Bool
  | 0, _, w => w
  | n + 1, z, w => tile n (z / 2) (ex (z % 2 == 1) w)

/-- Raw transport table for `d` bits: entry `2 y + c` is the column after a letter `c`. -/
def raw : Nat → Array Nat
  | 0 => #[0, 0]
  | d + 1 =>
    let T := raw d
    (Array.range (2 ^ (d + 2))).map fun k =>
      let y := k / 2
      let i := y % 2
      let z := T.getD (2 * (y / 2) + i) 0
      let z' := if k % 2 == 1 then T.getD (2 * z + i) 0 else z
      2 * z' + (1 - i)

/-- The weight of the label with letter `c` and first nine phase bits `y`. -/
def price (k : Nat) : Nat := max 5 (tile 9 (k / 2) [k % 2 == 1]).length

/-- The table of the search: `column · 128 + weight`. -/
def table (weighted : Bool) (d : Nat) : Array Nat :=
  let T := raw d
  let p := (Array.range 1024).map price
  (Array.range (2 ^ (d + 1))).map fun k =>
    T.getD k 0 * 128 + (if weighted then p.getD (k % 1024) 0 else 1)

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- One walk over a word: counts labels, adds `((m+1)³ − m³) · weight`, fails above `bd`. -/
def run (T : Array Nat) (bd : Nat) : List Bool → Nat → Nat → ByteArray → Bool
  | [], _, _, _ => true
  | c :: w, y, s, cnt =>
    let k := 2 * y + c.toNat
    let e := T.getD k 0
    let m := (cnt.get! k).toNat
    let s' := s + (3 * m * (m + 1) + 1) * (e &&& 127)
    if bd < s' then false
    else if 200 < m then false
    else run T bd w (e >>> 7) s' (cnt.set! k (UInt8.ofNat (m + 1)))

/-- Refinement tree: precision `d`, column `x` below `2 ^ (d - 3)`, at most `f` more bits. -/
def node (Ts : Array (Array Nat)) (Zs : Array ByteArray) (w : List Bool) (bd : Nat) :
    Nat → Nat → Nat → Bool
  | 0, d, x => run (Ts.getD d #[]) bd w x 0 (Zs.getD d (zeros 0))
  | f + 1, d, x =>
    run (Ts.getD d #[]) bd w x 0 (Zs.getD d (zeros 0)) ||
      (node Ts Zs w bd f (d + 1) x && node Ts Zs w bd f (d + 1) (x + 2 ^ (d - 3)))

/-- `p 0 ∧ … ∧ p (n-1)`. -/
@[specialize] def allB (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allB p n

/-- The bound for the double followed by the `h` phase bits `z`. -/
def bound (weighted : Bool) (h z : Nat) : Nat :=
  if weighted then 3650 * max 5 (tile (h - 9) z [true]).length else 5926

/-- All columns for one root. -/
def root (weighted : Bool) (Ts : Array (Array Nat)) (Zs : Array ByteArray) (f h z : Nat) : Bool :=
  let w := tile h z [true]
  let bd := bound weighted h z
  allB (fun x => node Ts Zs w bd f 12 x) 512

def tabs (weighted : Bool) (D : Nat) : Array (Array Nat) :=
  (Array.range (D + 1)).map (table weighted)
def zers (D : Nat) : Array ByteArray := (Array.range (D + 1)).map fun d => zeros (2 ^ (d + 1))

/-- All roots `z < 2 ^ h`, in tasks of `2 ^ 6` roots (`h ≥ 6`). -/
def level (weighted : Bool) (Ts : Array (Array Nat)) (Zs : Array ByteArray) (f h : Nat) : Bool :=
  if h < 6 then allB (root weighted Ts Zs f h) (2 ^ h)
  else
    let ts := (List.range (2 ^ (h - 6))).map fun k =>
      Task.spawn fun _ => allB (fun j => root weighted Ts Zs f h (64 * k + j)) 64
    ts.all fun t => t.get

/-- (4b) at depths `lo ≤ h < lo + n`: labels of at most 18 bits. A function, not a constant, so that
nothing is evaluated when the module is loaded. -/
def weightedOK (lo n : Nat) : Bool :=
  let Ts := tabs true 18
  let Zs := zers 18
  allB (fun i => level true Ts Zs 6 (lo + i)) n

/-- (4a) at depth `h`: labels of at most 21 bits. -/
def unweightedOK (h : Nat) : Bool := level false (tabs false 21) (zers 21) 9 h

end Kol.EN
