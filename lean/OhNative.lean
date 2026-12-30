/-!
# The table of `structure/one-height`, §6: the program

No Mathlib, so that it is compiled to native code. `OhTab.lean` proves what a run means.

A string y₁…y_n of first letters is the number with these binary digits, y₁ the highest. For each
string the arrays hold the code `len*2^26 + #2` of the word below a single letter 1 or 2, and the
strings after crossing a letter 1 or 2.
-/
namespace Kol.Oh

structure Tb where
  /-- word below the letter 1 -/
  s : Array Nat
  /-- word below the letter 2 -/
  l : Array Nat
  /-- crossing a 1 -/
  a : Array Nat
  /-- crossing a 2 -/
  b : Array Nat

/-- The array of f 0, …, f (n-1). -/
def mk (n : Nat) (f : Nat → Nat) : Array Nat := Array.ofFn (n := n) fun i => f i.1

/-- The array, read with default 0. -/
@[inline] def at' (t : Array Nat) (i : Nat) : Nat := t.getD i 0

/-- The next level, for strings of n+1 letters, N = 2^n. -/
def up (N : Nat) (t : Tb) : Tb where
  s := mk (N+N) fun i => if i < N then at' t.s i else at' t.l (i-N)
  l := mk (N+N) fun i => if i < N then at' t.s i+at' t.s (at' t.a i)
    else at' t.l (i-N)+at' t.l (at' t.b (i-N))
  a := mk (N+N) fun i => if i < N then at' t.a i+N else at' t.b (i-N)
  b := mk (N+N) fun i => if i < N then at' t.a (at' t.a i)+N else at' t.b (at' t.b (i-N))

def base : Tb := ⟨#[67108864],#[67108865],#[0],#[0]⟩

def tab : Nat → Tb
  | 0 => base
  | n+1 => up (2^n) (tab n)

/-- |disc| q ≤ p len for the code c. -/
@[inline] def good (p q c : Nat) : Bool :=
  let len := c/67108864
  let two := c%67108864
  Nat.ble (2*two*q) ((p+q)*len) && Nat.ble ((q-p)*len) (2*two*q)

def all (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => if f n then all f n else false

/-- Every tile of height n+1 has |disc| ≤ (p/q) len, and the tile with number w has equality. -/
def test (n p q w : Nat) : Bool :=
  let t := tab n
  let N := 2^n
  let f (i : Nat) : Nat := if i < N then at' t.s i+at' t.s (at' t.a i)
    else at' t.l (i-N)+at' t.l (at' t.b (i-N))
  all (fun i => good p q (f i)) (N+N) && Nat.blt w (N+N) &&
    (Nat.beq (2*(f w%67108864)*q) ((p+q)*(f w/67108864)))

end Kol.Oh
