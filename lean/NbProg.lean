/-!
# The table of `structure/extreme-neighbours`, §7: the program

No Mathlib, so that it is compiled to native code. `NbTab.lean` proves what a run means.

A string y₁…y_n of first letters is the number with these binary digits, y₁ the highest. For each
string the arrays hold the code `len*2^31 + #2` of the word below a single letter 1 or 2, and the
strings after crossing a letter 1 or 2. Columns of height k+n are split into the first k letters, which
give a short row, and the last n letters, for which the arrays are used letter by letter.
-/
namespace Kol.Np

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

def base : Tb := ⟨#[2147483648],#[2147483649],#[0],#[0]⟩

def tab : Nat → Tb
  | 0 => base
  | n+1 => up (2^n) (tab n)

/-- One expansion of a row, first letter b. -/
def ex1 : Bool → List Bool → List Bool
  | _,[] => []
  | b,true::w => b::b::ex1 (!b) w
  | b,false::w => b::ex1 (!b) w

/-- Expansions with the first letters p. -/
def exs : List Bool → List Bool → List Bool
  | [],v => v
  | b::p,v => exs p (ex1 b v)

/-- The code of the word below the row v. -/
def go (t : Tb) : List Bool → Nat → Nat → Nat
  | [],_,s => s
  | true::v,i,s => go t v (at' t.b i) (s+at' t.l i)
  | false::v,i,s => go t v (at' t.a i) (s+at' t.s i)

/-- The bias is more than P/Q. -/
@[inline] def hi (P Q c : Nat) : Bool :=
  Nat.blt ((P+Q)*(c/2147483648)) (2*(c%2147483648)*Q)

/-- The bias is less than -P/Q. -/
@[inline] def lw (P Q c : Nat) : Bool :=
  Nat.blt (2*(c%2147483648)*Q) ((Q-P)*(c/2147483648))

/-- Neither tile has |bias| > p/q, and they do not both have bias > P/Q or both < -P/Q. -/
@[inline] def chk (p q P Q c c' : Nat) : Bool :=
  !hi p q c && !lw p q c && !hi p q c' && !lw p q c' && !(hi P Q c && hi P Q c') &&
    !(lw P Q c && lw P Q c')

def all (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => if f n then all f n else false

/-- The words of k letters. -/
def wds : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (wds k).map (false::·) ++ (wds k).map (true::·)

/-- All columns that start with the word r. -/
def one (t : Tb) (N p q P Q : Nat) (r : List Bool) : Bool :=
  let v := exs r [true]
  let v' := exs (r.map not) [true]
  all (fun i => chk p q P Q (go t v i 0) (go t v' (N-1-i) 0)) N

/-- All columns that start with a 2, and one column of the largest bias. -/
def testf (k n p q P Q : Nat) (r : List Bool) (i : Nat) : Bool :=
  let t := tab n
  (wds k).all (fun u => one t (2^n) p q P Q (true::u)) &&
    (Nat.beq r.length (k+1) && Nat.blt i (2^n) && !lw' p q (go t (exs r [true]) i 0))
where
  /-- The bias is less than p/q. -/
  lw' (p q c : Nat) : Bool := Nat.blt (2*(c%2147483648)*q) ((p+q)*(c/2147483648))

/-- One pair with both biases at least P/Q. -/
def testp (k n P Q : Nat) (r : List Bool) (i : Nat) : Bool :=
  let t := tab n
  Nat.beq r.length (k+1) && Nat.blt i (2^n) && !testf.lw' P Q (go t (exs r [true]) i 0) &&
    !testf.lw' P Q (go t (exs (r.map not) [true]) (2^n-1-i) 0)

end Kol.Np
