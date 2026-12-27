/-! mixed-alphabets, Theorems 4(a) and 5: the finite search for good states, with tables.
A phase of l letters is a number below 2^l: the first letter is the lowest digit, the digit 1 is the
letter b and the digit 0 is the letter 1. No import, so that the file compiles to a small plugin. -/
namespace Kol.MF

def tab {α : Type} (n : Nat) (f : Nat → α) : Array α := Array.ofFn fun i : Fin n => f i.val

def at' (T : Array Nat) (x : Nat) : Nat := T.getD x 0
def is' (A : Array Bool) (x : Nat) : Bool := A.getD x false

/-- The table of the m-th power of the map with the table T, for m < 2^s. -/
def pw (n : Nat) : Nat → Array Nat → Nat → Array Nat
  | 0, _, _ => tab n fun x => x
  | s+1, T, m =>
    let S := pw n s (tab n fun x => at' T (at' T x)) (m/2)
    if m%2 = 0 then S else tab n fun x => at' S (at' T x)

/-- Is A true at one of the first m places of the orbit of x under T? -/
def orr (n : Nat) : Nat → Array Nat → Array Bool → Nat → Array Bool
  | 0, _, _, _ => tab n fun _ => false
  | s+1, T, A, m =>
    let O := orr n s (tab n fun x => at' T (at' T x)) (tab n fun x => is' A x || is' A (at' T x)) (m/2)
    if m%2 = 0 then O else tab n fun x => is' A x || is' O (at' T x)

/-- The maps g_1, g_b on phases of one length, and the good states of that height. -/
structure St where
  g0 : Array Nat
  g1 : Array Nat
  a0 : Array Bool
  a1 : Array Bool

/-- The maps, powers and orbits that one step uses. -/
structure Mid where
  s : St
  p0 : Array Nat
  p1 : Array Nat
  o0 : Array Bool
  o1 : Array Bool

def mid (b s n : Nat) (S : St) : Mid :=
  ⟨S,pw n s S.g0 b,pw n s S.g1 b,orr n s S.g0 S.a0 b,orr n s S.g1 S.a1 b⟩

def up (T0 T1 : Array Nat) (x : Nat) : Nat :=
  if x%2 = 0 then 1+2*at' T0 (x/2) else 2*at' T1 (x/2)

/-- Good states whose letter is 1. -/
def one (M : Mid) (x : Nat) : Bool :=
  if x%2 = 0 then is' M.s.a0 (x/2) || is' M.s.a1 (at' M.s.g0 (x/2))
  else is' M.s.a1 (x/2) || is' M.s.a0 (at' M.s.g1 (x/2))

/-- Good states whose letter is b. -/
def two (M : Mid) (x : Nat) : Bool :=
  if x%2 = 0 then is' M.o0 (x/2) || is' M.s.a1 (at' M.p0 (x/2))
  else is' M.o1 (x/2) || is' M.s.a0 (at' M.p1 (x/2))

def run (b s D : Nat) : Nat → St
  | 0 => ⟨tab 1 fun _ => 0,tab 1 fun _ => 0,tab 1 fun _ => true,tab 1 fun _ => true⟩
  | l+1 =>
    let M := mid b s (2^l) (run b s D l)
    if l+1 ≤ D then
      ⟨tab (2^(l+1)) (up M.s.g0 M.s.g1),tab (2^(l+1)) (up M.p0 M.p1),
        tab (2^(l+1)) fun x => x == 2^(l+1)-1,tab (2^(l+1)) fun x => x == 2^(l+1)-1⟩
    else
      ⟨tab (2^(l+1)) (up M.s.g0 M.s.g1),tab (2^(l+1)) (up M.p0 M.p1),
        tab (2^(l+1)) (one M),tab (2^(l+1)) (two M)⟩

def below (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && below f n

/-- Are all states of height l+1 good? -/
def force (b s D l : Nat) : Bool :=
  let M := mid b s (2^l) (run b s D l)
  D ≤ l && below (fun x => one M x && two M x) (2^(l+1))

/-! The lengths of the words L_D and R_D. -/

def bar (b n : Nat) : Nat := if n = 1 then b else 1

def rep (a : Nat) : Nat → List Nat → List Nat
  | 0, l => l
  | n+1, l => rep a n (a::l)

/-- The next word, read backwards, from a word. -/
def go (b : Nat) : List Nat → Nat → List Nat → List Nat
  | acc, a, [] => a::acc
  | acc, a, n::w => go b (rep a n acc) (bar b a) w

def rv : List Nat → List Nat → List Nat
  | acc, [] => acc
  | acc, x::l => rv (x::acc) l

def words (b a : Nat) : Nat → List Nat
  | 0 => []
  | D+1 => rv [] (go b [] a (words b a D))

def total : Nat → List Nat → Nat
  | s, [] => s
  | s, x::l => total (s+x) l

/-- The length of the word number D+1. -/
def len (b a D : Nat) : Nat := total 0 (words b a D)+1

/-- Is l+1 the least height at which all states are good? -/
def least (b s D l : Nat) : Bool := force b s D l && !force b s D (l-1)

/-- The even letters b from 2t to 2(t+n-1), the depth 3. -/
def three (t : Nat) : Nat → Bool
  | 0 => true
  | n+1 => least (2*(t+n)) 10 3 (if (2*(t+n))%4 = 2 ∧ 2*(t+n) ≠ 2 then 6 else 8) && three t n

/-- The even letters b from 2t to 2(t+n-1) that 8 does not divide, the depth 4. -/
def four (t : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (decide ((2*(t+n))%8 = 0) ||
      least (2*(t+n)) 13 4 (if (2*(t+n))%4 = 2 ∧ 2*(t+n) ≠ 2 then 8 else 11)) && four t n

end Kol.MF
