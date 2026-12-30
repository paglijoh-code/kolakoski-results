/-! parity-palindromes, §1: the finite checks. Letters are `false` = 1 and `true` = 2. -/
namespace Kol.PP

/-- The run lengths of `a :: w`, as letters, without a last run of length 1; `none` at a triple. -/
def scan : Bool → List Bool → Option (List Bool)
  | _, [] => some []
  | false, [false] => some [true]
  | true, [true] => some [true]
  | false, [true] => some [false]
  | true, [false] => some [false]
  | false, false :: false :: _ => none
  | true, true :: true :: _ => none
  | false, false :: true :: t => (scan true t).map (true :: ·)
  | true, true :: false :: t => (scan false t).map (true :: ·)
  | false, true :: c :: t => (scan true (c :: t)).map (false :: ·)
  | true, false :: c :: t => (scan false (c :: t)).map (false :: ·)

/-- Drop a first run of length 1. -/
def dh : List Bool → List Bool
  | false :: t => t
  | w => w

/-- No triple in the first `n` derivatives. -/
def ok : Nat → List Bool → Bool
  | 0, _ => true
  | _+1, [] => true
  | n+1, a :: w => match scan a w with
    | none => false
    | some d => ok n (dh d)

abbrev Wd := List Bool

/-- All common extensions by `n` letters to the right satisfy `K`. -/
def extR : Nat → Wd → Wd → (Wd → Wd → Bool) → Bool
  | 0, x, y, K => K x y
  | n+1, x, y, K =>
    (!(ok 8 (x ++ [false])) || !(ok 8 (y ++ [false])) || extR n (x ++ [false]) (y ++ [false]) K) &&
    (!(ok 8 (x ++ [true])) || !(ok 8 (y ++ [true])) || extR n (x ++ [true]) (y ++ [true]) K)

/-- The same to the left. -/
def extL : Nat → Wd → Wd → (Wd → Wd → Bool) → Bool
  | 0, x, y, K => K x y
  | n+1, x, y, K =>
    (!(ok 8 (false :: x)) || !(ok 8 (false :: y)) || extL n (false :: x) (false :: y) K) &&
    (!(ok 8 (true :: x)) || !(ok 8 (true :: y)) || extL n (true :: x) (true :: y) K)

/-- The changes which remain after decoding; the list is closed under decoding. -/
def TS : List (Wd × Wd) :=
  let a := false; let b := true
  [([a,b,b],[b,b,a]), ([b,b,a],[a,b,b]),
   ([a,a,b,a,b],[b,a,b,a,a]), ([b,a,b,a,a],[a,a,b,a,b]),
   ([a,b,a,a,b],[b,a,a,b,a]), ([b,a,a,b,a],[a,b,a,a,b]),
   ([a,b,a,b,b],[b,b,a,b,a]), ([b,b,a,b,a],[a,b,a,b,b])]

/-- A second change right here, and five more common letters. -/
def second (x y : Wd) : Bool :=
  TS.all fun t => !(ok 8 (x ++ t.1)) || !(ok 8 (y ++ t.2)) ||
    extR 5 (x ++ t.1) (y ++ t.2) fun _ _ => false

def go : Nat → Wd → Wd → Bool
  | 0, _, _ => true
  | n+1, x, y => second x y && extR 1 x y (go n)

/-- Two changes with 5 to 10 common letters between them, and five on each side. -/
def excl : Bool := TS.all fun s => extL 5 s.1 s.2 fun x y => extR 5 x y (go 6)

theorem excl_true : excl = true := by decide +kernel

/-- The letters after one 2 up to the next, at distance `n`. -/
def gw : Nat → Wd
  | 1 => [true]
  | 2 => [false,true]
  | 3 => [false,false,true]
  | _ => []

abbrev Gp := Nat × Nat

def rowL (l r : List Nat) (c : Nat) : Wd := true :: (l ++ c :: r.reverse).flatMap gw

/-- The words of both rows are smooth; the lists end next to the middle gap. -/
def fits (c : Gp) (l r : List Gp) : Bool :=
  ok 8 (rowL (l.map Prod.fst) (r.map Prod.fst) c.1) && ok 8 (rowL (l.map Prod.snd) (r.map Prod.snd) c.2)

def eqs (l : List Gp) : Bool := l.all fun q => q.1 == q.2

/-- Exactly one more gap differs, by the opposite amount, at distance 1 or 2. -/
def one (t : Gp) : List Gp → Bool
  | [] => false
  | [a] => a == t
  | a :: b :: r => (a == t && eqs (b :: r)) ||
      ((a == (2,2) || a == (3,3)) && b == t && eqs r)

def endsOk (c : Gp) (l r : List Gp) : Bool :=
  (one (c.2,c.1) r.reverse && eqs l) || (one (c.2,c.1) l.reverse && eqs r)

def chs : List Gp := [(1,1),(2,2),(3,3),(1,3),(3,1)]

/-- Extend by `n` gaps on each side. -/
def srch (c : Gp) : Nat → List Gp → List Gp → Bool
  | 0, l, r => endsOk c l r
  | n+1, l, r => chs.all fun a => !(fits c l (a :: r)) ||
      chs.all fun b => !(fits c (b :: l) (a :: r)) || srch c n (b :: l) (a :: r)

theorem srch_true : srch (1,3) 21 [] [] = true := by decide +kernel

#print axioms excl_true
#print axioms srch_true
end Kol.PP
