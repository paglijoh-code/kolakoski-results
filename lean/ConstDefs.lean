
/-! Programs for constant-progressions: the incremental smoothness test, the exhaustive search, and
a generator of K. -/
namespace Kol.CP

/-- The runs seen so far, at every derivative level: an initial single, a later single, a double. -/
inductive S
  | nil
  | ini (b : Bool)
  | sng (b : Bool) (s : S)
  | dbl (b : Bool) (s : S)

/-- Add a letter in front. -/
def push : S → Bool → Option S
  | .nil, a => some (.ini a)
  | .ini b, a => if a = b then some (.dbl b (.ini true)) else some (.sng a .nil)
  | .sng b s, a => if a = b then (push s true).map (.dbl b) else (push s false).map (.sng a)
  | .dbl b s, a => if a = b then none else some (.sng a s)

/-- All admissible words of length i+n that end in p. -/
def lev (d : Nat) : Nat → Nat → List Bool → S → List (List Bool)
  | 0, _, p, _ => [p]
  | n+1, i, p, s =>
    (match push s false with
      | none => []
      | some t => lev d n (i+1) (false :: p) t) ++
    (if i % d = 0 then [] else match push s true with
      | none => []
      | some t => lev d n (i+1) (true :: p) t)

/-- The number of admissible words of length at most i+n that end in a given word. -/
def tot (d : Nat) : Nat → Nat → S → Nat
  | 0, _, _ => 1
  | n+1, i, s =>
    1 + (match push s false with
      | none => 0
      | some t => tot d n (i+1) t) +
    (if i % d = 0 then 0 else match push s true with
      | none => 0
      | some t => tot d n (i+1) t)

/-- Append n more runs, starting with run number i. -/
def runs : Nat → Nat → Array Bool → Array Bool
  | 0, _, a => a
  | n+1, i, a =>
    let c := i % 2 == 1
    runs n (i+1) (if a.getD i false then (a.push c).push c else a.push c)

/-- The first 2+n runs of K. -/
def gen (n : Nat) : Array Bool := runs n 2 #[false,true,true]

/-- The search has the word at cut s, its reverse and nothing else, and the counts are right. -/
def check (d L D T n s : Nat) (flip : Bool) : Bool :=
  let a := gen n
  let w := (a.extract s (s+L)).toList
  let v := if flip then w.map (!·) else w
  let l := lev d L 0 [] .nil
  decide (s+L ≤ a.size) && (l == [v,v.reverse] || l == [v.reverse,v]) && !(v == v.reverse) &&
    (lev d D 0 [] .nil != []) && (lev d (D+1) 0 [] .nil == []) && (tot d D 0 .nil == T)

end Kol.CP
