/-! local-comparison, §3.6: the checker for the certificates of Theorem 4 (no imports, so that the
kernel can replay the certificates in little memory). A cut is a word in a = g₁, b = g₁⁻¹,
d = g₂⁻¹g₁². Soundness is in LcCheck. -/
namespace Kol.Lc.Ck
open List

inductive G | a | b | d
abbrev W := List G

def push : G → W → W
  | .a, .b::w => w
  | .b, .a::w => w
  | .d, .d::w => w
  | x, w => x::w
def pushs (u w : W) : W := u.foldr push w

/-- The section of a letter. -/
def one : G → Bool → Bool × W
  | .a, false => (true,[.a])
  | .a, true => (false,[.a,.a,.d])
  | .b, false => (true,[.d,.b,.b])
  | .b, true => (false,[.b])
  | .d, false => (true,[.d,.b])
  | .d, true => (false,[.a,.d])

def sec : W → Bool → Bool × W
  | [], i => (i,[])
  | x::w, i => ((one x (sec w i).1).1,pushs (one x (sec w i).1).2 (sec w i).2)

/-- A step: (to the right?, letter). -/
abbrev St := Bool × Bool
def gen : St → W
  | (true,false) => [.a]
  | (true,true) => [.a,.a,.d]
  | (false,false) => [.b]
  | (false,true) => [.d,.b,.b]
def stp (s : St) (g : W) : W := pushs (gen s) g

/-- The masses at depth |p| that make up the mass of a letter c at the cut g. -/
def mass : List Bool → Bool → W → List W
  | [], false, g => [g]
  | [], true, g => [g,push .a (push .d g)]
  | i::p, false, g => mass p (sec g i).1 (sec g i).2
  | i::p, true, g => mass p (sec g i).1 (sec g i).2 ++
      mass p (sec g i).1 (stp (true,(sec g i).1) (sec g i).2)

def cross (p : List Bool) : W → List St → List W
  | _, [] => []
  | g, s::st => mass p s.2 (if s.1 then g else stp s g) ++ cross p (stp s g) st

/-- A path: the steps to its start and its steps. -/
abbrev Path := List St × List St
structure Hy where
  big : List Path
  small : Path
  pre : List Bool

def ng (s : St) : St := (!s.1,s.2)
def turn (q : Bool) (st : List St) : List St := if q then st else st.map ng
def pw (p : List Bool) (q : Bool) (g : W) (P : Path) : List W :=
  cross p ((turn q P.1).foldl (fun g s => stp s g) g) (turn q P.2)

def code : W → Nat
  | [] => 0
  | .a::w => 4*code w+1
  | .b::w => 4*code w+2
  | .d::w => 4*code w+3
def dec : Nat → Nat → W
  | 0, _ => []
  | k+1, n => if n = 0 then [] else (if n%4 = 1 then G.a else if n%4 = 2 then .b else .d)::dec k (n/4)

def has (c : Nat) : List Nat → Bool
  | [] => false
  | x::l => if Nat.beq c x then true else has c l
def sub (kn : List Nat) : List W → Bool
  | [] => true
  | w::l => if has (code w) kn then sub kn l else false

def okpre (q : Bool) : List Bool → List Bool → W → Bool
  | [], _, _ => true
  | _::_, [], _ => false
  | i::r, j::p, g => (((sec g j).1 ^^ !q) == i) && okpre q r p (sec g j).2

/-- Theorem 2 and S ≤ L. -/
def T2 : Hy := ⟨[([],[(true,true),(true,true)])],([],[(true,false),(true,false)]),[]⟩
def SL : Hy := ⟨[([],[(true,true)])],([],[(true,false)]),[]⟩

/-- An instance: depth, cut, direction, which hypothesis. -/
abbrev Stp := Nat × Nat × Bool × Nat
def pick (H : Hy) (i : Nat) : Hy := if i = 0 then H else if i = 1 then T2 else SL
def bigs (p : List Bool) (q : Bool) (g : W) (l : List Path) : List W := l.flatMap (pw p q g)

def run (H : Hy) (p : List Bool) : List Stp → List Nat → Bool
  | [], kn => sub kn (mass p true (stp (false,true) []))
  | (k,g,q,i)::l, kn =>
    okpre q (pick H i).pre (p.drop k) (dec 250 g) &&
    sub kn (bigs (p.drop k) q (dec 250 g) (pick H i).big) &&
    run H p l ((pw (p.drop k) q (dec 250 g) (pick H i).small).map code ++ kn)

def chk (H : Hy) (e : List Bool × List Stp) : Bool :=
  run H e.1 e.2 ((mass e.1 true []).map code)

/-- The prefixes cover all rays. -/
def tails (b : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | []::l => tails b l
  | (c::p)::l => if c == b then p::tails b l else tails b l
def cov : Nat → List (List Bool) → Bool
  | 0, ps => ps.any List.isEmpty
  | d+1, ps => ps.any List.isEmpty || (cov d (tails false ps) && cov d (tails true ps))

/-- Hypothesis S1_1. -/
def hS1_1 : Hy := ⟨[([],[(false,true)])],([],[(true,false)]),[false]⟩
/-- Hypothesis B. -/
def hB : Hy := ⟨[([],[(false,true),(false,true),(false,false)])],([],[(true,false)]),[]⟩
end Kol.Lc.Ck
