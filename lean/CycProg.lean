/-! different-means: the program for tables with a parameter (no imports, so that the kernel has
room for the runs). The image of the symbol x is U(x) T(x)^u, where T(x) is empty for the letter 1.
Lengths and counts of letters are polynomials in u. -/
namespace Kol.Cy
universe v

/-- Binary trees, read by the binary digits of the index. -/
inductive Tr (α : Type) : Type
  | leaf (a : α) : Tr α
  | node (l r : Tr α) : Tr α

namespace Tr
variable {α β : Type}

def get : Tr α → Nat → α
  | leaf a, _ => a
  | node l r, i => bif Nat.beq (Nat.mod i 2) 0 then l.get (Nat.div i 2) else r.get (Nat.div i 2)

def map (f : α → β) : Tr α → Tr β
  | leaf a => leaf (f a)
  | node l r => node (l.map f) (r.map f)

end Tr

/-! Evaluation in the kernel: arguments are computed before they are used. -/

def fN {γ : Type v} (x : Nat) (k : Nat → γ) : γ := Nat.rec (k 0) (fun n _ => k (Nat.succ n)) x

def fL {γ : Type v} : List Nat → (List Nat → γ) → γ
  | [], k => k []
  | x::l, k => fN x fun x => fL l fun l => k (x::l)

/-! Polynomials with natural coefficients. -/

def ev (u : Nat) : List Nat → Nat
  | [] => 0
  | a::l => a+u*ev u l

def pa : List Nat → List Nat → List Nat
  | [], m => m
  | a::l, [] => a::l
  | a::l, b::m => (a+b)::pa l m

def ps (c : Nat) : List Nat → List Nat
  | [] => []
  | a::l => (c*a)::ps c l

def pm : List Nat → List Nat → List Nat
  | [], _ => []
  | a::l, m => pa (ps a m) (0::pm l m)

def ple : List Nat → List Nat → Bool
  | [], _ => true
  | a::l, [] => Nat.beq a 0 && ple l []
  | a::l, b::m => Nat.ble a b && ple l m

/-- The constant term is less, the others are not greater. -/
def plt : List Nat → List Nat → Bool
  | [], [] => false
  | [], b::_ => Nat.blt 0 b
  | _::_, [] => false
  | a::l, b::m => Nat.blt a b && ple l m

/-! Tables. -/

/-- A table: images (U,T), neighbours, phases, whether the run below is of the letter b, seeds;
the number of phases and the lengths of U and T. -/
structure Dat where
  D : Tr (List Nat × List Nat)
  adj : Tr (List Nat)
  ph : Tr Nat
  hb : Tr Bool
  sd : Tr Nat
  c : Nat
  a : Nat
  t : Nat

namespace Dat
variable {n : Nat} [NeZero n] (d : Dat)

def wd (n : Nat) [NeZero n] (l : List Nat) : List (Fin n) := l.map (Fin.ofNat n)

def U (x : Fin n) : List (Fin n) := wd n (d.D.get x.val).1

def T (x : Fin n) : List (Fin n) := wd n (d.D.get x.val).2

/-- Whether the symbol has the letter b. -/
def big (x : Nat) : Bool := !(d.D.get x).2.isEmpty

def sg (u : Nat) (x : Fin n) : List (Fin n) := d.U x++(List.replicate u (d.T x)).flatten

def z (n : Nat) [NeZero n] (d : Dat) (i : Nat) : Fin n := Fin.ofNat n (d.sd.get (i % d.c))

def R (x y : Fin n) : Prop := y.val ∈ d.adj.get x.val

instance : DecidableRel (d.R (n := n)) := fun x y => inferInstanceAs (Decidable (y.val ∈ d.adj.get x.val))

/-- One step of the counts. -/
def psum (n : Nat) (t : Tr (List Nat)) : List Nat → List Nat
  | [] => []
  | i::l => pa (t.get (i%n)) (psum n t l)

def stp (n : Nat) (d : Dat) (t : Tr (List Nat)) : Tr (List Nat) :=
  d.D.map fun L => match L.2 with
    | [] => psum n t L.1
    | i::l => pa (psum n t L.1) (0::psum n t (i::l))

/-- The table of the lengths after no step. -/
def one : Tr (List Nat) := d.D.map fun _ => [1]

/-- The table of the numbers of letters b after no step. -/
def bs : Tr (List Nat) := d.D.map fun L => if L.2.isEmpty then [0] else [1]

def orl (t : Tr Nat) : List Nat → Nat
  | [] => 0
  | i::l => Nat.lor (t.get i) (orl t l)

def fM {γ : Type v} : Tr Nat → (Tr Nat → γ) → γ
  | .leaf a, k => fN a fun a => k (.leaf a)
  | .node l r, k => fM l fun l => fM r fun r => k (.node l r)

/-- Steps of the sets of symbols that occur; `su` lists different symbols of the words U. -/
def gm {γ : Type v} (su : Tr (List Nat)) : Nat → Tr Nat → (Tr Nat → γ) → γ
  | 0, t, k => k t
  | m+1, t, k => fM (su.map (orl t)) fun t => gm su m t k

/-- The table of the sets {x}, as binary numbers. -/
def ids (n : Nat) (t : Tr Nat) : Prop := ∀ x : Fin n, t.get x.val = 2^x.val

/-- Every symbol gives every symbol of its phase after P steps. -/
def reach (n : Nat) (d : Dat) (su : Tr (List Nat)) (P : Nat) (t : Tr Nat) : Bool :=
  gm su P t fun t => decide (∀ x y : Fin n, d.ph.get x.val = d.ph.get y.val →
    (t.get x.val).testBit y.val = true)

/-! Symbols with equal counts form a class. An image is given by the pairs (class, multiplicity). -/

/-- Images (U,T) of the classes. -/
abbrev Cl := Tr (List (Nat × Nat) × List (Nat × Nat))

/-- p holds for all numbers less than n. -/
def allN (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => bif p n then allN p n else false

def rm (c : Nat) : List Nat → List Nat
  | [] => []
  | x::l => bif Nat.beq x c then rm c l else x::rm c l

/-- The list l consists of the entries of e with their multiplicities. -/
def cnt : List (Nat × Nat) → List Nat → Bool
  | [], l => l.isEmpty
  | a::e, l => fL (rm a.1 l) fun l' =>
    bif Nat.beq l.length (Nat.add a.2 l'.length) then cnt e l' else false

/-- The classes `cl`, less than m, are given by the table q. -/
def okq (n m : Nat) (d : Dat) (q : Cl) (cl : Tr Nat) : Bool :=
  allN (fun x => match d.D.get x with
    | (U,T) => match q.get (cl.get x) with
      | (e,f) => bif Nat.blt (cl.get x) m then bif T.isEmpty == f.isEmpty then
        bif cnt e (U.map fun i => cl.get (Nat.mod i n)) then
          cnt f (T.map fun i => cl.get (Nat.mod i n)) else false else false else false) n

def qsum (t : Tr Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | a::l => Nat.add (Nat.mul a.2 (t.get a.1)) (qsum t l)

def qst (u : Nat) (q : Cl) (t : Tr Nat) : Tr Nat :=
  q.map fun L => Nat.add (qsum t L.1) (Nat.mul u (qsum t L.2))

def qgo {γ : Type v} (u : Nat) (q : Cl) : Nat → Tr Nat → (Tr Nat → γ) → γ
  | 0, t, k => k t
  | m+1, t, k => fM (qst u q t) fun t => qgo u q m t k

def qone (q : Cl) : Tr Nat := q.map fun _ => 1

def qbs (q : Cl) : Tr Nat := q.map fun L => bif L.2.isEmpty then 0 else 1

/-- The digits of x in the base B: the coefficients, if they are less than B. -/
def dg : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f+1, B, x => Nat.mod x B::dg f B (Nat.div x B)

/-- After P steps all coefficients are less than B, and at most f are needed. -/
def small (m f B P : Nat) (q : Cl) : Bool :=
  qgo 1 q P (qone q) fun t => allN (fun c => Nat.blt (t.get c) B) m &&
    qgo B q P (qone q) fun t => fN (Nat.pow B f) fun F => allN (fun c => Nat.blt (t.get c) F) m

/-- In the phase i the share of b after P steps is less than V/W. -/
def lo (m f B : Nat) (ph : Tr Nat) (i : Nat) (V W : List Nat) (N Z : Tr Nat) : Bool :=
  allN (fun c => bif Nat.beq (ph.get c) i then
    plt (pm (dg f B (Z.get c)) W) (pm V (dg f B (N.get c))) else true) m

/-- In the phase i the share of b after P steps is greater than V/W. -/
def up (m f B : Nat) (ph : Tr Nat) (i : Nat) (V W : List Nat) (N Z : Tr Nat) : Bool :=
  allN (fun c => bif Nat.beq (ph.get c) i then
    plt (pm V (dg f B (N.get c))) (pm (dg f B (Z.get c)) W) else true) m

/-- A check on both tables after P steps. -/
def both (B P : Nat) (q : Cl) (k : Tr Nat → Tr Nat → Bool) : Bool :=
  qgo B q P (qone q) fun N => qgo B q P (qbs q) fun Z => k N Z

end Dat
end Kol.Cy
