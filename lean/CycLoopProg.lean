import CycProg

/-! different-means, Theorem 3: the program for the two loops (no Mathlib, so that the kernel has
room). A state is a number below 256: its top digit is the letter (1 for b), the next one the letter
of the run below. -/
namespace Kol.Cy.Lp
open Kol.Cy.Dat

/-- The next state across a change of letter. -/
def fl (t : Nat) : Nat := Nat.xor t (Nat.sub 128 (Nat.pow 2 (Nat.sub (Nat.log2 t) 1)))

/-- The states t, fl t, fl (fl t), … -/
def cy : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, t => fN t fun t => t::cy n (fl t)

/-- The first state below x in a step with the digit d. -/
def tg (d x : Nat) : Nat := Nat.mod (Nat.add (Nat.mul 2 x) d) 256

/-- The digit c of the binary number q. -/
def tb (q c : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight q c) 2) 1

/-- The set of the numbers of a list as a binary number. -/
def mk : List Nat → Nat
  | [] => 0
  | c::l => Nat.lor (Nat.pow 2 c) (mk l)

def al (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | a::l => bif p a then al p l else false

/-- Neighbours in the list are pairs of the set q. -/
def aj (q : Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | a::b::l => bif tb q (Nat.add (Nat.mul 256 a) b) then aj q (b::l) else false

def la : List Nat → Nat
  | [] => 0
  | [a] => a
  | _::b::l => la (b::l)

/-- The images of x before they are repeated k times. -/
def im (d x : Nat) : List Nat := bif Nat.blt x 128 then [tg d x] else cy 16 (tg d x)

/-- The letter of the run below x. -/
def lb (x : Nat) : Nat := Nat.mod (Nat.div x 64) 2

/-- One step: states A and pairs P above, states B and pairs Q below. -/
def stq (d : Nat) (A B P Q : List Nat) : Bool :=
  fN (mk B) fun b => fN (mk Q) fun q =>
    al (fun x => fL (im d x) fun L => al (fun y => tb b y && Nat.beq (Nat.div y 128) (lb x)) L &&
      aj q L && (Nat.blt x 128 || tb q (Nat.add (Nat.mul 256 (la L)) (tg d x)))) A &&
    al (fun c => fN (Nat.div c 256) fun x => fN (Nat.mod c 256) fun y =>
      Bool.not (Nat.beq (lb x) (lb y)) && fN (la (im d x)) fun a =>
        tb q (Nat.add (Nat.mul 256 a) (tg d y))) P

/-- The numbers o + s·i for i < 2^n, read by the digits of i. -/
def mT : Nat → Nat → Nat → Tr Nat
  | 0, _, o => .leaf o
  | n+1, s, o => .node (mT n (Nat.mul 2 s) o) (mT n (Nat.mul 2 s) (Nat.add o s))

/-- The numbers below 256. -/
def idt : Tr Nat := mT 8 1 0

def fo (o : Nat → Nat → Nat) (t : Tr Nat) : List Nat → Nat
  | [] => 0
  | y::l => o (t.get y) (fo o t l)

/-- The values of the words one step further up. -/
def tst (o : Nat → Nat → Nat) (c d : Nat) (t : Tr Nat) : Tr Nat :=
  idt.map fun x => bif Nat.blt x 128 then t.get (tg d x) else Nat.mul c (fo o t (cy 16 (tg d x)))

universe v
def trun {γ : Type v} (o : Nat → Nat → Nat) (c : Nat) : List Nat → Tr Nat → (Tr Nat → γ) → γ
  | [], t, k => k t
  | d::ds, t, k => fM (tst o c d t) fun t => trun o c ds t k

/-- Every state of A gives every state of A. -/
def rch (ds A : List Nat) : Bool :=
  trun Nat.lor 1 ds (idt.map fun x => Nat.pow 2 x) fun t => al (fun x => al (fun y => tb (t.get x) y) A) A

/-- All coefficients of the lengths are below B. -/
def onq (B : Nat) (ds A : List Nat) : Bool :=
  trun Nat.add 2 ds (idt.map fun _ => 1) fun t => al (fun x => Nat.blt (t.get x) B) A

/-- The shares of b lie below V/W (or above it). -/
def spq (up : Bool) (B f : Nat) (V W ds A : List Nat) : Bool :=
  fN (Nat.pow B (Nat.succ f)) fun C => fN (Nat.pow B f) fun F =>
    trun Nat.add (Nat.succ B) ds (idt.map fun x => Nat.add 1 (Nat.mul C (Nat.div x 128))) fun t =>
      al (fun x => fN (Nat.mod (t.get x) C) fun n => fN (Nat.div (t.get x) C) fun z =>
        Nat.blt n F && bif up then plt (pm V (dg f B n)) (pm (dg f B z) W)
          else plt (pm (dg f B z) W) (pm V (dg f B n))) A

end Kol.Cy.Lp
