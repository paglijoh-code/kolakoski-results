import CycProg

/-! different-means: positivity of a large table through one symbol of each phase. The program;
no Mathlib is imported, so that the kernel has the memory. A set of symbols is a number whose
binary digits say which symbols belong to it. `ml` lists the pairs (x, set of the symbols of U(x)). -/
namespace Kol.Cy.Dat

/-- The symbols that occur in the image of the set s. -/
def fwd : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | a::l, s => bif Nat.testBit s a.1 then Nat.lor a.2 (fwd l s) else fwd l s

/-- The symbols whose image meets the set s. -/
def bwd : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | a::l, s => bif Nat.beq (Nat.land a.2 s) 0 then bwd l s else Nat.lor (Nat.pow 2 a.1) (bwd l s)

def itn {γ : Type v} (f : Nat → Nat) : Nat → Nat → (Nat → γ) → γ
  | 0, s, k => k s
  | m+1, s, k => fN (f s) fun s => itn f m s k

/-- The sets of the symbols of the images. -/
def ckM (n : Nat) (d : Dat) : List (Nat × Nat) → Bool
  | [] => true
  | a::l => bif Nat.blt a.1 n && Nat.beq a.2 ((d.D.get a.1).1.foldl
      (fun s i => Nat.lor s (Nat.pow 2 i)) 0) then ckM n d l else false

/-- Every symbol of the phase i leads to the seed in a steps, the seed to every symbol in b steps. -/
def hub (n : Nat) [NeZero n] (d : Dat) (ml : List (Nat × Nat)) (a b i : Nat) : Bool :=
  itn (bwd ml) a (Nat.pow 2 (d.z n i).val) fun s => itn (fwd ml) b (Nat.pow 2 (d.z n i).val) fun t =>
    allN (fun x => bif Nat.beq (d.ph.get x) i then Nat.testBit s x && Nat.testBit t x else true) n

/-! The conditions on a large table, with numbers in place of the type of symbols. -/

def memb (x : Nat) : List Nat → Bool
  | [] => false
  | y::l => bif Nat.beq x y then true else memb x l

def lst : Nat → List Nat → Nat
  | v, [] => v
  | _, w::l => lst w l

def chn (adj : Tr (List Nat)) : Nat → List Nat → Bool
  | _, [] => true
  | v, w::l => bif memb w (adj.get v) then chn adj w l else false

def allL (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | y::l => bif p y then allL p l else false

/-- The symbols of an image: less than n, all with the letter h, and in the phase j. -/
def kid (n : Nat) (d : Dat) (h : Bool) (j : Nat) (y : Nat) : Bool :=
  Nat.blt y n && (d.big y == h && Nat.beq (d.ph.get y) j)

/-- Lengths, letters and phases. -/
def ckA (n : Nat) (d : Dat) : Bool := allN (fun x => match d.D.get x with
  | (U,T) => bif bif T.isEmpty then Nat.beq U.length 1 else
      Nat.beq U.length d.a && Nat.beq T.length d.t then
    fN (Nat.mod (Nat.succ (d.ph.get x)) d.c) fun j =>
    bif allL (kid n d (d.hb.get x) j) U then allL (kid n d (d.hb.get x) j) T else false else false) n

/-- Neighbours inside the images. -/
def ckB (n : Nat) (d : Dat) : Bool := allN (fun x => match d.D.get x with
  | ([],_) => false
  | (v::U,[]) => chn d.adj v U
  | (v::U,w::T) => chn d.adj v U && (memb w (d.adj.get (lst v U)) && (chn d.adj w T &&
      (Nat.beq (lst w T) (lst v U) && memb w (d.adj.get (lst w T)))))) n

/-- Neighbours at the joints of two images. -/
def ckC (n : Nat) (d : Dat) : Bool := allN (fun x => match d.D.get x with
  | ([],_) => false
  | (v::U,_) => allL (fun y => Nat.blt y n && ((d.hb.get x != d.hb.get y) && match d.D.get y with
    | ([],_) => false
    | (w::_,_) => memb w (d.adj.get (lst v U)))) (d.adj.get x)) n

/-! Both tables of a large table in one run: the lengths plus C times the numbers of letters b. -/

def qpk (C : Nat) (q : Cl) : Tr Nat := q.map fun L => bif L.2.isEmpty then 1 else Nat.add 1 C

/-- After P steps the share of b in the phase i is less, in the phase j greater than V/W. -/
def sepr (m f B P i j : Nat) (q : Cl) (ph : Tr Nat) (V W : List Nat) : Bool :=
  fN (Nat.pow B f) fun C => qgo B q P (qpk C q) fun t =>
    fM (t.map fun x => Nat.mod x C) fun N => fM (t.map fun x => Nat.div x C) fun Z =>
      lo m f B ph i V W N Z && up m f B ph j V W N Z

/-! Columns. `cc` lists for each symbol the letters of the first 20 symbols f^k(x) as binary
digits, f(x) being the first symbol of the image. -/

def hd (d : Dat) (x : Nat) : Nat := match (d.D.get x).1 with
  | [] => 0
  | v::_ => v

def ckF (n : Nat) (d : Dat) (cc : Tr Nat) : Bool := allN (fun x => Nat.beq (cc.get x)
  (Nat.add (bif d.big x then 1 else 0) (Nat.mul 2 (Nat.mod (cc.get (d.hd x)) 524288)))) n

/-- The columns before and after the run below the symbol x agree, except at the ninth letter below
the symbols with the mark 1. -/
def ckO (n : Nat) (d : Dat) (cc : Tr Nat) (qn cl : Tr Nat) : Bool := allN (fun x => bif d.big x then
  allL (fun y => Nat.beq (Nat.div (Nat.xor (cc.get x) (cc.get y)) 4)
    (bif Nat.beq (qn.get (cl.get x)) 1 then 256 else 0)) (d.adj.get x) else true) n

end Kol.Cy.Dat
