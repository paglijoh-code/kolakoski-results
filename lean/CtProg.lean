/-!
# `returns/contact-set`, Theorem 2.1, Proposition 6.5 and Remark 6.6: the program

No Mathlib, so that it is compiled to native code. `CtRun.lean` runs it and `CtNat.lean` proves
what a run means.

A word is a list of letters (true is 2). In the tables a word is a number, first letter lowest.
-/
namespace Kol.CtP

/-- `3^h l_h` and the word crossed by the letter `s`; `h` is the length of the word. -/
def go : Nat → Bool → List Bool → Nat × List Bool
  | 0, s, _ => (s.toNat, [])
  | _+1, _, [] => (0, [])
  | h+1, s, t :: v =>
    let a := go h t v
    if s then
      let b := go h t a.2
      (max (3^(h+1)) (2*(a.1+b.1)), (!t) :: b.2)
    else (2*a.1, (!t) :: a.2)

/-- The length `L_h` and the word crossed by the letter `s`. -/
def ln : Nat → Bool → List Bool → Nat × List Bool
  | 0, _, _ => (1, [])
  | _+1, _, [] => (0, [])
  | h+1, s, t :: v =>
    let a := ln h t v
    if s then
      let b := ln h t a.2
      (a.1+b.1, (!t) :: b.2)
    else (a.1, (!t) :: a.2)

/-- For all words of length `h`: the values `3^h l_h` and the crossed words, for the letter 1 and
for the letter 2. -/
structure Tab where
  A1 : Array Nat
  A2 : Array Nat
  G1 : Array Nat
  G2 : Array Nat

def step (h : Nat) (T : Tab) : Tab :=
  let n := 2^(h+1)
  let p := 3^(h+1)
  { A1 := Array.ofFn (n := n) fun j => 2 * (if j.1 % 2 = 1 then T.A2 else T.A1)[j.1/2]!
    A2 := Array.ofFn (n := n) fun j =>
      if j.1 % 2 = 1 then max p (2 * (T.A2[j.1/2]! + T.A2[T.G2[j.1/2]!]!))
      else max p (2 * (T.A1[j.1/2]! + T.A1[T.G1[j.1/2]!]!))
    G1 := Array.ofFn (n := n) fun j =>
      if j.1 % 2 = 1 then 2 * T.G2[j.1/2]! else 1 + 2 * T.G1[j.1/2]!
    G2 := Array.ofFn (n := n) fun j =>
      if j.1 % 2 = 1 then 2 * T.G2[T.G2[j.1/2]!]! else 1 + 2 * T.G1[T.G1[j.1/2]!]! }

def tab : Nat → Tab
  | 0 => ⟨#[0], #[1], #[0], #[0]⟩
  | h+1 => step h (tab h)

/-- All `j < n`. -/
def al (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => if f n then al f n else false

/-- How many `j < n`. -/
def ct (f : Nat → Bool) : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => ct f n (if f n then a+1 else a)

/-- Some `j < n`. -/
def ex (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => if f n then true else ex f n

/-- The start 1121 or 1211. -/
def st (j : Nat) : Bool := j % 16 == 4 || j % 16 == 2

/-- The number of words with `l_h = 1`; whether they all start with 1121 or 1211; and whether all
starts of 10 letters of this kind occur. -/
def res (h : Nat) : Nat × Bool × Bool :=
  let T := (tab h).A2
  let p := 3^h
  let f := fun j => T[j]! == p
  (ct f (2^h) 0, al (fun j => !(f j) || st j) (2^h),
    al (fun i => !(st i) || ex (fun k => f (i + 1024*k)) (2^(h-10))) 1024)

def wd (l : List Nat) : List Bool := l.map (· == 2)

/-- 45 letters of `u_f`. -/
def U : List Bool := wd [1,1,1,1,2,2,2,1,1,1,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,2,2,1,2,2,1,2,2,2,1,2,1,2,1,1,1,1]
/-- The first record word, with a last letter added on which the length does not depend. -/
def P45 : List Bool := wd [1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,2,2,1,2,1,1,1,1,2,2,2,1,1,2,1,1,1,2,2,2,2,1,1,1,1,1,1]
/-- The second record word, again with a last letter added. -/
def P44 : List Bool := wd [1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,2,2,1,2,1,1,1,1,2,2,2,1,1,2,2,2,2,2,2,2,1,2,2,2,1,1]

end Kol.CtP
