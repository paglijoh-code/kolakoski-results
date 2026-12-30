/-!
# structure/even-spreading, Theorem 9: the automaton and its checks

The functions that the kernel evaluates. `T` holds the table of the automaton: 32 bits for each state,
namely the output bit, the next state after the colour 1 and the next state after the colour 2.
`Y j` holds the reachable tuples, 72 bits each and 1024 in each block. This file imports nothing.
-/

namespace Kol.Ev.Nine

/-- Field number i of width b. -/
def lk (N b i : Nat) : Nat := Nat.mod (Nat.shiftRight N (Nat.mul b i)) (Nat.pow 2 b)

/-- Bits a, …, a + b − 1. -/
def fd (e a b : Nat) : Nat := Nat.mod (Nat.shiftRight e a) (Nat.pow 2 b)

/-- The output of a state. -/
def out (T s : Nat) : Bool := Nat.beq (fd (lk T 32 s) 0 1) 1
/-- The next state after the colour 1 (`false`) or 2 (`true`). -/
def nx (T : Nat) (c : Bool) (s : Nat) : Nat := cond c (fd (lk T 32 s) 11 10) (fd (lk T 32 s) 1 10)

/-- Bounded check. -/
def allB (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | a, n+1 => cond (f a) (allB f (Nat.succ a) n) false

def beqB : Bool → Bool → Bool
  | true, b => b
  | false, true => false
  | false, false => true

def xorB : Bool → Bool → Bool
  | true, true => false
  | true, false => true
  | false, b => b

def andB : Bool → Bool → Bool
  | true, b => b
  | false, _ => false

/-- The tuple e has the given entries: the states after dz, after z and after A_t z, the bit that says
whether A_t changes the next colour, min(|z|, 2), and the colour d. -/
def isT (e w u v : Nat) (f : Bool) (l : Nat) (d : Bool) : Bool :=
  andB (Nat.beq (fd e 0 10) w) (andB (Nat.beq (fd e 10 10) u) (andB (Nat.beq (fd e 20 10) v)
    (andB (beqB (Nat.beq (fd e 30 1) 1) f) (andB (Nat.beq (fd e 31 2) l)
      (beqB (Nat.beq (fd e 33 1) 1) d)))))

/-- min(l + 1, 2). -/
def up2 : Nat → Nat
  | 0 => 1
  | _+1 => 2

/-- One tuple: the rule holds if |z| ≥ 2, and both next tuples are in the list. -/
def okT (T : Nat) (E : Nat → Nat) (n i : Nat) : Bool :=
  let e := E i
  let w := fd e 0 10
  let u := fd e 10 10
  let v := fd e 20 10
  let f := Nat.beq (fd e 30 1) 1
  let l := fd e 31 2
  let d := Nat.beq (fd e 33 1) 1
  let g := fun (j : Nat) (c : Bool) => andB (Nat.blt j n)
    (isT (E j) (nx T c w) (nx T c u) (nx T (xorB c f) v) (out T u) (up2 l) d)
  andB (cond (Nat.beq l 2) (beqB (out T w) (xorB (out T u) (andB d (out T v)))) true)
    (andB (g (fd e 34 17) false) (g (fd e 51 17) true))

/-- Follow the marked colours for n steps. -/
def path (T G : Nat) : Nat → Nat → Nat
  | 0, s => s
  | n+1, s => path T G n (nx T (Nat.beq (lk G 1 s) 1) s)

/-- The numbers f 0, …, f (n − 1) in fields of width b. -/
def bld (b : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Nat.add (bld b f n) (Nat.mul (f n) (Nat.pow 2 (Nat.mul b n)))

/-- One step of the numbers w_n. -/
def stp (T m V : Nat) : Nat :=
  bld 128 (fun i => Nat.add (lk V 128 (nx T false i)) (lk V 128 (nx T true i))) m

def itr (T m : Nat) : Nat → Nat → Nat
  | 0, V => V
  | n+1, V => itr T m n (stp T m V)

/-- The two inequalities for one state. -/
def ineq (V V' i : Nat) : Bool :=
  andB (Nat.ble (Nat.mul 1977662319362 (lk V 128 i)) (Nat.mul 1000000000000 (lk V' 128 i)))
    (Nat.ble (Nat.mul 1000000000000 (lk V' 128 i)) (Nat.mul 1977662319364 (lk V 128 i)))

end Kol.Ev.Nine
