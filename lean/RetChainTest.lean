import RetTest

/-!
# Finite checks for four cuts four levels apart: the program

No further imports, so that the kernel can run the checks. `RetChain.lean` proves what they mean.
A state is a word seen from the current cut, with a flag which says that one of the balanced
blocks under comparison ends exactly at the end of the word.
-/

namespace Kol.Ret

/-- Four expansions with phases `1,1,1,c`, seen from the cut after three letters. -/
def TT (c : Bool) (v : List Bool) : List Bool := (exs [false, false, false, c] v).drop 3

/-- Cut the word at its first return, if there is one. -/
def clip (s : List Bool × Bool) : List Bool × Bool :=
  match ret s.1 with
  | 0 => s
  | m + 1 => (s.1.take (m + 1), true)

def stp (c : Bool) (s : List Bool × Bool) : List Bool × Bool := clip (TT c s.1, s.2)

/-- The word does not begin with 2. -/
def low : List Bool → Bool
  | true :: _ => false
  | _ => true

def fin (N : Nat) (s : List Bool × Bool) : Bool := s.2 && Nat.ble s.1.length N

def mid (N : Nat) (s : List Bool × Bool) : Bool :=
  low s.1 || (fin N (stp false s) && fin N (stp true s))

def two (N : Nat) (s : List Bool × Bool) : Bool :=
  low s.1 || (mid N (stp false s) && mid N (stp true s))

/-- The top word, cut at its first return if there is one. -/
def ini (w : List Bool) : List Bool × Bool := clip (w, false)

def offV (N : Nat) (b : Bool) : Nat → List Bool → Bool
  | 0, _ => true
  | m + 1, v => two N (clip (v, b)) && offV N b m v.tail

def chkV (N : Nat) (α w : List Bool) : Bool :=
  offV N (ini w).2 (exs α (w.take 1)).length (exs α (ini w).1)

def srchV (f : List Bool → Bool) : Nat → List Bool → Bool
  | 0, w => f w
  | n + 1, w => f w ||
      ((!tst 9 (w ++ [false]) || srchV f n (w ++ [false])) &&
       (!tst 9 (w ++ [true]) || srchV f n (w ++ [true])))

def allV (N n : Nat) : Bool :=
  (cube 4).all fun α => srchV (chkV N α) n [false] && srchV (chkV N α) n [true]

/-- Three steps from the top word `22`; the last word returns first after 254 letters. -/
def chkU : Bool :=
  [false, true].all fun a => low (TT a [true, true]) ||
    [false, true].all fun b => low (TT b (TT a [true, true])) ||
      [false, true].all fun c => Nat.beq (ret (TT c (TT b (TT a [true, true])))) 254

/-- Every image of a letter four levels down has at most 9 letters. -/
def tile9 : Bool := (cube 4).all fun α => Nat.ble (exs α [false]).length 9 &&
  Nat.ble (exs α [true]).length 9

theorem chkU_ok : chkU = true := by decide +kernel
theorem tile9_ok : tile9 = true := by decide +kernel
theorem chkV_ok : allV 894 13 = true := by decide +kernel

end Kol.Ret
