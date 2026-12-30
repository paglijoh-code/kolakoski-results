/-!
# Finite checks for returns to balance: the program

Letters are `Bool`: `true` stands for 2, `false` for 1. This file has no imports, so that the
kernel can run the checks. `RetSound.lean` proves what a passed check means.

* `ex c w`: the word with run lengths `w` whose first run has letter `c`.
* `exs α w`: `ex` repeated, with the letters of `α` used from left to right.
* `ret w`: length of the shortest nonempty balanced prefix of `w`, or `0` if there is none.
* `tst n w`: the run test for finite words.
* `chk N exc α w`: for each offset `j` in the image of the first letter of `w`, either `exc` allows
  the case, or one of the two balanced blocks ends at most `N` letters after the cut.
* `all N exc k n`: the check for all phases of length `k` and all top words, where a top word is
  lengthened only as long as the check has not passed.
-/

namespace Kol.Ret

def ex : Bool → List Bool → List Bool
  | _, [] => []
  | c, true :: w => c :: c :: ex (!c) w
  | c, false :: w => c :: ex (!c) w

def exs : List Bool → List Bool → List Bool
  | [], w => w
  | c :: α, w => exs α (ex c w)

/-- Search for the first return, at height `±(h+1)` (sign `s`) after `i` letters. -/
def go : Bool → Nat → Nat → List Bool → Nat
  | _, _, _, [] => 0
  | true, h, i, true :: l => go true h.succ i.succ l
  | false, h, i, false :: l => go false h.succ i.succ l
  | true, 0, i, false :: _ => i.succ
  | false, 0, i, true :: _ => i.succ
  | true, h + 1, i, false :: l => go true h i.succ l
  | false, h + 1, i, true :: l => go false h i.succ l

def ret : List Bool → Nat
  | [] => 0
  | x :: l => go x 0 1 l

/-- Run lengths, in order. -/
def rln : List Bool → List Nat
  | [] => []
  | [_] => [1]
  | true :: true :: w => match rln (true :: w) with
    | [] => [1]
    | n :: r => (n + 1) :: r
  | false :: false :: w => match rln (false :: w) with
    | [] => [1]
    | n :: r => (n + 1) :: r
  | true :: false :: w => 1 :: rln (false :: w)
  | false :: true :: w => 1 :: rln (true :: w)

def drop1 : List Nat → List Nat
  | 1 :: r => r
  | r => r

def dropl : List Nat → List Nat
  | [] => []
  | [1] => []
  | [n] => [n]
  | n :: m :: r => n :: dropl (m :: r)

def le2 : List Nat → Bool
  | [] => true
  | n :: r => Nat.ble n 2 && le2 r

/-- The run test, with a bound on the number of rounds. -/
def tst : Nat → List Bool → Bool
  | 0, _ => true
  | n + 1, w => let r := rln w; le2 r && tst n ((dropl (drop1 r)).map (Nat.beq · 2))

/-- All words of length `k`, without any test. -/
def cube : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (cube n).map (false :: ·) ++ (cube n).map (true :: ·)

/-- The end of the upper block, measured from the start of the image; `0` if it is not seen. -/
def top (α w : List Bool) : Nat :=
  match ret w with
  | 0 => 0
  | n + 1 => (exs α (w.take (n + 1))).length

def ok (N e j : Nat) (v : List Bool) : Bool :=
  (match ret v with
    | 0 => false
    | n + 1 => Nat.ble (n + 1) N) ||
  (match e with
    | 0 => false
    | n + 1 => Nat.ble (n + 1) (N + j))

/-- Go through the offsets `j, j+1, …` (`m` of them); `v` is the image from offset `j` on. -/
def offs (N e : Nat) (exc : Nat → Bool) : Nat → Nat → List Bool → Bool
  | 0, _, _ => true
  | m + 1, j, v => (exc j || ok N e j v) && offs N e exc m (j + 1) v.tail

def chk (N : Nat) (exc : List Bool → List Bool → Nat → Bool) (α w : List Bool) : Bool :=
  offs N (top α w) (exc α w) (exs α (w.take 1)).length 0 (exs α w)

def none3 : List Bool → List Bool → Nat → Bool := fun _ _ _ => false

/-- The exceptional alignment: top letter 2, first three phases 1, offset 3. -/
def exc4 : List Bool → List Bool → Nat → Bool
  | false :: false :: false :: _, true :: _, j => Nat.beq j 3
  | _, _, _ => false

/-- Lengthen `w` letter by letter, keeping words that pass the run test, until the check passes.
The first argument bounds the number of new letters. -/
def srch (N : Nat) (exc : List Bool → List Bool → Nat → Bool) (α : List Bool) :
    Nat → List Bool → Bool
  | 0, w => chk N exc α w
  | n + 1, w => chk N exc α w ||
      ((!tst 9 (w ++ [false]) || srch N exc α n (w ++ [false])) &&
       (!tst 9 (w ++ [true]) || srch N exc α n (w ++ [true])))

/-- The search from both first letters, for all phases of length `k`. -/
def all (N : Nat) (exc : List Bool → List Bool → Nat → Bool) (k n : Nat) : Bool :=
  (cube k).all fun α => srch N exc α n [false] && srch N exc α n [true]

theorem chk1 : all 4 none3 1 9 = true := by decide +kernel
theorem chk2 : all 10 none3 2 13 = true := by decide +kernel
theorem chk3 : all 82 none3 3 27 = true := by decide +kernel
theorem chk4 : all 54 exc4 4 11 = true := by decide +kernel

end Kol.Ret
