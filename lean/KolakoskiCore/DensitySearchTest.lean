import KolakoskiCore.DensitySearch

/-!
# Tests of the density search program

Each `#guard` compares the packed-word program with a direct evaluation of the definitions it is
proved against. They are tests, not part of any proof.
-/

namespace Kol.DS.Test
open Kol List

/-- All words of length `n`. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun w => [w ++ [false], w ++ [true]]

/-- `DB.Smooth`, decided by iterating `Dw` past the length of the word. -/
def smoothB (w : List Bool) : Bool :=
  (List.range (w.length + 1)).all fun k => (DB.rl (DB.Dw^[k] w)).all (· ≤ 2)

/-- Push all letters of `w`; `0` = rejected. -/
def pushAll (w : List Bool) : UInt64 :=
  (w.foldl (fun st b => st.bind fun s =>
    let q := push 16 s (if b then 1 else 0)
    if q == 0 then none else some q) (some (0 : UInt64))).getD 0

-- the online recognizer accepts exactly the finite smooth words, for all lengths 1..11
#guard (List.range 11).all fun n => (words (n + 1)).all fun w => (pushAll w != 0) == smoothB w
-- number of finite smooth words of length 1..11
#guard (List.range 11).map (fun n => ((words (n + 1)).filter smoothB).length) =
  (List.range 11).map (fun n => ((words (n + 1)).filter fun w => pushAll w != 0).length)

/-- Table entry for state `ts` and letter `b` agrees with `Bf` and `cc`. -/
def entryOk (r : ℕ) (A : ℕ) (neg : Bool) (T : ByteArray) (ts : List Bool) (b : Bool) : Bool :=
  let e := get64 T (UInt64.ofNat (2 * enc ts + b.toNat))
  (e &&& msk).toNat = enc (Bf [b] ts) ∧
    ((e >>> 28).toNat : ℤ) - 2 ^ 35 = cc r (if neg then -A else A) ts [b]

#guard [false, true].all fun neg => let T := tab 8 5 20000 neg
  (words 8).all fun ts => [false, true].all fun b => entryOk 5 20000 neg T ts b

/-- Live words by brute force: nonempty smooth words with every nonempty prefix of positive cost. -/
def liveCount (r : ℕ) (a : ℤ) (ts : List Bool) : ℕ → List Bool → ℕ
  | 0, _ => 0
  | n + 1, p => ([false, true].map fun b =>
      let q := p ++ [b]
      if smoothB q ∧ 0 < cc r a ts q then 1 + liveCount r a ts n q else 0).sum

-- the search returns 1 + the number of live words (6 levels, 4 counted rows, 5%)
#guard [false, true].all fun neg => (words 6).all fun ts =>
  let k := go (tab 6 4 20 neg) 2048 (UInt64.ofNat (enc ts)) 0 0
  k ≠ 0 ∧ k.toNat = 1 + liveCount 4 (if neg then -20 else 20) ts 60 []

-- too little fuel is reported as failure, not as success
#guard search 6 4 20 false 2 0 4 16 = 0
#guard search 6 4 20 false 2048 0 4 16 ≠ 0

end Kol.DS.Test
