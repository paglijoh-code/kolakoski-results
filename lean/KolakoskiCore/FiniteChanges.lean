import KolakoskiCore.Kseq

/-!
# Finite changes in the smooth shift: the finite enumeration

Source: kolakoski-results `results/structure/finite-changes` (NOTE.md §§3–5, `code/surgery.py`,
`code/collars.py`). This file ports the two programs and certifies what they print.

This file covers the finite graph, its core, the exit tree and the counts read off it. The
reduction from bi-infinite words to the finite graph is in `FCThmB`, `FCTails`, `FCThmA`,
`FCThmACount` and `FCCorY`.

Every enumeration is checked by the kernel (`decide +kernel`); no `native_decide`. The sets of the
programs are bit sets (`PSet`), whose membership is `PSet.contains_ofList`. The file takes about
two minutes to check.

Letters are `Bool`, with `false` = 1. `expand(w, c)` of the programs is `E c w`. Python's
`s[1:-1]` is `trim`.
-/

namespace Kol
namespace FC

abbrev Pair := List Bool × List Bool

def noTriple : List Bool → Bool
  | a :: b :: c :: t => !(a == b && b == c) && noTriple (b :: c :: t)
  | _ => true

/-- Nonempty triple-free words of length ≤ 8. -/
def short : List (List Bool) := ((List.range 8).flatMap fun n => allLists (n + 1)).filter noTriple

def trim (w : List Bool) : List Bool := (w.drop 1).dropLast

/-- `surgery.py`'s `step`: the trimmed expansions. Their signed lengths are `lens`. -/
def step (v : Pair) (c : Bool) : Pair := (trim (E c v.1), trim (E c v.2))

/-- Signed lengths of `step v c` (independent of `c`): `|E c x| − 2 = valsum x − 2`. -/
def lens (v : Pair) : ℤ × ℤ := ((valsum v.1 : ℤ) - 2, (valsum v.2 : ℤ) - 2)

def isVertex (v : Pair) : Bool :=
  v.1.length % 2 == v.2.length % 2 && v.1.head? != v.2.head? && v.1.getLast? != v.2.getLast?

/-- The 4006-vertex list. -/
def V0 : List Pair := short.flatMap fun x => (short.map fun y => (x, y)).filter isVertex

/-! ### Sets of pairs as bit sets

The kernel evaluates `ℕ` arithmetic on literals natively, so a set of pairs of words of length
`≤ 8` is stored as one natural number. `PSet.contains_ofList` proves that this is membership. -/

/-- The word read in binary after a leading 1. -/
def codeW (x : List Bool) : ℕ := x.foldr (fun b n => 2 * n + b.toNat) 1

/-- The code of a pair of words of length `≤ 8`. -/
def codeP (v : Pair) : ℕ := codeW v.1 * 512 + codeW v.2

/-- A set of pairs of words of length `≤ 8`, as a bit set. -/
structure PSet where
  /-- The bits. -/
  bits : ℕ

/-- Pairs of words of length `≤ 8`. -/
def isShort (v : Pair) : Bool := decide (v.1.length ≤ 8) && decide (v.2.length ≤ 8)

/-- The set of the entries of a list (longer pairs are dropped). -/
def PSet.ofList (V : List Pair) : PSet :=
  ⟨V.foldr (fun v s => if isShort v then s ||| 1 <<< codeP v else s) 0⟩

/-- Membership. -/
def PSet.contains (S : PSet) (v : Pair) : Bool := isShort v && S.bits.testBit (codeP v)

lemma codeW_pos (x : List Bool) : 0 < codeW x := by
  induction x with
  | nil => simp [codeW]
  | cons b x ih => simp only [codeW, List.foldr_cons] at ih ⊢; omega

lemma codeW_cons (b : Bool) (x : List Bool) : codeW (b :: x) = 2 * codeW x + b.toNat := rfl

lemma codeW_inj : Function.Injective codeW := by
  intro x
  induction x with
  | nil =>
    intro y h
    cases y with
    | nil => rfl
    | cons b y =>
      have := codeW_pos y
      rw [codeW_cons] at h; simp only [codeW, List.foldr_nil] at h this; omega
  | cons a x ih =>
    intro y h
    cases y with
    | nil =>
      have := codeW_pos x
      rw [codeW_cons] at h; simp only [codeW, List.foldr_nil] at h this; omega
    | cons b y =>
      rw [codeW_cons, codeW_cons] at h
      have h1 : codeW x = codeW y := by cases a <;> cases b <;> simp at h <;> omega
      have h2 : a = b := by cases a <;> cases b <;> simp at h ⊢ <;> omega
      rw [ih h1, h2]

lemma codeW_lt (x : List Bool) : codeW x < 2 ^ (x.length + 1) := by
  induction x with
  | nil => simp [codeW]
  | cons b x ih =>
    rw [codeW_cons, List.length_cons, pow_succ]; cases b <;> simp <;> omega

lemma codeP_inj {u v : Pair} (hu : isShort u = true) (hv : isShort v = true)
    (h : codeP u = codeP v) : u = v := by
  simp only [isShort, Bool.and_eq_true, decide_eq_true_eq] at hu hv
  have b : ∀ x : List Bool, x.length ≤ 8 → codeW x < 512 := fun x hx =>
    (codeW_lt x).trans_le ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans_eq
      (by norm_num : 2 ^ 9 = 512))
  have h1 := b _ hu.2; have h2 := b _ hv.2
  unfold codeP at h
  exact Prod.ext (codeW_inj (by omega)) (codeW_inj (by omega))

/-- **The bit set of a list is its set of entries.** -/
theorem PSet.contains_ofList (V : List Pair) (v : Pair) :
    (PSet.ofList V).contains v = true ↔ v ∈ V ∧ isShort v = true := by
  unfold PSet.contains PSet.ofList
  rw [Bool.and_eq_true, and_comm]
  refine and_congr_left fun hv => ?_
  simp only
  induction V with
  | nil => simp
  | cons u V ih =>
    rw [List.foldr_cons, List.mem_cons]
    by_cases hu : isShort u = true
    · rw [ite_eq_left (by simpa using hu), Nat.testBit_or, Bool.or_eq_true, ih, or_comm]
      refine or_congr_left ?_
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]
      exact ⟨fun h => (codeP_inj hu hv h).symm, fun h => by rw [h]⟩
    · rw [ite_eq_right (by simpa using hu), ih]
      refine ⟨Or.inr, fun h => h.resolve_left ?_⟩
      rintro rfl; exact hu hv

def succs (S : PSet) (v : Pair) : List (Bool × Pair) :=
  [false, true].filterMap fun c =>
    let z := step v c
    if (lens v).1 > 0 && (lens v).2 > 0 && S.contains z
    then some (c, z) else none

def pruneStep (V : List Pair) : List Pair :=
  let S := PSet.ofList V
  let tgt := PSet.ofList (V.flatMap fun v => (succs S v).map Prod.snd)
  V.filter fun v => (succs S v) != [] && tgt.contains v

def prune : ℕ → List Pair → List Pair
  | 0, V => V
  | n + 1, V => let U := pruneStep V; if U.length == V.length then V else prune n U

def core : List Pair := prune 100 V0

def coreSet : PSet := PSet.ofList core

def w (s : String) : List Bool := s.toList.map (· == '2')

/-- The table of NOTE.md §3: vertex, arrow label c, core successor. -/
def coreTable : List (Pair × Bool × Pair) :=
  [ ((w "11212", w "21211"), false, (w "21121", w "12112")),
    ((w "11221", w "212"),   true,  (w "12211", w "212")),
    ((w "12112", w "21121"), true,  (w "11212", w "21211")),
    ((w "122",   w "221"),   false, (w "221",   w "122")),
    ((w "12211", w "212"),   true,  (w "11221", w "212")),
    ((w "21121", w "12112"), true,  (w "21211", w "11212")),
    ((w "212",   w "11221"), true,  (w "212",   w "12211")),
    ((w "212",   w "12211"), true,  (w "212",   w "11221")),
    ((w "21211", w "11212"), false, (w "12112", w "21121")),
    ((w "221",   w "122"),   false, (w "122",   w "221")) ]

theorem V0_card : V0.length = 4006 := by decide +kernel

theorem core_card : core.length = 10 := by decide +kernel

/-- The core is exactly the table, and each core vertex has exactly one core successor, the
listed one. -/
theorem core_eq_table :
    coreTable.all (fun e => core.contains e.1 && succs coreSet e.1 == [(e.2.1, e.2.2)]) = true := by
  decide +kernel

/-- The core is a fixed point of the pruning: every vertex has a predecessor and a successor. -/
theorem core_fixed : (pruneStep core).length = core.length := by decide +kernel

/-! ### The exit tree (`surgery.py` `classify`) -/

structure Rec where
  seed : Pair
  path : List Bool
  a : ℤ
  b : ℤ
  z : Pair
deriving BEq, Repr

def exits (seed : Pair) : ℕ → List Bool → Pair → List Bool → List Rec
  | 0, _, _, _ => []
  | f + 1, path, st, choices => choices.flatMap fun c =>
      let z := step st c
      let ab := lens st
      let new := path ++ [c]
      ⟨seed, new, ab.1, ab.2, z⟩ ::
        (if (ab.1 - ab.2) % 2 == 0 then exits seed f new z [false, true] else [])

def recordsF (fuel : ℕ) : List Rec :=
  coreTable.flatMap fun e =>
    let v := e.1
    ⟨v, [], v.1.length, v.2.length, v⟩ :: exits v fuel [] v [!e.2.1]

def records : List Rec := recordsF 12

/-- The tree is finite and the fuel does not cut it: more fuel gives the same list. -/
theorem records_saturated : recordsF 12 == recordsF 20 := by decide +kernel

/-- `surgery.py`'s assertions: no exit re-enters the core; an equal-parity state has both lengths
positive and differing first and last letters (so it is again a vertex shape). -/
theorem exits_ok : records.all (fun r =>
    (r.path == [] || !coreSet.contains r.z) &&
    ((r.a - r.b) % 2 != 0 || (r.a > 0 && r.b > 0 && isVertex r.z))) = true := by decide +kernel

theorem depth_le_10 : records.all (fun r => r.path.length ≤ 10) = true := by decide +kernel

/-- Records are distinct as (seed, path). -/
theorem records_nodup : (records.map fun r => (r.seed, r.path)).Nodup := by decide +kernel

def lag (r : Rec) : ℕ := (r.a - r.b).natAbs

def fixed : List Rec := records.filter fun r => r.a == r.b

/-- **544 ordered records, 256 with equal alignment.** -/
theorem records_count : records.length = 544 ∧ fixed.length = 256 := by decide +kernel

/-- Swapping the two words is a fixed-point-free involution on records: the swapped record is
(swapped seed, same path), and no seed equals its swap. Hence 272 and 128 unordered pairs. -/
theorem swap_free : records.all (fun r =>
    r.seed.1 != r.seed.2 &&
    records.any (fun r' => r'.seed == (r.seed.2, r.seed.1) && r'.path == r.path &&
      r'.a == r.b && r'.b == r.a && r'.z == (r.z.2, r.z.1))) = true := by decide +kernel

/-- **Theorem A′'s lag table** (ordered counts; halve for pairs): 256, 256, 8, 8, 8, 8 at lags
0, 1, 2, 4, 5, 7, and no other lag. -/
theorem lag_table :
    [0, 1, 2, 4, 5, 7].map (fun l => (records.filter fun r => lag r == l).length)
      = [256, 256, 8, 8, 8, 8] := by decide +kernel

/-- Signed lengths range over [−1, 36]. -/
theorem signed_range :
    records.all (fun r => -1 ≤ r.a && r.a ≤ 36 && -1 ≤ r.b && r.b ≤ 36) = true ∧
    records.any (fun r => r.a == -1 || r.b == -1) = true ∧
    records.any (fun r => r.a == 36 || r.b == 36) = true := by decide +kernel

def hamming (r : Rec) : ℕ := ((r.z.1.zip r.z.2).filter fun p => p.1 != p.2).length

def twos (r : Rec) : ℤ := (r.z.2.count true : ℤ) - r.z.1.count true

/-- **Theorem A's bounds.** Equal alignment: the difference set spans at most 25 sites (attained),
has at most 9 elements (attained), and the number of 2s changes by at most one. Exactly 8
ordered (4 unordered) pairs change a single letter, and their centres are 1 / 2. -/
theorem thmA_bounds :
    fixed.all (fun r => r.a ≤ 25 && hamming r ≤ 9 && -1 ≤ twos r && twos r ≤ 1) = true ∧
    fixed.any (fun r => r.a == 25) = true ∧ fixed.any (fun r => hamming r == 9) = true ∧
    (fixed.filter fun r => hamming r == 1).length = 8 ∧
    (fixed.filter fun r => hamming r == 1).all (fun r =>
      (r.z == ([false], [true]) || r.z == ([true], [false]))) = true := by decide +kernel

/-- The two witnesses of NOTE.md §4. -/
theorem witnesses :
    records.contains ⟨(w "12112", w "21121"), [false, true, false, true, false, true, true, false, false],
      25, 25, (w "2212112212211211212212112", w "1221211212211211212212211")⟩ = true ∧
    records.contains ⟨(w "12112", w "21121"), [false, true, false, true, true, false, false, false],
      18, 18, (w "221121121221221121", w "122122121122122112")⟩ = true := by decide +kernel

/-- Corollary C: the core states with equal lengths are the three listed pairs (six ordered),
and those with lag 2 are 212 / 11221 and 212 / 12211 (four ordered). -/
theorem corC :
    (coreTable.filter fun e => e.1.1.length == e.1.2.length).map (·.1) =
      [(w "11212", w "21211"), (w "12112", w "21121"), (w "122", w "221"),
       (w "21121", w "12112"), (w "21211", w "11212"), (w "221", w "122")] ∧
    (coreTable.filter fun e => e.1.1.length != e.1.2.length).length = 4 := by decide +kernel

/-! ### Collars (`collars.py`): no walk of five edges avoids the core -/

def V0set : PSet := PSet.ofList V0

def inV (v : Pair) : Bool := V0set.contains v

/-- Four-step returns: some colour word of length 4 brings `v` back to itself inside V. -/
def fourReturn (v : Pair) : Bool :=
  (allLists 4).any fun code =>
    let r := code.foldl (fun (acc : Option Pair) c => acc.bind fun s =>
      let t := step s c; if inV t then some t else none) (some v)
    r == some v

theorem fourReturn_core :
    (V0.filter fourReturn).length = 10 ∧ (V0.filter fourReturn).all core.contains = true := by
  decide +kernel

def transientStep (T : List Pair) : List Pair :=
  let S := PSet.ofList (T.flatMap fun v => [step v false, step v true])
  V0.filter fun v => S.contains v && !coreSet.contains v

def transients : ℕ → List Pair → List ℕ
  | 0, _ => []
  | n + 1, T => T.length :: (if T.isEmpty then [] else transients n (transientStep T))

/-- **The transient sets** have sizes 3996, 786, 194, 68, 16, 0: no walk of five edges in the
4006-vertex graph avoids the core (NOTE.md §5). -/
theorem transient_sizes :
    transients 7 (V0.filter fun v => !coreSet.contains v) = [3996, 786, 194, 68, 16, 0] := by
  decide +kernel

/-! ### The flank recursion of Theorem B -/

def bseq : ℕ → ℕ
  | 0 => 9
  | j + 1 => bseq j + bseq j / 3 - 2

def fseq : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | j + 2 => 3 + 2 * (fseq (j + 1) - 1) - (fseq (j + 1) - 1) / 3

/-- For d = 26: h = 8 and f₁₃ = 2047; for d = 36, f₁₅ = 5690 (`collars.py`'s table). -/
theorem flank_values : bseq 7 ≤ 26 ∧ 26 < bseq 8 ∧ fseq 13 = 2047 ∧
    bseq 9 ≤ 36 ∧ 36 < bseq 10 ∧ fseq 15 = 5690 := by decide

end FC
end Kol
