/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import Mathlib

/-!
# The {1,3} control sequence `O` (marked-repetitions, Remarks 3.1, 4.1, 5.1, 6.3)

`O = 1333111333131…` is the sequence over {1, 3} that starts with 1 and equals its own run-length
sequence. Letters are `Bool`: `false` is 1 and `true` is 3. As for `K`, `O` is the limit of the
prefix chain `op 0 = 1333`, `op (m+1) = E false (op m)`. `o x` is the letter after cut `x`, and
`PO x` is the sum of the first `x` letters (the cut map). `oseg a b = O[a, b)`.

Main results:
* `o_self`: `O` reads itself (`E false (opre x) = opre (PO x)`), and `oseg_E`: the expansion of a
  segment, with first colour the parity of its left cut, is the segment between the images.
* `PO_bodd`, `ceqO_iff`: all letters are odd, so `PO x ≡ x (mod 2)` and the column of a cut
  depends only on the parity of the cut (Remarks 3.1, 4.1).
* `square_9`, `square_periods`, `long_squares`: `3131` is a marked square at cuts 9, 11, 13, its
  expansions are marked squares of periods 4, 10, 22, 48, and `O` has marked squares of every
  period (Remark 3.1). `pair_31`: `31` is marked equal at cuts 9 and 11 with gap 0 (Remark 5.1).
* `rem63`: the counterexample to Theorem 4 over {1, 3} (Remark 6.3).
-/

namespace Kol.OT

open List

/-- Value of a letter: `false ↦ 1`, `true ↦ 3`. -/
def v3 (x : Bool) : ℕ := if x then 3 else 1

/-- Sum of the values. -/
def vs (w : List Bool) : ℕ := (w.map v3).sum

/-- Run expansion over {1, 3} with first colour `b`. -/
def E : Bool → List Bool → List Bool
  | _, [] => []
  | b, x :: w => replicate (v3 x) b ++ E (!b) w

lemma E_append (b : Bool) (u v : List Bool) :
    E b (u ++ v) = E b u ++ E (b ^^ u.length.bodd) v := by
  induction u generalizing b with
  | nil => simp [E]
  | cons x u ih => cases b <;> simp [E, ih, Nat.bodd_succ]

lemma length_E (b : Bool) (w : List Bool) : (E b w).length = vs w := by
  induction w generalizing b with
  | nil => simp [E, vs]
  | cons x w ih => simp [E, vs, ih] at *

lemma vs_append (u v : List Bool) : vs (u ++ v) = vs u + vs v := by simp [vs]

lemma vs_eq (w : List Bool) : vs w = w.length + 2 * w.count true := by
  induction w with
  | nil => simp [vs]
  | cons x w ih => cases x <;> simp_all [vs, v3] <;> omega

/-! ### The prefix chain -/

/-- `1333, 1333111333, …` -/
def op : ℕ → List Bool
  | 0 => [false, true, true, true]
  | m + 1 => E false (op m)

/-- The first `op m` of length at least `n`. -/
def opUntil (n : ℕ) : List Bool := go n (op 0)
where
  go : ℕ → List Bool → List Bool
    | 0, w => w
    | f + 1, w => if n ≤ w.length then w else go f (E false w)

/-- The first `x` letters of `O`. -/
def opre (x : ℕ) : List Bool := (opUntil x).take x

/-- `o x = O_{x+1}`. -/
def o (x : ℕ) : Bool := (opre (x + 1)).getD x false

/-- `PO x = Σ_{j<x} O_{j+1}`. -/
def PO (x : ℕ) : ℕ := vs (opre x)

/-- `O[a, b)`. -/
def oseg (a b : ℕ) : List Bool := (opre b).drop a

lemma E_prefix {u v : List Bool} (h : u <+: v) (b : Bool) : E b u <+: E b v := by
  obtain ⟨t, rfl⟩ := h
  rw [E_append]; exact prefix_append _ _

lemma op_prefix_succ (m : ℕ) : op m <+: op (m + 1) := by
  induction m with
  | zero => exact ⟨[false, false, false, true, true, true], rfl⟩
  | succ m ih => exact E_prefix ih false

lemma op_prefix {m m' : ℕ} (h : m ≤ m') : op m <+: op m' := by
  induction h with
  | refl => exact prefix_refl _
  | step _ ih => exact ih.trans (op_prefix_succ _)

lemma true_mem_op (m : ℕ) : true ∈ op m :=
  (op_prefix (Nat.zero_le m)).subset (by simp [op])

lemma length_op (m : ℕ) : m + 4 ≤ (op m).length := by
  induction m with
  | zero => simp [op]
  | succ m ih =>
    rw [op, length_E, vs_eq]
    have := count_pos_iff.2 (true_mem_op m)
    omega

lemma opUntil_go (n f m : ℕ) :
    ∃ m', opUntil.go n f (op m) = op m' ∧ (n ≤ (op m').length ∨ m' = m + f) := by
  induction f generalizing m with
  | zero => exact ⟨m, rfl, Or.inr rfl⟩
  | succ f ih =>
    simp only [opUntil.go]
    split_ifs with h
    · exact ⟨m, rfl, Or.inl h⟩
    · obtain ⟨m', h1, h2⟩ := ih (m + 1)
      refine ⟨m', h1, ?_⟩
      rcases h2 with h2 | h2
      · exact Or.inl h2
      · right; omega

lemma opUntil_spec (n : ℕ) : ∃ m, opUntil n = op m ∧ n ≤ (op m).length := by
  obtain ⟨m', h1, h2⟩ := opUntil_go n n 0
  refine ⟨m', h1, ?_⟩
  rcases h2 with h2 | h2
  · exact h2
  · have := length_op m'; omega

lemma take_of_prefix {u v : List Bool} (h : u <+: v) {x : ℕ} (hx : x ≤ u.length) :
    u.take x = v.take x := by
  obtain ⟨t, rfl⟩ := h
  rw [take_append_of_le_length hx]

lemma opre_eq {x m : ℕ} (hx : x ≤ (op m).length) : opre x = (op m).take x := by
  obtain ⟨m', h1, h2⟩ := opUntil_spec x
  rw [opre, h1]
  rcases le_total m m' with h | h
  · exact (take_of_prefix (op_prefix h) hx).symm
  · exact take_of_prefix (op_prefix h) h2

lemma opre_eq' (x : ℕ) : opre x = (op x).take x :=
  opre_eq (by have := length_op x; omega)

lemma length_opre (x : ℕ) : (opre x).length = x := by
  rw [opre_eq', length_take]; have := length_op x; omega

lemma opre_take {a b : ℕ} (h : a ≤ b) : opre a = (opre b).take a := by
  rw [opre_eq (m := b) (by have := length_op b; omega), opre_eq' b, take_take, min_eq_left h]

lemma opre_succ (x : ℕ) : opre (x + 1) = opre x ++ [o x] := by
  have h1 := opre_take (Nat.le_succ x)
  have hl := length_opre (x + 1)
  conv_lhs => rw [← take_append_drop x (opre (x + 1))]
  rw [← h1]
  congr 1
  have : (opre (x + 1)).drop x = [(opre (x + 1))[x]'(by omega)] := by
    apply List.ext_getElem
    · simp [hl]
    · intro i h1 h2
      simp at h2; subst h2; simp
  rw [this, o]
  rw [getD_eq_getElem?_getD, getElem?_eq_getElem (by omega)]; rfl

/-- **Self-reading.** The run expansion of `O` (first colour 1) is `O`. -/
lemma o_self (x : ℕ) : E false (opre x) = opre (PO x) := by
  have hpre : E false (opre x) <+: op (x + 1) := by
    rw [opre_eq', op]
    exact E_prefix (take_prefix x _) false
  have hl : (E false (opre x)).length = PO x := length_E _ _
  rw [prefix_iff_eq_take.1 hpre, hl]
  exact (opre_eq (by rw [← hl]; exact hpre.length_le)).symm

lemma PO_succ (x : ℕ) : PO (x + 1) = PO x + v3 (o x) := by
  simp [PO, opre_succ, vs]

lemma PO_zero : PO 0 = 0 := by simp [PO, opre, vs]

lemma PO_mono : Monotone PO := by
  intro a b h
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [PO_succ]; omega

/-! ### Segments -/

lemma opre_append_oseg {a b : ℕ} (h : a ≤ b) : opre a ++ oseg a b = opre b := by
  rw [oseg, opre_take h, take_append_drop]

lemma length_oseg (a b : ℕ) : (oseg a b).length = b - a := by
  simp [oseg, length_opre]

lemma oseg_self (a : ℕ) : oseg a a = [] := by
  simp [oseg, length_opre]

lemma oseg_append {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) : oseg a b ++ oseg b c = oseg a c := by
  have e1 := opre_append_oseg h1
  have e2 := opre_append_oseg h2
  have e3 := opre_append_oseg (h1.trans h2)
  rw [← e1, append_assoc, ← e3] at e2
  exact append_cancel_left e2

lemma oseg_single (a : ℕ) : oseg a (a + 1) = [o a] := by
  have := opre_append_oseg (Nat.le_succ a)
  rw [opre_succ] at this
  exact append_cancel_left this

lemma oseg_snoc {a b : ℕ} (h : a ≤ b) : oseg a (b + 1) = oseg a b ++ [o b] := by
  rw [← oseg_append h (Nat.le_succ b), oseg_single]

/-- Cut `x` reads as the run `x` of colour `x mod 2`. -/
lemma oseg_run (x : ℕ) : oseg (PO x) (PO (x + 1)) = replicate (v3 (o x)) x.bodd := by
  have h1 : opre (PO (x + 1)) = opre (PO x) ++ replicate (v3 (o x)) x.bodd := by
    rw [← o_self, opre_succ, E_append, ← o_self, length_opre]
    simp [E]
  have h2 := opre_append_oseg (PO_mono (Nat.le_succ x))
  rw [h1] at h2
  exact append_cancel_left h2

lemma bodd_sub {a b : ℕ} (h : a ≤ b) : (a.bodd ^^ (b - a).bodd) = b.bodd := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  simp [Nat.bodd_add]

/-- **Expansion of segments.** -/
lemma oseg_E {a b : ℕ} (h : a ≤ b) : E a.bodd (oseg a b) = oseg (PO a) (PO b) := by
  induction b, h using Nat.le_induction with
  | base => simp [oseg_self, E]
  | succ b hab ih =>
    rw [oseg_snoc hab, E_append, ih, length_oseg, bodd_sub hab]
    have : E b.bodd [o b] = oseg (PO b) (PO (b + 1)) := by rw [oseg_run]; simp [E]
    rw [this]
    exact oseg_append (PO_mono hab) (PO_mono (Nat.le_succ b))

/-! ### Columns depend only on parity (Remarks 3.1, 4.1) -/

lemma vs_bodd (w : List Bool) : (vs w).bodd = w.length.bodd := by
  induction w with
  | nil => simp [vs]
  | cons x w ih =>
    have : vs (x :: w) = v3 x + vs w := by simp [vs]
    rw [this, Nat.bodd_add, ih, length_cons, Nat.bodd_succ]
    cases x <;> simp [v3]

/-- All letters of `O` are odd, so `PO x ≡ x (mod 2)`. -/
lemma PO_bodd (x : ℕ) : (PO x).bodd = x.bodd := by rw [PO, vs_bodd, length_opre]

lemma PO_iter_bodd (i x : ℕ) : (PO^[i] x).bodd = x.bodd := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, ih, PO_bodd]

/-- Equal columns in `O`: `(POⁱ m mod 2)_i = (POⁱ m' mod 2)_i`. -/
def ceqO (m m' : ℕ) : Prop := ∀ i, (PO^[i] m).bodd = (PO^[i] m').bodd

/-- **Remarks 3.1 and 4.1.** In `O` two cuts have equal columns exactly when they have the same
parity. In particular equal columns occur at distance 2. -/
theorem ceqO_iff (m m' : ℕ) : ceqO m m' ↔ m.bodd = m'.bodd := by
  constructor
  · intro h; simpa using h 0
  · intro h i; rw [PO_iter_bodd, PO_iter_bodd, h]

/-- **Remark 4.1, rule (5).** The expansion of a word of odd letters has the parity of the word's
length, whatever its letters and first colour. -/
theorem E_length_bodd (b : Bool) (w : List Bool) : (E b w).length.bodd = w.length.bodd := by
  rw [length_E, vs_bodd]

/-! ### Squares (Remarks 3.1, 5.1) -/

/-- The first 13 letters: `1333111333131`. -/
theorem opre_13 : opre 13 =
    [false, true, true, true, false, false, false, true, true, true, false, true, false] := by
  decide +kernel

/-- **Remark 3.1.** `3131 = O[9, 13)` is the marked square `(31)(31)` with cuts 9, 11, 13. -/
theorem square_9 : oseg 9 13 = [true, false, true, false] ∧ oseg 9 11 = oseg 11 13 ∧
    ceqO 9 11 ∧ ceqO 11 13 :=
  ⟨by decide +kernel, by decide +kernel, (ceqO_iff _ _).2 rfl, (ceqO_iff _ _).2 rfl⟩

/-- **Remark 5.1.** `31` is marked equal at cuts 9 and 11 (gap 0). -/
theorem pair_31 : oseg 9 11 = [true, false] ∧ oseg 11 13 = oseg 9 11 ∧ ceqO 9 11 :=
  ⟨by decide +kernel, by decide +kernel, (ceqO_iff 9 11).2 rfl⟩

/-- A marked square `O[m, m+p) = O[m+p, m+2p)` with `m ≡ m+p` expands to a marked square of
period `PO(m+p) − PO m`. -/
lemma square_expand {m p : ℕ} (hp : p.bodd = false)
    (h : oseg m (m + p) = oseg (m + p) (m + 2 * p)) :
    oseg (PO m) (PO (m + p)) = oseg (PO (m + p)) (PO (m + 2 * p)) ∧
      (PO (m + p) - PO m).bodd = false := by
  have hb : (m + p).bodd = m.bodd := by rw [Nat.bodd_add, hp, Bool.xor_false]
  refine ⟨?_, ?_⟩
  · rw [← oseg_E (by omega), ← oseg_E (by omega), hb, h]
  · have := bodd_sub (PO_mono (show m ≤ m + p by omega))
    rw [PO_bodd, PO_bodd, hb] at this
    cases h1 : (PO (m + p) - PO m).bodd <;> simp_all

/-- **Remark 3.1.** The expansions of the marked square `3131` at cut 9 are marked squares of
periods 4, 10, 22, 48 (`k = 1, …, 4`). -/
theorem square_periods :
    (List.range 5).map (fun j => PO^[j] 11 - PO^[j] 9) = [2, 4, 10, 22, 48] ∧
    ∀ j < 5, oseg (PO^[j] 9) (PO^[j] 11) = oseg (PO^[j] 11) (PO^[j] 13) := by
  decide +kernel

lemma true_mem_E (b : Bool) {w : List Bool} (hw : 2 ≤ w.length) : true ∈ E b w := by
  match w, hw with
  | x :: y :: r, _ =>
    have hx : 0 < v3 x := by cases x <;> simp [v3]
    have hy : 0 < v3 y := by cases y <;> simp [v3]
    cases b <;> simp [E, mem_append, mem_replicate, hx.ne', hy.ne']

/-- **Remark 3.1.** `O` contains marked squares of every length: for every `n` there are a cut
`m` and an even period `p ≥ n` with `O[m, m+p) = O[m+p, m+2p)`. -/
theorem long_squares (n : ℕ) : ∃ m p, n ≤ p ∧ p.bodd = false ∧
    oseg m (m + p) = oseg (m + p) (m + 2 * p) := by
  have key : ∀ j, ∃ m p, j + 2 ≤ p ∧ p.bodd = false ∧
      oseg m (m + p) = oseg (m + p) (m + 2 * p) ∧ true ∈ oseg m (m + p) := by
    intro j
    induction j with
    | zero => exact ⟨9, 2, le_rfl, rfl, by decide +kernel, by decide +kernel⟩
    | succ j ih =>
      obtain ⟨m, p, hp, hb, h, ht⟩ := ih
      obtain ⟨h1, h2⟩ := square_expand hb h
      have hm1 := PO_mono (show m ≤ m + p by omega)
      have hm2 := PO_mono (show m + p ≤ m + 2 * p by omega)
      have hE := oseg_E (show m ≤ m + p by omega)
      have hl := congrArg List.length hE
      rw [length_E, vs_eq, length_oseg, length_oseg] at hl
      have hc := count_pos_iff.2 ht
      have hl1 := congrArg List.length h1
      rw [length_oseg, length_oseg] at hl1
      refine ⟨PO m, PO (m + p) - PO m, by omega, h2, ?_, ?_⟩
      · have e1 : PO m + (PO (m + p) - PO m) = PO (m + p) := by omega
        have e2 : PO m + 2 * (PO (m + p) - PO m) = PO (m + 2 * p) := by omega
        rw [e1, e2]; exact h1
      · have e1 : PO m + (PO (m + p) - PO m) = PO (m + p) := by omega
        rw [e1, ← hE]; exact true_mem_E _ (by rw [length_oseg]; omega)
  obtain ⟨m, p, hp, hb, h, -⟩ := key n
  exact ⟨m, p, by omega, hb, h⟩

/-! ### Remark 6.3: Theorem 4 fails over {1, 3} -/

/-- **Remark 6.3.** `U = O[0, 6) = 133311` and `V = O[2, 8) = 331113` are distinct parallel marked
words of length 6 (equal columns at both ends), and the marked match `3311 = O[2, 6) = O[2, 6)`
— which in `V` is `O[2, 6)` at margins `(0, 2)` and in `U` at margins `(2, 0)` — leaves at most two
letters of `U` uncovered at each end. So the conclusion of Theorem 4 fails at `d = 0`. -/
theorem rem63 :
    oseg 0 6 = [false, true, true, true, false, false] ∧
    oseg 2 8 = [true, true, false, false, false, true] ∧
    oseg 0 6 ≠ oseg 2 8 ∧ ceqO 0 2 ∧ ceqO 6 8 ∧
    -- the match `F = O[x, x+4)` inside `U`, `O[y, y+4)` inside `V`, with `x = y = 2`
    oseg 2 6 = [true, true, false, false] ∧ ceqO 2 2 ∧
    0 ≤ 2 ∧ 2 + 4 ≤ 0 + 6 ∧ 2 ≤ 2 ∧ 2 + 4 ≤ 2 + 6 ∧
    (2 - 0 ≤ 2 ∧ (0 + 6) - (2 + 4) ≤ 2) ∧ (2 - 2 ≤ 2 ∧ (2 + 6) - (2 + 4) ≤ 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, (ceqO_iff _ _).2 rfl,
    (ceqO_iff _ _).2 rfl, by decide +kernel, (ceqO_iff _ _).2 rfl, by omega, by omega, by omega,
    by omega, by omega, by omega⟩

/-- **Remark 6.3, against the formal statement.** The statement of `Kol.thm4`, with `K, P, seg,
ceq` replaced by `O, PO, oseg, ceqO`, is false. -/
theorem thm4_fails :
    ¬ ∀ u v h : ℕ, 5 ≤ h → oseg u (u + h) ≠ oseg v (v + h) → ceqO u v → ceqO (u + h) (v + h) →
      ∀ (d x y f : ℕ), 0 < f → oseg x (x + f) = oseg y (y + f) → ceqO x y →
        PO^[d] u ≤ x → x + f ≤ PO^[d] (u + h) → PO^[d] v ≤ y → y + f ≤ PO^[d] (v + h) →
        ¬ (x - PO^[d] u ≤ 2 ∧ PO^[d] (u + h) - (x + f) ≤ 2) := by
  intro H
  obtain ⟨-, -, hne, h1, h2, -⟩ := rem63
  exact H 0 2 6 (by omega) hne h1 h2 0 2 2 4 (by omega) rfl ((ceqO_iff _ _).2 rfl)
    (by simp) (by simp) (by simp) (by simp) (by simp)

end Kol.OT
