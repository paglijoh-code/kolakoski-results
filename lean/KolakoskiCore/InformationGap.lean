/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.EntropyBound
import KolakoskiCore.Records

/-!
# Information gap: finite parts and constants

Lemma 1.6 (with `Kol.recEquiv`), Corollary 2.4, and the arithmetic of the published note `results/entropy/information-gap/NOTE.md`.

* `h2_two_thirds` : `h₂(2/3) = log₂ 3 − 2/3`, and `thmA_const` : `0.459147917 < h₂(2/3)/2 < 0.459147918`
  (Theorem A's `h₂(2/3)/2 = 0.459147917…` is correct).
* `nine_h2_four_ninths` : `9·h₂(4/9) = log₂(3¹⁸ / (2⁸·5⁵))`.
* `h2_four_ninths_half_lt` : `h₂(4/9)/2 < 0.495538030`. **This refutes** the note's
  "`h_back ≥ p·h₂(4/9) = 0.99107606p ≥ 0.495538030` for `p ≥ 1/2`" (§5 (6), and
  Theorem B's `0.495538030…`) at `p = 1/2`: the true value is `0.4955380299…`, so the printed
  constant is a round-up in the ninth decimal. `h2_four_ninths_lt` likewise shows
  `h₂(4/9) < 0.99107606`.
* `thmB_const` : the corrected bound `0.495538029 < h₂(4/9)/2` (and `0.99107605 < h₂(4/9)`).

All proofs reduce to natural-number inequalities closed by `decide +kernel` (no `native_decide`).
-/

open Real

namespace Kol.IG

/-- Binary entropy in bits, `h₂(t) = −t log₂ t − (1−t) log₂(1−t)`. -/
noncomputable def h2 (t : ℝ) : ℝ := binEntropy t / log 2

/-- `h₂(2/3) = log₂ 3 − 2/3`. -/
theorem h2_two_thirds : h2 (2 / 3) = logb 2 3 - 2 / 3 := by
  rw [h2, binEntropy, logb, Real.log_inv, Real.log_inv,
    show (1 - 2 / 3 : ℝ) = 1 / 3 by norm_num, log_div (by norm_num) (by norm_num),
    log_div (by norm_num) (by norm_num), Real.log_one]
  have : 0 < log 2 := log_pos (by norm_num)
  field_simp; ring

/-- Theorem A's constant: `0.459147917 < h₂(2/3)/2 < 0.459147918`. -/
theorem thmA_const : (459147917 : ℝ) / 10 ^ 9 < h2 (2 / 3) / 2 ∧
    h2 (2 / 3) / 2 < 459147918 / 10 ^ 9 := by
  rw [h2_two_thirds]
  have e : (3 : ℝ) = ((3 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by norm_num
  rw [e]
  constructor
  · have := Kol.EB.lt_mul_logb_nat (zn := 3) (zd := 1) (c := 1) (p := 176251) (q := 111202)
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at this ⊢; linarith
  · have := Kol.EB.mul_logb_lt_nat (zn := 3) (zd := 1) (c := 1) (p := 24727) (q := 15601)
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at this ⊢; linarith

/-- `9·h₂(4/9) = log₂(3¹⁸ / (2⁸·5⁵))`. -/
theorem nine_h2_four_ninths :
    9 * h2 (4 / 9) = logb 2 (((3 ^ 18 : ℕ) : ℝ) / ((2 ^ 8 * 5 ^ 5 : ℕ) : ℝ)) := by
  rw [h2, binEntropy, logb]
  have h3 : log (((3 ^ 18 : ℕ) : ℝ) / ((2 ^ 8 * 5 ^ 5 : ℕ) : ℝ)) =
      18 * log 3 - 8 * log 2 - 5 * log 5 := by
    simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow,
      log_pow, log_pow]; push_cast; ring
  have e1 : log (4 / 9 : ℝ) = 2 * log 2 - 2 * log 3 := by
    rw [log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow, log_pow]; push_cast; ring
  have e2 : log (1 - 4 / 9 : ℝ) = log 5 - 2 * log 3 := by
    rw [show (1 - 4 / 9 : ℝ) = 5 / 9 by norm_num, log_div (by norm_num) (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]; push_cast; ring
  rw [h3, Real.log_inv, Real.log_inv, e1, e2]
  have : 0 < log 2 := log_pos (by norm_num)
  field_simp; ring

/-- **Counterexample to the printed constant.** `h₂(4/9)/2 < 0.495538030`, so the note's
"`p·h₂(4/9) ≥ 0.495538030` for `p ≥ 1/2`" fails at `p = 1/2`. -/
theorem h2_four_ninths_half_lt : h2 (4 / 9) / 2 < 495538030 / 10 ^ 9 := by
  have := Kol.EB.mul_logb_lt_nat (zn := 3 ^ 18) (zd := 2 ^ 8 * 5 ^ 5) (c := 1) (p := 196795)
    (q := 22063) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have h := nine_h2_four_ninths
  rw [Nat.cast_one, one_mul] at this
  push_cast at this h ⊢
  linarith

/-- `h₂(4/9) < 0.99107606` (the note writes `h₂(4/9) = 0.99107606`; true value `0.9910760598…`). -/
theorem h2_four_ninths_lt : h2 (4 / 9) < 99107606 / 10 ^ 8 := by
  have := h2_four_ninths_half_lt; linarith

/-- The corrected Theorem B constant: `0.99107605 < h₂(4/9)` and `0.495538029 < h₂(4/9)/2`. -/
theorem thmB_const : (99107605 : ℝ) / 10 ^ 8 < h2 (4 / 9) ∧
    (495538029 : ℝ) / 10 ^ 9 < h2 (4 / 9) / 2 := by
  have h := nine_h2_four_ninths
  constructor
  · have := Kol.EB.lt_mul_logb_nat (zn := 3 ^ 18) (zd := 2 ^ 8 * 5 ^ 5) (c := 1) (p := 24877)
      (q := 2789) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    rw [Nat.cast_one, one_mul] at this
    push_cast at this h ⊢; linarith
  · have := Kol.EB.lt_mul_logb_nat (zn := 3 ^ 18) (zd := 2 ^ 8 * 5 ^ 5) (c := 1) (p := 55418)
      (q := 6213) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    rw [Nat.cast_one, one_mul] at this
    push_cast at this h ⊢; linarith

/-- `p·h₂(4/9) ≥ 0.495538029` for every `p ≥ 1/2` (the corrected §5 (6) arithmetic). -/
theorem thmB_bound {p : ℝ} (hp : 1 / 2 ≤ p) : (495538029 : ℝ) / 10 ^ 9 ≤ p * h2 (4 / 9) := by
  have h := thmB_const
  nlinarith [h.1, h.2]

/-! ### Lemma 1.6: digits ↔ (tile type, offset)

The bijection itself is `Kol.recEquiv` (Records): a terminal letter `c₀` with a role list
`ρ = [Z₁, …, Zₙ]` (bottom first; roles `S, F, Z` are the digits `(1,0), (2,0), (2,1)`, i.e.
`(c_i, k_{i−1})`) ↔ a record `(y, o)` with `y.length = n + 1`, `o < Lty y`. Here we add the two facts
that identify records with the note's `(T_n, j)`: the key `y = c_n :: [b_{n−1}, …, b₀]` is the top
letter followed by the left-boundary letters (`key_boundary`), and the letter at offset `o` of the
tile word is the origin letter `c₀` (`enc_letter`); and the top letter is `c_n` (`enc_top`). -/

open Kol in
lemma E_head' (b x : Bool) (w : List Bool) : (E b (x :: w)).head? = some b := by
  cases x <;> simp [E, val]

open Kol in
lemma Wf_single_ne_nil (c : Bool) (ts : List Bool) : Wf [c] ts ≠ [] := by
  induction ts using List.reverseRecOn with
  | nil => simp [Wf]
  | append_singleton ts t ih =>
    rw [Wf_snoc]
    obtain ⟨x, w, hw⟩ := List.exists_cons_of_ne_nil ih
    rw [hw]; intro h; have := E_head' t x w; rw [h] at this; simp at this

open Kol in
/-- **Tile type = top letter + left-boundary letters.** For a key `c :: ts` (`ts` top-down), the
level-`(n−1−i)` word `W c (ts.take (i+1))` starts with the letter `ts[i]`; in particular the
level-0 tile word `Wty (c :: ts)` starts with the last phase. -/
theorem key_boundary (c : Bool) (ts : List Bool) (i : ℕ) (hi : i < ts.length) :
    (W c (ts.take (i + 1))).head? = some ts[i] := by
  rw [W, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, Wf_snoc]
  obtain ⟨x, w, hw⟩ := List.exists_cons_of_ne_nil (Wf_single_ne_nil c (ts.take i))
  rw [hw]; exact E_head' _ x w

open Kol in
lemma Wty_ne_nil {y : List Bool} (hy : y ≠ []) : Wty y ≠ [] := by
  cases y with
  | nil => exact absurd rfl hy
  | cons c ts => exact Wf_single_ne_nil c ts

open Kol in
/-- One upward step keeps the origin letter: the letter of the new tile word at the new offset is
the letter of the old tile word at the old offset. -/
lemma up_letter {n : ℕ} {r : Rec} (a : Role) (h : Valid n r) :
    (Wty (up a r).1).getD (up a r).2 false = (Wty r.1).getD r.2 false := by
  obtain ⟨y, o⟩ := r
  have hne := h.ne_nil
  obtain ⟨_, ho⟩ := h
  simp only at hne ho
  cases a
  · simp [up, Wty_false hne]
  · simp only [up, Wty_true hne]
    rw [List.getD_append _ _ _ _ (by simpa [Lty] using ho)]
  · simp only [up, Wty_true (Btyinv_ne_nil hne), Bty_Btyinv]
    rw [List.getD_append_right _ _ _ _ (by simp [Lty])]
    simp [Lty]

open Kol in
/-- **Origin letter.** The letter at offset `o` of the tile word of `enc c₀ ρ = (y, o)` is `c₀`. -/
theorem enc_letter (c : Bool) (ρ : List Role) :
    (Wty (enc c ρ).1).getD (enc c ρ).2 false = c := by
  induction ρ using List.reverseRecOn with
  | nil => simp [enc, upMany, Wty, W, Wf]
  | append_singleton ρ a ih =>
    have hv := valid_enc c ρ
    have := up_letter a hv
    simp only [enc, upMany_snoc] at ih this ⊢
    rw [this]; exact ih

open Kol in
/-- The top letter of the key is the letter of the last digit: `1` for `S`, `2` for `F` and `Z`. -/
theorem enc_top (c : Bool) (ρ : List Role) (a : Role) :
    (enc c (ρ ++ [a])).1.head? = some (decide (a ≠ Role.S)) := by
  simp only [enc, upMany_snoc]
  cases a <;> simp [up]

open Kol in
/-- `2^{n+1}` tile types of depth `n`. -/
theorem card_keysF (n : ℕ) : (keysF n).card = 2 ^ (n + 1) := by
  rw [keysF, List.toFinset_card_of_nodup (nodup_allLists _)]
  induction n + 1 with
  | zero => rfl
  | succ m ih => simp [allLists, ih, pow_succ]; ring

open Kol in
/-- **Lemma 1.6, law of `T_n`.** Under the uniform law on depth-`n` digit strings
(`pairsF n`, `2·3ⁿ` of them), `P(T_n = t) = L_t / (2·3ⁿ)`. -/
theorem prob_type (n : ℕ) (t : List Bool) (ht : t.length = n + 1) :
    (((pairsF n).filter fun p => (enc p.1 p.2).1 ∈ ({t} : Finset (List Bool))).card : ℚ) /
      (pairsF n).card = Lty t / (2 * 3 ^ n) := by
  rw [card_enc_mem n {t} (by simpa using ht), card_pairsF, Finset.sum_singleton]
  push_cast; rfl

/-! ### Corollary 2.4 (no LFF ⇒ no FF after a locked level) -/

/-- Lemma 2.3 as a hypothesis on a level sequence (`true` = locked): `L F F` never occurs. -/
def NoLFF (f : ℕ → Bool) : Prop := ∀ j, f j = true → f (j + 1) = true ∨ f (j + 2) = true

/-- After a locked level `ℓ`, no two consecutive levels are free. -/
lemma noFF_after {f : ℕ → Bool} (hf : NoLFF f) {ℓ : ℕ} (hl : f ℓ = true) (n : ℕ) :
    f (ℓ + n) = true ∨ f (ℓ + n + 1) = true := by
  induction n with
  | zero => left; simpa using hl
  | succ n ih =>
    by_cases h1 : f (ℓ + n + 1) = true
    · left; simpa [← add_assoc] using h1
    · have h0 : f (ℓ + n) = true := ih.resolve_right h1
      rcases hf _ h0 with h | h
      · exact absurd h h1
      · right; simpa [add_assoc] using h

/-- Number of free levels among `ℓ+1, …, ℓ+m`. -/
def freeCount (f : ℕ → Bool) (ℓ m : ℕ) : ℕ :=
  ((Finset.range m).filter fun i => f (ℓ + i + 1) = false).card

/-- **Corollary 2.4.** If level `ℓ` is locked then at most `⌈m/2⌉` of the next `m` levels are free. -/
theorem cor_2_4 {f : ℕ → Bool} (hf : NoLFF f) {ℓ : ℕ} (hl : f ℓ = true) (m : ℕ) :
    freeCount f ℓ m ≤ (m + 1) / 2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp [freeCount]
    | 1, _ =>
      simp only [freeCount]
      exact (Finset.card_filter_le _ _).trans (by simp)
    | m + 2, ih =>
      have h := ih m (by omega)
      have hp := noFF_after hf hl (m + 1)
      have e : freeCount f ℓ (m + 2) ≤ freeCount f ℓ m + 1 := by
        simp only [freeCount, Finset.card_filter, Finset.sum_range_succ]
        have : (if f (ℓ + m + 1) = false then 1 else 0) + (if f (ℓ + (m + 1) + 1) = false then 1 else 0)
            ≤ 1 := by
          rcases hp with hp | hp
          · rw [show ℓ + m + 1 = ℓ + (m + 1) by ring]
            simp only [hp, Bool.true_eq_false, ↓reduceIte]; split_ifs <;> simp
          · simp only [hp, Bool.true_eq_false, ↓reduceIte]; split_ifs <;> simp
        omega
      omega

/-- The density form: at least `⌊m/2⌋` of the next `m` levels are locked; and, as used in
Theorem A.1, the number of free levels is at most the number of locked levels plus one. -/
theorem cor_2_4_locked {f : ℕ → Bool} (hf : NoLFF f) {ℓ : ℕ} (hl : f ℓ = true) (m : ℕ) :
    m / 2 ≤ m - freeCount f ℓ m ∧ freeCount f ℓ m ≤ (m - freeCount f ℓ m) + 1 := by
  have := cor_2_4 hf hl m
  have hle : freeCount f ℓ m ≤ m := by
    simpa [freeCount] using Finset.card_filter_le (Finset.range m) _
  omega

/-! ### Theorem A.1 (no atoms): the arithmetic -/

/-- The per-level factor `m·(3/2)/(1+d)`: with `d ≤ 1`, at least `3/2` at locked levels (`m = 2`)
and at least `3/4` at free levels (`m = 1`); with `d ≤ 2/3`, at least `9/5` and `9/10`. -/
theorem atom_factor {d : ℝ} (hd0 : 0 ≤ d) :
    (d ≤ 1 → 3 / 2 ≤ 2 * (3 / 2) / (1 + d) ∧ 3 / 4 ≤ 1 * (3 / 2) / (1 + d)) ∧
    (d ≤ 2 / 3 → 9 / 5 ≤ 2 * (3 / 2) / (1 + d) ∧ 9 / 10 ≤ 1 * (3 / 2) / (1 + d)) := by
  have h1 : 0 < 1 + d := by linarith
  refine ⟨fun hd => ⟨?_, ?_⟩, fun hd => ⟨?_, ?_⟩⟩ <;> rw [le_div_iff₀ h1] <;> nlinarith

/-- `(3/4)^F (3/2)^L ≥ (3/4)(9/8)^L` when `F ≤ L + 1`; similarly `(9/10)^F (9/5)^L ≥ (9/10)(81/50)^L`. -/
theorem atom_growth {F L : ℕ} (h : F ≤ L + 1) :
    (3 / 4 : ℝ) * (9 / 8) ^ L ≤ (3 / 4) ^ F * (3 / 2) ^ L ∧
    (9 / 10 : ℝ) * (81 / 50) ^ L ≤ (9 / 10) ^ F * (9 / 5) ^ L := by
  constructor
  · calc (3 / 4 : ℝ) * (9 / 8) ^ L = (3 / 4) ^ (L + 1) * (3 / 2) ^ L := by
          rw [pow_succ, show (9 / 8 : ℝ) = 3 / 4 * (3 / 2) by norm_num, mul_pow]; ring
      _ ≤ (3 / 4) ^ F * (3 / 2) ^ L :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
            (by positivity)
  · calc (9 / 10 : ℝ) * (81 / 50) ^ L = (9 / 10) ^ (L + 1) * (9 / 5) ^ L := by
          rw [pow_succ, show (81 / 50 : ℝ) = 9 / 10 * (9 / 5) by norm_num, mul_pow]; ring
      _ ≤ (9 / 10) ^ F * (9 / 5) ^ L :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
            (by positivity)

/-- `(9/8)^L` is unbounded, so the atom masses would exceed `1`. -/
theorem atom_unbounded (w : ℝ) (hw : 0 < w) : ∃ L : ℕ, 1 < (3 / 4) * w * (9 / 8 : ℝ) ^ L := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (1 / ((3 / 4) * w)) (by norm_num : (1 : ℝ) < 9 / 8)
  refine ⟨L, ?_⟩
  have hpos : 0 < (3 / 4) * w := by positivity
  rw [div_lt_iff₀ hpos] at hL
  linarith

/-! ### Theorem A.2 (v), Theorem B (6) and Remark: the entropy arithmetic -/

/-- `H(A_n) = 1 + n log₂ 3` minus `2n/3 + n(1−p)h₂(2/3)` is `1 + n·p·h₂(2/3)`. -/
theorem thmA_v (n p : ℝ) :
    (1 + n * logb 2 3) - (2 / 3 * n + n * ((1 - p) * h2 (2 / 3))) = 1 + n * (p * h2 (2 / 3)) := by
  rw [h2_two_thirds]; ring

/-- `h₂ ≤ 1` (so `h_back ≤ p`). -/
theorem h2_le_one (t : ℝ) : h2 t ≤ 1 := by
  rw [h2, div_le_one (log_pos (by norm_num))]; exact binEntropy_le_log_two

/-- On `[4/9, 5/9]`, `h₂ ≥ h₂(4/9)`; hence for a letter-2 density `d ∈ [1/3, 2/3]`,
`h₂((1+d)/3) ≥ h₂(4/9)` (Theorem B (6)). -/
theorem h2_ge_four_ninths {d : ℝ} (h1 : 1 / 3 ≤ d) (h2' : d ≤ 2 / 3) :
    h2 (4 / 9) ≤ h2 ((1 + d) / 3) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  unfold h2
  rw [div_le_div_iff_of_pos_right hl]
  have mono := binEntropy_strictMonoOn.monotoneOn
  rcases le_or_gt ((1 + d) / 3) 2⁻¹ with hx | hx
  · exact mono ⟨by norm_num, by norm_num⟩ ⟨by linarith, hx⟩ (by linarith)
  · rw [← binEntropy_one_sub ((1 + d) / 3)]
    exact mono ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-! ### Theorem B (6): letter frequencies in words with runs of length at most 2 -/

/-- No three equal consecutive letters (every run has length `≤ 2`). -/
def NoTriple : List Bool → Prop
  | a :: b :: c :: w => ¬ (a = b ∧ b = c) ∧ NoTriple (b :: c :: w)
  | _ => True

lemma NoTriple.drop3 {a b c : Bool} {w : List Bool} (h : NoTriple (a :: b :: c :: w)) :
    NoTriple w ∧ ¬ (a = b ∧ b = c) := by
  refine ⟨?_, h.1⟩
  match w, h with
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | _ :: _ :: _ :: _, h => exact h.2.2.2

/-- In a word with all runs of length `≤ 2`, each letter occurs at least `⌊|w|/3⌋` times, so every
shift-invariant measure on the smooth subshift has `μ[2] ∈ [1/3, 2/3]` (by taking frequencies). -/
theorem count_ge (x : Bool) (w : List Bool) (h : NoTriple w) : w.length / 3 ≤ w.count x := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    match w, h with
    | [], _ => subst hn; simp
    | [_], _ => subst hn; simp
    | [_, _], _ => subst hn; simp
    | a :: b :: c :: w, h =>
      obtain ⟨hw, habc⟩ := h.drop3
      simp only [List.length_cons] at hn
      have := ih w.length (by omega) w hw rfl
      have hx : 1 ≤ [a, b, c].count x := by
        cases x <;> cases a <;> cases b <;> cases c <;> simp_all
      have e : (a :: b :: c :: w).count x = [a, b, c].count x + w.count x := by
        rw [show a :: b :: c :: w = [a, b, c] ++ w from rfl, List.count_append]
      omega

end Kol.IG

