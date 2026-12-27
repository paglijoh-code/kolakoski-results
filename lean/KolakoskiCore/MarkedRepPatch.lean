/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.MarkedRepThm5
import KolakoskiCore.InformationGap

/-!
# Marked repetitions, (4): forced patches

The forced patch of a cut `c` after `j` expansions is `K[lend c j, rend c j)`. Here
`lend c 0 = rend c 0 = c`, and one expansion maps the patch `[l, r)` to `[P l − 1, P r + 1)`: the
block expands, and one fixed letter is added at each end.
* `forced`: for `2 ≤ m` and `ceq m m'`, the patches of `m` and `m'` are equal words, placed at the
  same offsets from the centres `Pʲm`, `Pʲm'`. So they are fixed by the column alone.
* `gap_bound`: for `m + 8 ≤ m'` the gap between the patches satisfies
  `lend m' j − rend m j ≥ 8 + (D₀ − 8)(4/3)ʲ`, with `D₀ = m' − m`.
* `eq4`: (4) as printed, `D_j − w_j ≥ 8 + (D₀ − 8)(4/3)ʲ`, with `D₀ ≥ 16` (Theorem 2(b)) and
  `D₀ ≥ 10` (Theorem 2(a)), and the table entries `8 + 8(4/3)ʲ` and `8 + 2(4/3)ʲ`.
-/

namespace Kol
namespace MR

open List Kol.RO Kol.FC

/-- The upper count in §1 needs the exclusion of 222.
Here false denotes 1 and true denotes 2. -/
theorem only_no111_fails :
    ∃ w : List Bool, ¬ [false, false, false] <:+: w ∧
      w.length - w.length / 3 < w.count true := by
  refine ⟨[true, true, true], ?_⟩
  decide

/-- Both count bounds and (1) for the actual smooth-word hypothesis.
The last two bounds are written after clearing denominators. -/
theorem smooth_bounds (w : List Bool) (h : IG.NoTriple w) :
    w.length / 3 ≤ w.count true ∧ w.count true ≤ w.length - w.length / 3 ∧
    w.length + w.length / 3 ≤ valsum w ∧ valsum w ≤ 2 * w.length - w.length / 3 ∧
    4 * w.length ≤ 3 * valsum w + 2 ∧ 3 * valsum w ≤ 5 * w.length + 2 := by
  have counts := List.count_true_add_count_false w
  have vs :
      valsum w = w.length + w.count true := by
    clear h counts
    induction w with
    | nil => simp [valsum]
    | cons a w ih =>
      rw [valsum_cons, ih]
      cases a <;> simp [val] <;> omega
  have := IG.count_ge true w h
  have := IG.count_ge false w h
  omega

/-- Rule (5), for a word in any row. Only the first three lengths are
needed. Zero-based evens are the note's one-based odd positions. -/
theorem rule5 (w : List Bool) (b c : Bool) (h : w.length % 2 = 0)
    (h1 : (E b w).length % 2 = 0) (h2 : (E c (E b w)).length % 2 = 0) :
    (evens w).count true % 2 = w.length / 2 % 2 ∧
    (odds w).count true % 2 = w.length / 2 % 2 := by
  rw [length_E_mod] at h1 h2
  rw [ones_E_mod b w h1] at h2
  obtain ⟨hs, hl⟩ := evens_odds_sum w
  have he := length_evens w
  have ha := List.count_true_add_count_false (evens w)
  have hb := List.count_true_add_count_false (odds w)
  unfold ones at hs h1 h2
  omega

theorem rule5_K {m n : ℕ} (hm : m ≤ n) (hc : ceq m n) :
    (evens (seg m n)).count true % 2 = (seg m n).length / 2 % 2 ∧
    (odds (seg m n)).count true % 2 = (seg m n).length / 2 % 2 := by
  have he := (loop_iff 3 hm).mp (ceq_col hc 3)
  apply rule5 (seg m n) m.bodd (P m).bodd (he 0 (by decide))
  · rw [E_seg hm]
    exact he 1 (by decide)
  · rw [E_seg hm, E_seg (P_mono hm)]
    exact he 2 (by decide)

/-- Left end of the forced patch. -/
def lend (c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => P (lend c j) - 1

/-- Right end of the forced patch. -/
def rend (c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => P (rend c j) + 1

lemma xor_inj {a b c d : Bool} (h1 : (a ^^ c) = d) (h2 : (b ^^ c) = d) : a = b := by
  revert h1 h2; cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma P_lt_succ' (y : ℕ) : P y < P (y + 1) := by
  rw [P_succ]; cases k y <;> simp [val]

lemma k_P_pred {x : ℕ} (hx : 1 ≤ x) : k (P x - 1) = (x - 1).bodd := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  have h := seg_run y
  have hlt := P_lt_succ' y
  have e := seg_append (show P y ≤ P (y + 1) - 1 by omega) (show P (y + 1) - 1 ≤ P (y + 1) by omega)
  have e1 : seg (P (y + 1) - 1) (P (y + 1)) = [k (P (y + 1) - 1)] := by
    have := seg_single (P (y + 1) - 1)
    rwa [show P (y + 1) - 1 + 1 = P (y + 1) by omega] at this
  rw [e1, h] at e
  have hm : k (P (y + 1) - 1) ∈ List.replicate (val (k y)) y.bodd := by
    rw [← e]; simp
  simpa using List.eq_of_mem_replicate hm

lemma P_ge_succ {x : ℕ} (hx : 2 ≤ x) : x + 1 ≤ P x := by
  have h2 : P 2 = 3 := by decide
  have := run_grow 2 (x - 2)
  rw [show 2 + (x - 2) = x by omega, h2] at this
  have := P_mono hx
  rw [h2] at this
  omega

/-- Backward transport: equal words ending at cuts with equal columns start at cuts with equal
columns. -/
lemma ceq_back {x y x' y' : ℕ} (hxy : x ≤ y) (hx'y' : x' ≤ y') (hs : seg x y = seg x' y')
    (hc : ceq y y') : ceq x x' := by
  have key : ∀ i, (P^[i] x).bodd = (P^[i] x').bodd ∧
      seg (P^[i] x) (P^[i] y) = seg (P^[i] x') (P^[i] y') := by
    intro i
    induction i with
    | zero =>
      refine ⟨?_, hs⟩
      have hl := congrArg List.length hs
      rw [length_seg, length_seg] at hl
      have a1 := bodd_sub hxy; have a2 := bodd_sub hx'y'
      have h0 : y.bodd = y'.bodd := hc 0
      rw [hl] at a1
      exact xor_inj a1 (a2.trans h0.symm)
    | succ i ih =>
      have hseg : seg (P^[i + 1] x) (P^[i + 1] y) = seg (P^[i + 1] x') (P^[i + 1] y') := by
        simp only [Function.iterate_succ_apply']
        rw [← E_seg (P_iter_mono i hxy),
          ← E_seg (P_iter_mono i hx'y'), ih.1, ih.2]
      refine ⟨?_, hseg⟩
      have hl := congrArg List.length hseg
      rw [length_seg, length_seg] at hl
      have a1 := bodd_sub (P_iter_mono (i + 1) hxy)
      have a2 := bodd_sub (P_iter_mono (i + 1) hx'y')
      have h0 : (P^[i + 1] y).bodd = (P^[i + 1] y').bodd := hc (i + 1)
      rw [hl] at a1
      exact xor_inj a1 (a2.trans h0.symm)
  exact fun i => (key i).1

lemma ceq_P {c c' : ℕ} (h : ceq c c') : ceq (P c) (P c') := by
  intro i
  have := h (i + 1)
  rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at this

lemma ceq_iter {c c' : ℕ} (h : ceq c c') (j : ℕ) : ceq (P^[j] c) (P^[j] c') := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ceq_P ih

/-- The invariant of the forced patches. -/
def PatchInv (m m' j : ℕ) : Prop :=
  2 ≤ lend m j ∧ 2 ≤ lend m' j ∧ lend m j ≤ P^[j] m ∧ lend m' j ≤ P^[j] m' ∧
  P^[j] m ≤ rend m j ∧ P^[j] m' ≤ rend m' j ∧
  seg (lend m j) (P^[j] m) = seg (lend m' j) (P^[j] m') ∧
  seg (P^[j] m) (rend m j) = seg (P^[j] m') (rend m' j)

lemma patchInv_succ {m m' j : ℕ} (hc : ceq m m') (h : PatchInv m m' j) : PatchInv m m' (j + 1) := by
  obtain ⟨l2, l2', lc, lc', cr, cr', sl, sr⟩ := h
  have hcc : ceq (P^[j] m) (P^[j] m') := ceq_iter hc j
  have hll : ceq (lend m j) (lend m' j) := ceq_back lc lc' sl hcc
  have hrr : ceq (rend m j) (rend m' j) := by
    have hl := congrArg List.length sr
    rw [length_seg, length_seg] at hl
    have := ceq_transport (m := (P^[j] m)) (m' := (P^[j] m')) (w := (rend m j) - (P^[j] m))
      (by rw [show (P^[j] m) + ((rend m j) - (P^[j] m)) = (rend m j) by omega,
            show (P^[j] m') + ((rend m j) - (P^[j] m)) = (rend m' j) by omega]; exact sr)
      hcc (i := (rend m j) - (P^[j] m)) le_rfl
    rwa [show (P^[j] m) + ((rend m j) - (P^[j] m)) = (rend m j) by omega,
      show (P^[j] m') + ((rend m j) - (P^[j] m)) = (rend m' j) by omega] at this
  have Pl := P_ge_succ l2; have Pl' := P_ge_succ l2'
  have Plc := P_mono lc; have Plc' := P_mono lc'
  have Pcr := P_mono cr; have Pcr' := P_mono cr'
  simp only [PatchInv, lend, rend, Function.iterate_succ_apply']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 6
  all_goals try omega
  · rw [seg_cons (show P (lend m j) - 1 < P (P^[j] m) by omega),
      seg_cons (show P (lend m' j) - 1 < P (P^[j] m') by omega),
      show P (lend m j) - 1 + 1 = P (lend m j) by omega,
      show P (lend m' j) - 1 + 1 = P (lend m' j) by omega,
      k_P_pred (by omega), k_P_pred (by omega), ← E_seg lc, ← E_seg lc', sl]
    have h0 : (lend m j).bodd = (lend m' j).bodd := hll 0
    have h1 : ((lend m j) - 1).bodd = ((lend m' j) - 1).bodd := by
      have a := bodd_sub (show 1 ≤ (lend m j) by omega)
      have b := bodd_sub (show 1 ≤ (lend m' j) by omega)
      rw [← h0] at b
      rw [Bool.xor_comm] at a b
      exact xor_inj a b
    rw [h0, h1]
  · rw [← seg_append (P_mono cr) (show P (rend m j) ≤ P (rend m j) + 1 by omega),
      ← seg_append (P_mono cr') (show P (rend m' j) ≤ P (rend m' j) + 1 by omega), seg_single,
      seg_single, k_P, k_P,
      ← E_seg cr, ← E_seg cr', sr, show (P^[j] m).bodd = (P^[j] m').bodd from hcc 0]
    have := hrr 0
    simp only [Function.iterate_zero, id] at this
    rw [this]

lemma patchInv_all {m m' : ℕ} (hm : 2 ≤ m) (hc : ceq m m') (hm' : 2 ≤ m') :
    ∀ j, PatchInv m m' j := by
  intro j
  induction j with
  | zero => exact ⟨hm, hm', le_rfl, le_rfl, le_rfl, le_rfl, by simp [lend, seg_self],
      by simp [rend, seg_self]⟩
  | succ j ih => exact patchInv_succ hc ih

/-- **Forced patches.** For `2 ≤ m` and `ceq m m'`, after `j` expansions the patches around
`Pʲm` and `Pʲm'` are the same word, at the same offsets from the centres. -/
theorem forced {m m' : ℕ} (hm : 2 ≤ m) (hm' : 2 ≤ m') (hc : ceq m m') (j : ℕ) :
    P^[j] m - lend m j = P^[j] m' - lend m' j ∧ rend m j - P^[j] m = rend m' j - P^[j] m' ∧
    seg (lend m j) (rend m j) = seg (lend m' j) (rend m' j) := by
  obtain ⟨-, -, lc, lc', cr, cr', sl, sr⟩ := patchInv_all hm hc hm' j
  have h1 := congrArg List.length sl; have h2 := congrArg List.length sr
  rw [length_seg, length_seg] at h1 h2
  refine ⟨h1, h2, ?_⟩
  rw [← seg_append lc cr, ← seg_append lc' cr', sl, sr]

/-- **The gap between the patches.** -/
theorem gap_bound {m m' : ℕ} (h8 : m + 8 ≤ m') (j : ℕ) :
    rend m j + 8 ≤ lend m' j ∧
    (8 : ℝ) + ((m' - m : ℕ) - 8 : ℝ) * (4 / 3) ^ j ≤ (lend m' j : ℝ) - rend m j := by
  induction j with
  | zero =>
    refine ⟨by simp [lend, rend]; omega, ?_⟩
    simp only [lend, rend, pow_zero, mul_one]
    rw [Nat.cast_sub (by omega)]; ring_nf; rfl
  | succ j ih =>
    obtain ⟨hle, hreal⟩ := ih
    obtain ⟨a, ha⟩ : ∃ a, a = lend m' j - rend m j := ⟨_, rfl⟩
    have g := run_grow (rend m j) a
    rw [show rend m j + a = lend m' j by omega] at g
    have hP := P_mono (show rend m j ≤ lend m' j by omega)
    have hPr : 1 ≤ P (lend m' j) := le_trans (by omega) (le_P (lend m' j))
    have key : P (rend m j) + 1 + 8 ≤ P (lend m' j) - 1 := by
      have : 8 ≤ a := by omega
      have : 2 ≤ a / 3 := by omega
      omega
    refine ⟨by simp only [lend, rend]; omega, ?_⟩
    simp only [lend, rend]
    have ha' : (a : ℝ) = (lend m' j : ℝ) - rend m j := by
      rw [ha, Nat.cast_sub (by omega)]
    have hfl : (a : ℝ) - 2 ≤ 3 * ((a / 3 : ℕ) : ℝ) := by
      have : a - 2 ≤ 3 * (a / 3) := by omega
      have : ((a - 2 : ℕ) : ℝ) ≤ 3 * ((a / 3 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
    have hg : ((a + a / 3 : ℕ) : ℝ) ≤ (P (lend m' j) : ℝ) - P (rend m j) := by
      rw [← Nat.cast_sub hP]; exact_mod_cast g
    push_cast at hg
    rw [Nat.cast_sub hPr]
    push_cast
    rw [pow_succ]
    nlinarith [hreal, hg, hfl, ha']

/-- **(4).** For cuts `m < m'` with equal columns, `D₀ = m' − m ≥ 16`, and after `j` expansions
`D_j − w_j ≥ 8 + (D₀ − 8)(4/3)ʲ ≥ 8 + 8(4/3)ʲ`, where `D_j = Pʲm' − Pʲm` and `w_j` is the common
length of the forced patches. -/
theorem eq4 {m m' : ℕ} (hm : 2 ≤ m) (hlt : m < m') (hc : ceq m m') (j : ℕ) :
    16 ≤ m' - m ∧
    (rend m j - lend m j = rend m' j - lend m' j) ∧
    (8 : ℝ) + ((m' - m : ℕ) - 8 : ℝ) * (4 / 3) ^ j ≤
      ((P^[j] m' - P^[j] m : ℕ) : ℝ) - (rend m j - lend m j : ℕ) ∧
    (8 : ℝ) + 8 * (4 / 3) ^ j ≤ ((P^[j] m' - P^[j] m : ℕ) : ℝ) - (rend m j - lend m j : ℕ) := by
  have h16 := thm2 hlt hc
  obtain ⟨e1, e2, -⟩ := forced hm (by omega) hc j
  obtain ⟨-, -, lc, lc', cr, cr', -, -⟩ := patchInv_all hm hc (by omega) j
  obtain ⟨hle, hg⟩ := gap_bound (show m + 8 ≤ m' by omega) j
  have hDw : ((P^[j] m' - P^[j] m : ℕ) : ℝ) - (rend m j - lend m j : ℕ) =
      (lend m' j : ℝ) - rend m j := by
    rw [Nat.cast_sub (P_iter_mono j hlt.le), Nat.cast_sub (lc.trans cr)]
    have : (P^[j] m' : ℝ) - lend m' j = (P^[j] m : ℝ) - lend m j := by
      rw [← Nat.cast_sub lc, ← Nat.cast_sub lc', e1]
    linarith
  refine ⟨by omega, by omega, by rw [hDw]; exact hg, ?_⟩
  rw [hDw]
  have : (8 : ℝ) ≤ ((m' - m : ℕ) : ℝ) - 8 := by
    have : (16 : ℝ) ≤ ((m' - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 16 ≤ m' - m)
    linarith
  have hp : (0 : ℝ) ≤ (4 / 3) ^ j := by positivity
  nlinarith

/-- (4) with the hand constant: from Theorem 2(a) alone, `D_j − w_j ≥ 8 + 2(4/3)ʲ`. -/
theorem eq4_hand {m m' : ℕ} (hm : 2 ≤ m) (hlt : m < m') (hc : ceq m m') (j : ℕ) :
    (8 : ℝ) + 2 * (4 / 3) ^ j ≤ ((P^[j] m' - P^[j] m : ℕ) : ℝ) - (rend m j - lend m j : ℕ) := by
  have h10 := thm2a hlt hc
  obtain ⟨-, -, h, -⟩ := eq4 hm hlt hc j
  refine le_trans ?_ h
  have : (2 : ℝ) ≤ ((m' - m : ℕ) : ℝ) - 8 := by
    have : (10 : ℝ) ≤ ((m' - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 10 ≤ m' - m)
    linarith
  have hp : (0 : ℝ) ≤ (4 / 3) ^ j := by positivity
  nlinarith


/-- At the origin there is no preceding letter. At cut one the first expansion
reaches the origin on the left. Trim the second patch to exactly the same
available left context. Its left endpoint can only move to the right. -/
lemma clipped_halves {m m' : ℕ} (hlt : m < m') (hc : ceq m m') (j : ℕ) :
    ∃ b, lend m' j ≤ b ∧ lend m j ≤ P^[j] m ∧ b ≤ P^[j] m' ∧
      P^[j] m ≤ rend m j ∧ P^[j] m' ≤ rend m' j ∧
      seg (lend m j) (P^[j] m) = seg b (P^[j] m') ∧
      seg (P^[j] m) (rend m j) = seg (P^[j] m') (rend m' j) := by
  induction j with
  | zero => exact ⟨m', le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
      by simp [lend, seg_self], by simp [rend, seg_self]⟩
  | succ j ih =>
    obtain ⟨b, hb, lc, lc', cr, cr', sl, sr⟩ := ih
    have hcc := ceq_iter hc j
    have hll := ceq_back lc lc' sl hcc
    have hrr : ceq (rend m j) (rend m' j) := by
      have hl := congrArg List.length sr
      rw [length_seg, length_seg] at hl
      have := ceq_transport (m := (P^[j] m)) (m' := (P^[j] m')) (w := (rend m j) - (P^[j] m))
        (by rw [show (P^[j] m) + ((rend m j) - (P^[j] m)) = (rend m j) by omega,
              show (P^[j] m') + ((rend m j) - (P^[j] m)) = (rend m' j) by omega]; exact sr)
        hcc (i := (rend m j) - (P^[j] m)) le_rfl
      rwa [show (P^[j] m) + ((rend m j) - (P^[j] m)) = (rend m j) by omega,
        show (P^[j] m') + ((rend m j) - (P^[j] m)) = (rend m' j) by omega] at this

    have h16 := thm2 hlt hc
    have lb := (patchInv_all (m := m') (m' := m') (by omega) (fun _ => rfl) (by omega) j).1
    have pb := P_mono hb
    have pl := P_mono lc
    have pl' := P_mono lc'
    have pr := P_mono cr
    have pr' := P_mono cr'
    have left : ∃ a, P (lend m' j) - 1 ≤ a ∧ a ≤ P (P^[j] m') ∧
        seg (P (lend m j) - 1) (P (P^[j] m)) = seg a (P (P^[j] m')) := by
      by_cases z : lend m j = 0
      · refine ⟨P b, by omega, pl', ?_⟩
        have hz : P (lend m j) - 1 = P (lend m j) := by rw [z]; decide
        rw [hz, ← E_seg lc, ← E_seg lc', sl, show (lend m j).bodd = b.bodd from hll 0]
      · have hl := le_P (lend m j)
        have hr := le_P b
        refine ⟨P b - 1, by omega, by omega, ?_⟩
        rw [seg_cons (show P (lend m j) - 1 < P (P^[j] m) by omega),
            seg_cons (show P (b) - 1 < P (P^[j] m') by omega),
            show P (lend m j) - 1 + 1 = P (lend m j) by omega,
            show P (b) - 1 + 1 = P (b) by omega,
            k_P_pred (by omega), k_P_pred (by omega), ← E_seg lc, ← E_seg lc', sl]
        have h0 : (lend m j).bodd = (b).bodd := hll 0
        have h1 : ((lend m j) - 1).bodd = ((b) - 1).bodd := by
          have a := bodd_sub (show 1 ≤ (lend m j) by omega)
          have b := bodd_sub (show 1 ≤ (b) by omega)
          rw [← h0] at b
          rw [Bool.xor_comm] at a b
          exact xor_inj a b
        rw [h0, h1]
    obtain ⟨a, ha, ha', hs⟩ := left
    simp only [Function.iterate_succ_apply', lend, rend]
    refine ⟨a, ha, by omega, ha', by omega, by omega, hs, ?_⟩
    rw [← seg_append (P_mono cr) (show P (rend m j) ≤ P (rend m j) + 1 by omega),
        ← seg_append (P_mono cr') (show P (rend m' j) ≤ P (rend m' j) + 1 by omega), seg_single,
        seg_single, k_P, k_P,
        ← E_seg cr, ← E_seg cr', sr, show (P^[j] m).bodd = (P^[j] m').bodd from hcc 0]
    have := hrr 0
    simp only [Function.iterate_zero, id] at this
    rw [this]


/-- Equation (4) on all of K. The left patch has its actual one-sided
width. The matching patch at the second cut has that same width and
offset, and equal columns at the left endpoints. -/
theorem eq4_all {m m' : ℕ} (hlt : m < m') (hc : ceq m m') (j : ℕ) :
    16 ≤ m' - m ∧
    (∃ b, lend m' j ≤ b ∧ b ≤ P^[j] m' ∧ ceq (lend m j) b ∧
      P^[j] m - lend m j = P^[j] m' - b ∧
      rend m j - lend m j = rend m' j - b ∧
      seg (lend m j) (rend m j) = seg b (rend m' j)) ∧
    (8 : ℝ) + ((m' - m : ℕ) - 8 : ℝ) * (4 / 3) ^ j ≤
      ((P^[j] m' - P^[j] m : ℕ) : ℝ) - (rend m j - lend m j : ℕ) := by
  have h16 := thm2 hlt hc
  obtain ⟨b, hb, lc, lc', cr, cr', sl, sr⟩ := clipped_halves hlt hc j
  have hl := congrArg List.length sl
  have hr := congrArg List.length sr
  rw [length_seg, length_seg] at hl hr
  refine ⟨by omega, ⟨b, hb, lc', ceq_back lc lc' sl (ceq_iter hc j), hl, by omega, ?_⟩, ?_⟩
  · rw [← seg_append lc cr, ← seg_append lc' cr', sl, sr]
  · have hg := (gap_bound (show m + 8 ≤ m' by omega) j).2
    rw [Nat.cast_sub (P_iter_mono j hlt.le), Nat.cast_sub (lc.trans cr)]
    have he : (P^[j] m : ℝ) - lend m j = (P^[j] m' : ℝ) - b := by
      rw [← Nat.cast_sub lc, ← Nat.cast_sub lc', hl]
    have hle : (lend m' j : ℝ) ≤ b := by exact_mod_cast hb
    linarith

end MR
end Kol

#print axioms Kol.MR.eq4_all
#print axioms Kol.MR.smooth_bounds
#print axioms Kol.MR.only_no111_fails
#print axioms Kol.MR.rule5
#print axioms Kol.MR.rule5_K
