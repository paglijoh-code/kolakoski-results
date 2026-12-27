/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.Kseq
import KolakoskiCore.NoAffineTrend

/-!
# no-affine-trend, Step 4: the window substitution is well defined

Windows of length `L` of `K` are `win L a = K(a, a+L] = seg a (a + L)` (with `k x = K_{x+1}`).
Step 3 of the note gives: every length-`L` window occurs only at cuts of one parity. Under that
hypothesis (`OnePhase L`), the window at `a` has the children `win L (P a + i)`, `i < k_{a+1}`,
and these depend only on the window, not on `a` (`children_eq`). So `tau L` below is a
well-defined substitution on windows with `tau L (win L a) = children L a` for every `a`
(`tau_win`), with `|tau L (win L a)| = val (k a) = P (a+1) - P a` (`length_tau_win`), and
the first letter of each window is the letter of `K` at its position (`head_win`).
-/

namespace Kol.NAT

open List Kol

/-- The window of length `L` at cut `a`: `K(a, a+L]`. -/
def win (L a : ℕ) : List Bool := seg a (a + L)

/-- Step 3's conclusion: equal windows occur only at cuts of equal parity. -/
def OnePhase (L : ℕ) : Prop := ∀ a a', win L a = win L a' → a.bodd = a'.bodd

/-- The children of the window at `a`: the windows at `P a, …, P (a+1) - 1`. -/
def children (L a : ℕ) : List (List Bool) := (range (val (k a))).map fun i => win L (P a + i)

lemma P_sub_seg {a b : ℕ} (h : a ≤ b) : P b = P a + valsum (seg a b) := by
  rw [P, P, ← pre_append_seg h, valsum_append]

lemma seg_sub {x x' y' y : ℕ} (h1 : x ≤ x') (_h2 : x' ≤ y') (h3 : y' ≤ y) :
    seg x' y' = ((seg x y).drop (x' - x)).take (y' - x') := by
  simp only [seg, drop_drop]
  rw [Nat.add_sub_cancel' h1, ← drop_take, pre_take h3]

lemma head_win {L : ℕ} (hL : 0 < L) (a : ℕ) : (win L a).head? = some (k a) := by
  rw [win, seg_cons (by omega)]; rfl

lemma valsum_win {L : ℕ} (hL : 0 < L) (a : ℕ) : L + val (k a) - 1 ≤ valsum (win L a) := by
  rw [win, seg_cons (by omega), show k a :: seg (a + 1) (a + L) = [k a] ++ seg (a + 1) (a + L)
    from rfl, valsum_append]
  have := length_le_valsum (seg (a + 1) (a + L))
  rw [length_seg] at this
  simp only [valsum, map_cons, map_nil, sum_cons, sum_nil] at *
  omega

/-- **Step 4.** Under Step 3's conclusion, the children of a window depend only on the window. -/
theorem children_eq {L : ℕ} (hL : 0 < L) (h3 : OnePhase L) {a a' : ℕ}
    (hw : win L a = win L a') : children L a = children L a' := by
  have hk : k a = k a' := by
    have h1 := head_win hL a; rw [hw, head_win hL a'] at h1; exact (Option.some.inj h1).symm
  have hb := h3 a a' hw
  have he : seg (P a) (P (a + L)) = seg (P a') (P (a' + L)) := by
    rw [← E_seg (by omega), ← E_seg (by omega), hb]; exact congrArg _ hw
  have hl : P (a + L) = P a + valsum (win L a) := P_sub_seg (by omega)
  have hl' : P (a' + L) = P a' + valsum (win L a') := P_sub_seg (by omega)
  have hv := valsum_win hL a
  unfold children
  rw [hk]
  refine map_congr_left fun i hi => ?_
  rw [mem_range] at hi
  have hi' : i + L ≤ valsum (win L a) := by
    rw [← hk] at hi; have := val_pos (k a); omega
  have hs : win L (P a + i) = ((seg (P a) (P (a + L))).drop i).take L := by
    rw [win, seg_sub (y := P (a + L)) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      (by rw [hl]; omega)]; simp
  have hs' : win L (P a' + i) = ((seg (P a') (P (a' + L))).drop i).take L := by
    rw [win, seg_sub (y := P (a' + L)) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      (by rw [hl', ← hw]; omega)]
    simp
  rw [hs, hs', he]

lemma seg_bound {β C : ℝ}
    (hP : ∀ a b : ℕ, a ≤ b → |(P b : ℝ) - P a - β * ((b : ℝ) - a)| ≤ 2 * C) {x y : ℕ}
    (hxy : x ≤ y) : |(valsum (seg x y) : ℝ) - β * (seg x y).length| ≤ 2 * C := by
  have h1 := P_sub_seg hxy
  have h2 : ((valsum (seg x y) : ℕ) : ℝ) = (P y : ℝ) - P x := by rw [h1]; push_cast; ring
  rw [h2, length_seg, Nat.cast_sub hxy]
  exact hP x y hxy

/-- **Step 3 ⇒ the hypothesis of Step 4.** If `|P b − P a − β(b − a)| ≤ 2C` for all `a ≤ b`
and `L |β − 3/2| > 2C`, then every length-`L` window occurs only at cuts of one parity. -/
theorem onePhase_of_bound {β C : ℝ}
    (hP : ∀ a b : ℕ, a ≤ b → |(P b : ℝ) - P a - β * ((b : ℝ) - a)| ≤ 2 * C) {L : ℕ}
    (hLC : 2 * C < (L : ℝ) * |β - 3 / 2|) : OnePhase L := by
  intro a a' hw
  by_contra hne
  have hb' : a'.bodd = !a.bodd := by cases ha : a.bodd <;> cases ha' : a'.bodd <;> simp_all
  have hLw : (L : ℝ) ≤ valsum (win L a) := by
    have := length_le_valsum (seg a (a + L)); rw [length_seg] at this
    exact_mod_cast (by unfold win; omega : L ≤ valsum (win L a))
  set w := win L a with hwdef
  have e1 : E a.bodd w = seg (P a) (P (a + L)) := E_seg (by omega)
  have e2 : E (!a.bodd) w = seg (P a') (P (a' + L)) := by rw [hw, ← hb']; exact E_seg (by omega)
  have l1 := length_E a.bodd w
  have l2 := length_E (!a.bodd) w
  have b1 := seg_bound hP (P_mono (Nat.le_add_right a L))
  have b2 := seg_bound hP (P_mono (Nat.le_add_right a' L))
  rw [← e1, l1] at b1
  rw [← e2, l2] at b2
  exact one_phase a.bodd w (lt_of_lt_of_le hLC
    (mul_le_mul_of_nonneg_right hLw (abs_nonneg _))) ⟨b1, b2⟩

open Classical in
/-- The window substitution: a window that occurs in `K` maps to the children of any of its
occurrences (well defined by `children_eq`); other words map to `[]`. -/
noncomputable def tau (L : ℕ) (w : List Bool) : List (List Bool) :=
  if h : ∃ a, win L a = w then children L h.choose else []

/-- `tau` on the window at `a` is the list of windows at `P a, …, P (a+1) - 1`. -/
theorem tau_win {L : ℕ} (hL : 0 < L) (h3 : OnePhase L) (a : ℕ) :
    tau L (win L a) = children L a := by
  have h : ∃ a', win L a' = win L a := ⟨a, rfl⟩
  unfold tau
  split
  · next h' => exact children_eq hL h3 h'.choose_spec
  · next h' => exact absurd h h'

/-- The substitution is non-erasing with one or two children: `|tau (win a)| = k_{a+1} =
P (a+1) - P a`, the projected letter of the window. -/
theorem length_tau_win {L : ℕ} (hL : 0 < L) (h3 : OnePhase L) (a : ℕ) :
    (tau L (win L a)).length = val (k a) ∧ val (k a) = P (a + 1) - P a := by
  rw [tau_win hL h3, children, length_map, length_range, P_succ]; omega

/-- The windows of `K` form a fixed point of `tau`: the children of the windows at
`0, 1, …, x - 1`, concatenated, are the windows at `0, 1, …, P x - 1`. -/
theorem tau_fixed {L : ℕ} (hL : 0 < L) (h3 : OnePhase L) (x : ℕ) :
    ((range x).map fun a => tau L (win L a)).flatten = (range (P x)).map (win L) := by
  induction x with
  | zero => simp [P_zero]
  | succ x ih =>
    rw [range_succ, map_append, flatten_append, ih, P_succ, range_add, map_append]
    simp [tau_win hL h3, children, Function.comp_def]

end Kol.NAT
