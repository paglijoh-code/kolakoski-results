/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.RangeF4

/-!
# The finite core of the switch-rate route

Headline results: `sum_lw`, `L_flip`, `e_flip` (item 1); `N_values`, `N_growth`, `N_lower`,
`N_ratio` (item 2); `var_identity` (item 3); `internal_le`, `crossing_le`, `switch_cost`
(item 4); `prefix_bound` (item 5).

It is used for Theorem B (`KeanePsi.lean`) and for `results/measures/keane-criteria`, §3.

Conventions (as in `Kseq.lean`): cuts are numbered from `0`, the letter at cut `x` is `k x`
(`true` = 2), `P` is the partial-sum map, `u r = P^r 2`, `row r = [u r, u (r+1))`,
`N r = |row r|`. A depth-`n` key of the cut `x` is `keyK n x = k x :: [P^j x mod 2]_{j<n}`;
its `n`-tile is `[P^n x, P^n (x+1))`, with charge `TD n x = #2 − #1` and length `TL n x`.
The depth-`d` key with `d = n + 1` is `keyK (n+1) x = keyK n x ++ [hb n x]`: its
`(d−1)`-prefix type is `keyK n x` and its hidden last phase is `hb n x = P^n x mod 2`.

Sums over sites of a function of the tile are written as `Σ_tiles length · value`, so
`N_r V_{r,d} = Ent d (r − d) = Σ_{x ∈ row (r−d)} TD² / TL`.
-/

namespace Kol

open List

/-! ### Executable checks (run before the proofs) -/

/-- Charge `#2 − #1` of the `n`-tile with source cut `x`. -/
def TD (n x : ℕ) : ℤ := d (Wty (keyK n x))

/-- Length of the `n`-tile with source cut `x`. -/
def TL (n x : ℕ) : ℕ := Lty (keyK n x)

/-- Squared-mean energy `l·e² = D²/L` of the `n`-tile of `x`. -/
def tQ (n x : ℕ) : ℚ := (TD n x : ℚ) ^ 2 / TL n x

/-- `N_{s+n} · V_{s+n,n}`: total energy of the `n`-tiles with sources in `row s`. -/
def Ent (n s : ℕ) : ℚ := ∑ x ∈ row s, tQ n x

/-- The hidden last phase of the depth-`(n+1)` key of `x`. -/
def hb (n x : ℕ) : Bool := (P^[n] x).bodd

/-- `y` is the next copy, after `x`, of the type `keyK n x` among the cuts of `row s`. -/
def IsNext (s n x y : ℕ) : Prop :=
  x < y ∧ keyK n y = keyK n x ∧ ∀ z ∈ row s, x < z → z < y → keyK n z ≠ keyK n x

instance (s n x y : ℕ) : Decidable (IsNext s n x y) := by unfold IsNext; infer_instance

/-- Switched consecutive-return edges of depth-`n` types in `row s`. -/
def edges (s n : ℕ) : Finset (ℕ × ℕ) :=
  (row s ×ˢ row s).filter fun e => IsNext s n e.1 e.2 ∧ hb n e.1 ≠ hb n e.2

/-- `s_t`: the number of changes of the hidden phase along the copies of `t` in `row s`. -/
def sw (s n : ℕ) (t : List Bool) : ℕ := ((edges s n).filter fun e => keyK n e.1 = t).card

/-- `l_t = L_d(t,0) = L_d(t,1)`. -/
def lw (t : List Bool) : ℕ := valsum (Wty t)

/-- `x_t = e_d(t,0) = −e_d(t,1)`. -/
def xt (t : List Bool) : ℚ := (d (Wty (t ++ [false])) : ℚ) / lw t

/-- The parent (source in the row `k` levels up) of a cut: the greatest `z` with `P^k z ≤ x`. -/
def parent (k x : ℕ) : ℕ := Nat.findGreatest (fun z => P^[k] z ≤ x) x

-- row lengths, including the corrected `N_2 = 2`
#guard (List.range 9).map N = [1, 2, 2, 3, 5, 8, 11, 16, 25]
-- the length sum over typed keys
#guard (List.range 8).all fun n =>
  ((allLists (n + 1)).map lw).sum = 3 ^ (n + 1)
-- last-flip symmetry on all keys of depth ≤ 6
#guard (List.range 6).all fun n => (allLists (n + 1)).all fun t =>
  Lty (t ++ [false]) == Lty (t ++ [true]) &&
  d (Wty (t ++ [false])) == - d (Wty (t ++ [true]))
-- growth and ratio bounds, `r ≤ 14`
#guard (List.range 14).all fun j => 4 * N j ≤ 3 * N (j + 1) + 2
#guard (List.range 15).all fun r => 2 * 4 ^ r ≤ 3 ^ (r + 1) * N r
#guard (List.range 15).all fun r => (List.range (r + 1)).all fun m =>
  4 ^ m * N (r - m) ≤ 3 * 3 ^ m * N r
-- the variance identity and (6), terminal rows `r = q + k + n + 1 ≤ 12`
def lossQ (n k q : ℕ) : ℚ :=
  ∑ x ∈ row (q + k), (TL n x : ℚ) *
    ((TD n x : ℚ) / TL n x - (TD (n + k) (parent k x) : ℚ) / TL (n + k) (parent k x)) ^ 2
#guard (List.range 4).all fun n => (List.range 4).all fun k => (List.range 4).all fun q =>
  lossQ n k q == Ent n (q + k) - Ent (n + k) q
#guard (List.range 4).all fun n => (List.range 4).all fun k => (List.range 4).all fun q =>
  decide (∑ t ∈ (row (q + k)).image (keyK n), (sw (q + k) n t : ℚ) * (lw t * xt t ^ 2)
    ≤ Ent (n + 1) (q + k) - Ent (n + 1 + k) q + 3 ^ (n + 1) * N q)
-- the prefix bound, `r = s + n ≤ 10`
#guard (List.range 4).all fun n => (List.range 6).all fun s =>
  (List.range (N (s + n) + 1)).all fun j =>
    decide ((max ((|d (seg (u (s + n)) (u (s + n) + j))| : ℚ) - 2 ^ n) 0) ^ 2
      ≤ N (s + n) * Ent n s)

/-! ### Item 1: notation, the last-flip symmetry and `Σ l_t = 3^d` -/

lemma keyK_snoc (n x : ℕ) : keyK (n + 1) x = keyK n x ++ [hb n x] := by
  simp [keyK, phs, hb, List.range_succ]

lemma keyK_ne_nil (n x : ℕ) : keyK n x ≠ [] := by simp [keyK]

lemma E_not_map (w : List Bool) : ∀ b : Bool, E (!b) w = (E b w).map (!·) := by
  induction w with
  | nil => intro b; rfl
  | cons a w ih =>
    intro b
    rw [E, E, ih b, List.map_append, List.map_map]
    simp [Function.comp_def]

lemma d_map_not (w : List Bool) : d (w.map (!·)) = - d w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp_all [d] <;> linarith

lemma abs_d_le (w : List Bool) : |d w| ≤ w.length := by
  induction w with
  | nil => simp [d]
  | cons a w ih =>
    have h : d (a :: w) = d w + (if a then 1 else -1) := by
      cases a <;> simp [d] <;> ring
    rw [h]; push_cast [List.length_cons]
    split_ifs <;> exact (abs_add_le _ _).trans (by simp; linarith)

/-- **Item 1, `l_t`.** `L_d(t,0) = L_d(t,1) = l_t`. -/
theorem L_flip {t : List Bool} (ht : t ≠ []) :
    Lty (t ++ [false]) = lw t ∧ Lty (t ++ [true]) = lw t :=
  ⟨Lty_snoc ht false, Lty_snoc ht true⟩

/-- **Item 1, `x_t`.** `#2 − #1` of the two completions are opposite, so `e_d(t,0) = −e_d(t,1)`. -/
theorem d_flip {t : List Bool} (ht : t ≠ []) :
    d (Wty (t ++ [true])) = - d (Wty (t ++ [false])) := by
  rw [Wty_snoc ht, Wty_snoc ht, show true = !false from rfl, E_not_map, d_map_not]

/-- The mean form of item 1: `e_d(t,0) = x_t = −e_d(t,1)`. -/
theorem e_flip {t : List Bool} (ht : t ≠ []) :
    (d (Wty (t ++ [false])) : ℚ) / Lty (t ++ [false]) = xt t ∧
    (d (Wty (t ++ [true])) : ℚ) / Lty (t ++ [true]) = - xt t := by
  rw [(L_flip ht).1, (L_flip ht).2, d_flip ht, xt]; push_cast; exact ⟨rfl, neg_div _ _⟩

lemma count_true_map_not (l : List Bool) : (l.map (!·)).count true = l.count false := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp_all

lemma count_true_false (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp <;> omega

lemma valsum_E_add (w : List Bool) (b : Bool) :
    valsum (E b w) + valsum (E (!b) w) = 3 * valsum w := by
  rw [E_not_map, valsum_eq, valsum_eq, count_true_map_not, List.length_map, length_E]
  have := count_true_false (E b w)
  rw [length_E] at this
  omega

lemma keysF_succ (h : ℕ) :
    keysF (h + 1) = (keysF h).biUnion fun z => {z ++ [false], z ++ [true]} := by
  ext y
  simp only [mem_keysF, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hy
    obtain ⟨z, b, rfl⟩ : ∃ z b, y = z ++ [b] := by
      rcases List.eq_nil_or_concat y with h | ⟨z, b, h⟩
      · subst h; simp at hy
      · exact ⟨z, b, by simpa using h⟩
    refine ⟨z, by simpa using hy, ?_⟩
    cases b <;> simp
  · rintro ⟨z, hz, rfl | rfl⟩ <;> simp [hz]

/-- **Item 1, `Σ_{t'} l_{t'} = 3^d`**, over all typed `(d−1)`-keys `t'` (strings of length `d`). -/
theorem sum_lw (n : ℕ) : ∑ t ∈ keysF n, lw t = 3 ^ (n + 1) := by
  induction n with
  | zero =>
    rw [show keysF 0 = {[false], [true]} by decide]
    decide
  | succ n ih =>
    rw [keysF_succ, Finset.sum_biUnion]
    · rw [pow_succ, ← ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hne : z ≠ [] := by
        intro h; rw [mem_keysF, h] at hz; simp at hz
      rw [Finset.sum_pair (by simp), lw, lw, Wty_snoc hne, Wty_snoc hne, lw]
      have := valsum_E_add (Wty z) false
      simp only [Bool.not_false] at this; omega
    · intro z _ z' _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
      intro y h1 h2
      apply hne
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact (List.append_inj' h rfl).1

/-! ### Item 2: row lengths -/

/-- **Item 2.** `N = 1, 2, 2, 3, 5, 8, 11, 16, 25`. -/
theorem N_values : N 0 = 1 ∧ N 1 = 2 ∧ N 2 = 2 ∧ N 3 = 3 ∧ N 4 = 5 ∧ N 5 = 8 ∧
    N 6 = 11 ∧ N 7 = 16 ∧ N 8 = 25 := by decide

/-- **Item 2.** `N_{j+1} ≥ (4/3) N_j − 2/3`, by no triples. -/
theorem N_growth (j : ℕ) : 4 * N j ≤ 3 * N (j + 1) + 2 := by
  have h := P_growth (u_lt_succ j).le
  rw [← u_succ, ← u_succ] at h
  simpa [N] using h

lemma N_iter (s m : ℕ) : 4 ^ m * ((N s : ℤ) - 2) ≤ 3 ^ m * ((N (s + m) : ℤ) - 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := N_growth (s + m)
    have h' : (4 : ℤ) * ((N (s + m) : ℤ) - 2) ≤ 3 * ((N (s + m + 1) : ℤ) - 2) := by
      have h2 : (4 : ℤ) * N (s + m) ≤ 3 * N (s + m + 1) + 2 := by exact_mod_cast h
      linarith
    rw [pow_succ, pow_succ, ← add_assoc]
    calc 4 ^ m * 4 * ((N s : ℤ) - 2) = 4 * (4 ^ m * ((N s : ℤ) - 2)) := by ring
      _ ≤ 4 * (3 ^ m * ((N (s + m) : ℤ) - 2)) := by linarith
      _ = 3 ^ m * (4 * ((N (s + m) : ℤ) - 2)) := by ring
      _ ≤ 3 ^ m * (3 * ((N (s + m + 1) : ℤ) - 2)) := by gcongr
      _ = 3 ^ m * 3 * ((N (s + m + 1) : ℤ) - 2) := by ring

/-- **Item 2.** `N_r ≥ (2/3)(4/3)^r` for every `r` (proved from `N_8 = 25` for `r ≥ 8`,
checked directly below). -/
theorem N_lower (r : ℕ) : 2 * 4 ^ r ≤ 3 ^ (r + 1) * N r := by
  rcases Nat.lt_or_ge r 8 with hr | hr
  · interval_cases r <;> decide
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
    have h := N_iter 8 m
    rw [N_values.2.2.2.2.2.2.2.2] at h
    have h3 : (0 : ℤ) ≤ 3 ^ m * 2 := by positivity
    have key : (2 : ℤ) * 4 ^ (8 + m) ≤ 3 ^ (8 + m + 1) * N (8 + m) := by
      have e1 : (2 : ℤ) * 4 ^ (8 + m) = 131072 * 4 ^ m := by ring
      have e2 : (3 : ℤ) ^ (8 + m + 1) * N (8 + m) = 19683 * (3 ^ m * N (8 + m)) := by ring
      rw [e1, e2]
      have : (0 : ℤ) ≤ 4 ^ m := by positivity
      push_cast at h
      nlinarith
    exact_mod_cast key

/-- **Item 2.** `N_{r−m} / N_r ≤ 3 (3/4)^m` for all `0 ≤ m ≤ r`. -/
theorem N_ratio (s m : ℕ) : 4 ^ m * N s ≤ 3 * 3 ^ m * N (s + m) := by
  rcases Nat.lt_or_ge (N s) 3 with hs | hs
  · have hl := N_lower (s + m)
    have h4 : 4 ^ m * 3 ^ s ≤ 4 ^ (s + m) := by
      rw [pow_add 4 s m, mul_comm]; gcongr; norm_num
    have : 3 ^ s * (2 * 4 ^ m) ≤ 3 ^ s * (3 * 3 ^ m * N (s + m)) := by
      calc 3 ^ s * (2 * 4 ^ m) = 2 * (4 ^ m * 3 ^ s) := by ring
        _ ≤ 2 * 4 ^ (s + m) := by gcongr
        _ ≤ 3 ^ (s + m + 1) * N (s + m) := hl
        _ = 3 ^ s * (3 * 3 ^ m * N (s + m)) := by ring
    have := Nat.le_of_mul_le_mul_left this (by positivity)
    calc 4 ^ m * N s ≤ 4 ^ m * 2 := by gcongr; omega
      _ ≤ _ := by linarith
  · have h := N_iter s m
    have : ((4 : ℤ) ^ m * N s) ≤ 3 * 3 ^ m * N (s + m) := by
      have h0 : (0 : ℤ) ≤ 4 ^ m := by positivity
      have h0' : (0 : ℤ) ≤ 3 ^ m * 2 := by positivity
      have hs' : (3 : ℤ) ≤ N s := by exact_mod_cast hs
      nlinarith
    exact_mod_cast this


/-! ### Tiles and parents -/

lemma P_strictMono_sr : StrictMono P := strictMono_nat_of_lt_succ P_lt_succ

lemma Piter_strictMono_sr (n : ℕ) : StrictMono (P^[n]) := P_strictMono_sr.iterate n

lemma TL_eq (n x : ℕ) : TL n x = P^[n] (x + 1) - P^[n] x := Lty_keyK n x

lemma TD_eq (n x : ℕ) : TD n x = d (seg (P^[n] x) (P^[n] (x + 1))) := by
  rw [TD, Wty_keyK]

lemma TL_pos (n x : ℕ) : 0 < TL n x := by
  rw [TL_eq]; have := Piter_strictMono_sr n (show x < x + 1 by omega); omega

lemma TL_le (n x : ℕ) : TL n x ≤ 2 ^ n := by
  rw [TL_eq]; simpa using iter_sub_le n (show x ≤ x + 1 by omega)

lemma abs_TD_le (n x : ℕ) : |TD n x| ≤ TL n x := by
  rw [TD, TL, Lty]; exact abs_d_le _

lemma tQ_nonneg (n x : ℕ) : 0 ≤ tQ n x := by unfold tQ; positivity

lemma tQ_le (n x : ℕ) : tQ n x ≤ TL n x := by
  unfold tQ
  have hL : (0 : ℚ) < TL n x := by exact_mod_cast TL_pos n x
  rw [div_le_iff₀ hL]
  have h : |(TD n x : ℚ)| ≤ TL n x := by exact_mod_cast abs_TD_le n x
  nlinarith [abs_nonneg (TD n x : ℚ), sq_abs (TD n x : ℚ)]

/-- Charges and lengths of tiles add along a run of consecutive sources. -/
lemma d_seg_split (n : ℕ) {a b : ℕ} (h : a ≤ b) :
    d (seg (P^[n] a) (P^[n] b)) = ∑ x ∈ Finset.Ico a b, TD n x := by
  induction b, h using Nat.le_induction with
  | base => simp [seg_self, d]
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ← ih, TD_eq,
      ← seg_append (P_iter_mono n hab) (P_iter_mono n (show b ≤ b + 1 by omega)), d_append]

lemma len_split (n : ℕ) {a b : ℕ} (h : a ≤ b) :
    P^[n] b - P^[n] a = ∑ x ∈ Finset.Ico a b, TL n x := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ← ih, TL_eq]
    have := P_iter_mono n hab; have := P_iter_mono n (show b ≤ b + 1 by omega); omega

/-- Sum over a run of intervals cut out by a monotone map. -/
lemma sum_Ico_split {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ) (hg : Monotone g) (f : ℕ → M)
    {a b : ℕ} (h : a ≤ b) :
    ∑ x ∈ Finset.Ico (g a) (g b), f x =
      ∑ z ∈ Finset.Ico a b, ∑ x ∈ Finset.Ico (g z) (g (z + 1)), f x := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ← ih,
      Finset.sum_Ico_consecutive _ (hg hab) (hg (show b ≤ b + 1 by omega))]

lemma parent_spec (k x : ℕ) : P^[k] (parent k x) ≤ x :=
  Nat.findGreatest_spec (P := fun z => P^[k] z ≤ x) (Nat.zero_le x) (by simp [iter_zero])

lemma lt_parent_succ (k x : ℕ) : x < P^[k] (parent k x + 1) := by
  by_contra h
  push Not at h
  have h1 : parent k x + 1 ≤ x := (le_P_iter k _).trans h
  have := Nat.le_findGreatest (P := fun z => P^[k] z ≤ x) h1 h
  unfold parent at this; omega

lemma parent_eq {k x z : ℕ} (h1 : P^[k] z ≤ x) (h2 : x < P^[k] (z + 1)) : parent k x = z := by
  have a1 := parent_spec k x
  have a2 := lt_parent_succ k x
  rcases lt_trichotomy (parent k x) z with h | h | h
  · have := P_iter_mono k (show parent k x + 1 ≤ z by omega); omega
  · exact h
  · have := P_iter_mono k (show z + 1 ≤ parent k x by omega); omega

lemma parent_mono (k : ℕ) : Monotone (parent k) := by
  intro x x' h
  by_contra hc
  push Not at hc
  have := P_iter_mono k (show parent k x' + 1 ≤ parent k x by omega)
  have := lt_parent_succ k x'
  have := parent_spec k x
  omega

lemma row_eq_Ico (k q : ℕ) : row (q + k) = Finset.Ico (P^[k] (u q)) (P^[k] (u (q + 1))) := by
  rw [row, u_add, u_add, show q + 1 + k = q + k + 1 by omega]

lemma parent_mem_row {k q x : ℕ} (hx : x ∈ row (q + k)) : parent k x ∈ row q := by
  rw [row_eq_Ico, Finset.mem_Ico] at hx
  rw [row, Finset.mem_Ico]
  constructor
  · exact Nat.le_findGreatest ((le_P_iter k _).trans hx.1) hx.1
  · by_contra hc
    push Not at hc
    have := P_iter_mono k hc
    have := parent_spec k x
    omega

/-! ### Item 3: the variance identity (conditional averaging) -/

/-- Pythagoras over one cell of a partition, with weights `L > 0` and charges `D`. -/
lemma pyth {ι : Type*} (S : Finset ι) (L D : ι → ℚ) (hL : ∀ i ∈ S, 0 < L i) :
    ∑ i ∈ S, L i * (D i / L i - (∑ j ∈ S, D j) / ∑ j ∈ S, L j) ^ 2
      = ∑ i ∈ S, D i ^ 2 / L i - (∑ j ∈ S, D j) ^ 2 / ∑ j ∈ S, L j := by
  set c := (∑ j ∈ S, D j) / ∑ j ∈ S, L j with hc
  have hterm : ∀ i ∈ S, L i * (D i / L i - c) ^ 2 = D i ^ 2 / L i - 2 * c * D i + c ^ 2 * L i := by
    intro i hi
    have := (hL i hi).ne'
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  have hpos : 0 < ∑ j ∈ S, L j := Finset.sum_pos hL hS
  rw [hc]
  field_simp
  ring

/-- **Item 3.** For `m = n + k ≥ n`, the `n`-tiles of row `r = q + k + n` refine its `m`-tiles,
and `Σ_sites (e_n − e_m)² = N_r V_{r,n} − N_r V_{r,m}`. -/
theorem var_identity (n k q : ℕ) : lossQ n k q = Ent n (q + k) - Ent (n + k) q := by
  have hmono := P_iter_mono k
  have hle : u q ≤ u (q + 1) := (u_lt_succ q).le
  unfold lossQ Ent
  rw [row_eq_Ico, sum_Ico_split _ hmono _ hle, sum_Ico_split _ hmono _ hle, ← row,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : P^[k] z ≤ P^[k] (z + 1) := hmono (show z ≤ z + 1 by omega)
  have hD : (TD (n + k) z : ℚ) = ∑ x ∈ Finset.Ico (P^[k] z) (P^[k] (z + 1)), (TD n x : ℚ) := by
    rw [TD_eq, Function.iterate_add_apply, Function.iterate_add_apply, d_seg_split n hz]
    push_cast; rfl
  have hL : (TL (n + k) z : ℚ) = ∑ x ∈ Finset.Ico (P^[k] z) (P^[k] (z + 1)), (TL n x : ℚ) := by
    rw [TL_eq, Function.iterate_add_apply, Function.iterate_add_apply, len_split n hz]
    push_cast; rfl
  have hpar : ∀ x ∈ Finset.Ico (P^[k] z) (P^[k] (z + 1)), parent k x = z := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    exact parent_eq hx.1 hx.2
  rw [Finset.sum_congr rfl fun x hx => by rw [hpar x hx], tQ, hD, hL]
  exact pyth _ (fun x => (TL n x : ℚ)) (fun x => (TD n x : ℚ))
    (fun x _ => by exact_mod_cast TL_pos n x)


/-! ### Item 4: the switch cost (6) -/

lemma TL_succ (n x : ℕ) : TL (n + 1) x = lw (keyK n x) := by
  rw [TL, keyK_snoc]; exact Lty_snoc (keyK_ne_nil n x) _

lemma TD_succ_sq (n x : ℕ) : TD (n + 1) x ^ 2 = d (Wty (keyK n x ++ [false])) ^ 2 := by
  rw [TD, keyK_snoc]
  cases hb n x
  · rfl
  · rw [d_flip (keyK_ne_nil n x), neg_sq]

lemma tQ_succ (n x : ℕ) :
    tQ (n + 1) x = (d (Wty (keyK n x ++ [false])) : ℚ) ^ 2 / lw (keyK n x) := by
  rw [tQ, TL_succ, ← Int.cast_pow, TD_succ_sq, Int.cast_pow]

lemma lw_xt (t : List Bool) : (lw t : ℚ) * xt t ^ 2 = (d (Wty (t ++ [false])) : ℚ) ^ 2 / lw t := by
  unfold xt
  rcases eq_or_ne (lw t : ℚ) 0 with h | h
  · simp [h]
  · field_simp

/-- Two copies of one type with opposite hidden phases: opposite charges, equal lengths. -/
lemma switched {n x y : ℕ} (ht : keyK n y = keyK n x) (hb' : hb n x ≠ hb n y) :
    TD (n + 1) y = - TD (n + 1) x ∧ TL (n + 1) y = TL (n + 1) x := by
  refine ⟨?_, by rw [TL_succ, TL_succ, ht]⟩
  rw [TD, TD, keyK_snoc, keyK_snoc, ht]
  have hne := keyK_ne_nil n x
  cases h1 : hb n x <;> cases h2 : hb n y <;> simp_all [d_flip hne]

lemma mem_edges {s n : ℕ} {e : ℕ × ℕ} : e ∈ edges s n ↔
    e.1 ∈ row s ∧ e.2 ∈ row s ∧ IsNext s n e.1 e.2 ∧ hb n e.1 ≠ hb n e.2 := by
  simp [edges, Finset.mem_product, and_assoc]

lemma next_le {s n : ℕ} {e : ℕ × ℕ} (he : e ∈ edges s n) {y : ℕ} (hy : y ∈ row s)
    (ht : keyK n y = keyK n e.1) (hlt : e.1 < y) : e.2 ≤ y := by
  obtain ⟨-, -, ⟨-, -, h⟩, -⟩ := mem_edges.1 he
  by_contra hc
  exact h y hy hlt (by omega) ht

lemma next_unique {s n : ℕ} {e e' : ℕ × ℕ} (he : e ∈ edges s n) (he' : e' ∈ edges s n)
    (h : e.1 = e'.1) : e = e' := by
  obtain ⟨-, h2, ⟨l1, t1, -⟩, -⟩ := mem_edges.1 he
  obtain ⟨-, h2', ⟨l1', t1', -⟩, -⟩ := mem_edges.1 he'
  have a := next_le he h2' (by rw [t1', h]) (by omega)
  have b := next_le he' h2 (by rw [t1, h]) (by omega)
  exact Prod.ext h (by omega)

lemma prev_unique {s n : ℕ} {e e' : ℕ × ℕ} (he : e ∈ edges s n) (he' : e' ∈ edges s n)
    (h : e.2 = e'.2) : e = e' := by
  obtain ⟨h1, -, ⟨l1, t1, -⟩, -⟩ := mem_edges.1 he
  obtain ⟨h1', -, ⟨l1', t1', -⟩, -⟩ := mem_edges.1 he'
  rcases lt_trichotomy e.1 e'.1 with c | c | c
  · have := next_le he h1' (by rw [← t1', ← h, t1]) c; omega
  · exact next_unique he he' c
  · have := next_le he' h1 (by rw [← t1, h, t1']) c; omega

/-- The left side of (6) is the total energy of the switched edges. -/
theorem sw_sum (s n : ℕ) :
    ∑ t ∈ (row s).image (keyK n), (sw s n t : ℚ) * (lw t * xt t ^ 2)
      = ∑ e ∈ edges s n, tQ (n + 1) e.1 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun e => keyK n e.1) (t := (row s).image (keyK n))
    (fun e he => Finset.mem_image_of_mem _ (mem_edges.1 he).1)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (d (Wty (t ++ [false])) : ℚ) ^ 2 / lw t)
    (fun e he => by rw [tQ_succ, (Finset.mem_filter.1 he).2]), Finset.sum_const, nsmul_eq_mul,
    lw_xt, sw]

/-- The loss term of the variance identity, site by site. -/
def wl (n k x : ℕ) : ℚ := (TL n x : ℚ) *
  ((TD n x : ℚ) / TL n x - (TD (n + k) (parent k x) : ℚ) / TL (n + k) (parent k x)) ^ 2

lemma wl_nonneg (n k x : ℕ) : 0 ≤ wl n k x := by unfold wl; positivity

/-- **(6), internal edges.** A switched pair inside one parent costs at least `2x²`, and each
copy meets at most two edges, so the internal switches cost at most the variance loss. -/
theorem internal_le (n k q : ℕ) :
    ∑ e ∈ (edges (q + k) n).filter (fun e => parent k e.1 = parent k e.2), tQ (n + 1) e.1
      ≤ Ent (n + 1) (q + k) - Ent (n + 1 + k) q := by
  set EI := (edges (q + k) n).filter (fun e => parent k e.1 = parent k e.2)
  rw [← var_identity]
  have hEI : ∀ e ∈ EI, e ∈ edges (q + k) n := fun e he => (Finset.mem_filter.1 he).1
  have hpt : ∀ e ∈ EI, 2 * tQ (n + 1) e.1 ≤ wl (n + 1) k e.1 + wl (n + 1) k e.2 := by
    intro e he
    obtain ⟨he, hp⟩ := Finset.mem_filter.1 he
    obtain ⟨-, -, ⟨-, ht, -⟩, hb'⟩ := mem_edges.1 he
    obtain ⟨hD, hL⟩ := switched ht hb'
    unfold wl tQ
    rw [hD, hL, ← hp]
    set ℓ : ℚ := ((TL (n + 1) e.1 : ℕ) : ℚ)
    set c : ℚ := (TD (n + 1 + k) (parent k e.1) : ℚ) / TL (n + 1 + k) (parent k e.1)
    set D : ℚ := ((TD (n + 1) e.1 : ℤ) : ℚ)
    have hℓ : 0 < ℓ := by simp only [ℓ]; exact_mod_cast TL_pos (n + 1) e.1
    have e1 : D ^ 2 / ℓ = ℓ * (D / ℓ) ^ 2 := by field_simp
    have e2 : ((-TD (n + 1) e.1 : ℤ) : ℚ) / ℓ = -(D / ℓ) := by push_cast; ring
    rw [e1, e2]
    nlinarith [mul_nonneg hℓ.le (sq_nonneg c)]
  have hfst : ∑ e ∈ EI, wl (n + 1) k e.1 ≤ lossQ (n + 1) k q := by
    rw [← Finset.sum_image (f := wl (n + 1) k) (g := Prod.fst)
      (fun e he e' he' h => next_unique (hEI e he) (hEI e' he') h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
        exact (mem_edges.1 (hEI e he)).1)
      (fun x _ _ => wl_nonneg _ _ _)
  have hsnd : ∑ e ∈ EI, wl (n + 1) k e.2 ≤ lossQ (n + 1) k q := by
    rw [← Finset.sum_image (f := wl (n + 1) k) (g := Prod.snd)
      (fun e he e' he' h => prev_unique (hEI e he) (hEI e' he') h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
        exact (mem_edges.1 (hEI e he)).2.1)
      (fun x _ _ => wl_nonneg _ _ _)
  have := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at this
  linarith

lemma card_row (q : ℕ) : (row q).card = N q := by simp [row, N]

/-- **(6), crossing edges.** Consecutive copies of one type cross each parent boundary at most
once, so for each type there are at most `N_{r−m}` crossing edges. -/
theorem card_cross (n k q : ℕ) (t : List Bool) :
    (((edges (q + k) n).filter (fun e => ¬ parent k e.1 = parent k e.2)).filter
      (fun e => keyK n e.1 = t)).card ≤ N q := by
  rw [← card_row]
  apply Finset.card_le_card_of_injOn (fun e => parent k e.1)
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter] at he
    exact parent_mem_row (mem_edges.1 he.1.1).1
  · intro e he e' he' h
    simp only [Finset.mem_coe, Finset.mem_filter] at he he'
    obtain ⟨⟨E, hc⟩, ht⟩ := he
    obtain ⟨⟨E', hc'⟩, ht'⟩ := he'
    simp only at h
    obtain ⟨h1, h2, ⟨l, -, -⟩, -⟩ := mem_edges.1 E
    obtain ⟨h1', h2', ⟨l', -, -⟩, -⟩ := mem_edges.1 E'
    rcases lt_trichotomy e.1 e'.1 with c | c | c
    · have := next_le E h1' (by rw [ht, ht']) c
      have a := parent_mono k this
      have b := parent_mono k l.le
      exact absurd (by omega) hc
    · exact next_unique E E' c
    · have := next_le E' h1 (by rw [ht, ht']) c
      have a := parent_mono k this
      have b := parent_mono k l'.le
      exact absurd (by omega) hc'

theorem crossing_le (n k q : ℕ) :
    ∑ e ∈ (edges (q + k) n).filter (fun e => ¬ parent k e.1 = parent k e.2), tQ (n + 1) e.1
      ≤ 3 ^ (n + 1) * N q := by
  set EC := (edges (q + k) n).filter (fun e => ¬ parent k e.1 = parent k e.2)
  set T := (row (q + k)).image (keyK n)
  have hmap : ∀ e ∈ EC, keyK n e.1 ∈ T :=
    fun e he => Finset.mem_image_of_mem _ (mem_edges.1 (Finset.mem_filter.1 he).1).1
  calc ∑ e ∈ EC, tQ (n + 1) e.1 ≤ ∑ e ∈ EC, (lw (keyK n e.1) : ℚ) :=
        Finset.sum_le_sum fun e _ => by rw [← TL_succ]; exact tQ_le _ _
    _ = ∑ t ∈ T, ∑ e ∈ EC.filter (fun e => keyK n e.1 = t), (lw (keyK n e.1) : ℚ) :=
        (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ = ∑ t ∈ T, ((EC.filter (fun e => keyK n e.1 = t)).card : ℚ) * lw t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_congr rfl (g := fun _ => (lw t : ℚ))
          (fun e he => by rw [(Finset.mem_filter.1 he).2]), Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ T, (N q : ℚ) * lw t :=
        Finset.sum_le_sum fun t _ => by gcongr; exact_mod_cast card_cross n k q t
    _ = N q * ∑ t ∈ T, (lw t : ℚ) := by rw [Finset.mul_sum]
    _ ≤ N q * 3 ^ (n + 1) := by
        gcongr
        have := Q_le n T (fun z hz => by
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz; exact length_keyK n x)
        exact_mod_cast this
    _ = 3 ^ (n + 1) * N q := by ring

/-- **Item 4, the switch cost (6).** With `d = n + 1`, `m = d + k`, terminal row
`r = q + k + d` (so `r − d = q + k`, `r − m = q`):
`Σ_{t'} s_{t'} l_{t'} x_{t'}² ≤ N_r (V_{r,d} − V_{r,m}) + 3^d N_{r−m}`. -/
theorem switch_cost (n k q : ℕ) :
    ∑ t ∈ (row (q + k)).image (keyK n), (sw (q + k) n t : ℚ) * (lw t * xt t ^ 2)
      ≤ Ent (n + 1) (q + k) - Ent (n + 1 + k) q + 3 ^ (n + 1) * N q := by
  rw [sw_sum, ← Finset.sum_filter_add_sum_filter_not _ (fun e => parent k e.1 = parent k e.2)]
  exact add_le_add (internal_le n k q) (crossing_le n k q)


/-! ### Item 5: the prefix bound -/

/-- **Item 5, the prefix bound (squared, Cauchy–Schwarz form).** For every initial part `J` of
`I_r`, `r = s + n`: `(|#2(J) − #1(J)| − 2^n)_+² ≤ N_r · (N_r V_{r,n})`, i.e.
`|#2(J) − #1(J)| / N_r ≤ √V_{r,n} + 2^n / N_r`. -/
theorem prefix_bound (n s j : ℕ) (hj : j ≤ N (s + n)) :
    (max ((|d (seg (u (s + n)) (u (s + n) + j))| : ℚ) - 2 ^ n) 0) ^ 2
      ≤ N (s + n) * Ent n s := by
  set x0 := u (s + n) + j
  have hu : P^[n] (u s) = u (s + n) := u_add s n
  have hu1 : P^[n] (u (s + 1)) = u (s + n + 1) := by rw [u_add]; congr 1; omega
  have hx0 : x0 ≤ u (s + n + 1) := by
    have := u_lt_succ (s + n); simp only [N] at hj; omega
  have ha : u s ≤ (parent n x0) := Nat.le_findGreatest ((le_P_iter n _).trans (by rw [hu]; omega))
    (by rw [hu]; omega)
  have hy : (parent n x0) ≤ u (s + 1) := by
    by_contra hc
    push Not at hc
    have h1 := P_iter_mono n (show u (s + 1) + 1 ≤ (parent n x0) by omega)
    have h2 := Piter_strictMono_sr n (show u (s + 1) < u (s + 1) + 1 by omega)
    rw [hu1] at h2
    have h3 := parent_spec n x0
    omega
  have hPy : P^[n] (u s) ≤ P^[n] (parent n x0) := P_iter_mono n ha
  have hyx : P^[n] (parent n x0) ≤ x0 := parent_spec n x0
  have hsplit : d (seg (u (s + n)) x0)
      = ∑ x ∈ Finset.Ico (u s) (parent n x0), TD n x + d (seg (P^[n] (parent n x0)) x0) := by
    rw [← hu, ← seg_append hPy hyx, d_append, d_seg_split n ha]
  have hpart : |d (seg (P^[n] (parent n x0)) x0)| ≤ 2 ^ n := by
    have h1 := abs_d_le (seg (P^[n] (parent n x0)) x0)
    rw [length_seg] at h1
    have h2 := lt_parent_succ n x0
    have h3 := TL_le n (parent n x0)
    rw [TL_eq] at h3
    have : x0 - P^[n] (parent n x0) ≤ 2 ^ n := by omega
    exact h1.trans (by exact_mod_cast this)
  set S := Finset.Ico (u s) (parent n x0)
  have hS : S ⊆ row s := Finset.Ico_subset_Ico_right hy
  set A : ℚ := ∑ x ∈ S, |(TD n x : ℚ)|
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD : (|d (seg (u (s + n)) x0)| : ℚ) ≤ A + 2 ^ n := by
    rw [hsplit]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact Finset.abs_sum_le_sum_abs _ _
    · exact_mod_cast hpart
  have hL : ∑ x ∈ S, (TL n x : ℚ) ≤ N (s + n) := by
    rw [← sum_row_Lty n s]
    push_cast
    exact Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
  have hQ : ∑ x ∈ S, tQ n x ≤ Ent n s :=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun x _ _ => tQ_nonneg n x)
  have hCS : A ^ 2 ≤ N (s + n) * Ent n s := by
    rcases S.eq_empty_or_nonempty with he | hne
    · have : A = 0 := by simp [A, he]
      rw [this]
      have := Finset.sum_nonneg (s := row s) fun x _ => tQ_nonneg n x
      unfold Ent; positivity
    have hpos : 0 < ∑ x ∈ S, (TL n x : ℚ) :=
      Finset.sum_pos (fun x _ => by exact_mod_cast TL_pos n x) hne
    have h := Finset.sq_sum_div_le_sum_sq_div S (fun x => |(TD n x : ℚ)|)
      (g := fun x => (TL n x : ℚ)) (fun x _ => by exact_mod_cast TL_pos n x)
    rw [div_le_iff₀ hpos] at h
    simp only [sq_abs] at h
    calc A ^ 2 ≤ (∑ x ∈ S, tQ n x) * ∑ x ∈ S, (TL n x : ℚ) := h
      _ ≤ Ent n s * N (s + n) := by
        gcongr
        exact Finset.sum_nonneg fun x _ => tQ_nonneg n x
      _ = N (s + n) * Ent n s := by ring
  calc (max ((|d (seg (u (s + n)) x0)| : ℚ) - 2 ^ n) 0) ^ 2 ≤ A ^ 2 := by
        exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) hA0) 2
    _ ≤ _ := hCS


end Kol
