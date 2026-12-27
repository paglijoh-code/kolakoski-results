import EndsNative
import KolakoskiCore.Crossing
import KolakoskiCore.DekkingAnchor
import KolakoskiCore.BlockDiscLemma2

/-!
# Density bound, §5. Arbitrary finite smooth words

The state is listed from the input level down to the output level.
No enumeration runs when importing this module.
-/

namespace Kol.DB.Finite
open List Kol.Dek

/-- Recover the central runs. A singleton word is trimmed only once. -/
lemma peel {w : List Bool} (hw : Smooth w) :
    ∃ l r : List Bool, ∃ b, l.length ≤ 1 ∧ r.length ≤ 1 ∧
      w = l ++ E b (Dw w) ++ r := by
  cases w with
  | nil => exact ⟨[], [], false, by decide, by decide, rfl⟩
  | cons a t =>
    set s := rl (a :: t)
    obtain ⟨l, hl, el⟩ := d1_spec s
    obtain ⟨r, hr, er⟩ := dl_spec (d1 s)
    set m := dl (d1 s)
    have split : s = l ++ m ++ r := by rw [el, er, append_assoc]
    have em : (Dw (a :: t)).map val = m := by
      apply map_val_two
      intro n hn
      change n ∈ m at hn
      have hns : n ∈ s := by rw [split]; simp [hn]
      have lo := rl_pos (a :: t) n hns
      have hi := hw 0 n hns
      omega
    let b := a ^^ l.length.bodd
    refine ⟨unrl a l, unrl (b ^^ m.length.bodd) r, b, ?_, ?_, ?_⟩
    · rw [length_unrl]; rcases hl with rfl | rfl <;> decide
    · rw [length_unrl]; rcases hr with rfl | rfl <;> decide
    · have recov : unrl a s = a :: t := unrl_rl a t
      rw [E_unrl, em, ← recov, split, unrl_append, unrl_append, length_append, Nat.bodd_add]
      simp [b, append_assoc]

/-- An optional word produced by a single letter through exactly i levels. -/
def Piece (i : ℕ) (w : List Bool) : Prop :=
  w = [] ∨ ∃ a ts, ts.length = i ∧ w = Wf [a] ts

/-- One slot per depth i through i+n-1. The two orientations account for
the left and right ends, with the shallowest slot outermost. -/
def EndWords (left : Bool) (i : ℕ) : ℕ → List Bool → Prop
  | 0, w => w = []
  | n+1, w => ∃ u v, Piece i u ∧ EndWords left (i+1) n v ∧
      w = if left then u ++ v else v ++ u

lemma piece_zero {w : List Bool} (h : w.length ≤ 1) : Piece 0 w := by
  match w with
  | [] => exact Or.inl rfl
  | [a] => exact Or.inr ⟨a, [], rfl, rfl⟩
  | _ :: _ :: _ => simp at h

lemma piece_step {i : ℕ} {w : List Bool} (h : Piece i w) (b : Bool) :
    Piece (i+1) (E b w) := by
  rcases h with rfl | ⟨a, ts, ht, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨a, ts ++ [b], by simp [ht], (Wf_snoc _ _ _).symm⟩

lemma expand_end {left : Bool} {i n : ℕ} {w : List Bool}
    (h : EndWords left i n w) (b : Bool) : EndWords left (i+1) n (E b w) := by
  induction n generalizing i w b with
  | zero => change w = [] at h; subst w; rfl
  | succ n ih =>
    obtain ⟨u, v, hu, hv, rfl⟩ := h
    cases left
    · simp only [Bool.false_eq_true, ↓reduceIte, E_append]
      exact ⟨_, _, piece_step hu _, ih hv b, rfl⟩
    · simp only [↓reduceIte, E_append]
      exact ⟨_, _, piece_step hu b, ih hv _, rfl⟩

/-- Lemma 3, including the exact input and both depth budgets. -/
theorem lemma3 {w : List Bool} (hw : Smooth w) (k : ℕ) :
    ∃ l r ts : List Bool, ts.length = k ∧ EndWords true 0 k l ∧ EndWords false 0 k r ∧
      w = l ++ Wf (Dw^[k] w) ts ++ r := by
  induction k generalizing w with
  | zero => exact ⟨[], [], [], rfl, rfl, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨l, r, b, hl, hr, he⟩ := peel hw
    obtain ⟨u, v, ts, ht, hu, hv, hd⟩ := ih (smooth_Dw hw)
    let z := Wf (Dw^[k] (Dw w)) ts
    refine ⟨l ++ E b u, E (b ^^ (u ++ z).length.bodd) v ++ r,
      ts ++ [b ^^ u.length.bodd], by simp [ht],
      ⟨l, _, piece_zero hl, expand_end hu b, rfl⟩,
      ⟨r, _, piece_zero hr, expand_end hv _, rfl⟩, ?_⟩
    rw [Function.iterate_succ_apply, Wf_snoc]
    conv => lhs; rw [he, hd, E_append, E_append]
    simp only [z, append_assoc]

/-- Published upper bounds. Only the first 26 entries are used. -/
def maxima : List ℤ :=
  [1,2,2,2,2,3,3,3,4,4,6,8,8,9,10,14,16,19,24,32,36,47,57,73,89,110]

/-- Finite obligation for the two ends. This asks for upper bounds only.
Attainment of the entries is a separate claim in the note. -/
def EndCheck : Prop :=
  ∀ i m, maxima[i]? = some m → ∀ a ts, List.length ts = i → |d (Wf [a] ts)| ≤ m

lemma end_bound (check : EndCheck) {left : Bool} {i n : ℕ} {w : List Bool}
    (h : EndWords left i n w) (size : i + n ≤ maxima.length) :
    |d w| ≤ ((maxima.drop i).take n).sum := by
  induction n generalizing i w with
  | zero =>
    change w = [] at h
    subst w
    simp [d]
  | succ n ih =>
    obtain ⟨u, v, hu, hv, hw⟩ := h
    have hi : i < maxima.length := by omega
    have hm := check i maxima[i] (getElem?_eq_getElem hi)
    have ub : |d u| ≤ maxima[i] := by
      rcases hu with rfl | ⟨a, ts, ht, rfl⟩
      · have hn := (abs_nonneg _).trans (hm true (replicate i false) (by simp))
        simpa [d] using hn
      · exact hm a ts ht
    have vb := ih hv (by omega)
    rw [drop_eq_getElem_cons hi, take_succ_cons, sum_cons, hw]
    cases left
    · simp only [Bool.false_eq_true, ↓reduceIte, d_append]
      rw [add_comm (d v)]
      exact (abs_add_le _ _).trans (add_le_add ub vb)
    · simp only [↓reduceIte, d_append]
      exact (abs_add_le _ _).trans (add_le_add ub vb)

/-- Cost for one sign, bottom level only. -/
def charge (s x : List Bool) : ℤ :=
  1000000 * d (Wf x s) - 100 * (Wf x s).length

/-- All live inputs, including the empty word, for the depth-26 search. -/
def LiveCheck : Prop :=
  ∀ s : List Bool, s.length = 26 → ∀ x, Smooth x →
    (∀ p q, x = p ++ q → p ≠ [] → 0 < charge s p) → charge s x ≤ 1600784100

lemma positive_bound (search : LiveCheck) (s : List Bool) (hs : s.length = 26)
    (x : List Bool) (hx : Smooth x) : charge s x ≤ 1600784100 := by
  apply passage charge (fun s u => Bf u s) (fun s => s.length = 26) _ _ Smooth _
    1600784100 search s hs x hx
  · intro t u ht
    rw [length_Bf, ht]
  · intro t u v
    simp only [charge, Wf_append, d_append, length_append, Nat.cast_add]
    ring
  · exact fun u v => smooth_suffix (suffix_append u v)

/-- Flipping only the final state bit negates every bottom-row discrepancy. -/
lemma bottom_bound (search : LiveCheck) (s : List Bool) (hs : s.length = 26)
    (x : List Bool) (hx : Smooth x) :
    1000000 * |d (Wf x s)| ≤ 100 * (Wf x s).length + (1600784100 : ℤ) := by
  obtain ⟨t, b, rfl⟩ : ∃ t b, s = t ++ [b] := by
    have h : s ≠ [] := by intro h; simp [h] at hs
    exact ⟨_, _, (dropLast_append_getLast h).symm⟩
  have hp := positive_bound search _ hs x hx
  have hn := positive_bound search (t ++ [!b]) (by simpa using hs) x hx
  unfold charge at hp hn
  rw [Wf_snoc, E_not, BD.d_comp_neg, length_comp] at hn
  rw [Wf_snoc] at hp ⊢
  rcases le_total 0 (d (E b (Wf x t))) with h | h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_nonpos h]; omega

theorem sum_maxima : maxima.sum = 584 := by decide +kernel

/-- Theorem C, before rounding up the additive constant. -/
theorem scaled (search : LiveCheck) (ends : EndCheck) {w : List Bool} (hw : Smooth w) :
    1000000 * |d w| ≤ 100 * (w.length : ℤ) + 2768784100 := by
  obtain ⟨l, r, s, hs, hl, hr, split⟩ := lemma3 hw 26
  have he : ∀ {side : Bool} {v}, EndWords side 0 26 v → |d v| ≤ 584 := by
    intro side v h
    have hb := end_bound ends h (by decide)
    exact hb.trans (by decide +kernel)
  have hmid : Smooth (Dw^[26] w) := by
    intro k
    rw [← Function.iterate_add_apply]
    exact hw (k + 26)
  have hm := bottom_bound search s hs _ hmid
  generalize Wf (Dw^[26] w) s = v at hm split
  have hd : |d w| ≤ (584 + |d v|) + 584 := by
    rw [split, d_append, d_append]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (he hl) le_rfl)) (he hr))
  have hlen := congrArg List.length split
  rw [length_append, length_append] at hlen
  omega

theorem theoremC (search : LiveCheck) (ends : EndCheck) {w : List Bool} (hw : Smooth w) :
    |(d w : ℝ)| ≤ (w.length : ℝ) / 10000 + 2769 := by
  have h : (1000000 : ℝ) * |(d w : ℝ)| ≤ 100 * w.length + 2768784100 := by
    exact_mod_cast scaled search ends hw
  linarith

theorem share (search : LiveCheck) (ends : EndCheck) {w : List Bool} (hw : Smooth w)
    (hne : w ≠ []) :
    |(w.count true : ℝ) / w.length - 1/2| ≤ 1/20000 + 1385 / w.length := by
  have hl : (0 : ℝ) < w.length := by exact_mod_cast List.length_pos_iff.mpr hne
  have h := theoremC search ends hw
  rw [BD.d_eq, abs_le] at h
  push_cast at h
  rw [abs_le]
  constructor <;> field_simp <;> linarith

/-- Block discrepancy v3, Lemma 3(a). -/
theorem every_block (search : LiveCheck) (ends : EndCheck) {u v : ℕ} (huv : u ≤ v) :
    |(d (seg u v) : ℝ)| ≤ 100 / 10 ^ 6 * ((v : ℝ) - u) + 2769 := by
  have h := theoremC search ends (smooth_seg u v)
  rw [length_seg, Nat.cast_sub huv] at h
  linarith

/-! ### Correctness of the one-letter table -/
open Kol.Ends

/-- The first phase is the least significant bit. -/
def code : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * code bs + b.toNat

lemma code_lt (s : List Bool) : code s < 2^s.length := by
  induction s with
  | nil => decide
  | cons b s ih => cases b <;> simp [code, pow_succ] <;> omega

lemma code_onto (k i : ℕ) (hi : i < 2^k) :
    ∃ s : List Bool, s.length = k ∧ code s = i := by
  induction k generalizing i with
  | zero => exact ⟨[], rfl, by simp [code]; omega⟩
  | succ k ih =>
    rw [pow_succ] at hi
    obtain ⟨s, hs, he⟩ := ih (i/2) (by omega)
    by_cases h : i % 2 = 0
    · exact ⟨false :: s, by simp [hs], by simp [code, he]; omega⟩
    · exact ⟨true :: s, by simp [hs], by simp [code, he]; omega⟩

lemma target_pack {s : ℕ} (h : s < 67108864) (z : ℤ) : target (pack s z) = s := by
  unfold target pack
  omega

lemma weight_pack {s : ℕ} (h : s < 67108864) (z : ℤ) : weight (pack s z) = z := by
  unfold weight pack
  omega

lemma small {s : List Bool} (h : s.length ≤ 25) : code s < 67108864 := by
  exact (code_lt s).trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (by decide))

lemma step_index (t : Array ℤ) (s : ℕ) (c a : Bool) :
    step t (2 * (2 * s + c.toNat) + a.toNat) =
      let u := edge t s c.toNat
      let v := edge t (target u) c.toNat
      if a then pack (2 * target v + (!c).toNat) (weight u + weight v)
      else pack (2 * target u + (!c).toNat) (weight u) := by
  let i := 2 * (2 * s + c.toNat) + a.toNat
  have ha : a.toNat < 2 := by cases a <;> decide
  have hc : c.toNat < 2 := by cases c <;> decide
  have e1 : i / 4 = s := by unfold i; omega
  have e2 : i / 2 % 2 = c.toNat := by unfold i; omega
  have e3 : i % 2 = a.toNat := by unfold i; omega
  unfold step
  rw [e1, e2, e3]
  cases c <;> cases a <;> rfl

lemma table_edge (s : List Bool) (a : Bool) (h : s.length ≤ 25) :
    edge (table s.length) (code s) a.toNat =
      pack (code (Bf [a] s)) (d (Wf [a] s)) := by
  induction n : s.length generalizing s a with
  | zero =>
    have e := List.length_eq_zero_iff.mp n
    subst s
    cases a <;> rfl
  | succ k ih =>
    cases s with
    | nil => simp at n
    | cons c s =>
    have ek : s.length = k := Nat.succ.inj n
    subst k
    rw [← n]
    have hs : s.length ≤ 25 := by simp at h; omega
    have hi : 2 * code (c :: s) + a.toNat < 2 ^ (s.length + 2) := by
      have hi := code_lt (c :: s)
      rw [length_cons] at hi
      rw [pow_succ]
      cases a <;> simp <;> omega
    have e : edge (table (c :: s).length) (code (c :: s)) a.toNat =
        step (table s.length) (2 * code (c :: s) + a.toNat) := by
      unfold edge
      rw [length_cons, table, Array.getElem?_ofFn, dite_eq_left hi]
      rfl
    rw [e, code, step_index]
    have hu : code (Bf [c] s) < 67108864 := small (by rw [length_Bf]; exact hs)
    have hv : code (Bf [c] (Bf [c] s)) < 67108864 := small (by rw [length_Bf, length_Bf]; exact hs)
    have second : edge (table s.length) (code (Bf [c] s)) c.toNat =
        pack (code (Bf [c] (Bf [c] s))) (d (Wf [c] (Bf [c] s))) := by
      -- The second transition starts at the target of the first.
      have he := ih (Bf [c] s) c (by rw [length_Bf]; exact hs) (length_Bf _ _)
      exact he
    simp only [ih s c hs rfl, target_pack hu, weight_pack hu, second, target_pack hv, weight_pack hv]
    have flip : (c ^^ [a].length.bodd) = !c := by simp [Nat.bodd_succ]
    rw [Bf_cons, flip, code, Wf_cons]
    cases a
    · rfl
    · rw [show E c [true] = [c] ++ [c] from rfl, Bf_append, Wf_append, d_append]
      rfl

lemma table_size (i : ℕ) : (table i).size = 2^(i+1) := by
  cases i with
  | zero => rfl
  | succ i => rw [table, Array.size_ofFn]

lemma edge_index {i : ℕ} (s : List Bool) (a : Bool) (hs : s.length = i) :
    2 * code s + a.toNat < (table i).size := by
  rw [table_size, ← hs, pow_succ]
  have := code_lt s
  cases a <;> simp <;> omega

lemma edge_weight {i : ℕ} (s : List Bool) (a : Bool) (hs : s.length = i) (hi : i ≤ 25) :
    weight ((table i)[2 * code s + a.toNat]'(edge_index s a hs)) = d (Wf [a] s) := by
  subst i
  have he := table_edge s a hi
  rw [edge, Array.getElem?_eq_getElem (edge_index s a rfl), Option.getD_some] at he
  rw [he, weight_pack (small (by rw [length_Bf]; exact hi))]

/-- Both upper bounds and witnesses, with the exact quantifiers of the M_i table. -/
theorem exact_maxima (hrun : check maxima = true) {i : ℕ} {m : ℤ}
    (hm : maxima[i]? = some m) :
    (∀ a ts, List.length ts = i → |d (Wf [a] ts)| ≤ m) ∧
    (∃ a ts, List.length ts = i ∧ |d (Wf [a] ts)| = m) := by
  have hi : i < maxima.length := List.getElem?_eq_some_iff.mp hm |>.choose
  have h25 : i ≤ 25 := by have : maxima.length = 26 := rfl; omega
  have ht := List.all_eq_true.mp hrun i (List.mem_range.mpr hi)
  simp only [hm, Option.getD_some, exactAt, Bool.and_eq_true, Array.all_eq_true,
    Array.any_eq_true, decide_eq_true_eq] at ht
  constructor
  · intro a ts hts
    have ub := ht.1 _ (edge_index ts a hts)
    rw [edge_weight ts a hts h25, Int.natCast_natAbs] at ub
    exact ub
  · obtain ⟨j, hj, he⟩ := ht.2
    have hjs := hj
    rw [table_size, pow_succ] at hjs
    obtain ⟨s, hs, hcode⟩ := code_onto i (j / 2) (by omega)
    let a := decide (j % 2 = 1)
    have ha : 2 * code s + a.toNat = j := by
      unfold a
      by_cases h : j % 2 = 1 <;> simp [h] <;> omega
    refine ⟨a, s, hs, ?_⟩
    rw [← edge_weight s a hs h25]
    simpa only [ha, Int.natCast_natAbs] using he

theorem endCheck_of_run (hrun : check maxima = true) : EndCheck :=
  fun _ _ hm => (exact_maxima hrun hm).1

#print axioms exact_maxima
#print axioms lemma3
#print axioms end_bound
#print axioms bottom_bound
#print axioms sum_maxima
#print axioms theoremC
#print axioms share
#print axioms every_block
end Kol.DB.Finite
