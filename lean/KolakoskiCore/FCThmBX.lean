/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FCTower

/-!
# Finite changes: Theorem B for factors of two towers

`FCThmB.lean` proves Theorem B for two factors of K. This file proves it for two factors of the
bottom words `T1.w 0` and `T2.w 0` of two towers `T1 T2 : Tower N` (`FCTower.lean`). The proof is
the same decoding argument. One decoding step (`decodeT`) takes place at one height `n`, between
the words `w n` and `w (n + 1)` of both towers; the `Lvl` structure holds that data. The colour
condition `a ≡ b (mod 2)` of K becomes equality of run colours.

**Depth.** `thmB_tower` needs `h + 7 ≤ N`. The decodings run at heights `0, …, h + 4`, and the
bounds of `run_sum` and `run_grow` at height `j` use that `w (j + 1)` has no three equal
consecutive letters, so they need `j + 1 < N`, i.e. `h + 6 ≤ N` (the extra level is slack).
-/

namespace Kol
namespace FC

open List

/-! ### Factors of a word -/

lemma wseg_length (w : ℕ → Bool) (a b : ℕ) : (wseg w a b).length = b - a := by simp [wseg]

lemma wseg_self (w : ℕ → Bool) (a : ℕ) : wseg w a a = [] := by simp [wseg]

lemma wseg_snoc (w : ℕ → Bool) {a b : ℕ} (h : a ≤ b) : wseg w a (b + 1) = wseg w a b ++ [w b] := by
  simp only [wseg, show b + 1 - a = (b - a) + 1 by omega, List.range_succ, List.map_append,
    List.map_cons, List.map_nil]
  rw [show a + (b - a) = b by omega]

lemma wseg_cons (w : ℕ → Bool) {a b : ℕ} (h : a < b) :
    wseg w a b = w a :: wseg w (a + 1) b := by
  have e : b - a = (b - (a + 1)) + 1 := by omega
  simp [wseg, e, List.range_succ_eq_map, Nat.add_assoc, Nat.add_comm 1]

lemma wseg_append (w : ℕ → Bool) {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    wseg w a b ++ wseg w b c = wseg w a c := by
  induction c, h2 using Nat.le_induction with
  | base => simp [wseg_self]
  | succ c hc ih => rw [wseg_snoc w hc, wseg_snoc w (h1.trans hc), ← ih, append_assoc]

lemma wseg_get (w : ℕ → Bool) (p L i : ℕ) (hi : i < L) :
    (wseg w p (p + L))[i]? = some (w (p + i)) := by simp [wseg, hi]

lemma wseg_head (w : ℕ → Bool) {a b : ℕ} (h : a < b) : (wseg w a b).head? = some (w a) := by
  rw [wseg_cons w h]; rfl

lemma wseg_getLast (w : ℕ → Bool) {a b : ℕ} (h : a < b) :
    (wseg w a b).getLast? = some (w (b - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  rw [wseg_snoc w (by omega)]; simp

lemma trim_wseg (w : ℕ → Bool) {a b : ℕ} (h : a + 2 ≤ b) :
    trim (wseg w a b) = wseg w (a + 1) (b - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  rw [wseg_cons w (by omega), wseg_snoc w (show a + 1 ≤ m by omega)]
  simp [trim]

/-- No three consecutive equal letters. -/
def NoT (f : ℕ → Bool) : Prop := ∀ j, f j = f (j + 1) → f (j + 2) ≠ f (j + 1)

lemma noTriple_wseg {f : ℕ → Bool} (hf : NoT f) (n : ℕ) :
    ∀ a, noTriple (wseg f a (a + n)) = true := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n
      · simp [wseg_self, noTriple]
      · simp [wseg, noTriple]
      · simp [wseg, noTriple, List.range_succ]
    · rw [wseg_cons f (by omega), wseg_cons f (by omega), wseg_cons f (by omega)]
      have := ih (n - 1) (by omega) (a + 1)
      rw [show a + 1 + (n - 1) = a + n by omega, wseg_cons f (by omega),
        wseg_cons f (by omega)] at this
      simp only [noTriple, this, Bool.and_true]
      have hn := hf a
      by_cases e : f a = f (a + 1)
      · have h2 := hn e
        have h3 : ¬ f (a + 1) = f (a + 1 + 1) := fun h' =>
          h2 (by rw [show a + 2 = a + 1 + 1 by omega]; exact h'.symm)
        simp [e, h3]
      · simp [e]

/-! ### One level of a tower -/

/-- One level of a tower: the word `x` is the run expansion of `y`, run `a` starting at `Q a`. -/
structure Lvl where
  /-- The lower word. -/
  x : ℕ → Bool
  /-- The upper word. -/
  y : ℕ → Bool
  /-- The start of run `a` of `x`. -/
  Q : ℕ → ℕ
  zero : Q 0 = 0
  succ : ∀ a, Q (a + 1) = Q a + val (y a)
  run : ∀ a i, i < val (y a) → x (Q a + i) = xor (x 0) a.bodd

/-- The level `n → n + 1` of a tower. -/
def Tower.lvl {N : ℕ} (T : Tower N) (n : ℕ) (h : n < N) : Lvl :=
  ⟨T.w n, T.w (n + 1), T.Q n, T.zero n h, T.succ n h, T.run n h⟩

lemma val_pos' (b : Bool) : 1 ≤ val b := by cases b <;> simp [val]

lemma val_le' (b : Bool) : val b ≤ 2 := by cases b <;> simp [val]

namespace Lvl

variable (L : Lvl)

lemma lt_succ (a : ℕ) : L.Q a < L.Q (a + 1) := by
  rw [L.succ]; have := val_pos' (L.y a); omega

lemma succ_le (a : ℕ) : L.Q (a + 1) ≤ L.Q a + 2 := by
  rw [L.succ]; have := val_le' (L.y a); omega

lemma strictMono : StrictMono L.Q := strictMono_nat_of_lt_succ L.lt_succ

lemma mono : Monotone L.Q := L.strictMono.monotone

lemma lt_iff {a b : ℕ} : L.Q a < L.Q b ↔ a < b := L.strictMono.lt_iff_lt

lemma le_iff {a b : ℕ} : L.Q a ≤ L.Q b ↔ a ≤ b := L.strictMono.le_iff_le

lemma inj {a b : ℕ} (h : L.Q a = L.Q b) : a = b := L.strictMono.injective h

lemma le_Q (a : ℕ) : a ≤ L.Q a := L.strictMono.id_le a

/-- The run containing position `j`. -/
lemma exists_run (j : ℕ) : ∃ c, L.Q c ≤ j ∧ j < L.Q (c + 1) := by
  have hex : ∃ c, j < L.Q (c + 1) := ⟨j, by have := L.le_Q (j + 1); omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | c
  · simp [L.zero]
  · have := Nat.find_min hex (show c < Nat.find hex by omega)
    omega

lemma x_run {c i : ℕ} (h1 : L.Q c ≤ i) (h2 : i < L.Q (c + 1)) : L.x i = xor (L.x 0) c.bodd := by
  have := L.run c (i - L.Q c) (by rw [L.succ] at h2; omega)
  rwa [Nat.add_sub_cancel' h1] at this

lemma x_Q (c : ℕ) : L.x (L.Q c) = xor (L.x 0) c.bodd := L.x_run le_rfl (L.lt_succ c)

/-- The lower word has no three equal consecutive letters. -/
lemma no3 : NoT L.x := by
  intro j h
  obtain ⟨c, h1, h2⟩ := L.exists_run j
  have hj := L.x_run h1 h2
  have h3 := L.succ_le c
  have hn : L.x (L.Q (c + 1)) = !xor (L.x 0) c.bodd := by
    rw [L.x_Q, Nat.bodd_succ]; cases L.x 0 <;> cases c.bodd <;> simp
  by_cases h' : j + 1 < L.Q (c + 1)
  · have e : L.Q (c + 1) = j + 2 := by omega
    rw [e] at hn
    have : L.x (j + 1) = xor (L.x 0) c.bodd := L.x_run (by omega) h'
    rw [hn, this]
    generalize xor (L.x 0) c.bodd = b
    cases b <;> simp
  · have e : L.Q (c + 1) = j + 1 := by omega
    rw [e] at hn
    rw [hn, hj] at h
    revert h
    generalize xor (L.x 0) c.bodd = b
    cases b <;> simp

/-- Cut `t` is a run end. -/
def bd (t : ℕ) : Prop := ∃ c, L.Q c = t

lemma bd_iff {t : ℕ} (ht : 1 ≤ t) : L.bd t ↔ L.x (t - 1) ≠ L.x t := by
  constructor
  · rintro ⟨c, rfl⟩
    rcases c with _ | c
    · simp [L.zero] at ht
    · have := L.lt_succ c
      rw [L.x_Q, Nat.bodd_succ, L.x_run (c := c) (i := L.Q (c + 1) - 1) (by omega) (by omega)]
      cases L.x 0 <;> cases c.bodd <;> simp
  · intro hne
    obtain ⟨c, h1, h2⟩ := L.exists_run t
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · exact ⟨c, h⟩
    · exact absurd ((L.x_run (c := c) (by omega) (by omega)).trans (L.x_run h1 h2).symm) hne

/-- `j` consecutive run lengths sum to between `j + ⌊j/3⌋` and `2j − ⌊j/3⌋`, if the upper
word has no three equal consecutive letters. -/
lemma sum_bounds (hy : NoT L.y) (a t : ℕ) :
    t + t / 3 ≤ L.Q (a + t) - L.Q a ∧ L.Q (a + t) - L.Q a ≤ 2 * t - t / 3 := by
  induction t using Nat.strong_induction_on generalizing a with
  | _ t ih =>
    rcases Nat.lt_or_ge t 3 with h | h
    · have h1 := L.lt_succ a; have h2 := L.succ_le a
      have h3 := L.lt_succ (a + 1); have h4 := L.succ_le (a + 1)
      interval_cases t
      · simp
      · omega
      · rw [show a + 2 = a + 1 + 1 by omega]; omega
    · obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le h
      have key : 4 ≤ val (L.y a) + val (L.y (a + 1)) + val (L.y (a + 2)) ∧
          val (L.y a) + val (L.y (a + 1)) + val (L.y (a + 2)) ≤ 5 := by
        have h2 := hy a
        revert h2
        cases L.y a <;> cases L.y (a + 1) <;> cases L.y (a + 2) <;> simp [val]
      have s1 := L.succ a; have s2 := L.succ (a + 1); have s3 := L.succ (a + 2)
      have := ih t' (by omega) (a + 3)
      rw [show a + (3 + t') = a + 3 + t' by omega]
      have e3 : L.Q (a + 3) = L.Q a + (val (L.y a) + val (L.y (a + 1)) + val (L.y (a + 2))) := by
        rw [show a + 3 = a + 2 + 1 by omega, L.succ, show a + 2 = a + 1 + 1 by omega, L.succ,
          L.succ]; omega
      have := L.mono (show a + 3 ≤ a + 3 + t' by omega)
      omega

lemma run_sum (hy : NoT L.y) (a t : ℕ) : L.Q (a + t) - L.Q a ≤ 2 * t - t / 3 :=
  (L.sum_bounds hy a t).2

lemma run_grow (hy : NoT L.y) (a t : ℕ) : t + t / 3 ≤ L.Q (a + t) - L.Q a :=
  (L.sum_bounds hy a t).1

lemma wseg_run (c : ℕ) :
    wseg L.x (L.Q c) (L.Q (c + 1)) = replicate (val (L.y c)) (xor (L.x 0) c.bodd) := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp [wseg, L.succ], ?_⟩
  intro b hb
  simp only [wseg, List.mem_map, List.mem_range] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  exact L.run c i (by rw [L.succ] at hi; omega)

/-- **Core lemma.** The expansion of a factor of the upper word is the factor between the
corresponding run starts. -/
lemma E_wseg {a b : ℕ} (h : a ≤ b) :
    E (xor (L.x 0) a.bodd) (wseg L.y a b) = wseg L.x (L.Q a) (L.Q b) := by
  induction b, h using Nat.le_induction with
  | base => simp [wseg_self]
  | succ b hab ih =>
    rw [wseg_snoc L.y hab, E_append, ih, wseg_length]
    have hb : xor (xor (L.x 0) a.bodd) (b - a).bodd = xor (L.x 0) b.bodd := by
      rw [Bool.xor_assoc, bodd_sub hab]
    rw [hb]
    have : E (xor (L.x 0) b.bodd) [L.y b] = wseg L.x (L.Q b) (L.Q (b + 1)) := by
      rw [L.wseg_run]; simp [E]
    rw [this]
    exact wseg_append L.x (L.mono hab) (L.mono (Nat.le_succ b))

lemma valsum_wseg {a b : ℕ} (h : a ≤ b) : valsum (wseg L.y a b) = L.Q b - L.Q a := by
  induction b, h using Nat.le_induction with
  | base => simp [wseg_self, valsum]
  | succ b hab ih =>
    rw [wseg_snoc L.y hab, valsum_append, ih, L.succ]
    have := L.mono hab
    simp [valsum]; omega

end Lvl


/-! ### Matching run ends in a common region -/

/-- In a common region `L1.x[x, x+L) = L2.x[y, y+L)` that starts at run ends `x = L1.Q cx`,
`y = L2.Q cy`, the run ends match one-to-one. -/
lemma match_runsT (L1 L2 : Lvl) {x y L cx cy : ℕ} (hx : L1.Q cx = x) (hy : L2.Q cy = y)
    (hc : ∀ i < L, L1.x (x + i) = L2.x (y + i)) :
    ∀ j, L1.Q (cx + j) < x + L → L1.Q (cx + j) + y = L2.Q (cy + j) + x := by
  intro j
  induction j with
  | zero => intro _; simp only [Nat.add_zero]; omega
  | succ j ih =>
    intro hj
    have hlt : L1.Q (cx + j) < L1.Q (cx + (j + 1)) := L1.lt_iff.mpr (by omega)
    have ih := ih (by omega)
    have hge : x ≤ L1.Q (cx + j) := by rw [← hx]; exact L1.mono (by omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show x ≤ L1.Q (cx + (j + 1)) by omega)
    have hbd : L2.bd (y + m) := by
      rw [L2.bd_iff (by omega)]
      have e1 := hc m (by omega)
      have e2 := hc (m - 1) (by omega)
      have hu : L1.x (x + m - 1) ≠ L1.x (x + m) :=
        (L1.bd_iff (by omega)).mp ⟨cx + (j + 1), by omega⟩
      rw [show x + (m - 1) = x + m - 1 by omega, show y + (m - 1) = y + m - 1 by omega] at e2
      rw [← e1, ← e2]; exact hu
    obtain ⟨c', hc'⟩ := hbd
    have h1 : cy + j < c' := L2.lt_iff.mp (by omega)
    have h2 : L2.Q (cy + (j + 1)) ≤ L2.Q c' := L2.mono (by omega)
    have hlt' : L2.Q (cy + j) < L2.Q (cy + (j + 1)) := L2.lt_iff.mpr (by omega)
    obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le (show y ≤ L2.Q (cy + (j + 1)) by omega)
    have hbd' : L1.bd (x + m') := by
      rw [L1.bd_iff (by omega)]
      have e1 := hc m' (by omega)
      have e2 := hc (m' - 1) (by omega)
      have hv : L2.x (y + m' - 1) ≠ L2.x (y + m') :=
        (L2.bd_iff (by omega)).mp ⟨cy + (j + 1), by omega⟩
      rw [show x + (m' - 1) = x + m' - 1 by omega, show y + (m' - 1) = y + m' - 1 by omega] at e2
      rw [e1, e2]; exact hv
    obtain ⟨c'', hc''⟩ := hbd'
    have h3 : cx + j < c'' := L1.lt_iff.mp (by omega)
    have h4 : L1.Q (cx + (j + 1)) ≤ L1.Q c'' := L1.mono (by omega)
    omega

lemma match_lettersT (L1 L2 : Lvl) {x y L cx cy : ℕ} (hx : L1.Q cx = x) (hy : L2.Q cy = y)
    (hc : ∀ i < L, L1.x (x + i) = L2.x (y + i)) :
    ∀ j, L1.Q (cx + j + 1) < x + L → L1.y (cx + j) = L2.y (cy + j) := by
  intro j hj
  have h1 := match_runsT L1 L2 hx hy hc j (by have := L1.lt_succ (cx + j); omega)
  have h2 := match_runsT L1 L2 hx hy hc (j + 1) (by rw [← add_assoc]; exact hj)
  rw [← add_assoc, ← add_assoc, L1.succ, L2.succ] at h2
  exact val_inj (by omega)

/-! ### Configurations and one decoding step -/

/-- Two occurrences with centres `w1[s, e)` and `w2[t, f)` that differ in their first and last
letters, a common left flank of length `α` and a common right flank of length `β`. -/
structure CfgT (w1 w2 : ℕ → Bool) (p : Pos) (α β : ℕ) : Prop where
  se : p.s < p.e
  tf : p.t < p.f
  αs : α ≤ p.s
  αt : α ≤ p.t
  left : ∀ i < α, w1 (p.s - α + i) = w2 (p.t - α + i)
  right : ∀ i < β, w1 (p.e + i) = w2 (p.f + i)
  first : w1 p.s ≠ w2 p.t
  last : w1 (p.e - 1) ≠ w2 (p.f - 1)

/-- `q` is the decoding of `p` at a level with run starts `Q1`, `Q2` and bottom colours `c1`,
`c2`: the cuts just outside `p`'s centres are `q`'s run ends, with equal run colours. -/
structure UpT (c1 c2 : Bool) (Q1 Q2 : ℕ → ℕ) (p q : Pos) : Prop where
  s : Q1 q.s + 1 = p.s
  t : Q2 q.t + 1 = p.t
  e : Q1 q.e = p.e + 1
  f : Q2 q.f = p.f + 1
  cs : xor c1 q.s.bodd = xor c2 q.t.bodd
  ce : xor c1 q.e.bodd = xor c2 q.f.bodd

lemma xor_not_eq {c1 c2 u v : Bool} (h : xor c1 u = xor c2 v) : xor c1 (!u) = xor c2 (!v) := by
  cases c1 <;> cases c2 <;> cases u <;> cases v <;> simp_all

/-- The decoded centres expand with the run colour of the first cut and trim back. -/
lemma step_upT (L1 L2 : Lvl) {p q : Pos} (hU : UpT (L1.x 0) (L2.x 0) L1.Q L2.Q p q)
    (hq : q.s < q.e) (hq' : q.t < q.f) (hp : p.s ≤ p.e) (hp' : p.t ≤ p.f) :
    step (wseg L1.y q.s q.e, wseg L2.y q.t q.f) (xor (L1.x 0) q.s.bodd) =
      (wseg L1.x p.s p.e, wseg L2.x p.t p.f) := by
  simp only [step]
  rw [L1.E_wseg hq.le, hU.cs, L2.E_wseg hq'.le,
    trim_wseg L1.x (by have := hU.s; have := hU.e; omega),
    trim_wseg L2.x (by have := hU.t; have := hU.f; omega), hU.s, hU.e, hU.t, hU.f]
  simp

lemma first_neT (L1 L2 : Lvl) {a b x y : ℕ} (ha : L1.Q a + 1 = x) (hb : L2.Q b + 1 = y)
    (hxy : L1.x (x - 1) = L2.x (y - 1)) (hne : L1.x x ≠ L2.x y) : L1.y a ≠ L2.y b := by
  intro hk
  have va := L1.succ a
  have vb := L2.succ b
  have e3 : L1.x (x - 1) = xor (L1.x 0) a.bodd := by rw [show x - 1 = L1.Q a by omega, L1.x_Q]
  have e4 : L2.x (y - 1) = xor (L2.x 0) b.bodd := by rw [show y - 1 = L2.Q b by omega, L2.x_Q]
  have h5 : xor (L1.x 0) a.bodd = xor (L2.x 0) b.bodd := by rw [← e3, ← e4]; exact hxy
  rcases Bool.eq_false_or_eq_true (L1.y a) with la | la
  swap
  · have hx : L1.Q (a + 1) = x := by rw [va, la]; simp [val]; omega
    have hy : L2.Q (b + 1) = y := by rw [vb, ← hk, la]; simp [val]; omega
    have e1 : L1.x x = xor (L1.x 0) (a + 1).bodd := by rw [← hx, L1.x_Q]
    have e2 : L2.x y = xor (L2.x 0) (b + 1).bodd := by rw [← hy, L2.x_Q]
    apply hne; rw [e1, e2, Nat.bodd_succ, Nat.bodd_succ]; exact xor_not_eq h5
  · have hx : L1.Q (a + 1) = x + 1 := by rw [va, la]; simp [val]; omega
    have hy : L2.Q (b + 1) = y + 1 := by rw [vb, ← hk, la]; simp [val]; omega
    have e1 : L1.x x = xor (L1.x 0) a.bodd := L1.x_run (by omega) (by omega)
    have e2 : L2.x y = xor (L2.x 0) b.bodd := L2.x_run (by omega) (by omega)
    apply hne; rw [e1, e2]; exact h5

lemma last_neT (L1 L2 : Lvl) {a b x y : ℕ} (ha : L1.Q a = x + 1) (hb : L2.Q b = y + 1)
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hxy : L1.x x = L2.x y) (hne : L1.x (x - 1) ≠ L2.x (y - 1)) :
    L1.y (a - 1) ≠ L2.y (b - 1) := by
  intro hk
  have a1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, L1.zero] at ha; omega
    · exact h
  have b1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, L2.zero] at hb; omega
    · exact h
  have va := L1.succ (a - 1)
  have vb := L2.succ (b - 1)
  rw [Nat.sub_add_cancel a1] at va
  rw [Nat.sub_add_cancel b1] at vb
  rcases Bool.eq_false_or_eq_true (L1.y (a - 1)) with la | la
  · -- runs of length 2: x and x-1 in the same run
    have hx : L1.Q (a - 1) = x - 1 := by rw [la] at va; simp [val] at va; omega
    have hy : L2.Q (b - 1) = y - 1 := by rw [← hk, la] at vb; simp [val] at vb; omega
    have e1 : L1.x x = xor (L1.x 0) (a - 1).bodd :=
      L1.x_run (by omega) (by rw [Nat.sub_add_cancel a1]; omega)
    have e2 : L2.x y = xor (L2.x 0) (b - 1).bodd :=
      L2.x_run (by omega) (by rw [Nat.sub_add_cancel b1]; omega)
    have e3 : L1.x (x - 1) = xor (L1.x 0) (a - 1).bodd := by rw [← hx, L1.x_Q]
    have e4 : L2.x (y - 1) = xor (L2.x 0) (b - 1).bodd := by rw [← hy, L2.x_Q]
    apply hne; rw [e3, e4, ← e1, ← e2, hxy]
  · -- runs of length 1: x and y are run starts
    have hx : L1.Q (a - 1) = x := by rw [la] at va; simp [val] at va; omega
    have hy : L2.Q (b - 1) = y := by rw [← hk, la] at vb; simp [val] at vb; omega
    have ex : L1.x (x - 1) ≠ L1.x x := (L1.bd_iff hx1).mp ⟨a - 1, hx⟩
    have ey : L2.x (y - 1) ≠ L2.x y := (L2.bd_iff hy1).mp ⟨b - 1, hy⟩
    apply hne
    rw [← hxy] at ey
    revert ex ey; cases L1.x (x - 1) <;> cases L2.x (y - 1) <;> cases L1.x x <;> simp


/-- **One decoding step** at one level of two towers, with the flank bookkeeping. -/
theorem decodeT (L1 L2 : Lvl) {p : Pos} {α β : ℕ} (C : CfgT L1.x L2.x p α β) (hα : 2 ≤ α)
    (hβ : 2 ≤ β) :
    ∃ q α' β', CfgT L1.y L2.y q α' β' ∧ UpT (L1.x 0) (L2.x 0) L1.Q L2.Q p q ∧
      α ≤ L1.Q q.s - L1.Q (q.s - α') + 2 ∧ β ≤ L1.Q (q.e + β') - L1.Q q.e + 2 := by
  obtain ⟨hse, htf, hαs, hαt, hL, hR, hfirst, hlast⟩ := C
  -- the letters just outside the centres
  have l1 : L1.x (p.s - 1) = L2.x (p.t - 1) := by
    have := hL (α - 1) (by omega)
    rwa [show p.s - α + (α - 1) = p.s - 1 by omega,
      show p.t - α + (α - 1) = p.t - 1 by omega] at this
  have l2 : L1.x (p.s - 2) = L2.x (p.t - 2) := by
    have := hL (α - 2) (by omega)
    rwa [show p.s - α + (α - 2) = p.s - 2 by omega,
      show p.t - α + (α - 2) = p.t - 2 by omega] at this
  have r0 : L1.x p.e = L2.x p.f := by have := hR 0 (by omega); simpa using this
  have r1 : L1.x (p.e + 1) = L2.x (p.f + 1) := hR 1 (by omega)
  -- s − 1 and t − 1 are run ends
  have bs : L1.x (p.s - 2) ≠ L1.x (p.s - 1) := by
    intro h
    have h1 := L1.no3 (p.s - 2) (by rw [h, show p.s - 2 + 1 = p.s - 1 by omega])
    have h2 := L2.no3 (p.t - 2) (by rw [← l2, h, l1, show p.t - 2 + 1 = p.t - 1 by omega])
    rw [show p.s - 2 + 2 = p.s by omega, show p.s - 2 + 1 = p.s - 1 by omega] at h1
    rw [show p.t - 2 + 2 = p.t by omega, show p.t - 2 + 1 = p.t - 1 by omega, ← l1] at h2
    apply hfirst; revert h1 h2
    cases L1.x p.s <;> cases L2.x p.t <;> cases L1.x (p.s - 1) <;> simp
  obtain ⟨a0, ha0⟩ : L1.bd (p.s - 1) := (L1.bd_iff (by omega)).mpr
    (by rw [show p.s - 1 - 1 = p.s - 2 by omega]; exact bs)
  obtain ⟨b0, hb0⟩ : L2.bd (p.t - 1) := (L2.bd_iff (by omega)).mpr
    (by rw [show p.t - 1 - 1 = p.t - 2 by omega, ← l2, ← l1]; exact bs)
  -- e + 1 and f + 1 are run ends
  have be : L1.x p.e ≠ L1.x (p.e + 1) := by
    intro h
    have h1 : L1.x (p.e - 1) ≠ L1.x p.e := by
      intro h'; have := L1.no3 (p.e - 1) (by rw [h', show p.e - 1 + 1 = p.e by omega])
      rw [show p.e - 1 + 2 = p.e + 1 by omega, show p.e - 1 + 1 = p.e by omega] at this
      exact this h.symm
    have h2 : L2.x (p.f - 1) ≠ L2.x p.f := by
      intro h'; have := L2.no3 (p.f - 1) (by rw [h', show p.f - 1 + 1 = p.f by omega])
      rw [show p.f - 1 + 2 = p.f + 1 by omega, show p.f - 1 + 1 = p.f by omega, ← r0, ← r1]
        at this
      exact this h.symm
    rw [← r0] at h2
    apply hlast; revert h1 h2
    cases L1.x (p.e - 1) <;> cases L2.x (p.f - 1) <;> cases L1.x p.e <;> simp
  obtain ⟨a1, ha1⟩ : L1.bd (p.e + 1) := (L1.bd_iff (by omega)).mpr (by simpa using be)
  obtain ⟨b1, hb1⟩ : L2.bd (p.f + 1) :=
    (L2.bd_iff (by omega)).mpr (by simpa [← r0, ← r1] using be)
  have cs : xor (L1.x 0) a0.bodd = xor (L2.x 0) b0.bodd := by
    rw [← L1.x_Q, ← L2.x_Q, ha0, hb0, l1]
  have ce : xor (L1.x 0) a1.bodd = xor (L2.x 0) b1.bodd := by
    rw [← L1.x_Q, ← L2.x_Q, ha1, hb1, r1]
  -- the left flank: its far run end
  obtain ⟨xL, yL, cx, cy, hcx, hcy, hxL1, hxL2, hyL, hcom⟩ : ∃ xL yL cx cy, L1.Q cx = xL ∧
      L2.Q cy = yL ∧ p.s - α ≤ xL ∧ xL ≤ p.s - α + 1 ∧ yL + p.s = xL + p.t ∧
      ∀ i < p.s - xL, L1.x (xL + i) = L2.x (yL + i) := by
    by_cases hd : L1.x (p.s - α) = L1.x (p.s - α + 1)
    · have bdx : L1.bd (p.s - α) := by
        rcases Nat.eq_zero_or_pos (p.s - α) with h0 | h0
        · exact ⟨0, by rw [L1.zero, h0]⟩
        · refine (L1.bd_iff h0).mpr fun h => ?_
          have := L1.no3 (p.s - α - 1) (by rw [h, show p.s - α - 1 + 1 = p.s - α by omega])
          rw [show p.s - α - 1 + 2 = p.s - α + 1 by omega,
            show p.s - α - 1 + 1 = p.s - α by omega] at this
          exact this hd.symm
      have hd' : L2.x (p.t - α) = L2.x (p.t - α + 1) := by
        have e0 := hL 0 (by omega); have e1 := hL 1 (by omega)
        simp only [add_zero] at e0; rw [← e0, ← e1, hd]
      have bdy : L2.bd (p.t - α) := by
        rcases Nat.eq_zero_or_pos (p.t - α) with h0 | h0
        · exact ⟨0, by rw [L2.zero, h0]⟩
        · refine (L2.bd_iff h0).mpr fun h => ?_
          have := L2.no3 (p.t - α - 1) (by rw [h, show p.t - α - 1 + 1 = p.t - α by omega])
          rw [show p.t - α - 1 + 2 = p.t - α + 1 by omega,
            show p.t - α - 1 + 1 = p.t - α by omega] at this
          exact this hd'.symm
      obtain ⟨cx, hcx⟩ := bdx
      obtain ⟨cy, hcy⟩ := bdy
      exact ⟨_, _, cx, cy, hcx, hcy, le_rfl, by omega, by omega, fun i hi => hL i (by omega)⟩
    · have bdx : L1.bd (p.s - α + 1) := (L1.bd_iff (by omega)).mpr (by simpa using hd)
      have bdy : L2.bd (p.t - α + 1) := (L2.bd_iff (by omega)).mpr (by
        have e0 := hL 0 (by omega); have e1 := hL 1 (by omega)
        simp only [add_zero] at e0; simpa [← e0, ← e1] using hd)
      obtain ⟨cx, hcx⟩ := bdx
      obtain ⟨cy, hcy⟩ := bdy
      refine ⟨_, _, cx, cy, hcx, hcy, by omega, le_rfl, by omega, fun i hi => ?_⟩
      have := hL (i + 1) (by omega)
      rwa [← add_assoc, ← add_assoc, add_right_comm (p.s - α), add_right_comm (p.t - α)] at this
  have hcxa : cx ≤ a0 := L1.le_iff.mp (by omega)
  have mL := match_runsT L1 L2 hcx hcy hcom (a0 - cx) (by rw [Nat.add_sub_cancel' hcxa]; omega)
  rw [Nat.add_sub_cancel' hcxa, ha0] at mL
  have hcyb : cy + (a0 - cx) = b0 := L2.inj (by omega)
  -- the right flank: its far run end
  obtain ⟨xR, L, cR, hcR, hxR1, hxR2, hxR3, hcomR⟩ : ∃ xR L cR, L1.Q cR = xR ∧
      p.e + 1 ≤ xR ∧ xR < p.e + 1 + L ∧ β ≤ xR - (p.e + 1) + 2 ∧
      ∀ i < L, L1.x (p.e + 1 + i) = L2.x (p.f + 1 + i) := by
    by_cases hd : L1.x (p.e + β - 2) = L1.x (p.e + β - 1)
    · have hβ3 : 3 ≤ β := by
        by_contra h3
        rw [show p.e + β - 2 = p.e by omega, show p.e + β - 1 = p.e + 1 by omega] at hd
        exact be hd
      have n1 := L1.no3 (p.e + β - 2)
        (by rw [hd, show p.e + β - 2 + 1 = p.e + β - 1 by omega])
      have hdf : L2.x (p.f + β - 2) = L2.x (p.f + β - 1) := by
        have e0 := hR (β - 2) (by omega); have e1 := hR (β - 1) (by omega)
        rw [show p.e + (β - 2) = p.e + β - 2 by omega,
          show p.f + (β - 2) = p.f + β - 2 by omega] at e0
        rw [show p.e + (β - 1) = p.e + β - 1 by omega,
          show p.f + (β - 1) = p.f + β - 1 by omega] at e1
        rw [← e0, ← e1, hd]
      have n2 := L2.no3 (p.f + β - 2)
        (by rw [hdf, show p.f + β - 2 + 1 = p.f + β - 1 by omega])
      rw [show p.e + β - 2 + 2 = p.e + β by omega,
        show p.e + β - 2 + 1 = p.e + β - 1 by omega] at n1
      rw [show p.f + β - 2 + 2 = p.f + β by omega,
        show p.f + β - 2 + 1 = p.f + β - 1 by omega] at n2
      have e1 := hR (β - 1) (by omega)
      rw [show p.e + (β - 1) = p.e + β - 1 by omega,
        show p.f + (β - 1) = p.f + β - 1 by omega] at e1
      have ext : L1.x (p.e + β) = L2.x (p.f + β) := by
        rw [← e1] at n2; revert n1 n2
        cases L1.x (p.e + β) <;> cases L2.x (p.f + β) <;> cases L1.x (p.e + β - 1) <;> simp
      obtain ⟨cR, hcR⟩ : L1.bd (p.e + β) :=
        (L1.bd_iff (by omega)).mpr (fun h => n1 h.symm)
      refine ⟨_, β, cR, hcR, by omega, by omega, by omega, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i (β - 1) with h | h
      · have := hR (i + 1) (by omega)
        rwa [← add_assoc, ← add_assoc, add_right_comm p.e, add_right_comm p.f] at this
      · rw [show p.e + 1 + i = p.e + β by omega, show p.f + 1 + i = p.f + β by omega]; exact ext
    · obtain ⟨cR, hcR⟩ : L1.bd (p.e + β - 1) := (L1.bd_iff (by omega)).mpr (by
        rw [show p.e + β - 1 - 1 = p.e + β - 2 by omega]; exact hd)
      refine ⟨_, β - 1, cR, hcR, by omega, by omega, by omega, fun i hi => ?_⟩
      have := hR (i + 1) (by omega)
      rwa [← add_assoc, ← add_assoc, add_right_comm p.e, add_right_comm p.f] at this
  have hcRa : a1 ≤ cR := L1.le_iff.mp (by omega)
  have mR := match_runsT L1 L2 ha1 hb1 hcomR (cR - a1) (by rw [Nat.add_sub_cancel' hcRa]; omega)
  rw [Nat.add_sub_cancel' hcRa] at mR
  -- assemble
  refine ⟨⟨a0, b0, a1, b1⟩, a0 - cx, cR - a1, ⟨?_, ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega, cs, ce⟩, ?_, ?_⟩
  · exact L1.lt_iff.mp (by simp; omega)
  · exact L2.lt_iff.mp (by simp; omega)
  · simp; omega
  · intro i hi
    simp only
    rw [show a0 - (a0 - cx) + i = cx + i by omega, show b0 - (a0 - cx) + i = cy + i by omega]
    exact match_lettersT L1 L2 hcx hcy hcom i (by
      have := L1.mono (show cx + i + 1 ≤ a0 by omega); omega)
  · intro i hi
    simp only
    exact match_lettersT L1 L2 ha1 hb1 hcomR i (by
      have := L1.mono (show a1 + i + 1 ≤ cR by omega); omega)
  · show L1.y a0 ≠ L2.y b0
    exact first_neT L1 L2 (x := p.s) (y := p.t) (by omega) (by omega) l1 hfirst
  · show L1.y (a1 - 1) ≠ L2.y (b1 - 1)
    exact last_neT L1 L2 (x := p.e) (y := p.f) ha1 hb1 (by omega) (by omega) r0 hlast
  · simp only; rw [show a0 - (a0 - cx) = cx by omega]; omega
  · simp only; rw [Nat.add_sub_cancel' hcRa]; omega


/-! ### The flank recursion -/

/-- **Tower.** With both flanks at least `f_n`, a configuration at height `j` decodes `n` times,
provided `j + n < N`. -/
theorem towerT {N : ℕ} (T1 T2 : Tower N) (n : ℕ) : ∀ (j : ℕ), j + n < N → ∀ (p : Pos) (α β : ℕ),
    CfgT (T1.w j) (T2.w j) p α β → fseq n ≤ α → fseq n ≤ β →
    ∃ ps : ℕ → Pos, ps 0 = p ∧
      (∀ i ≤ n, ∃ α β, CfgT (T1.w (j + i)) (T2.w (j + i)) (ps i) α β) ∧
      ∀ i < n, UpT (T1.w (j + i) 0) (T2.w (j + i) 0) (T1.Q (j + i)) (T2.Q (j + i)) (ps i)
        (ps (i + 1)) := by
  induction n with
  | zero =>
    intro j _ p α β C _ _
    refine ⟨fun _ => p, rfl, fun i hi => ?_, fun i hi => absurd hi (by omega)⟩
    obtain rfl : i = 0 := by omega
    exact ⟨α, β, C⟩
  | succ n ih =>
    intro j hj p α β C hα hβ
    have h2 := fseq_two n
    obtain ⟨q, α', β', C', hU, hbα, hbβ⟩ :=
      decodeT (T1.lvl j (by omega)) (T2.lvl j (by omega)) C (by omega) (by omega)
    have hy1 : NoT (T1.w (j + 1)) := (T1.lvl (j + 1) (by omega)).no3
    have hy2 : NoT (T2.w (j + 1)) := (T2.lvl (j + 1) (by omega)).no3
    have hα' : fseq n ≤ α' := book hα hbα (by
      have := (T1.lvl j (by omega)).run_sum hy1 (q.s - α') α'
      rw [Nat.sub_add_cancel C'.αs] at this; exact this)
    have hβ' : fseq n ≤ β' := book hβ hbβ ((T1.lvl j (by omega)).run_sum hy1 q.e β')
    obtain ⟨ps, h0, hC, hUp⟩ := ih (j + 1) (by omega) q α' β' C' hα' hβ'
    refine ⟨fun i => match i with | 0 => p | i + 1 => ps i, rfl, ?_, ?_⟩
    · intro i hi
      rcases i with _ | i
      · exact ⟨α, β, C⟩
      · rw [show j + (i + 1) = j + 1 + i by omega]; exact hC i (by omega)
    · intro i hi
      rcases i with _ | i
      · simp only; rw [h0]; exact hU
      · rw [show j + (i + 1) = j + 1 + i by omega]; exact hUp i (by omega)

/-! ### Lengths along the tower -/

lemma grow1T (L : Lvl) (hy : NoT L.y) {a b x y : ℕ} (h1 : L.Q a + 1 = x) (h2 : L.Q b = y + 1)
    (hab : a < b) : (b - a) + (b - a) / 3 ≤ y - x + 2 := by
  have := L.run_grow hy a (b - a)
  rw [Nat.add_sub_cancel' hab.le] at this
  omega

/-- If the run colours of two occurrences agree at both ends, the lengths agree mod 2. -/
lemma col_par {c1 c2 : Bool} {s t e f : ℕ} (h1 : xor c1 s.bodd = xor c2 t.bodd)
    (h2 : xor c1 e.bodd = xor c2 f.bodd) (hse : s ≤ e) (htf : t ≤ f) :
    (e - s) % 2 = (f - t) % 2 := by
  have a1 := Nat.mod_two_of_bodd s
  have a2 := Nat.mod_two_of_bodd t
  have a3 := Nat.mod_two_of_bodd e
  have a4 := Nat.mod_two_of_bodd f
  revert a1 a2 a3 a4 h1 h2
  cases c1 <;> cases c2 <;> cases s.bodd <;> cases t.bodd <;> cases e.bodd <;> cases f.bodd <;>
    simp <;> omega

lemma vtx_ofT {w1 w2 : ℕ → Bool} (h1' : NoT w1) (h2' : NoT w2) {q : Pos} {α β : ℕ}
    (C : CfgT w1 w2 q α β) (hpar : (q.e - q.s) % 2 = (q.f - q.t) % 2) (h1 : q.e - q.s ≤ 8)
    (h2 : q.f - q.t ≤ 8) : vtx (wseg w1 q.s q.e, wseg w2 q.t q.f) = true := by
  have hse := C.se; have htf := C.tf
  have n1 := noTriple_wseg h1' (q.e - q.s) q.s
  have n2 := noTriple_wseg h2' (q.f - q.t) q.t
  rw [Nat.add_sub_cancel' hse.le] at n1
  rw [Nat.add_sub_cancel' htf.le] at n2
  simp only [vtx, isVertex, wseg_length, wseg_head _ hse, wseg_head _ htf, wseg_getLast _ hse,
    wseg_getLast _ htf, n1, n2, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
    ne_eq, Option.some.injEq]
  refine ⟨⟨⟨⟨⟨⟨by omega, h1⟩, by omega⟩, h2⟩, trivial⟩, trivial⟩, ⟨hpar, C.first⟩, C.last⟩

lemma lens_upT (L1 L2 : Lvl) {p q : Pos} (hU : UpT (L1.x 0) (L2.x 0) L1.Q L2.Q p q)
    (hq : q.s < q.e) (hq' : q.t < q.f) (hp : p.s ≤ p.e) (hp' : p.t ≤ p.f) :
    lens (wseg L1.y q.s q.e, wseg L2.y q.t q.f) =
      (((p.e - p.s : ℕ) : ℤ), ((p.f - p.t : ℕ) : ℤ)) := by
  have u1 := hU.s; have u2 := hU.t; have u3 := hU.e; have u4 := hU.f
  have m1 := L1.mono hq.le; have m2 := L2.mono hq'.le
  simp only [lens, L1.valsum_wseg hq.le, L2.valsum_wseg hq'.le, Prod.mk.injEq]
  omega


/-! ### Theorem B for towers -/

/-- **Theorem B, positional form, for two towers.** -/
theorem thmB_posT {N : ℕ} (T1 T2 : Tower N) (p : Pos) (α β h : ℕ)
    (C : CfgT (T1.w 0) (T2.w 0) p α β) (hh : 1 ≤ h) (hN : h + 6 ≤ N)
    (hu : p.e - p.s < bseq h) (hv : p.f - p.t < bseq h)
    (hα : fseq (h + 5) ≤ α) (hβ : fseq (h + 5) ≤ β) :
    ∃ r ∈ records, r.z = (wseg (T1.w 0) p.s p.e, wseg (T2.w 0) p.t p.f) ∧
      r.a = ((p.e - p.s : ℕ) : ℤ) ∧ r.b = ((p.f - p.t : ℕ) : ℤ) := by
  obtain ⟨ps, h0, hC, hU⟩ := towerT T1 T2 (h + 5) 0 (by omega) p α β C hα hβ
  simp only [Nat.zero_add] at hC hU
  have noT1 : ∀ j < N, NoT (T1.w j) := fun j hj => (T1.lvl j hj).no3
  have noT2 : ∀ j < N, NoT (T2.w j) := fun j hj => (T2.lvl j hj).no3
  have cfg : ∀ j ≤ h + 5, (ps j).s < (ps j).e ∧ (ps j).t < (ps j).f := by
    intro j hj; obtain ⟨_, _, Cj⟩ := hC j hj; exact ⟨Cj.se, Cj.tf⟩
  let st : ℕ → Pair := fun j =>
    (wseg (T1.w j) (ps j).s (ps j).e, wseg (T2.w j) (ps j).t (ps j).f)
  let col : ℕ → Bool := fun j => xor (T1.w j 0) (ps (j + 1)).s.bodd
  have hstep : ∀ j < h + 5, st j = step (st (j + 1)) (col j) := fun j hj =>
    (step_upT (T1.lvl j (by omega)) (T2.lvl j (by omega)) (hU j hj)
      (cfg (j + 1) (by omega)).1 (cfg (j + 1) (by omega)).2
      (cfg j (by omega)).1.le (cfg j (by omega)).2.le).symm
  have hlens : ∀ j < h + 5, lens (st (j + 1)) =
      ((((ps j).e - (ps j).s : ℕ) : ℤ), (((ps j).f - (ps j).t : ℕ) : ℤ)) := fun j hj =>
    lens_upT (T1.lvl j (by omega)) (T2.lvl j (by omega)) (hU j hj)
      (cfg (j + 1) (by omega)).1 (cfg (j + 1) (by omega)).2
      (cfg j (by omega)).1.le (cfg j (by omega)).2.le
  -- parity of the lengths at heights ≥ 1
  have hpar : ∀ j, 1 ≤ j → j ≤ h + 5 →
      ((ps j).e - (ps j).s) % 2 = ((ps j).f - (ps j).t) % 2 := by
    intro j h1 h2
    have hU' := hU (j - 1) (by omega)
    rw [Nat.sub_add_cancel h1] at hU'
    exact col_par hU'.cs hU'.ce (cfg j h2).1.le (cfg j h2).2.le
  -- lengths at heights h, …, h+5 are at most 8
  let L1 : ℕ → ℕ := fun j => (ps j).e - (ps j).s
  let L2 : ℕ → ℕ := fun j => (ps j).f - (ps j).t
  have g1 : ∀ j < h + 5, L1 (j + 1) + L1 (j + 1) / 3 ≤ L1 j + 2 := fun j hj =>
    grow1T (T1.lvl j (by omega)) (noT1 (j + 1) (by omega)) (hU j hj).s (hU j hj).e
      (cfg (j + 1) (by omega)).1
  have g2 : ∀ j < h + 5, L2 (j + 1) + L2 (j + 1) / 3 ≤ L2 j + 2 := fun j hj =>
    grow1T (T2.lvl j (by omega)) (noT2 (j + 1) (by omega)) (hU j hj).t (hU j hj).f
      (cfg (j + 1) (by omega)).2
  have s1 : ∀ j, h ≤ j → j ≤ h + 5 → L1 j ≤ 8 := by
    intro j hj1 hj2; by_contra hc
    have := bseq_down L1 (h + 5) g1 j hj2 0 (by show 9 ≤ _; omega)
    have := bseq_mono (show h ≤ 0 + j by omega)
    simp only [L1, h0] at *; omega
  have s2 : ∀ j, h ≤ j → j ≤ h + 5 → L2 j ≤ 8 := by
    intro j hj1 hj2; by_contra hc
    have := bseq_down L2 (h + 5) g2 j hj2 0 (by show 9 ≤ _; omega)
    have := bseq_mono (show h ≤ 0 + j by omega)
    simp only [L2, h0] at *; omega
  have hvtx : ∀ i ≤ 5, vtx (st (h + i)) = true := fun i hi => by
    obtain ⟨_, _, Cj⟩ := hC (h + i) (by omega)
    exact vtx_ofT (noT1 _ (by omega)) (noT2 _ (by omega)) Cj (hpar (h + i) (by omega) (by omega))
      (s1 (h + i) (by omega) (by omega)) (s2 (h + i) (by omega) (by omega))
  -- some state at heights h, …, h+5 is in the core
  have hex : ∃ j, inCore (st j) = true := by
    by_contra hno
    push Not at hno
    have hw := avoid_of_walk (fun i => st (h + i)) (fun i => col (h + i)) 5
      (fun i hi => hstep (h + i) (by omega))
      (fun i hi => ⟨hvtx i (by omega), by simpa using hno (h + i)⟩)
    have := List.all_eq_true.mp no_avoid _ (mem_V0 (hvtx 5 le_rfl))
    rw [hw] at this; simp at this
  classical
  let J := Nat.find hex
  have hJ : inCore (st J) = true := Nat.find_spec hex
  have hJmin : ∀ j < J, inCore (st j) = false := fun j hj => by
    simpa using Nat.find_min hex hj
  have hJle : J ≤ h + 5 := by
    by_contra hc
    -- every height ≤ h+5 is outside the core, so the walk at h, …, h+5 avoids it
    have hw := avoid_of_walk (fun i => st (h + i)) (fun i => col (h + i)) 5
      (fun i hi => hstep (h + i) (by omega))
      (fun i hi => ⟨hvtx i (by omega), hJmin (h + i) (by omega)⟩)
    have := List.all_eq_true.mp no_avoid _ (mem_V0 (hvtx 5 le_rfl))
    rw [hw] at this; simp at this
  obtain ⟨e, he, hee⟩ := List.any_eq_true.mp hJ
  have hee' : e.1 = st J := by simpa using hee
  have hp0 : st 0 = (wseg (T1.w 0) p.s p.e, wseg (T2.w 0) p.t p.f) := by
    show (wseg (T1.w 0) (ps 0).s (ps 0).e, wseg (T2.w 0) (ps 0).t (ps 0).f) = _
    rw [h0]
  rcases Nat.eq_zero_or_pos J with hJ0 | hJ0
  · -- (u, v) is itself a core state
    refine ⟨⟨e.1, [], e.1.1.length, e.1.2.length, e.1⟩, ?_, ?_, ?_, ?_⟩
    · unfold records recordsF; rw [mem_flatMap]; exact ⟨e, he, by simp⟩
    · simp only; rw [hee', hJ0]; exact hp0
    · simp only; rw [hee', hJ0]; simp [st, h0, wseg_length]
    · simp only; rw [hee', hJ0]; simp [st, h0, wseg_length]
  · -- the colour at J leaves the core
    have hcol : col (J - 1) = !e.2.1 := by
      have hs := hstep (J - 1) (by omega)
      rw [Nat.sub_add_cancel hJ0] at hs
      have hm := hJmin (J - 1) (by omega)
      have hcs := List.all_eq_true.mp core_succ e he
      simp only [Bool.and_eq_true, beq_iff_eq] at hcs
      cases hb : col (J - 1) <;> cases he2 : e.2.1 <;> simp only [Bool.not_false, Bool.not_true]
      · rw [hb, ← hee', ← he2, hcs.1] at hs; rw [hs] at hm; simp [hcs.2] at hm
      · rw [hb, ← hee', ← he2, hcs.1] at hs; rw [hs] at hm; simp [hcs.2] at hm
    -- the walk down from height J
    let x : ℕ → Pair := fun i => st (J - i)
    let d : ℕ → Bool := fun i => col (J - i - 1)
    have hx : ∀ i < J, x (i + 1) = step (x i) (d i) := by
      intro i hi
      have := hstep (J - i - 1) (by omega)
      rw [show J - i - 1 + 1 = J - i by omega] at this
      show st (J - (i + 1)) = _
      rw [show J - (i + 1) = J - i - 1 by omega]; exact this
    have hp : ∀ i, i + 1 < J → ((lens (x i)).1 - (lens (x i)).2) % 2 = 0 := by
      intro i hi
      show ((lens (st (J - i))).1 - (lens (st (J - i))).2) % 2 = 0
      have hl := hlens (J - i - 1) (by omega)
      rw [show J - i - 1 + 1 = J - i by omega] at hl
      rw [hl]
      have := hpar (J - i - 1) (by omega) (by omega)
      simp only; omega
    have hc0 : d 0 ∈ [!e.2.1] := by simp [d, hcol]
    have hrec : ∀ r ∈ exits e.1 12 [] e.1 [!e.2.1], r ∈ records := by
      intro r hr; unfold records recordsF; rw [mem_flatMap]; exact ⟨e, he, by simp [hr]⟩
    rcases Nat.lt_or_ge J 11 with hJ11 | hJ11
    · obtain ⟨r, hr, -, h2, h3, h4⟩ := mem_exits e.1 (J - 1) x d 12 [] [!e.2.1]
        (fun i hi => hx i (by omega)) (fun i hi => hp i (by omega)) (by omega) hc0
      have hx0 : x 0 = e.1 := by simp [x, hee']
      rw [hx0] at hr
      refine ⟨r, hrec r hr, ?_, ?_, ?_⟩
      · rw [h4]; show st (J - (J - 1 + 1)) = _; rw [show J - (J - 1 + 1) = 0 by omega]; exact hp0
      · rw [h2]; show (lens (st (J - (J - 1)))).1 = _
        rw [show J - (J - 1) = 0 + 1 by omega, hlens 0 (by omega), h0]
      · rw [h3]; show (lens (st (J - (J - 1)))).2 = _
        rw [show J - (J - 1) = 0 + 1 by omega, hlens 0 (by omega), h0]
    · -- an exit path of length 11 would contradict `depth_le_10`
      exfalso
      obtain ⟨r, hr, h1, -⟩ := mem_exits e.1 10 x d 12 [] [!e.2.1]
        (fun i hi => hx i (by omega)) (fun i hi => hp i (by omega)) (by omega) hc0
      have hx0 : x 0 = e.1 := by simp [x, hee']
      rw [hx0] at hr
      have := List.all_eq_true.mp depth_le_10 r (hrec r hr)
      simp only [decide_eq_true_eq] at this
      simp at h1; omega


/-! ### Theorem B for words -/

lemma wseg_split {w : ℕ → Bool} {p : ℕ} {A u B : List Bool}
    (h : wseg w p (p + (A ++ u ++ B).length) = A ++ u ++ B) :
    wseg w (p + A.length) (p + A.length + u.length) = u ∧
      ∀ i < A.length, A[i]? = some (w (p + i)) := by
  simp only [length_append] at h
  have e1 := wseg_append w (show p ≤ p + A.length by omega)
    (show p + A.length ≤ p + (A.length + u.length + B.length) by omega)
  have e2 := wseg_append w (show p + A.length ≤ p + A.length + u.length by omega)
    (show p + A.length + u.length ≤ p + (A.length + u.length + B.length) by omega)
  rw [← e1, ← e2, ← append_assoc] at h
  have l1 : (wseg w p (p + A.length)).length = A.length := by rw [wseg_length]; omega
  have l2 : (wseg w (p + A.length) (p + A.length + u.length)).length = u.length := by
    rw [wseg_length]; omega
  have l3 : (wseg w p (p + A.length) ++ wseg w (p + A.length) (p + A.length + u.length)).length =
      (A ++ u).length := by simp [l1, l2]
  obtain ⟨h12, -⟩ := List.append_inj h l3
  obtain ⟨hA, hu⟩ := List.append_inj h12 l1
  refine ⟨hu, fun i hi => ?_⟩
  rw [← hA]; exact wseg_get w p A.length i hi

lemma wseg_split_right {w : ℕ → Bool} {p : ℕ} {A u B : List Bool}
    (h : wseg w p (p + (A ++ u ++ B).length) = A ++ u ++ B) :
    ∀ i < B.length, B[i]? = some (w (p + A.length + u.length + i)) := by
  intro i hi
  have := wseg_get w p (A ++ u ++ B).length (A.length + u.length + i) (by simp; omega)
  rw [h] at this
  rw [show p + (A.length + u.length + i) = p + A.length + u.length + i by omega] at this
  rw [← this, List.getElem?_append_right (by simp)]
  congr 1; simp

/-- **Theorem B for two towers.** Let `AuB` and `AvB` be factors of the bottom words of two towers
of depth `N ≥ h + 6`, with `u, v` nonempty and differing in their first and in their last letters.
Let `h ≥ 1` with `b_h > max(|u|, |v|)`, and `|A|, |B| ≥ f_{h+5}`. Then `(u, v)` is the central
pair `r.z` of one of the records of the exit tree, and the record's signed lengths are `|u|, |v|`.
(Depth `N ≥ h + 6` suffices.) -/
theorem thmB_tower {N : ℕ} (T1 T2 : Tower N) (p q h : ℕ) (A B u v : List Bool)
    (hu : u ≠ []) (hv : v ≠ [])
    (h1 : wseg (T1.w 0) p (p + (A ++ u ++ B).length) = A ++ u ++ B)
    (h2 : wseg (T2.w 0) q (q + (A ++ v ++ B).length) = A ++ v ++ B)
    (hfirst : u.head? ≠ v.head?) (hlast : u.getLast? ≠ v.getLast?)
    (hh : 1 ≤ h) (hd : max u.length v.length < bseq h)
    (hA : fseq (h + 5) ≤ A.length) (hB : fseq (h + 5) ≤ B.length) (hN : h + 6 ≤ N) :
    ∃ r ∈ records, r.z = (u, v) ∧ r.a = u.length ∧ r.b = v.length := by
  obtain ⟨su, hAu⟩ := wseg_split h1
  obtain ⟨sv, hAv⟩ := wseg_split h2
  have hBu := wseg_split_right h1
  have hBv := wseg_split_right h2
  have lu : 1 ≤ u.length := List.length_pos_iff.mpr hu
  have lv : 1 ≤ v.length := List.length_pos_iff.mpr hv
  let pos : Pos := ⟨p + A.length, q + A.length, p + A.length + u.length, q + A.length + v.length⟩
  have hf2 := fseq_two (h + 4)
  have C : CfgT (T1.w 0) (T2.w 0) pos A.length B.length := by
    refine ⟨by simp [pos]; omega, by simp [pos]; omega, by simp [pos], by simp [pos], ?_, ?_,
      ?_, ?_⟩
    · intro i hi
      have a1 := hAu i hi; have a2 := hAv i hi; rw [a1] at a2
      simp only [pos, Nat.add_sub_cancel]; exact (Option.some.inj a2)
    · intro i hi
      have b1 := hBu i hi; have b2 := hBv i hi; rw [b1] at b2
      exact Option.some.inj b2
    · intro hk
      apply hfirst
      rw [← su, ← sv, wseg_head _ (by omega), wseg_head _ (by omega)]
      simp only [pos] at hk; rw [hk]
    · intro hk
      apply hlast
      rw [← su, ← sv, wseg_getLast _ (by omega), wseg_getLast _ (by omega)]
      simp only [pos] at hk; rw [hk]
  obtain ⟨r, hr, hz, ha, hb⟩ := thmB_posT T1 T2 pos A.length B.length h C hh hN
    (by simp [pos]; omega) (by simp [pos]; omega) hA hB
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · rw [hz]; simp only [pos, su, sv]
  · rw [ha]; simp [pos]
  · rw [hb]; simp [pos]

/-- **Theorem B's numerical consequences, for two towers.** `d ≤ 36`; the lag `||u| − |v||` is
one of 0, 1, 2, 4, 5, 7; and when `|u| = |v|`, `d ≤ 25`, `u, v` differ in at most 9 places and
their numbers of 2s differ by at most one. -/
theorem thmB_tower_bounds {N : ℕ} (T1 T2 : Tower N) (p q h : ℕ) (A B u v : List Bool)
    (hu : u ≠ []) (hv : v ≠ [])
    (h1 : wseg (T1.w 0) p (p + (A ++ u ++ B).length) = A ++ u ++ B)
    (h2 : wseg (T2.w 0) q (q + (A ++ v ++ B).length) = A ++ v ++ B)
    (hfirst : u.head? ≠ v.head?) (hlast : u.getLast? ≠ v.getLast?)
    (hh : 1 ≤ h) (hd : max u.length v.length < bseq h)
    (hA : fseq (h + 5) ≤ A.length) (hB : fseq (h + 5) ≤ B.length) (hN : h + 6 ≤ N) :
    u.length ≤ 36 ∧ v.length ≤ 36 ∧
      ((u.length : ℤ) - v.length).natAbs ∈ [0, 1, 2, 4, 5, 7] ∧
      (u.length = v.length → u.length ≤ 25 ∧
        ((u.zip v).filter fun x => x.1 != x.2).length ≤ 9 ∧
        -1 ≤ (v.count true : ℤ) - u.count true ∧ (v.count true : ℤ) - u.count true ≤ 1) := by
  obtain ⟨r, hr, hz, ha, hb⟩ :=
    thmB_tower T1 T2 p q h A B u v hu hv h1 h2 hfirst hlast hh hd hA hB hN
  have sr := List.all_eq_true.mp signed_range.1 r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at sr
  have lg := List.all_eq_true.mp lag_all r hr
  simp only [lag, ha, hb] at lg
  refine ⟨by omega, by omega, by simpa using lg, fun heq => ?_⟩
  have hf : r ∈ fixed := by
    unfold fixed; rw [mem_filter]; exact ⟨hr, by simp [ha, hb, heq]⟩
  have tb := List.all_eq_true.mp thmA_bounds.1 r hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, hamming, twos, hz] at tb
  refine ⟨by omega, tb.1.1.2, tb.1.2, tb.2⟩

/-- In Theorem B for towers the record found has both lengths positive, so it is one of the
520. -/
theorem thmB_tower_positive {N : ℕ} (T1 T2 : Tower N) (p q h : ℕ) (A B u v : List Bool)
    (hu : u ≠ []) (hv : v ≠ [])
    (h1 : wseg (T1.w 0) p (p + (A ++ u ++ B).length) = A ++ u ++ B)
    (h2 : wseg (T2.w 0) q (q + (A ++ v ++ B).length) = A ++ v ++ B)
    (hfirst : u.head? ≠ v.head?) (hlast : u.getLast? ≠ v.getLast?)
    (hh : 1 ≤ h) (hd : max u.length v.length < bseq h)
    (hA : fseq (h + 5) ≤ A.length) (hB : fseq (h + 5) ≤ B.length) (hN : h + 6 ≤ N) :
    ∃ r ∈ records.filter (fun r => 1 ≤ r.a && 1 ≤ r.b), r.z = (u, v) := by
  obtain ⟨r, hr, hz, ha, hb⟩ :=
    thmB_tower T1 T2 p q h A B u v hu hv h1 h2 hfirst hlast hh hd hA hB hN
  have lu : 1 ≤ u.length := List.length_pos_iff.mpr hu
  have lv : 1 ≤ v.length := List.length_pos_iff.mpr hv
  refine ⟨r, mem_filter.mpr ⟨hr, ?_⟩, hz⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, ha, hb]; omega

/-- Sanity check: Theorem B for K (`thmB`) is the case of two copies of `kTower`. -/
theorem thmB_K' (p q h : ℕ) (A B u v : List Bool) (hu : u ≠ []) (hv : v ≠ [])
    (h1 : seg p (p + (A ++ u ++ B).length) = A ++ u ++ B)
    (h2 : seg q (q + (A ++ v ++ B).length) = A ++ v ++ B)
    (hfirst : u.head? ≠ v.head?) (hlast : u.getLast? ≠ v.getLast?)
    (hh : 1 ≤ h) (hd : max u.length v.length < bseq h)
    (hA : fseq (h + 5) ≤ A.length) (hB : fseq (h + 5) ≤ B.length) :
    ∃ r ∈ records, r.z = (u, v) ∧ r.a = u.length ∧ r.b = v.length :=
  thmB_tower (kTower (h + 6)) (kTower (h + 6)) p q h A B u v hu hv
    (by show wseg k _ _ = _; rw [wseg_k]; exact h1)
    (by show wseg k _ _ = _; rw [wseg_k]; exact h2) hfirst hlast hh hd hA hB le_rfl

end FC
end Kol
