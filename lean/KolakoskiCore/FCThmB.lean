import KolakoskiCore.FiniteChanges
import KolakoskiCore.ReversalThm
import KolakoskiCore.Theorems

/-!
# Finite changes: Theorem B (finite flanks in K) and Corollary C for factors of K

Published note `structure/finite-changes`, §5. `FiniteChanges.lean` certifies the finite
graph, its core, the exit tree and the counts, all by kernel `decide`. This file proves the
reduction from factors of K to that finite data.

* **One decoding step** (`decode`). Suppose two occurrences in K carry centres `u = K[s, e)` and
  `v = K[t, f)`, with a common left flank of length `α ≥ 2` and a common right flank of length
  `β ≥ 2`, where `u, v` differ in their first and last letters. Then the cuts `s − 1`, `t − 1`,
  `e + 1` and `f + 1` are run ends `P a₀`, `P b₀`, `P a₁`, `P b₁`. The decoded centres
  `K[a₀, a₁)` and `K[b₀, b₁)` again differ in their first and last letters, have equal colours
  (`a₀ ≡ b₀`, `a₁ ≡ b₁`), and expand and trim back to `u, v`. Their common flanks `α'`, `β'`
  satisfy the note's bookkeeping `α ≤ (sum of α' run lengths) + 2`.
* **Flank recursion** (`book`, `tower`). With `α, β ≥ f_n` there are `n` decodings.
* **Remote ancestors are short** (`grow_step`, `big_len`).
* **Theorem B** (`thmB`). The walk at heights `h, …, h+5` lies in the 4006-vertex graph, so it
  meets the core (`no_avoid`). From the last core state, the path down to height
  0 is a branch of the exit tree (`mem_exits`), so `(u, v)` is a record.
* **Corollary C for factors** (`corC_factors`). Under a parity lock of length `H`, with flanks
  `≥ max(H, f_{h+5})`, `(u, v)` is a core state.

Positions are 0-based. `Pos` holds the four cuts `s, t, e, f`, and `Pos.pair` is
`(K[s, e), K[t, f))`.
-/

namespace Kol
namespace FC

open List Kol.RO

/-! ### Letters of K -/

lemma no3 (j : ℕ) (h : k j = k (j + 1)) : k (j + 2) ≠ k (j + 1) := by
  obtain ⟨c, h1, h2⟩ := exists_run j
  have hj := k_run h1 h2
  have h3 := P_succ_le c
  have hn : k (P (c + 1)) = !c.bodd := by rw [k_P]; simp [Nat.bodd_succ]
  by_cases h' : j + 1 < P (c + 1)
  · have e : P (c + 1) = j + 2 := by omega
    rw [e] at hn
    have : k (j + 1) = c.bodd := k_run (by omega) h'
    rw [hn, this]; cases c.bodd <;> simp
  · have e : P (c + 1) = j + 1 := by omega
    rw [e] at hn
    rw [hn, hj] at h
    exact absurd h (by cases c.bodd <;> simp)

lemma no_222 (j : ℕ) : k j = false ∨ k (j + 1) = false ∨ k (j + 2) = false := by
  by_contra hc
  simp only [not_or, Bool.not_eq_false] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  exact no3 j (by rw [h1, h2]) (by rw [h3, h2])

/-- `t` consecutive letters of K contain at least `⌊t/3⌋` ones. -/
lemma count_false_seg (a t : ℕ) : t ≤ 3 * (seg a (a + t)).count false + 2 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.lt_or_ge t 3 with h | h
    · omega
    · obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show 3 + t' = t' + 3 by omega, ← add_assoc, seg_snoc3, count_append]
      have := ih t' (by omega)
      have h3 : 1 ≤ [k (a + t'), k (a + t' + 1), k (a + t' + 2)].count false := by
        rcases no_222 (a + t') with e | e | e <;> simp [count_cons, e] <;> split_ifs <;> omega
      omega

lemma count_tf (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => simp
  | cons x w ih => cases x <;> simp <;> omega

/-- **Run sums.** `j` consecutive run lengths of K sum to at most `2j − ⌊j/3⌋`. -/
lemma run_sum (a t : ℕ) : P (a + t) - P a ≤ 2 * t - t / 3 := by
  have e := P_eq_add (show a ≤ a + t by omega)
  have c := count_false_seg a t
  have := count_tf (seg a (a + t))
  rw [valsum_eq, length_seg] at e; rw [length_seg] at this; omega

/-- Expansion grows a factor of length `t` to at least `t + ⌊t/3⌋`. -/
lemma run_grow (a t : ℕ) : t + t / 3 ≤ P (a + t) - P a := by
  have e := P_eq_add (show a ≤ a + t by omega)
  have c := count_true_seg a t
  rw [valsum_eq, length_seg] at e; omega

lemma noTriple_seg (n : ℕ) : ∀ a, noTriple (seg a (a + n)) = true := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n
      · simp [seg_self, noTriple]
      · rw [seg_single]; simp [noTriple]
      · rw [show a + 2 = a + 1 + 1 by omega, seg_snoc (by omega), seg_single]; simp [noTriple]
    · rw [seg_cons (by omega), seg_cons (by omega), seg_cons (by omega)]
      have := ih (n - 1) (by omega) (a + 1)
      rw [show a + 1 + (n - 1) = a + n by omega, seg_cons (by omega), seg_cons (by omega)] at this
      simp only [noTriple, this, Bool.and_true]
      have hn := no3 a
      by_cases e : k a = k (a + 1)
      · have h2 := hn e
        have h3 : ¬ k (a + 1) = k (a + 1 + 1) := fun h' =>
          h2 (by rw [show a + 2 = a + 1 + 1 by omega]; exact h'.symm)
        simp [e, h3]
      · simp [e]

lemma seg_head {a b : ℕ} (h : a < b) : (seg a b).head? = some (k a) := by
  rw [seg_cons h]; rfl

lemma seg_getLast {a b : ℕ} (h : a < b) : (seg a b).getLast? = some (k (b - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  rw [seg_snoc (by omega)]; simp

lemma trim_seg {a b : ℕ} (h : a + 2 ≤ b) : trim (seg a b) = seg (a + 1) (b - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  rw [seg_cons (by omega), seg_snoc (show a + 1 ≤ m by omega)]
  simp [trim]

lemma val_inj {x y : Bool} (h : val x = val y) : x = y := by
  cases x <;> cases y <;> simp_all [val]

lemma mod_of_bodd {a b : ℕ} (h : a.bodd = b.bodd) : a % 2 = b % 2 := by
  rw [Nat.mod_two_of_bodd, Nat.mod_two_of_bodd, h]

lemma bodd_of_mod' {a b : ℕ} (h : a % 2 = b % 2) : a.bodd = b.bodd := by
  have e1 := Nat.mod_two_of_bodd a
  have e2 := Nat.mod_two_of_bodd b
  cases ha : a.bodd <;> cases hb : b.bodd <;> simp_all

lemma P_le_iff {a b : ℕ} : P a ≤ P b ↔ a ≤ b := P_strictMono.le_iff_le

/-! ### Matching run ends in a common region -/

/-- In a common region `K[x, x+L) = K[y, y+L)` that starts at run ends `x = P cx`, `y = P cy`,
the run ends match one-to-one. -/
lemma match_runs {x y L cx cy : ℕ} (hx : P cx = x) (hy : P cy = y)
    (hc : ∀ i < L, k (x + i) = k (y + i)) :
    ∀ j, P (cx + j) < x + L → P (cx + j) + y = P (cy + j) + x := by
  intro j
  induction j with
  | zero => intro _; simp; omega
  | succ j ih =>
    intro hj
    have hlt : P (cx + j) < P (cx + (j + 1)) := P_lt_iff.mpr (by omega)
    have ih := ih (by omega)
    have hge : x ≤ P (cx + j) := by rw [← hx]; exact P_mono (by omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show x ≤ P (cx + (j + 1)) by omega)
    have hbd : bd (y + m) := by
      rw [bd_iff (by omega)]
      have e1 := hc m (by omega)
      have e2 := hc (m - 1) (by omega)
      have hu : k (x + m - 1) ≠ k (x + m) := (bd_iff (by omega)).mp ⟨cx + (j + 1), by omega⟩
      rw [show x + (m - 1) = x + m - 1 by omega, show y + (m - 1) = y + m - 1 by omega] at e2
      rw [← e1, ← e2]; exact hu
    obtain ⟨c', hc'⟩ := hbd
    have h1 : cy + j < c' := P_lt_iff.mp (by omega)
    have h2 : P (cy + (j + 1)) ≤ P c' := P_mono (by omega)
    have hlt' : P (cy + j) < P (cy + (j + 1)) := P_lt_iff.mpr (by omega)
    obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le (show y ≤ P (cy + (j + 1)) by omega)
    have hbd' : bd (x + m') := by
      rw [bd_iff (by omega)]
      have e1 := hc m' (by omega)
      have e2 := hc (m' - 1) (by omega)
      have hv : k (y + m' - 1) ≠ k (y + m') := (bd_iff (by omega)).mp ⟨cy + (j + 1), by omega⟩
      rw [show x + (m' - 1) = x + m' - 1 by omega, show y + (m' - 1) = y + m' - 1 by omega] at e2
      rw [e1, e2]; exact hv
    obtain ⟨c'', hc''⟩ := hbd'
    have h3 : cx + j < c'' := P_lt_iff.mp (by omega)
    have h4 : P (cx + (j + 1)) ≤ P c'' := P_mono (by omega)
    omega

lemma match_letters {x y L cx cy : ℕ} (hx : P cx = x) (hy : P cy = y)
    (hc : ∀ i < L, k (x + i) = k (y + i)) :
    ∀ j, P (cx + j + 1) < x + L → k (cx + j) = k (cy + j) := by
  intro j hj
  have h1 := match_runs hx hy hc j (by have := P_lt_succ (cx + j); omega)
  have h2 := match_runs hx hy hc (j + 1) (by rw [← add_assoc]; exact hj)
  rw [← add_assoc, ← add_assoc, P_succ, P_succ] at h2
  exact val_inj (by omega)

/-! ### Configurations and one decoding step -/

structure Pos where
  s : ℕ
  t : ℕ
  e : ℕ
  f : ℕ

/-- The two centres `(K[s, e), K[t, f))`. -/
def Pos.pair (p : Pos) : Pair := (seg p.s p.e, seg p.t p.f)

/-- Two occurrences with centres `K[s, e)` and `K[t, f)` that differ in their first and last
letters, a common left flank of length `α` and a common right flank of length `β`. -/
structure Cfg (p : Pos) (α β : ℕ) : Prop where
  se : p.s < p.e
  tf : p.t < p.f
  αs : α ≤ p.s
  αt : α ≤ p.t
  left : ∀ i < α, k (p.s - α + i) = k (p.t - α + i)
  right : ∀ i < β, k (p.e + i) = k (p.f + i)
  first : k p.s ≠ k p.t
  last : k (p.e - 1) ≠ k (p.f - 1)

/-- `q` is the decoding of `p`: the cuts just outside `p`'s centres are `q`'s run ends, with
equal colours on both sides. -/
structure Up (p q : Pos) : Prop where
  s : P q.s + 1 = p.s
  t : P q.t + 1 = p.t
  e : P q.e = p.e + 1
  f : P q.f = p.f + 1
  cs : q.s.bodd = q.t.bodd
  ce : q.e.bodd = q.f.bodd

/-- The update (2): the decoded pair expands with colour `c = a₀ mod 2` and trims back. -/
lemma step_up {p q : Pos} (hU : Up p q) (hq : q.s < q.e) (hq' : q.t < q.f) (hp : p.s ≤ p.e)
    (hp' : p.t ≤ p.f) : step q.pair q.s.bodd = p.pair := by
  simp only [step, Pos.pair]
  rw [E_seg hq.le, hU.cs, E_seg hq'.le, trim_seg (by have := hU.s; have := hU.e; omega),
    trim_seg (by have := hU.t; have := hU.f; omega), hU.s, hU.e, hU.t, hU.f]
  simp

lemma first_ne {a b x y : ℕ} (ha : P a + 1 = x) (hb : P b + 1 = y)
    (hxy : k (x - 1) = k (y - 1)) (hne : k x ≠ k y) : k a ≠ k b := by
  intro hk
  have va := P_succ a
  have vb := P_succ b
  have la : k a = false ∨ k a = true := by cases k a <;> simp
  -- run lengths are equal, so the runs end at the same offset
  rcases la with la | la
  · have hx : P (a + 1) = x := by rw [va, la]; simp [val]; omega
    have hy : P (b + 1) = y := by rw [vb, ← hk, la]; simp [val]; omega
    have e1 : k x = (a + 1).bodd := by rw [← hx, k_P]
    have e2 : k y = (b + 1).bodd := by rw [← hy, k_P]
    have e3 : k (x - 1) = a.bodd := by rw [show x - 1 = P a by omega, k_P]
    have e4 : k (y - 1) = b.bodd := by rw [show y - 1 = P b by omega, k_P]
    apply hne; rw [e1, e2, Nat.bodd_succ, Nat.bodd_succ, ← e3, ← e4, hxy]
  · have hx : P (a + 1) = x + 1 := by rw [va, la]; simp [val]; omega
    have hy : P (b + 1) = y + 1 := by rw [vb, ← hk, la]; simp [val]; omega
    have e1 : k x = a.bodd := k_run (by omega) (by omega)
    have e2 : k y = b.bodd := k_run (by omega) (by omega)
    have e3 : k (x - 1) = a.bodd := by rw [show x - 1 = P a by omega, k_P]
    have e4 : k (y - 1) = b.bodd := by rw [show y - 1 = P b by omega, k_P]
    apply hne; rw [e1, e2, ← e3, ← e4, hxy]

lemma last_ne {a b x y : ℕ} (ha : P a = x + 1) (hb : P b = y + 1) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hxy : k x = k y) (hne : k (x - 1) ≠ k (y - 1)) : k (a - 1) ≠ k (b - 1) := by
  intro hk
  have a1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, P_zero] at ha; omega
    · exact h
  have b1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, P_zero] at hb; omega
    · exact h
  have va := P_succ (a - 1)
  have vb := P_succ (b - 1)
  rw [Nat.sub_add_cancel a1] at va
  rw [Nat.sub_add_cancel b1] at vb
  rcases Bool.eq_false_or_eq_true (k (a - 1)) with la | la
  · -- runs of length 2: x and x-1 in the same run
    have hx : P (a - 1) = x - 1 := by rw [la] at va; simp [val] at va; omega
    have hy : P (b - 1) = y - 1 := by rw [← hk, la] at vb; simp [val] at vb; omega
    have e1 : k x = (a - 1).bodd := k_run (by omega) (by rw [Nat.sub_add_cancel a1]; omega)
    have e2 : k y = (b - 1).bodd := k_run (by omega) (by rw [Nat.sub_add_cancel b1]; omega)
    have e3 : k (x - 1) = (a - 1).bodd := by rw [← hx, k_P]
    have e4 : k (y - 1) = (b - 1).bodd := by rw [← hy, k_P]
    apply hne; rw [e3, e4, ← e1, ← e2, hxy]
  · -- runs of length 1: x and y are run starts
    have hx : P (a - 1) = x := by rw [la] at va; simp [val] at va; omega
    have hy : P (b - 1) = y := by rw [← hk, la] at vb; simp [val] at vb; omega
    have ex : k (x - 1) ≠ k x := (bd_iff hx1).mp ⟨a - 1, hx⟩
    have ey : k (y - 1) ≠ k y := (bd_iff hy1).mp ⟨b - 1, hy⟩
    apply hne
    rw [← hxy] at ey
    revert ex ey; cases k (x - 1) <;> cases k (y - 1) <;> cases k x <;> simp

/-- **One decoding step** (NOTE.md §5) with the flank bookkeeping. -/
theorem decode {p : Pos} {α β : ℕ} (C : Cfg p α β) (hα : 2 ≤ α) (hβ : 2 ≤ β) :
    ∃ q α' β', Cfg q α' β' ∧ Up p q ∧ α ≤ P q.s - P (q.s - α') + 2 ∧
      β ≤ P (q.e + β') - P q.e + 2 := by
  obtain ⟨hse, htf, hαs, hαt, hL, hR, hfirst, hlast⟩ := C
  -- the letters just outside the centres
  have l1 : k (p.s - 1) = k (p.t - 1) := by
    have := hL (α - 1) (by omega)
    rwa [show p.s - α + (α - 1) = p.s - 1 by omega, show p.t - α + (α - 1) = p.t - 1 by omega] at this
  have l2 : k (p.s - 2) = k (p.t - 2) := by
    have := hL (α - 2) (by omega)
    rwa [show p.s - α + (α - 2) = p.s - 2 by omega, show p.t - α + (α - 2) = p.t - 2 by omega] at this
  have r0 : k p.e = k p.f := by have := hR 0 (by omega); simpa using this
  have r1 : k (p.e + 1) = k (p.f + 1) := hR 1 (by omega)
  -- s − 1 and t − 1 are run ends
  have bs : k (p.s - 2) ≠ k (p.s - 1) := by
    intro h
    have h1 := no3 (p.s - 2) (by rw [h, show p.s - 2 + 1 = p.s - 1 by omega])
    have h2 := no3 (p.t - 2) (by rw [← l2, h, l1, show p.t - 2 + 1 = p.t - 1 by omega])
    rw [show p.s - 2 + 2 = p.s by omega, show p.s - 2 + 1 = p.s - 1 by omega] at h1
    rw [show p.t - 2 + 2 = p.t by omega, show p.t - 2 + 1 = p.t - 1 by omega, ← l1] at h2
    apply hfirst; revert h1 h2; cases k p.s <;> cases k p.t <;> cases k (p.s - 1) <;> simp
  obtain ⟨a0, ha0⟩ : bd (p.s - 1) := (bd_iff (by omega)).mpr
    (by rw [show p.s - 1 - 1 = p.s - 2 by omega]; exact bs)
  obtain ⟨b0, hb0⟩ : bd (p.t - 1) := (bd_iff (by omega)).mpr
    (by rw [show p.t - 1 - 1 = p.t - 2 by omega, ← l2, ← l1]; exact bs)
  -- e + 1 and f + 1 are run ends
  have be : k p.e ≠ k (p.e + 1) := by
    intro h
    have h1 : k (p.e - 1) ≠ k p.e := by
      intro h'; have := no3 (p.e - 1) (by rw [h', show p.e - 1 + 1 = p.e by omega])
      rw [show p.e - 1 + 2 = p.e + 1 by omega, show p.e - 1 + 1 = p.e by omega] at this
      exact this h.symm
    have h2 : k (p.f - 1) ≠ k p.f := by
      intro h'; have := no3 (p.f - 1) (by rw [h', show p.f - 1 + 1 = p.f by omega])
      rw [show p.f - 1 + 2 = p.f + 1 by omega, show p.f - 1 + 1 = p.f by omega, ← r0, ← r1] at this
      exact this h.symm
    rw [← r0] at h2
    apply hlast; revert h1 h2; cases k (p.e - 1) <;> cases k (p.f - 1) <;> cases k p.e <;> simp
  obtain ⟨a1, ha1⟩ : bd (p.e + 1) := (bd_iff (by omega)).mpr (by simpa using be)
  obtain ⟨b1, hb1⟩ : bd (p.f + 1) := (bd_iff (by omega)).mpr (by simpa [← r0, ← r1] using be)
  have cs : a0.bodd = b0.bodd := by rw [← k_P, ← k_P, ha0, hb0, l1]
  have ce : a1.bodd = b1.bodd := by rw [← k_P, ← k_P, ha1, hb1, r1]
  -- the left flank: its far run end
  obtain ⟨xL, yL, cx, cy, hcx, hcy, hxL1, hxL2, hyL, hcom⟩ : ∃ xL yL cx cy, P cx = xL ∧ P cy = yL ∧
      p.s - α ≤ xL ∧ xL ≤ p.s - α + 1 ∧ yL + p.s = xL + p.t ∧
      ∀ i < p.s - xL, k (xL + i) = k (yL + i) := by
    by_cases hd : k (p.s - α) = k (p.s - α + 1)
    · have bdx : bd (p.s - α) := by
        rcases Nat.eq_zero_or_pos (p.s - α) with h0 | h0
        · exact ⟨0, by rw [P_zero, h0]⟩
        · refine (bd_iff h0).mpr fun h => ?_
          have := no3 (p.s - α - 1) (by rw [h, show p.s - α - 1 + 1 = p.s - α by omega])
          rw [show p.s - α - 1 + 2 = p.s - α + 1 by omega, show p.s - α - 1 + 1 = p.s - α by omega]
            at this
          exact this hd.symm
      have hd' : k (p.t - α) = k (p.t - α + 1) := by
        have e0 := hL 0 (by omega); have e1 := hL 1 (by omega)
        simp only [add_zero] at e0; rw [← e0, ← e1, hd]
      have bdy : bd (p.t - α) := by
        rcases Nat.eq_zero_or_pos (p.t - α) with h0 | h0
        · exact ⟨0, by rw [P_zero, h0]⟩
        · refine (bd_iff h0).mpr fun h => ?_
          have := no3 (p.t - α - 1) (by rw [h, show p.t - α - 1 + 1 = p.t - α by omega])
          rw [show p.t - α - 1 + 2 = p.t - α + 1 by omega, show p.t - α - 1 + 1 = p.t - α by omega]
            at this
          exact this hd'.symm
      obtain ⟨cx, hcx⟩ := bdx
      obtain ⟨cy, hcy⟩ := bdy
      exact ⟨_, _, cx, cy, hcx, hcy, le_rfl, by omega, by omega, fun i hi => hL i (by omega)⟩
    · have bdx : bd (p.s - α + 1) := (bd_iff (by omega)).mpr (by simpa using hd)
      have bdy : bd (p.t - α + 1) := (bd_iff (by omega)).mpr (by
        have e0 := hL 0 (by omega); have e1 := hL 1 (by omega)
        simp only [add_zero] at e0; simpa [← e0, ← e1] using hd)
      obtain ⟨cx, hcx⟩ := bdx
      obtain ⟨cy, hcy⟩ := bdy
      refine ⟨_, _, cx, cy, hcx, hcy, by omega, le_rfl, by omega, fun i hi => ?_⟩
      have := hL (i + 1) (by omega)
      rwa [← add_assoc, ← add_assoc, add_right_comm (p.s - α), add_right_comm (p.t - α)] at this
  have hcxa : cx ≤ a0 := P_le_iff.mp (by omega)
  have mL := match_runs hcx hcy hcom (a0 - cx) (by rw [Nat.add_sub_cancel' hcxa]; omega)
  rw [Nat.add_sub_cancel' hcxa, ha0] at mL
  have hcyb : cy + (a0 - cx) = b0 := P_inj (by omega)
  -- the right flank: its far run end
  obtain ⟨xR, L, cR, hcR, hxR1, hxR2, hxR3, hcomR⟩ : ∃ xR L cR, P cR = xR ∧ p.e + 1 ≤ xR ∧
      xR < p.e + 1 + L ∧ β ≤ xR - (p.e + 1) + 2 ∧ ∀ i < L, k (p.e + 1 + i) = k (p.f + 1 + i) := by
    by_cases hd : k (p.e + β - 2) = k (p.e + β - 1)
    · have hβ3 : 3 ≤ β := by
        by_contra h3
        rw [show p.e + β - 2 = p.e by omega, show p.e + β - 1 = p.e + 1 by omega] at hd
        exact be hd
      have n1 := no3 (p.e + β - 2) (by rw [hd, show p.e + β - 2 + 1 = p.e + β - 1 by omega])
      have hdf : k (p.f + β - 2) = k (p.f + β - 1) := by
        have e0 := hR (β - 2) (by omega); have e1 := hR (β - 1) (by omega)
        rw [show p.e + (β - 2) = p.e + β - 2 by omega, show p.f + (β - 2) = p.f + β - 2 by omega]
          at e0
        rw [show p.e + (β - 1) = p.e + β - 1 by omega, show p.f + (β - 1) = p.f + β - 1 by omega]
          at e1
        rw [← e0, ← e1, hd]
      have n2 := no3 (p.f + β - 2) (by rw [hdf, show p.f + β - 2 + 1 = p.f + β - 1 by omega])
      rw [show p.e + β - 2 + 2 = p.e + β by omega, show p.e + β - 2 + 1 = p.e + β - 1 by omega]
        at n1
      rw [show p.f + β - 2 + 2 = p.f + β by omega, show p.f + β - 2 + 1 = p.f + β - 1 by omega]
        at n2
      have e1 := hR (β - 1) (by omega)
      rw [show p.e + (β - 1) = p.e + β - 1 by omega, show p.f + (β - 1) = p.f + β - 1 by omega]
        at e1
      have ext : k (p.e + β) = k (p.f + β) := by
        rw [← e1] at n2; revert n1 n2
        cases k (p.e + β) <;> cases k (p.f + β) <;> cases k (p.e + β - 1) <;> simp
      obtain ⟨cR, hcR⟩ : bd (p.e + β) := (bd_iff (by omega)).mpr (by
        rw [show p.e + β - 1 = p.e + β - 1 from rfl]; exact fun h => n1 h.symm)
      refine ⟨_, β, cR, hcR, by omega, by omega, by omega, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i (β - 1) with h | h
      · have := hR (i + 1) (by omega)
        rwa [← add_assoc, ← add_assoc, add_right_comm p.e, add_right_comm p.f] at this
      · rw [show p.e + 1 + i = p.e + β by omega, show p.f + 1 + i = p.f + β by omega]; exact ext
    · obtain ⟨cR, hcR⟩ : bd (p.e + β - 1) := (bd_iff (by omega)).mpr (by
        rw [show p.e + β - 1 - 1 = p.e + β - 2 by omega]; exact hd)
      refine ⟨_, β - 1, cR, hcR, by omega, by omega, by omega, fun i hi => ?_⟩
      have := hR (i + 1) (by omega)
      rwa [← add_assoc, ← add_assoc, add_right_comm p.e, add_right_comm p.f] at this
  have hcRa : a1 ≤ cR := P_le_iff.mp (by omega)
  have mR := match_runs ha1 hb1 hcomR (cR - a1) (by rw [Nat.add_sub_cancel' hcRa]; omega)
  rw [Nat.add_sub_cancel' hcRa] at mR
  -- assemble
  refine ⟨⟨a0, b0, a1, b1⟩, a0 - cx, cR - a1, ⟨?_, ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega, cs, ce⟩, ?_, ?_⟩
  · exact P_lt_iff.mp (by simp; omega)
  · exact P_lt_iff.mp (by simp; omega)
  · simp; omega
  · intro i hi
    simp only
    rw [show a0 - (a0 - cx) + i = cx + i by omega, show b0 - (a0 - cx) + i = cy + i by omega]
    exact match_letters hcx hcy hcom i (by
      have := P_mono (show cx + i + 1 ≤ a0 by omega); omega)
  · intro i hi
    simp only
    exact match_letters ha1 hb1 hcomR i (by
      have := P_mono (show a1 + i + 1 ≤ cR by omega); omega)
  · show k a0 ≠ k b0
    exact first_ne (x := p.s) (y := p.t) (by omega) (by omega) l1 hfirst
  · show k (a1 - 1) ≠ k (b1 - 1)
    exact last_ne (x := p.e) (y := p.f) ha1 hb1 (by omega) (by omega) r0 hlast
  · simp only; rw [show a0 - (a0 - cx) = cx by omega]; omega
  · simp only; rw [Nat.add_sub_cancel' hcRa]; omega

/-! ### The flank recursion -/

lemma fseq_two (n : ℕ) : 2 ≤ fseq (n + 1) := by
  cases n with
  | zero => decide
  | succ n => show 2 ≤ 3 + 2 * (fseq (n + 1) - 1) - (fseq (n + 1) - 1) / 3; omega

/-- **Flank bookkeeping.** A flank of length `f_{n+1}` leaves at least `f_n` decoded letters. -/
lemma book {n α α' S : ℕ} (hα : fseq (n + 1) ≤ α) (h : α ≤ S + 2) (hS : S ≤ 2 * α' - α' / 3) :
    fseq n ≤ α' := by
  cases n with
  | zero => simp [fseq]
  | succ m =>
    have hf : fseq (m + 1 + 1) = 3 + 2 * (fseq (m + 1) - 1) - (fseq (m + 1) - 1) / 3 := rfl
    have := fseq_two m
    by_contra hc
    have : 2 * α' - α' / 3 ≤ 2 * (fseq (m + 1) - 1) - (fseq (m + 1) - 1) / 3 := by omega
    omega

/-- **Tower.** With both flanks at least `f_n`, a configuration decodes `n` times. -/
theorem tower (n : ℕ) : ∀ (p : Pos) (α β : ℕ), Cfg p α β → fseq n ≤ α → fseq n ≤ β →
    ∃ ps : ℕ → Pos, ps 0 = p ∧ (∀ j ≤ n, ∃ α β, Cfg (ps j) α β) ∧
      ∀ j < n, Up (ps j) (ps (j + 1)) := by
  induction n with
  | zero => intro p α β C _ _; exact ⟨fun _ => p, rfl, fun j _ => ⟨α, β, C⟩, fun j hj => absurd hj (by omega)⟩
  | succ n ih =>
    intro p α β C hα hβ
    have h2 := fseq_two n
    obtain ⟨q, α', β', C', hU, hbα, hbβ⟩ := decode C (by omega) (by omega)
    have hα' : fseq n ≤ α' := book hα hbα (by
      have := run_sum (q.s - α') α'; rw [Nat.sub_add_cancel C'.αs] at this; exact this)
    have hβ' : fseq n ≤ β' := book hβ hbβ (run_sum q.e β')
    obtain ⟨ps, h0, hC, hUp⟩ := ih q α' β' C' hα' hβ'
    refine ⟨fun j => match j with | 0 => p | j + 1 => ps j, rfl, ?_, ?_⟩
    · intro j hj
      rcases j with _ | j
      · exact ⟨α, β, C⟩
      · exact hC j (by omega)
    · intro j hj
      rcases j with _ | j
      · simp only; rw [h0]; exact hU
      · exact hUp j (by omega)

/-! ### Lengths along the tower -/

lemma grow1 {a b x y : ℕ} (h1 : P a + 1 = x) (h2 : P b = y + 1) (hab : a < b) :
    (b - a) + (b - a) / 3 ≤ y - x + 2 := by
  have := run_grow a (b - a)
  rw [Nat.add_sub_cancel' hab.le] at this
  omega

lemma bseq_ge (i : ℕ) : 9 ≤ bseq i := by
  induction i with
  | zero => decide
  | succ i ih => show 9 ≤ bseq i + bseq i / 3 - 2; omega

lemma bseq_mono {i j : ℕ} (h : i ≤ j) : bseq i ≤ bseq j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := ih (by omega); have := bseq_ge j
      show bseq i ≤ bseq j + bseq j / 3 - 2; omega
    · rw [show i = j + 1 by omega]

/-- If the lengths `L` grow by the trimmed-expansion bound at each step down, a length `≥ b_i`
at height `m` forces a length `≥ b_{i+m}` at height 0. -/
lemma bseq_down (L : ℕ → ℕ) (n : ℕ) (hL : ∀ j < n, L (j + 1) + L (j + 1) / 3 ≤ L j + 2) :
    ∀ m ≤ n, ∀ i, bseq i ≤ L m → bseq (i + m) ≤ L 0 := by
  intro m
  induction m with
  | zero => intro _ i h; simpa using h
  | succ m ih =>
    intro hm i h
    have h1 := hL m (by omega)
    have h2 : bseq (i + 1) ≤ L m := by show bseq i + bseq i / 3 - 2 ≤ L m; omega
    have := ih (by omega) (i + 1) h2
    rwa [show i + 1 + m = i + (m + 1) by omega] at this

/-! ### The finite check: walks of five edges meet the core -/

def inCore (v : Pair) : Bool := coreTable.any fun e => e.1 == v

/-- Membership in the 4006-vertex list, as a predicate. -/
def vtx (v : Pair) : Bool :=
  1 ≤ v.1.length && v.1.length ≤ 8 && 1 ≤ v.2.length && v.2.length ≤ 8 &&
    noTriple v.1 && noTriple v.2 && isVertex v

/-- `avoidWalk n v`: some walk of `n` edges from `v` stays among vertices outside the core. -/
def avoidWalk : ℕ → Pair → Bool
  | 0, v => vtx v && !inCore v
  | n + 1, v => vtx v && !inCore v && (avoidWalk n (step v false) || avoidWalk n (step v true))

/-- **No walk of five edges avoids the core** (NOTE.md §5; `collars.py`). -/
theorem no_avoid : V0.all (fun v => !avoidWalk 5 v) = true := by decide +kernel

/-- The core is closed under its own colour. -/
theorem core_succ : coreTable.all (fun e => step e.1 e.2.1 == e.2.2 && inCore e.2.2) = true := by
  decide +kernel

/-- No lag other than 0, 1, 2, 4, 5, 7 occurs. -/
theorem lag_all : records.all (fun r => [0, 1, 2, 4, 5, 7].contains (lag r)) = true := by
  decide +kernel

lemma mem_short {x : List Bool} (h1 : 1 ≤ x.length) (h2 : x.length ≤ 8) (h3 : noTriple x = true) :
    x ∈ short := by
  unfold short
  rw [mem_filter, mem_flatMap]
  exact ⟨⟨x.length - 1, mem_range.mpr (by omega), (mem_allLists _ _).mpr (by omega)⟩, h3⟩

lemma mem_V0 {v : Pair} (h : vtx v = true) : v ∈ V0 := by
  simp only [vtx, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  unfold V0
  rw [mem_flatMap]
  refine ⟨v.1, mem_short h1 h2 h5, ?_⟩
  rw [mem_filter, mem_map]
  exact ⟨⟨v.2, mem_short h3 h4 h6, rfl⟩, h7⟩

lemma avoid_of_walk (st : ℕ → Pair) (cs : ℕ → Bool) :
    ∀ n, (∀ i < n, st i = step (st (i + 1)) (cs i)) →
      (∀ i ≤ n, vtx (st i) = true ∧ inCore (st i) = false) → avoidWalk n (st n) = true := by
  intro n
  induction n with
  | zero => intro _ hv; have := hv 0 le_rfl; simp [avoidWalk, this.1, this.2]
  | succ n ih =>
    intro hs hv
    have h0 := hv (n + 1) le_rfl
    have hn := ih (fun i hi => hs i (by omega)) (fun i hi => hv i (by omega))
    rw [hs n (by omega)] at hn
    simp only [avoidWalk, h0.1, h0.2, Bool.not_false, Bool.true_and]
    cases hc : cs n <;> rw [hc] at hn <;> simp [hn]

/-! ### Membership in the exit tree -/

lemma mem_exits (seed : Pair) : ∀ (n : ℕ) (x : ℕ → Pair) (d : ℕ → Bool) (fuel : ℕ)
    (path choices : List Bool), (∀ i ≤ n, x (i + 1) = step (x i) (d i)) →
    (∀ i < n, ((lens (x i)).1 - (lens (x i)).2) % 2 = 0) → n < fuel → d 0 ∈ choices →
    ∃ r ∈ exits seed fuel path (x 0) choices, r.path.length = path.length + n + 1 ∧
      r.a = (lens (x n)).1 ∧ r.b = (lens (x n)).2 ∧ r.z = x (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro x d fuel path choices hx _ hf hc
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    refine ⟨⟨seed, path ++ [d 0], (lens (x 0)).1, (lens (x 0)).2, step (x 0) (d 0)⟩, ?_,
      by simp, rfl, rfl, (hx 0 le_rfl).symm⟩
    rw [exits, mem_flatMap]
    exact ⟨d 0, hc, by simp⟩
  | succ n ih =>
    intro x d fuel path choices hx hp hf hc
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨r, hr, h1, h2, h3, h4⟩ := ih (fun i => x (i + 1)) (fun i => d (i + 1)) f
      (path ++ [d 0]) [false, true] (fun i hi => hx (i + 1) (by omega))
      (fun i hi => hp (i + 1) (by omega)) (by omega) (by cases d (0 + 1) <;> simp)
    refine ⟨r, ?_, by simp at h1 ⊢; omega, h2, h3, h4⟩
    rw [hx 0 (by omega)] at hr
    have hp0 := hp 0 (by omega)
    rw [exits, mem_flatMap]
    refine ⟨d 0, hc, ?_⟩
    simp only [mem_cons]
    right
    simpa [hp0] using hr

/-! ### Theorem B -/

lemma vtx_of {p q : Pos} {α β : ℕ} (C : Cfg q α β) (hU : Up p q) (h1 : q.e - q.s ≤ 8)
    (h2 : q.f - q.t ≤ 8) : vtx q.pair = true := by
  have hse := C.se; have htf := C.tf
  have m1 := mod_of_bodd hU.cs
  have m2 := mod_of_bodd hU.ce
  have n1 := noTriple_seg (q.e - q.s) q.s
  have n2 := noTriple_seg (q.f - q.t) q.t
  rw [Nat.add_sub_cancel' hse.le] at n1
  rw [Nat.add_sub_cancel' htf.le] at n2
  simp only [vtx, Pos.pair, isVertex, length_seg, seg_head hse, seg_head htf, seg_getLast hse,
    seg_getLast htf, n1, n2, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq,
    Option.some.injEq]
  refine ⟨⟨⟨⟨⟨⟨by omega, h1⟩, by omega⟩, h2⟩, trivial⟩, trivial⟩, ⟨by omega, C.first⟩, C.last⟩

lemma lens_up {p q : Pos} (hU : Up p q) (hq : q.s < q.e) (hq' : q.t < q.f) (hp : p.s ≤ p.e)
    (hp' : p.t ≤ p.f) : lens q.pair = (((p.e - p.s : ℕ) : ℤ), ((p.f - p.t : ℕ) : ℤ)) := by
  have u1 := hU.s; have u2 := hU.t; have u3 := hU.e; have u4 := hU.f
  have m1 := P_mono hq.le; have m2 := P_mono hq'.le
  simp only [lens, Pos.pair, valsum_seg hq.le, valsum_seg hq'.le, Prod.mk.injEq]
  omega

/-- **Theorem B, positional form.** -/
theorem thmB_pos (p : Pos) (α β h : ℕ) (C : Cfg p α β) (hh : 1 ≤ h) (hu : p.e - p.s < bseq h)
    (hv : p.f - p.t < bseq h) (hα : fseq (h + 5) ≤ α) (hβ : fseq (h + 5) ≤ β) :
    ∃ r ∈ records, r.z = p.pair ∧ r.a = ((p.e - p.s : ℕ) : ℤ) ∧ r.b = ((p.f - p.t : ℕ) : ℤ) := by
  obtain ⟨ps, h0, hC, hU⟩ := tower (h + 5) p α β C hα hβ
  have cfg : ∀ j ≤ h + 5, (ps j).s < (ps j).e ∧ (ps j).t < (ps j).f := by
    intro j hj; obtain ⟨_, _, Cj⟩ := hC j hj; exact ⟨Cj.se, Cj.tf⟩
  let st : ℕ → Pair := fun j => (ps j).pair
  have hstep : ∀ j < h + 5, st j = step (st (j + 1)) (ps (j + 1)).s.bodd := fun j hj =>
    (step_up (hU j hj) (cfg (j + 1) (by omega)).1 (cfg (j + 1) (by omega)).2
      (cfg j (by omega)).1.le (cfg j (by omega)).2.le).symm
  have hlens : ∀ j < h + 5, lens (st (j + 1)) =
      ((((ps j).e - (ps j).s : ℕ) : ℤ), (((ps j).f - (ps j).t : ℕ) : ℤ)) := fun j hj =>
    lens_up (hU j hj) (cfg (j + 1) (by omega)).1 (cfg (j + 1) (by omega)).2
      (cfg j (by omega)).1.le (cfg j (by omega)).2.le
  -- parity of the lengths at heights ≥ 1
  have hpar : ∀ j, 1 ≤ j → j ≤ h + 5 →
      ((ps j).e - (ps j).s) % 2 = ((ps j).f - (ps j).t) % 2 := by
    intro j h1 h2
    have hU' := hU (j - 1) (by omega)
    rw [Nat.sub_add_cancel h1] at hU'
    have := mod_of_bodd hU'.cs; have := mod_of_bodd hU'.ce; have := cfg j h2; omega
  -- lengths at heights h, …, h+5 are at most 8
  let L1 : ℕ → ℕ := fun j => (ps j).e - (ps j).s
  let L2 : ℕ → ℕ := fun j => (ps j).f - (ps j).t
  have g1 : ∀ j < h + 5, L1 (j + 1) + L1 (j + 1) / 3 ≤ L1 j + 2 := fun j hj =>
    grow1 (hU j hj).s (hU j hj).e (cfg (j + 1) (by omega)).1
  have g2 : ∀ j < h + 5, L2 (j + 1) + L2 (j + 1) / 3 ≤ L2 j + 2 := fun j hj =>
    grow1 (hU j hj).t (hU j hj).f (cfg (j + 1) (by omega)).2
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
  -- some state at heights h, …, h+5 is in the core
  have hex : ∃ j, inCore (st j) = true := by
    by_contra hno
    push Not at hno
    have hw := avoid_of_walk (fun i => st (h + i)) (fun i => (ps (h + i + 1)).s.bodd) 5
      (fun i hi => hstep (h + i) (by omega))
      (fun i hi => ⟨by
        have hU' := hU (h + i - 1) (by omega)
        rw [show h + i - 1 + 1 = h + i by omega] at hU'
        obtain ⟨_, _, Cj⟩ := hC (h + i) (by omega)
        exact vtx_of Cj hU' (s1 (h + i) (by omega) (by omega)) (s2 (h + i) (by omega) (by omega)),
        by simpa using hno (h + i)⟩)
    have hv5 : vtx (st (h + 5)) = true := by
      have hU' := hU (h + 4) (by omega)
      obtain ⟨_, _, Cj⟩ := hC (h + 5) le_rfl
      exact vtx_of Cj hU' (s1 (h + 5) (by omega) le_rfl) (s2 (h + 5) (by omega) le_rfl)
    have := List.all_eq_true.mp no_avoid _ (mem_V0 hv5)
    rw [hw] at this; simp at this
  classical
  let J := Nat.find hex
  have hJ : inCore (st J) = true := Nat.find_spec hex
  have hJmin : ∀ j < J, inCore (st j) = false := fun j hj => by
    simpa using Nat.find_min hex hj
  have hJle : J ≤ h + 5 := by
    by_contra hc
    -- every height ≤ h+5 is outside the core, so the walk at h, …, h+5 avoids it
    have hw := avoid_of_walk (fun i => st (h + i)) (fun i => (ps (h + i + 1)).s.bodd) 5
      (fun i hi => hstep (h + i) (by omega))
      (fun i hi => ⟨by
        have hU' := hU (h + i - 1) (by omega)
        rw [show h + i - 1 + 1 = h + i by omega] at hU'
        obtain ⟨_, _, Cj⟩ := hC (h + i) (by omega)
        exact vtx_of Cj hU' (s1 (h + i) (by omega) (by omega)) (s2 (h + i) (by omega) (by omega)),
        hJmin (h + i) (by omega)⟩)
    have hv5 : vtx (st (h + 5)) = true := by
      have hU' := hU (h + 4) (by omega)
      obtain ⟨_, _, Cj⟩ := hC (h + 5) le_rfl
      exact vtx_of Cj hU' (s1 (h + 5) (by omega) le_rfl) (s2 (h + 5) (by omega) le_rfl)
    have := List.all_eq_true.mp no_avoid _ (mem_V0 hv5)
    rw [hw] at this; simp at this
  obtain ⟨e, he, hee⟩ := List.any_eq_true.mp hJ
  have hee' : e.1 = st J := by simpa using hee
  have hp0 : (ps 0).pair = p.pair := by rw [h0]
  rcases Nat.eq_zero_or_pos J with hJ0 | hJ0
  · -- (u, v) is itself a core state
    refine ⟨⟨e.1, [], e.1.1.length, e.1.2.length, e.1⟩, ?_, ?_, ?_, ?_⟩
    · unfold records recordsF; rw [mem_flatMap]; exact ⟨e, he, by simp⟩
    · simp only; rw [hee', hJ0]; exact hp0
    · simp only; rw [hee', hJ0]; simp [st, Pos.pair, h0, length_seg]
    · simp only; rw [hee', hJ0]; simp [st, Pos.pair, h0, length_seg]
  · -- the colour at J leaves the core
    have hcol : (ps J).s.bodd = !e.2.1 := by
      have hs := hstep (J - 1) (by omega)
      rw [Nat.sub_add_cancel hJ0] at hs
      have hm := hJmin (J - 1) (by omega)
      have hcs := List.all_eq_true.mp core_succ e he
      simp only [Bool.and_eq_true, beq_iff_eq] at hcs
      cases hb : (ps J).s.bodd <;> cases he2 : e.2.1 <;> simp only [Bool.not_false, Bool.not_true]
      · rw [hb, ← hee', ← he2, hcs.1] at hs; rw [hs] at hm; simp [hcs.2] at hm
      · rw [hb, ← hee', ← he2, hcs.1] at hs; rw [hs] at hm; simp [hcs.2] at hm
    -- the walk down from height J
    let x : ℕ → Pair := fun i => st (J - i)
    let d : ℕ → Bool := fun i => (ps (J - i)).s.bodd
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

lemma seg_split {p : ℕ} {A u B : List Bool}
    (h : seg p (p + (A ++ u ++ B).length) = A ++ u ++ B) :
    seg (p + A.length) (p + A.length + u.length) = u ∧
      ∀ i < A.length, A[i]? = some (k (p + i)) := by
  simp only [length_append] at h
  have e1 := seg_append (show p ≤ p + A.length by omega)
    (show p + A.length ≤ p + (A.length + u.length + B.length) by omega)
  have e2 := seg_append (show p + A.length ≤ p + A.length + u.length by omega)
    (show p + A.length + u.length ≤ p + (A.length + u.length + B.length) by omega)
  rw [← e1, ← e2, ← append_assoc] at h
  have l1 : (seg p (p + A.length)).length = A.length := by rw [length_seg]; omega
  have l2 : (seg (p + A.length) (p + A.length + u.length)).length = u.length := by
    rw [length_seg]; omega
  have l3 : (seg p (p + A.length) ++ seg (p + A.length) (p + A.length + u.length)).length =
      (A ++ u).length := by simp [l1, l2]
  obtain ⟨h12, -⟩ := List.append_inj h l3
  obtain ⟨hA, hu⟩ := List.append_inj h12 l1
  refine ⟨hu, fun i hi => ?_⟩
  rw [← hA]; exact seg_get p A.length i hi

lemma seg_split_right {p : ℕ} {A u B : List Bool}
    (h : seg p (p + (A ++ u ++ B).length) = A ++ u ++ B) :
    ∀ i < B.length, B[i]? = some (k (p + A.length + u.length + i)) := by
  intro i hi
  have := seg_get p (A ++ u ++ B).length (A.length + u.length + i) (by simp; omega)
  rw [h] at this
  rw [show p + (A.length + u.length + i) = p + A.length + u.length + i by omega] at this
  rw [← this, List.getElem?_append_right (by simp)]
  congr 1; simp

/-- **Theorem B (finite flanks in K)**, NOTE.md §1. Let `AuB` and `AvB` be factors of K, with
`u, v` nonempty and differing in their first and in their last letters. Let `h ≥ 1` with
`b_h > max(|u|, |v|)`, and `|A|, |B| ≥ f_{h+5}`. Then `(u, v)` is the central pair `r.z` of one
of the records of the exit tree, and the record's signed lengths are `|u|, |v|` (so it is one of
the records with both lengths positive). -/
theorem thmB (p q h : ℕ) (A B u v : List Bool) (hu : u ≠ []) (hv : v ≠ [])
    (h1 : seg p (p + (A ++ u ++ B).length) = A ++ u ++ B)
    (h2 : seg q (q + (A ++ v ++ B).length) = A ++ v ++ B)
    (hfirst : u.head? ≠ v.head?) (hlast : u.getLast? ≠ v.getLast?)
    (hh : 1 ≤ h) (hd : max u.length v.length < bseq h)
    (hA : fseq (h + 5) ≤ A.length) (hB : fseq (h + 5) ≤ B.length) :
    ∃ r ∈ records, r.z = (u, v) ∧ r.a = u.length ∧ r.b = v.length := by
  obtain ⟨su, hAu⟩ := seg_split h1
  obtain ⟨sv, hAv⟩ := seg_split h2
  have hBu := seg_split_right h1
  have hBv := seg_split_right h2
  have lu : 1 ≤ u.length := List.length_pos_iff.mpr hu
  have lv : 1 ≤ v.length := List.length_pos_iff.mpr hv
  let pos : Pos := ⟨p + A.length, q + A.length, p + A.length + u.length, q + A.length + v.length⟩
  have hf2 := fseq_two (h + 4)
  have C : Cfg pos A.length B.length := by
    refine ⟨by simp [pos]; omega, by simp [pos]; omega, by simp [pos], by simp [pos], ?_, ?_, ?_, ?_⟩
    · intro i hi
      have a1 := hAu i hi; have a2 := hAv i hi; rw [a1] at a2
      simp only [pos, Nat.add_sub_cancel]; exact (Option.some.inj a2)
    · intro i hi
      have b1 := hBu i hi; have b2 := hBv i hi; rw [b1] at b2
      exact Option.some.inj b2
    · intro hk
      apply hfirst
      rw [← su, ← sv, seg_head (by omega), seg_head (by omega)]
      simp only [pos] at hk; rw [hk]
    · intro hk
      apply hlast
      rw [← su, ← sv, seg_getLast (by omega), seg_getLast (by omega)]
      simp only [pos] at hk; rw [hk]
  obtain ⟨r, hr, hz, ha, hb⟩ := thmB_pos pos A.length B.length h C hh
    (by simp [pos]; omega) (by simp [pos]; omega) hA hB
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · rw [hz]; simp only [Pos.pair, pos, su, sv]
  · rw [ha]; simp [pos]
  · rw [hb]; simp [pos]

/-- **Theorem B's numerical consequences.** `d ≤ 36`; the lag `||u| − |v||` is one of
0, 1, 2, 4, 5, 7; and when `|u| = |v|`, `d ≤ 25`, `u, v` differ in at most 9 places and their
numbers of 2s differ by at most one. -/
theorem thmB_bounds (p q h : ℕ) (A B u v : List Bool) (hu : u ≠ []) (hv : v ≠ [])
    (h1 : seg p (p + (A ++ u ++ B).length) = A ++ u ++ B)
    (h2 : seg q (q + (A ++ v ++ B).length) = A ++ v ++ B)
    (hfirst : u.head? ≠ v.head?) (hlast : u.getLast? ≠ v.getLast?)
    (hh : 1 ≤ h) (hd : max u.length v.length < bseq h)
    (hA : fseq (h + 5) ≤ A.length) (hB : fseq (h + 5) ≤ B.length) :
    u.length ≤ 36 ∧ v.length ≤ 36 ∧
      ((u.length : ℤ) - v.length).natAbs ∈ [0, 1, 2, 4, 5, 7] ∧
      (u.length = v.length → u.length ≤ 25 ∧
        ((u.zip v).filter fun x => x.1 != x.2).length ≤ 9 ∧
        -1 ≤ (v.count true : ℤ) - u.count true ∧ (v.count true : ℤ) - u.count true ≤ 1) := by
  obtain ⟨r, hr, hz, ha, hb⟩ := thmB p q h A B u v hu hv h1 h2 hfirst hlast hh hd hA hB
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

/-- 520 of the 544 ordered records have both lengths positive. The other 24 have odd lag, so
the tree stops at them. -/
theorem records_positive :
    (records.filter fun r => 1 ≤ r.a && 1 ≤ r.b).length = 520 ∧
    (records.filter fun r => !(1 ≤ r.a && 1 ≤ r.b)).all (fun r => lag r % 2 == 1) = true := by
  decide +kernel

/-- In Theorem B the record found has both lengths positive, so it is one of the 520. -/
theorem thmB_positive (p q h : ℕ) (A B u v : List Bool) (hu : u ≠ []) (hv : v ≠ [])
    (h1 : seg p (p + (A ++ u ++ B).length) = A ++ u ++ B)
    (h2 : seg q (q + (A ++ v ++ B).length) = A ++ v ++ B)
    (hfirst : u.head? ≠ v.head?) (hlast : u.getLast? ≠ v.getLast?)
    (hh : 1 ≤ h) (hd : max u.length v.length < bseq h)
    (hA : fseq (h + 5) ≤ A.length) (hB : fseq (h + 5) ≤ B.length) :
    ∃ r ∈ records.filter (fun r => 1 ≤ r.a && 1 ≤ r.b), r.z = (u, v) := by
  obtain ⟨r, hr, hz, ha, hb⟩ := thmB p q h A B u v hu hv h1 h2 hfirst hlast hh hd hA hB
  have lu : 1 ≤ u.length := List.length_pos_iff.mpr hu
  have lv : 1 ≤ v.length := List.length_pos_iff.mpr hv
  refine ⟨r, mem_filter.mpr ⟨hr, ?_⟩, hz⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, ha, hb]; omega

end FC
end Kol
