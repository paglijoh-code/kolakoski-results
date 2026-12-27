import KolakoskiCore.MarkedRep

/-!
# The squares of `K` (Lepistö 1994, Carpi 1994), for `K` itself

Every square `ww` occurring in `K` has `|w| ∈ {1, 2, 3, 9, 27}` (`square_length`). This is
"Input S" of the published note `structure/self-reader-barrier`, which cites it.

*Proof.* `Rep p a b` says that the letters of `K` between cuts `a` and `b` have period `p`.
A repetition of period `p` with at least `p + 3` letters is the expansion of a repetition of
*even* period `r < p` (`down`), up to one letter at each end; conversely a repetition of even
period expands to a repetition with exactly one more letter at each end (`up`). A repetition
missing at most five letters of a square comes from one missing at most five letters, so
descending reaches a period in `{6, 8, 10}`. From there a small search upwards (`base_ok`,
`decide +kernel`) lists all possibilities.
-/

namespace Kol
namespace SQ

open List Kol.RO Kol.MR Kol.FC

/-- The letters of `K` between cuts `a` and `b` have period `p`. -/
def Rep (p a b : ℕ) : Prop := ∀ y, a ≤ y → y + p < b → k y = k (y + p)

lemma P_add3 (x : ℕ) : P x + 4 ≤ P (x + 3) := by
  have h1 := P_succ x; have h2 := P_succ (x + 1); have h3 := P_succ (x + 2)
  have h := no3 x
  rw [show x + 1 + 1 = x + 2 by rfl] at h2
  rw [show x + 2 + 1 = x + 3 by rfl] at h3
  cases e1 : k x <;> cases e2 : k (x + 1) <;> cases e3 : k (x + 2) <;>
    simp_all

lemma P_add_le (x n : ℕ) : P x + n ≤ P (x + n) := by
  induction n with
  | zero => simp
  | succ n ih => have := P_lt_succ (x + n); rw [← add_assoc x n 1]; omega

lemma P_add_ge {x y : ℕ} (h : x ≤ y) : P x + (y - x) ≤ P y := by
  have := P_add_le x (y - x); rwa [Nat.add_sub_cancel' h] at this

lemma P_step (x : ℕ) : (k x = false ∧ P (x + 1) = P x + 1) ∨ (k x = true ∧ P (x + 1) = P x + 2) := by
  have := P_succ x
  cases e : k x <;> simp_all

lemma k_pred_P {i : ℕ} (h : 1 ≤ i) : k (P i - 1) = !i.bodd := by
  have h1 : 1 ≤ P i := h.trans (le_P i)
  have := (bd_iff h1).1 ⟨i, rfl⟩
  rw [k_P] at this
  cases e : k (P i - 1) <;> cases e' : i.bodd <;> simp_all

/-- Run lengths are read from the first two letters. -/
lemma run_len (x : ℕ) : k x = true ↔ k (P x + 1) = k (P x) := by
  rcases P_step x with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h, ← h', k_P, k_P]; simp
  · simp [h, k_P_succ h, k_P]

/-- **Desubstitution of a repetition.** -/
lemma down {p a b : ℕ} (h : Rep p a b) (hp : 0 < p) (hL : a + p + 3 ≤ b) :
    ∃ r a' b', r % 2 = 0 ∧ 0 < r ∧ 1 ≤ a' ∧ a' + r ≤ b' ∧ Rep r a' b' ∧
      (∀ x, a' ≤ x → x + r ≤ b' → P (x + r) = P x + p) ∧ P a' ≤ a + 1 ∧ b ≤ P b' + 1 := by
  obtain ⟨c, hc1, hc2⟩ := exists_run a
  have hs := P_step c
  set i := c + 1 with hi
  have hPi : P i ≤ a + 2 := by omega
  have hPi1 : 1 ≤ P i := by omega
  have hb : bd (P i + p) := by
    rw [bd_iff (by omega)]
    have h1 := h (P i - 1) (by omega) (by omega)
    have h2 := h (P i) (by omega) (by omega)
    rw [show P i + p - 1 = P i - 1 + p by omega, ← h1, ← h2]
    exact (bd_iff hPi1).1 ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := hb
  have hij : i < j := P_strictMono.lt_iff_lt.1 (by omega)
  obtain ⟨r, rfl⟩ : ∃ r, j = i + r := ⟨j - i, by omega⟩
  have hr : r.bodd = false := by
    have h2 := h (P i) (by omega) (by omega)
    rw [← hj, k_P, k_P, Nat.bodd_add] at h2
    cases e : i.bodd <;> cases e' : r.bodd <;> simp_all
  have hr2 : r % 2 = 0 := by rw [Nat.mod_two_of_bodd, hr]; rfl
  -- equal letters at corresponding runs
  have keq : ∀ x, P (x + r) = P x + p → a ≤ P x → P x + 1 + p < b → k x = k (x + r) := by
    intro x h1 h2 h3
    have e1 := h (P x) h2 (by omega)
    have e2 := h (P x + 1) (by omega) h3
    have a1 := run_len x
    have a2 := run_len (x + r)
    rw [h1, show P x + p + 1 = P x + 1 + p by omega, ← e1, ← e2] at a2
    rw [Bool.eq_iff_iff, a1, a2]
  have main : ∀ t, P (i + t) + p < b → P (i + t + r) = P (i + t) + p := by
    intro t
    induction t with
    | zero => intro _; simpa using hj
    | succ t ih =>
      intro ht
      have m : P (i + t) < P (i + (t + 1)) := P_strictMono (by omega)
      have m0 : P i ≤ P (i + t) := P_mono (by omega)
      have e := ih (by omega)
      have e2 := keq (i + t) e (by omega) (by omega)
      have s1 := P_step (i + t)
      have s2 := P_step (i + t + r)
      rw [← e2] at s2
      rw [show i + (t + 1) + r = i + t + r + 1 by ring, show i + (t + 1) = i + t + 1 by ring]
      rcases s1 with ⟨q, s1⟩ | ⟨q, s1⟩ <;> simp [q] at s2 <;> omega
  -- right end
  obtain ⟨d, hd1, hd2⟩ := exists_run (b - p - 1)
  have hid : i ≤ d := by
    by_contra hh
    have : P (d + 1) ≤ P i := P_mono (by omega)
    omega
  have hdr : P (d + r) = P d + p := by
    have := main (d - i) (by rw [Nat.add_sub_cancel' hid]; omega)
    rwa [Nat.add_sub_cancel' hid] at this
  have R : ∃ b', d + r ≤ b' ∧ b ≤ P b' + 1 ∧ (∀ x, i ≤ x → x + r < b' → k x = k (x + r)) ∧
      (∀ x, i ≤ x → x + r ≤ b' → P (x + r) = P x + p) := by
    have kk : ∀ x, i ≤ x → x < d → k x = k (x + r) := by
      intro x h1 h2
      have m : P (x + 1) ≤ P d := P_mono h2
      have m1 := P_lt_succ x
      have m0 : P i ≤ P x := P_mono h1
      refine keq x ?_ (by omega) (by omega)
      have := main (x - i) (by rw [Nat.add_sub_cancel' h1]; omega)
      rwa [Nat.add_sub_cancel' h1] at this
    have pp : ∀ x, i ≤ x → x ≤ d → P (x + r) = P x + p := by
      intro x h1 h2
      have m : P x ≤ P d := P_mono h2
      have := main (x - i) (by rw [Nat.add_sub_cancel' h1]; omega)
      rwa [Nat.add_sub_cancel' h1] at this
    by_cases e : k d = k (d + r)
    · have hd3 : P (d + r + 1) = P (d + 1) + p := by
        have s1 := P_step d
        have s2 := P_step (d + r)
        rw [← e] at s2
        rcases s1 with ⟨q, s1⟩ | ⟨q, s1⟩ <;> simp [q] at s2 <;> omega
      refine ⟨d + r + 1, by omega, by omega, ?_, ?_⟩
      · intro x h1 h2
        rcases Nat.lt_or_ge x d with h3 | h3
        · exact kk x h1 h3
        · obtain rfl : x = d := by omega
          exact e
      · intro x h1 h2
        rcases Nat.lt_or_ge d x with h3 | h3
        · obtain rfl : x = d + 1 := by omega
          rw [show d + 1 + r = d + r + 1 by ring, hd3]
        · exact pp x h1 h3
    · refine ⟨d + r, le_rfl, ?_, fun x h1 h2 => kk x h1 (by omega),
        fun x h1 h2 => pp x h1 (by omega)⟩
      by_contra hh
      have m0 : P i ≤ P d := P_mono hid
      exact e (keq d hdr (by omega) (by omega))
  obtain ⟨b', R1, R2, R3, R4⟩ := R
  -- left end
  rcases Nat.lt_or_ge (P i) (a + 2) with hl | hl
  · exact ⟨r, i, b', hr2, by omega, by omega, by omega, fun y h1 h2 => R3 y h1 h2, R4,
      by omega, R2⟩
  · rcases hs with ⟨q, hs⟩ | ⟨q, hs⟩
    · omega
    · have hPc : P c = a := by omega
      have hc0 : 1 ≤ c := by
        by_contra hh
        obtain rfl : c = 0 := by omega
        rw [k_zero] at q; cases q
      have hcr : P (c + r + 1) = a + 2 + p := by
        rw [show c + r + 1 = i + r by omega, hj]; omega
      have q' : k (c + r) = true ∧ P (c + r) = P c + p := by
        rcases P_step (c + r) with ⟨u, v⟩ | ⟨u, v⟩
        · exfalso
          have : bd (a + p + 1) := ⟨c + r, by omega⟩
          rw [bd_iff (by omega), show a + p + 1 - 1 = a + p by omega] at this
          apply this
          rw [← h a le_rfl (by omega), show a + p + 1 = a + 1 + p by ring,
            ← h (a + 1) (by omega) (by omega), ← hPc, (run_len c).1 q]
        · exact ⟨u, by omega⟩
      refine ⟨r, c, b', hr2, by omega, hc0, by omega, ?_, ?_, by omega, R2⟩
      · intro y h1 h2
        rcases Nat.lt_or_ge c y with h3 | h3
        · exact R3 y (by omega) h2
        · obtain rfl : y = c := by omega
          rw [q, q'.1]
      · intro x h1 h2
        rcases Nat.lt_or_ge c x with h3 | h3
        · exact R4 x (by omega) h2
        · obtain rfl : x = c := by omega
          exact q'.2

lemma per {r p a b : ℕ} (h : Rep r a b) (h0 : P (a + r) = P a + p) :
    ∀ x, a ≤ x → x + r ≤ b → P (x + r) = P x + p := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => intro _; exact h0
  | succ x hx ih =>
    intro h2
    have := ih (by omega)
    have e := h x hx (by omega)
    rw [show x + 1 + r = x + r + 1 by ring, P_succ, P_succ, ← e]; omega

/-- **Expansion of a repetition of even period**: one more letter at each end. -/
lemma up {r p a b : ℕ} (h : Rep r a b) (hr : r % 2 = 0) (ha : 1 ≤ a) (hab : a + r ≤ b)
    (h0 : P (a + r) = P a + p) : Rep p (P a - 1) (P b + 1) := by
  have hb : ∀ x : ℕ, (x + r).bodd = x.bodd := by
    intro x
    have : r.bodd = false := by rw [Nat.mod_two_of_bodd] at hr; cases e : r.bodd <;> simp_all
    simp [Nat.bodd_add, this]
  have hP := per h h0
  have ha' : 1 ≤ P a := ha.trans (le_P a)
  intro y h1 h2
  have h3 : y ≤ P (b - r) := by
    have := hP (b - r) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at this; omega
  rcases Nat.lt_or_ge y (P a) with h4 | h4
  · obtain rfl : y = P a - 1 := by omega
    rw [show P a - 1 + p = P (a + r) - 1 by omega, k_pred_P ha, k_pred_P (by omega), hb]
  · obtain ⟨c, c1, c2⟩ := exists_run y
    have ac : a ≤ c := by
      by_contra hh
      have : P (c + 1) ≤ P a := P_mono (by omega)
      omega
    have cb : c ≤ b - r := P_strictMono.le_iff_le.1 (c1.trans h3)
    have e := hP c ac (by omega)
    rcases Nat.eq_or_lt_of_le c1 with q | q
    · rw [← q, ← e, k_P, k_P, hb]
    · rcases P_step c with ⟨u, v⟩ | ⟨u, v⟩
      · omega
      · have cb' : c < b - r := by
          refine lt_of_le_of_ne cb ?_
          rintro rfl; omega
        have u' := h c ac (by omega)
        rw [u] at u'
        obtain rfl : y = P c + 1 := by omega
        rw [show P c + 1 + p = P (c + r) + 1 by omega, k_P_succ u, k_P_succ u'.symm, hb]

/-! ### The search -/

/-- `ok n w g`: the repetition with period word `w` and `g` further letters, and all its
expansions while the period stays even (at most `n` of them), is no square, except with
`|w| ∈ {1, 2, 3, 9, 27}`. -/
def ok : ℕ → List Bool → ℕ → Bool
  | n, w, g => (decide (g < w.length) || [1, 2, 3, 9, 27].contains w.length) &&
    (w.length % 2 == 1 || match n with
      | 0 => false
      | n + 1 => [false, true].all fun c =>
          ok n ((!c) :: (E c w).dropLast) (valsum (w.take g) + 2))

/-- The window of length `min 15 …` at `s` of the word of length `p + g` and period word `w`. -/
def win (w : List Bool) (p g s : ℕ) : List Bool :=
  (List.range (min 15 (p + g - s))).map fun t => w.getD ((s + t) % p) false

theorem base_ok : (List.range 3).all (fun i => (cand (2 * i + 6)).all fun w =>
    (List.range 6).all fun j =>
      !((List.range (4 * i + 7 + j)).all fun s =>
          (cand (min 15 (4 * i + 7 + j - s))).contains (win w (2 * i + 6) (2 * i + 1 + j) s)) ||
      (ok 8 w (2 * i + 1 + j) && decide (2 * i + 1 + j < 2 * i + 6))) = true := by
  decide +kernel

theorem small_ok : (List.range 8).all (fun p => (cand (2 * p)).all fun w =>
    !(w.take p == w.drop p) || p == 0 || [1, 2, 3, 9, 27].contains p) = true := by
  decide +kernel

lemma seg_eq_map (a n : ℕ) : seg a (a + n) = (List.range n).map fun t => k (a + t) := by
  induction n with
  | zero => simp [seg_self]
  | succ n ih => rw [← add_assoc, seg_snoc (by omega), ih, List.range_succ]; simp

lemma rep_mod {p a b : ℕ} (hp : 0 < p) (h : Rep p a b) : ∀ x, a + x < b → k (a + x) = k (a + x % p) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases Nat.lt_or_ge x p with h1 | h1
    · rw [Nat.mod_eq_of_lt h1]
    · have e := h (a + (x - p)) (by omega) (by omega)
      rw [show a + (x - p) + p = a + x by omega] at e
      rw [← e, ih (x - p) (by omega) (by omega), Nat.mod_eq_sub_mod h1]

/-- The base periods. -/
lemma base {p a b : ℕ} (hp : p = 6 ∨ p = 8 ∨ p = 10) (h : Rep p a b) (h1 : a + 2 * p ≤ b + 5) :
    b < a + 2 * p ∧ ok 8 (seg a (a + p)) (b - a - p) = true := by
  have key : ∀ b, Rep p a b → a + 2 * p ≤ b + 5 → b ≤ a + 2 * p →
      b < a + 2 * p ∧ ok 8 (seg a (a + p)) (b - a - p) = true := by
    intro b h h1 h2
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 3 ∧ p = 2 * i + 6 := ⟨(p - 6) / 2, by omega, by omega⟩
    obtain ⟨j, hj, rfl⟩ : ∃ j, j < 6 ∧ b = a + (4 * i + 7 + j) :=
      ⟨b - a - (4 * i + 7), by omega, by omega⟩
    have B := base_ok
    simp only [List.all_eq_true, List.mem_range] at B
    have B1 := B i hi _ (mem_cand (2 * i + 6) (by omega) a) j hj
    rw [Bool.or_eq_true] at B1
    rcases B1 with B1 | B1
    · exfalso
      rw [Bool.not_eq_true', ← Bool.not_eq_true] at B1
      apply B1
      rw [List.all_eq_true]
      intro s hs
      rw [List.mem_range] at hs
      rw [List.contains_iff_mem]
      have hw : win (seg a (a + (2 * i + 6))) (2 * i + 6) (2 * i + 1 + j) s =
          seg (a + s) (a + s + min 15 (4 * i + 7 + j - s)) := by
        rw [seg_eq_map, seg_eq_map, win, show 2 * i + 6 + (2 * i + 1 + j) - s = 4 * i + 7 + j - s by omega]
        apply List.map_congr_left
        intro t ht
        rw [List.mem_range] at ht
        have hm : (s + t) % (2 * i + 6) < 2 * i + 6 := Nat.mod_lt _ (by omega)
        rw [add_assoc, rep_mod (by omega) h (s + t) (by omega)]
        simp [List.getD, hm]
      rw [hw]
      exact mem_cand _ (min_le_left _ _) _
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at B1
      refine ⟨by omega, ?_⟩
      rw [show a + (4 * i + 7 + j) - a - (2 * i + 6) = 2 * i + 1 + j by omega]
      exact B1.1
  rcases le_total b (a + 2 * p) with h2 | h2
  · exact key b h h1 h2
  · have := (key (a + 2 * p) (fun y y1 y2 => h y y1 (by omega)) (by omega) le_rfl).1
    omega

/-- `down` for a near-square: the source is a near-square of smaller even period. -/
lemma down' {p a b : ℕ} (h : Rep p a b) (hp : 8 ≤ p) (hL : a + 2 * p ≤ b + 5) :
    ∃ r a' b', r % 2 = 0 ∧ 6 ≤ r ∧ r < p ∧ 1 ≤ a' ∧ Rep r a' b' ∧ a' + 2 * r ≤ b' + 5 ∧
      P (a' + r) = P a' + p ∧ P a' ≤ a + 1 ∧ b ≤ P b' + 1 := by
  obtain ⟨r, a', b', h1, h2, h3, h4, h5, h6, h7, h8⟩ := down h (by omega) (by omega)
  have h0 := h6 a' le_rfl h4
  have r6 : 6 ≤ r := by
    by_contra hh
    have : P (a' + r) ≤ P (a' + 4) := P_mono (by omega)
    have s0 := P_step a'
    have s1 := P_step (a' + 1)
    have s2 := P_step (a' + 2)
    have s3 := P_step (a' + 3)
    have n := no3 a'
    simp only [add_assoc] at s0 s1 s2 s3
    norm_num at s1 s2 s3
    rcases s0 with ⟨q0, s0⟩ | ⟨q0, s0⟩ <;> rcases s1 with ⟨q1, s1⟩ | ⟨q1, s1⟩ <;>
      rcases s2 with ⟨q2, s2⟩ | ⟨q2, s2⟩ <;> simp [q0, q1, q2] at n <;> omega
  refine ⟨r, a', b', h1, r6, ?_, h3, h5, ?_, h0, h7, h8⟩
  · have e1 := P_add3 a'
    have e2 := P_add_ge (show a' + 3 ≤ a' + r by omega)
    omega
  · by_contra hh
    have e := h6 (b' - r) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at e
    have e1 := P_add3 (b' - r)
    have e2 := P_add3 (b' - r + 3)
    have e3 : P (b' - r + 3 + 3) ≤ P (a' + r) := P_mono (by omega)
    omega

/-- No near-square of even period `≥ 8` starts at cut 0 or 1. -/
lemma start_ge : ∀ p a b, 8 ≤ p → p % 2 = 0 → Rep p a b → a + 2 * p ≤ b + 5 → 2 ≤ a := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro a b hp h2 h hL
    by_contra ha
    obtain ⟨r, a', b', r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := down' h hp hL
    have a1 : a' = 1 := by
      by_contra hh
      have : P 2 ≤ P a' := P_mono (by omega)
      rw [P_two] at this; omega
    subst a1
    rcases Nat.lt_or_ge r 8 with q | q
    · obtain rfl : r = 6 := by omega
      have e1 : P (1 + 6) = 10 := by decide
      have e2 : P 1 = 1 := by decide
      omega
    · have := ih r r3 1 b' q r1 r5 r6
      omega

/-- The state reached by the upward search. -/
def Good (p a b : ℕ) : Prop := ∃ a1 b1 n, a1 ≤ a ∧ b ≤ b1 ∧ a1 + p ≤ b1 ∧ Rep p a1 b1 ∧
  (p % 2 = 0 → 1 ≤ a1) ∧ ok n (seg a1 (a1 + p)) (b1 - a1 - p) = true

lemma ok_even {n g : ℕ} {w : List Bool} (h : ok n w g = true) (he : w.length % 2 = 0)
    (h6 : 6 ≤ w.length) : g < w.length ∧ ∃ m, ∀ c,
      ok m ((!c) :: (E c w).dropLast) (valsum (w.take g) + 2) = true := by
  rw [ok.eq_def] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | h1
    · exact h1
    · simp at h1; omega
  · rcases h2 with h2 | h2
    · simp at h2; omega
    · cases n with
      | zero => simp at h2
      | succ m => exact ⟨m, fun c => by cases c <;> simp_all⟩

/-- One step up. -/
lemma good_up {r p a' b' a b : ℕ} (hG : Good r a' b') (hp8 : 8 ≤ p)
    (hL : a + 2 * p ≤ b + 5) (hr : r % 2 = 0) (r6 : 6 ≤ r)
    (hab : a' + r ≤ b') (h0 : P (a' + r) = P a' + p) (ha : P a' ≤ a + 1) (hb : b ≤ P b' + 1) :
    Good p a b := by
  obtain ⟨a1, b1, n, g1, g2, g3, g4, g6, g5⟩ := hG
  have a11 := g6 hr
  have l : (seg a1 (a1 + r)).length = r := by simp [length_seg]
  obtain ⟨o1, m, o2⟩ := ok_even g5 (by rw [l]; exact hr) (by rw [l]; exact r6)
  rw [l] at o1
  have e0 : P (a1 + r) = P a1 + p := by
    have hle : P a1 ≤ P (a1 + r) := P_mono (by omega)
    have := per (p := P (a1 + r) - P a1) g4 (by omega) a' g1 (by omega)
    omega
  have hp : 0 < p := by have := P_strictMono (show a1 < a1 + r by omega); omega
  have hPa : 1 ≤ P a1 := a11.trans (le_P _)
  have i1 : P a1 ≤ P a' := P_mono g1
  have i2 : P b' ≤ P b1 := P_mono g2
  refine ⟨P a1 - 1, P b1 + 1, m, by omega, by omega, ?_, up g4 hr a11 g3 e0, fun h2 => ?_, ?_⟩
  · have : P (a1 + r) ≤ P b1 := P_mono g3
    omega
  · have := start_ge p _ _ hp8 h2 (up g4 hr a11 g3 e0) (by omega)
    omega
  · have hrb : (a1 + r).bodd = a1.bodd := by
      have : r.bodd = false := by rw [Nat.mod_two_of_bodd] at hr; cases e : r.bodd <;> simp_all
      simp [Nat.bodd_add, this]
    have w1 : seg (P a1 - 1) (P a1 - 1 + p) = (!a1.bodd) :: (E a1.bodd (seg a1 (a1 + r))).dropLast := by
      rw [E_seg (by omega), e0, seg_cons (by omega), k_pred_P a11, Nat.sub_add_cancel hPa]
      congr 1
      have : seg (P a1) (P a1 + p) = seg (P a1) (P a1 - 1 + p) ++ [k (P a1 - 1 + p)] := by
        rw [← seg_snoc (by omega)]; congr 1; omega
      rw [this, List.dropLast_concat]
    have w2 : valsum ((seg a1 (a1 + r)).take (b1 - a1 - r)) + 2 = P b1 + 1 - (P a1 - 1) - p := by
      have t : (seg a1 (a1 + r)).take (b1 - a1 - r) = seg a1 (b1 - r) := by
        rw [← seg_append (show a1 ≤ b1 - r by omega) (show b1 - r ≤ a1 + r by omega),
          List.take_left']
        rw [length_seg]; omega
      have v : P a1 + valsum (seg a1 (b1 - r)) = P (b1 - r) := by
        rw [P, P, ← valsum_append, pre_append_seg (by omega)]
      have e := per g4 e0 (b1 - r) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at e
      rw [t]; omega
    rw [w1, ← w2]
    exact o2 _

lemma good_even : ∀ p a b, 6 ≤ p → p % 2 = 0 → 1 ≤ a → Rep p a b → a + 2 * p ≤ b + 5 →
    Good p a b := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro a b hp h2 ha h hL
    rcases Nat.lt_or_ge p 11 with q | q
    · obtain ⟨-, e⟩ := base (p := p) (by omega) h hL
      exact ⟨a, b, 8, le_rfl, le_rfl, by omega, h, fun _ => ha, e⟩
    · obtain ⟨r, a', b', r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := down' h (by omega) hL
      exact good_up (ih r r3 a' b' r2 r1 r4 r5 r6) (by omega) hL r1 r2 (by omega) r7 r8 r9

/-- **Input S for `K`** (Lepistö, Carpi): every square `ww` in `K` has
`|w| ∈ {1, 2, 3, 9, 27}`. -/
theorem square_length {a p : ℕ} (hp : 0 < p)
    (h : seg a (a + p) = seg (a + p) (a + p + p)) : p ∈ [1, 2, 3, 9, 27] := by
  have hR : Rep p a (a + 2 * p) := by
    intro y h1 h2
    have := letters_eq h (i := y - a) (by omega)
    rwa [show a + (y - a) = y by omega, show a + p + (y - a) = y + p by omega] at this
  rcases Nat.lt_or_ge p 8 with q | q
  · have S := small_ok
    simp only [List.all_eq_true, List.mem_range] at S
    have := S p q _ (mem_cand (2 * p) (by omega) a)
    have t : (seg a (a + 2 * p)).take p = (seg a (a + 2 * p)).drop p := by
      rw [show a + 2 * p = a + p + p by ring,
        ← seg_append (show a ≤ a + p by omega) (show a + p ≤ a + p + p by omega),
        List.take_left' (by rw [length_seg]; omega), List.drop_left' (by rw [length_seg]; omega), h]
    rw [t] at this
    simpa [hp.ne'] using this
  · obtain ⟨r, a', b', r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := down' hR q (by omega)
    have G : Good p a (a + 2 * p) :=
      good_up (good_even r a' b' r2 r1 r4 r5 r6) q (by omega) r1 r2 (by omega) r7 r8 r9
    obtain ⟨a1, b1, n, g1, g2, g3, g4, -, g5⟩ := G
    have l : (seg a1 (a1 + p)).length = p := by simp [length_seg]
    rw [ok.eq_def] at g5
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, l] at g5
    rcases g5.1 with g | g
    · omega
    · simpa using g

end SQ
end Kol
