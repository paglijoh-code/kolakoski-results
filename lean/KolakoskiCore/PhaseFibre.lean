import KolakoskiCore.Squares
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Largest phase fibre against opposite seeds, for `K`

Section 5 of the published note `structure/self-reader-barrier`.

* `no_square_return`, `returns_squarefree`, `returns_count`: Lemma 5.1.
* `rs_count`: Lemma 5.2.
* `fibre_le`: Theorem 5.3, inequality (5.2); `fibre_log` and `fibre_little_o`: its two
  consequences.
-/

namespace Kol
namespace SRB

open List Kol.RO Kol.MR Kol.FC Kol.SQ

/-! ### Lemma 5.1 -/

lemma phs_head {n p p' : ℕ} (hn : 2 ≤ n) (h : phs n p = phs n p') :
    p.bodd = p'.bodd ∧ (P p).bodd = (P p').bodd := by
  have h2 : phs 2 p = phs 2 p' := by rw [← take_phs hn, ← take_phs hn, h]
  simp only [phs_succ, List.cons.injEq] at h2
  exact ⟨h2.1, h2.2.1⟩

/-- **Lemma 5.1.** Two cuts with the same history of depth `n ≥ 2` do not bound the first half
of a square. -/
theorem no_square_return {n p p' : ℕ} (hn : 2 ≤ n) (hp : p < p') (h : phs n p = phs n p') :
    seg p p' ≠ seg p' (2 * p' - p) := by
  intro hs
  obtain ⟨d, rfl⟩ : ∃ d, p' = p + d := ⟨p' - p, by omega⟩
  obtain ⟨h0, h1⟩ := phs_head hn h
  rw [show 2 * (p + d) - p = p + d + d by omega] at hs
  have hl := square_length (by omega) hs
  have hd : d.bodd = false := by
    rw [Nat.bodd_add] at h0
    cases e : p.bodd <;> cases e' : d.bodd <;> simp_all
  have h2 : d = 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp_all
  subst h2
  have e0 := letters_eq hs (i := 0) (by omega)
  have e1 := letters_eq hs (i := 1) (by omega)
  simp only [add_zero] at e0
  have n1 := no3 p
  have n2 := no3 (p + 1)
  have ne : k p ≠ k (p + 1) := by
    intro e; exact n1 e (by rw [← e, e0])
  have s0 := P_step p
  have s1 := P_step (p + 1)
  have : P (p + 2) = P p + 3 := by
    rcases s0 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases s1 with ⟨c, d⟩ | ⟨c, d⟩ <;> simp [a, c] at ne <;>
      rw [show p + 2 = p + 1 + 1 by rfl] <;> omega
  rw [this, Nat.bodd_add] at h1
  cases e : (P p).bodd <;> simp [e] at h1

/-- The names of the returns between cuts `p 0 < p 1 < …` of one history form a square-free
word. -/
theorem returns_squarefree {n M : ℕ} (hn : 2 ≤ n) {p : ℕ → ℕ}
    (hp : ∀ i, i + 1 < M → p i < p (i + 1)) (hh : ∀ i, i < M → phs n (p i) = phs n (p 0))
    {i l : ℕ} (hl : 0 < l) (hi : i + 2 * l < M) :
    ¬ ∀ j < l, seg (p (i + j)) (p (i + j + 1)) = seg (p (i + l + j)) (p (i + l + j + 1)) := by
  intro h
  have mono : ∀ a b, a ≤ b → b < M → p a ≤ p b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ b hb ih => intro hM; exact (ih (by omega)).trans (hp b hM).le
  have key : ∀ j ≤ l, seg (p i) (p (i + j)) = seg (p (i + l)) (p (i + l + j)) := by
    intro j
    induction j with
    | zero => simp [seg_self]
    | succ j ih =>
      intro hj
      have a1 := mono i (i + j) (by omega) (by omega)
      have a2 := hp (i + j) (by omega)
      have a3 := mono (i + l) (i + l + j) (by omega) (by omega)
      have a4 := hp (i + l + j) (by omega)
      rw [← add_assoc, ← add_assoc, ← seg_append a1 a2.le, ← seg_append a3 a4.le, ih (by omega),
        h j (by omega)]
  have e := key l le_rfl
  have hlt : p i < p (i + l) := (hp i (by omega)).trans_le (mono _ _ (by omega) (by omega))
  have hle := mono (i + l) (i + l + l) (by omega) (by omega)
  have el := congrArg List.length e
  rw [length_seg, length_seg] at el
  refine no_square_return hn hlt ((hh i (by omega)).trans (hh _ (by omega)).symm) ?_
  rw [e]; congr 1; omega

/-- A set of indices below `s` without two consecutive ones has at most `⌈s/2⌉` elements. -/
lemma card_no_consec (s : ℕ) (T : Finset ℕ) (h1 : ∀ i ∈ T, i < s)
    (h2 : ∀ i ∈ T, i + 1 ∉ T) : T.card ≤ (s + 1) / 2 := by
  have hc := Finset.card_le_card_of_injOn (s := T) (t := Finset.range ((s + 1) / 2)) (· / 2)
    (fun i hi => by
      have := h1 i hi
      simp only [Finset.coe_range, Set.mem_Iio]; omega)
    (fun i hi j hj e => by
      dsimp at e
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with q | q
      · exact h2 i hi (by rw [show i + 1 = j by omega]; exact hj)
      · exact h2 j hj (by rw [show j + 1 = i by omega]; exact hi))
  simpa using hc

/-- A word occurs at most `⌈(M − 1)/2⌉` times among the `M − 1` returns. -/
theorem returns_count {n M : ℕ} (hn : 2 ≤ n) {p : ℕ → ℕ}
    (hp : ∀ i, i + 1 < M → p i < p (i + 1)) (hh : ∀ i, i < M → phs n (p i) = phs n (p 0))
    (w : List Bool) (T : Finset ℕ) (hT : ∀ i ∈ T, i + 1 < M)
    (hw : ∀ i ∈ T, seg (p i) (p (i + 1)) = w) : T.card ≤ (M - 1 + 1) / 2 := by
  refine card_no_consec _ T (fun i hi => by have := hT i hi; omega) ?_
  intro i hi hi'
  have h1 := hT _ hi'
  refine returns_squarefree hn hp hh (i := i) (l := 1) one_pos (by omega) ?_
  intro j hj
  obtain rfl : j = 0 := by omega
  simp only [add_zero]
  rw [hw i hi, hw _ hi']

/-! ### Lemma 5.2 -/

/-- `u` is right-special in `K`: `u1` and `u2` are factors of `K`. -/
def RS (u : List Bool) : Prop := ∀ c, ∃ s, seg s (s + u.length + 1) = u ++ [c]

/-- Transfer of run boundaries between two occurrences of one word. -/
lemma transfer {a s m d j : ℕ} (h : ∀ y < m, k (a + y) = k (s + y)) (h1 : a + 1 ≤ P d)
    (h2 : P (d + j) + 1 ≤ a + m) :
    ∃ d', ∀ t ≤ j, P (d' + t) + a = P (d + t) + s ∧ (t < j → k (d' + t) = k (d + t)) := by
  have mb : ∀ t ≤ j, P (d + t) ≤ P (d + j) := fun t ht => P_mono (by omega)
  have hb : bd (P d - a + s) := by
    rw [bd_iff (by omega)]
    have := mb 0 (by omega)
    rw [add_zero] at this
    have e1 := h (P d - a - 1) (by omega)
    have e2 := h (P d - a) (by omega)
    rw [show P d - a + s - 1 = s + (P d - a - 1) by omega, show P d - a + s = s + (P d - a) by omega,
      ← e1, ← e2, show a + (P d - a - 1) = P d - 1 by omega, show a + (P d - a) = P d by omega]
    exact (bd_iff (by omega)).1 ⟨d, rfl⟩
  obtain ⟨d', hd'⟩ := hb
  have ex : ∀ x x', P x' + a = P x + s → a ≤ P x → P x + 2 ≤ a + m → k x' = k x := by
    intro x x' e1 e2 e3
    have u1 := h (P x - a) (by omega)
    have u2 := h (P x - a + 1) (by omega)
    rw [show a + (P x - a) = P x by omega, show s + (P x - a) = P x' by omega] at u1
    rw [show a + (P x - a + 1) = P x + 1 by omega, show s + (P x - a + 1) = P x' + 1 by omega] at u2
    rw [Bool.eq_iff_iff, run_len, run_len, u1, u2]
  have key : ∀ t ≤ j, P (d' + t) + a = P (d + t) + s := by
    intro t
    induction t with
    | zero => intro _; simp only [add_zero]; omega
    | succ t ih =>
      intro ht
      have e := ih (by omega)
      have m1 : P (d + t) < P (d + t + 1) := P_lt_succ _
      have m2 := mb (t + 1) ht
      have m3 : P d ≤ P (d + t) := P_mono (by omega)
      rw [← add_assoc] at m2
      have := ex (d + t) (d' + t) e (by omega) (by omega)
      rw [← add_assoc, ← add_assoc, P_succ, P_succ, this]; omega
  refine ⟨d', fun t ht => ⟨key t ht, fun ht' => ?_⟩⟩
  have m1 : P (d + t) < P (d + t + 1) := P_lt_succ _
  have m2 := mb (t + 1) ht'
  have m3 : P d ≤ P (d + t) := P_mono (by omega)
  rw [← add_assoc] at m2
  exact ex _ _ (key t ht) (by omega) (by omega)

lemma seg_ext {a s m : ℕ} (h : ∀ y < m, k (a + y) = k (s + y)) : seg a (a + m) = seg s (s + m) := by
  rw [seg_eq_map, seg_eq_map]
  exact List.map_congr_left fun t ht => h t (List.mem_range.1 ht)

lemma rs_iff {a l : ℕ} : RS (seg a (a + l)) ↔
    ∀ c, ∃ s, (∀ y < l, k (a + y) = k (s + y)) ∧ k (s + l) = c := by
  have hl : (seg a (a + l)).length = l := by simp [length_seg]
  unfold RS
  rw [hl]
  refine forall_congr' fun c => exists_congr fun s => ?_
  rw [seg_snoc (by omega)]
  constructor
  · intro h
    have h' := List.append_inj h (by simp [length_seg])
    refine ⟨fun y hy => ?_, by simpa using h'.2⟩
    exact letters_eq h'.1.symm hy
  · rintro ⟨h1, h2⟩
    rw [seg_ext h1, h2]

/-- One step of Lemma 5.2: a right-special prefix of length `l ≥ 2` of the suffix at `a` ends
just after a run start `P (d + j)`, and the `j` complete run lengths before it form a
right-special prefix of the derived suffix. -/
lemma rs_step {a d l : ℕ} (hd1 : a + 1 ≤ P d) (hd2 : ∀ c, a + 1 ≤ P c → d ≤ c) (hl : 2 ≤ l)
    (h : RS (seg a (a + l))) : ∃ j, P (d + j) + 1 = a + l ∧ RS (seg d (d + j)) := by
  rw [rs_iff] at h
  have ne : k (a + l - 2) ≠ k (a + l - 1) := by
    intro e
    obtain ⟨s, h1, h2⟩ := h (k (a + l - 1))
    have e1 := h1 (l - 2) (by omega)
    have e2 := h1 (l - 1) (by omega)
    rw [show a + (l - 2) = a + l - 2 by omega] at e1
    rw [show a + (l - 1) = a + l - 1 by omega] at e2
    have := no3 (s + (l - 2))
    rw [show s + (l - 2) + 1 = s + (l - 1) by omega, show s + (l - 2) + 2 = s + l by omega] at this
    exact this (by rw [← e1, ← e2, e]) (by rw [← e2, h2])
  have hb : bd (a + l - 1) := by
    rw [bd_iff (by omega), show a + l - 1 - 1 = a + l - 2 by omega]; exact ne
  obtain ⟨c, hc⟩ := hb
  have hdc := hd2 c (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, c = d + j := ⟨c - d, by omega⟩
  refine ⟨j, by omega, ?_⟩
  rw [rs_iff]
  intro q
  obtain ⟨s, h1, h2⟩ := h (if q then k (a + l - 1) else !k (a + l - 1))
  obtain ⟨d', hd'⟩ := transfer h1 hd1 (by omega : P (d + j) + 1 ≤ a + l)
  refine ⟨d', fun y hy => ((hd' y hy.le).2 hy).symm, ?_⟩
  have e := (hd' j le_rfl).1
  have e2 := h1 (l - 1) (by omega)
  have r := run_len (d' + j)
  rw [show P (d' + j) + 1 = s + l by omega, h2, show P (d' + j) = s + (l - 1) by omega, ← e2,
    show a + (l - 1) = a + l - 1 by omega] at r
  cases q
  · cases e4 : k (d' + j)
    · rfl
    · rw [e4] at r; simp at r
  · simpa using r

open Classical in
/-- The number of right-special prefixes of lengths `0, …, L` of the suffix of `K` at `a`. -/
noncomputable def rsN (a L : ℕ) : ℕ :=
  ((Finset.range (L + 1)).filter fun l => RS (seg a (a + l))).card

lemma P_third (x j : ℕ) : P x + j + j / 3 ≤ P (x + j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge j 3 with h | h
    · have := P_add_le x j; omega
    · have e := ih (j - 3) (by omega)
      have e2 := P_add3 (x + (j - 3))
      rw [show x + (j - 3) + 3 = x + j by omega] at e2
      omega

lemma rsN_step (a L : ℕ) (hL : 2 ≤ L) : ∃ d, rsN a L ≤ 2 + rsN d ((3 * L - 4) / 4) := by
  classical
  obtain ⟨c, hc1, hc2⟩ := exists_run a
  have hd2 : ∀ x, a + 1 ≤ P x → c + 1 ≤ x := by
    intro x hx
    by_contra hh
    have : P x ≤ P c := P_mono (by omega)
    omega
  refine ⟨c + 1, ?_⟩
  set S := (Finset.range (L + 1)).filter fun l => RS (seg a (a + l)) with hS
  set S' := (Finset.range ((3 * L - 4) / 4 + 1)).filter fun l => RS (seg (c + 1) (c + 1 + l))
  have h1 : S ⊆ Finset.range 2 ∪ S'.image fun j => P (c + 1 + j) + 1 - a := by
    intro l hl
    rw [hS, Finset.mem_filter, Finset.mem_range] at hl
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_image]
    rcases Nat.lt_or_ge l 2 with q | q
    · exact Or.inl q
    · right
      obtain ⟨j, j1, j2⟩ := rs_step (d := c + 1) (by omega) hd2 q hl.2
      refine ⟨j, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range]
      have := P_third (c + 1) j
      exact ⟨by omega, j2⟩
  calc S.card ≤ _ := Finset.card_le_card h1
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 + S'.card := by rw [Finset.card_range]; exact Nat.add_le_add_left Finset.card_image_le _

/-- `B(L) = 2 + 2⌈log_{4/3} L⌉`, display (5.1). -/
noncomputable def Bd (L : ℕ) : ℕ := 2 + 2 * ⌈Real.logb (4 / 3) L⌉₊

/-- **Lemma 5.2.** At most `B(L)` prefixes of lengths `0, …, L` of a suffix of `K` are
right-special in `K`. -/
theorem rs_count (a L : ℕ) (hL : 1 ≤ L) : rsN a L ≤ Bd L := by
  induction L using Nat.strong_induction_on generalizing a with
  | _ L ih =>
    have triv : ∀ a M, rsN a M ≤ M + 1 := fun a M => by
      classical
      unfold rsN
      exact (Finset.card_filter_le _ _).trans (by simp)
    rcases Nat.lt_or_ge L 2 with h | h
    · have := triv a L
      unfold Bd; omega
    · obtain ⟨d, hd⟩ := rsN_step a L h
      have hb : (1 : ℝ) < 4 / 3 := by norm_num
      have pos : 0 < Real.logb (4 / 3) L :=
        Real.logb_pos hb (by exact_mod_cast (by omega : 1 < L))
      have c1 : 1 ≤ ⌈Real.logb (4 / 3) L⌉₊ := Nat.one_le_ceil_iff.2 pos
      rcases Nat.lt_or_ge ((3 * L - 4) / 4) 1 with q | q
      · have := triv d ((3 * L - 4) / 4)
        unfold Bd; omega
      · have I := ih _ (by omega) d q
        have lg : Real.logb (4 / 3) ((3 * L - 4) / 4 : ℕ) ≤ Real.logb (4 / 3) L - 1 := by
          have e : Real.logb (4 / 3) L - 1 = Real.logb (4 / 3) (L / (4 / 3)) := by
            rw [Real.logb_div (by positivity) (by norm_num), Real.logb_self_eq_one hb]
          rw [e]
          apply Real.logb_le_logb_of_le hb (by exact_mod_cast q)
          rw [le_div_iff₀ (by norm_num)]
          have : ((3 * L - 4) / 4 : ℕ) * 4 ≤ 3 * L := by omega
          have : (((3 * L - 4) / 4 : ℕ) : ℝ) * 4 ≤ 3 * L := by exact_mod_cast this
          linarith
        have cl : ⌈Real.logb (4 / 3) ((3 * L - 4) / 4 : ℕ)⌉₊ + 1 ≤ ⌈Real.logb (4 / 3) L⌉₊ := by
          have : ⌈Real.logb (4 / 3) ((3 * L - 4) / 4 : ℕ)⌉₊ ≤ ⌈Real.logb (4 / 3) L⌉₊ - 1 := by
            rw [Nat.ceil_le]
            have := Nat.le_ceil (Real.logb (4 / 3) L)
            push_cast [c1]
            linarith
          omega
        unfold Bd at I ⊢; omega

/-! ### Theorem 5.3 -/

/-- The fibre of the history `t` in the interval `[A, A + N)`. -/
def fib (n A N : ℕ) (t : List Bool) : Finset ℕ :=
  (Finset.Ico A (A + N)).filter fun i => phs n i = t

/-- The part of the fibre with seed `c`. -/
def fibS (n A N : ℕ) (t : List Bool) (c : Bool) : Finset ℕ :=
  (Finset.Ico A (A + N)).filter fun i => phs n i = t ∧ k i = c

/-- Largest phase fibre. -/
def qmax (n A N : ℕ) : ℕ := ((Finset.Ico A (A + N)).image (phs n)).sup fun t => (fib n A N t).card

/-- Opposite-seed count. -/
def mmax (n A N : ℕ) : ℕ := ((Finset.Ico A (A + N)).image (phs n)).sup fun t =>
  min (fibS n A N t false).card (fibS n A N t true).card

lemma le_mmax (n A N : ℕ) (t : List Bool) :
    min (fibS n A N t false).card (fibS n A N t true).card ≤ mmax n A N := by
  by_cases h : t ∈ (Finset.Ico A (A + N)).image (phs n)
  · exact Finset.le_sup (f := fun t => min (fibS n A N t false).card (fibS n A N t true).card) h
  · have : fibS n A N t false = ∅ := by
      rw [fibS, Finset.filter_eq_empty_iff]
      intro i hi hh
      exact h (Finset.mem_image.2 ⟨i, hi, hh.1⟩)
    simp [this]

lemma le_qmax (n A N : ℕ) (t : List Bool) : (fib n A N t).card ≤ qmax n A N := by
  by_cases h : t ∈ (Finset.Ico A (A + N)).image (phs n)
  · exact Finset.le_sup (f := fun t => (fib n A N t).card) h
  · have : fib n A N t = ∅ := by
      rw [fib, Finset.filter_eq_empty_iff]
      intro i hi hh
      exact h (Finset.mem_image.2 ⟨i, hi, hh⟩)
    simp [this]

lemma two_mmax_le (n A N : ℕ) : 2 * mmax n A N ≤ qmax n A N := by
  rcases Finset.eq_empty_or_nonempty ((Finset.Ico A (A + N)).image (phs n)) with h | h
  · simp [mmax, h]
  · obtain ⟨t, -, e⟩ := Finset.exists_mem_eq_sup _ h
      fun t => min (fibS n A N t false).card (fibS n A N t true).card
    refine le_trans ?_ (le_qmax n A N t)
    have hd : Disjoint (fibS n A N t false) (fibS n A N t true) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [fibS, Finset.mem_filter] at h1 h2
      rw [h1.2.2] at h2; simp at h2
    have hs : fibS n A N t false ∪ fibS n A N t true ⊆ fib n A N t := by
      intro i hi
      simp only [fibS, fib, Finset.mem_union, Finset.mem_filter] at hi ⊢
      tauto
    have := Finset.card_le_card hs
    rw [Finset.card_union_of_disjoint hd] at this
    unfold mmax; rw [e]; omega

lemma qmax_le (n A N : ℕ) : qmax n A N ≤ N := by
  refine Finset.sup_le fun t _ => ?_
  exact (Finset.card_filter_le _ _).trans (by simp)

open Classical in
/-- The walk down the prefix tree of the short returns. -/
lemma walk {n A N M L : ℕ} (hn : 2 ≤ n) {p : ℕ → ℕ} (hp : ∀ i, i + 1 < M → p i < p (i + 1))
    (hh : ∀ i, i < M → phs n (p i) = phs n (p 0))
    (hfirst : ∀ i, i + 1 < M → ∀ y, p i < y → y < p (i + 1) → phs n y ≠ phs n (p 0))
    (hI : ∀ i, i < M → A ≤ p i ∧ p i < A + N) :
    ∀ e d, d + e = L → ∀ S : Finset ℕ, S.Nonempty →
      (∀ i ∈ S, i + 1 < M ∧ p i + d ≤ p (i + 1) ∧ p (i + 1) ≤ p i + L) →
      (∀ i ∈ S, ∀ j ∈ S, seg (p i) (p i + d) = seg (p j) (p j + d)) →
      ∃ i ∈ S, S.card ≤ mmax n A N *
        ((Finset.Ico d L).filter fun l => RS (seg (p i) (p i + l))).card + (M - 1 + 1) / 2 := by
  intro e
  induction e with
  | zero =>
    intro d hd S ⟨i, hi⟩ h1 h2
    refine ⟨i, hi, ?_⟩
    have : S.card ≤ (M - 1 + 1) / 2 := by
      refine returns_count hn hp hh (seg (p i) (p i + d)) S (fun j hj => (h1 j hj).1) ?_
      intro j hj
      have := h1 j hj
      rw [show p (j + 1) = p j + d by omega]
      exact h2 j hj i hi
    omega
  | succ e ih =>
    intro d hd S hS h1 h2
    have hist : ∀ i ∈ S, ∀ j ∈ S, phs n (p i + d) = phs n (p j + d) := by
      intro i hi j hj
      rw [← Bf_seg n (show p i ≤ p i + d by omega), ← Bf_seg n (show p j ≤ p j + d by omega),
        h2 i hi j hj, hh i (by have := h1 i hi; omega), hh j (by have := h1 j hj; omega)]
    by_cases hstop : ∃ i ∈ S, p (i + 1) = p i + d
    · obtain ⟨i, hi, hs⟩ := hstop
      refine ⟨i, hi, ?_⟩
      have : S.card ≤ (M - 1 + 1) / 2 := by
        refine returns_count hn hp hh (seg (p i) (p i + d)) S (fun j hj => (h1 j hj).1) ?_
        intro j hj
        have hj1 := h1 j hj
        have hi1 := h1 i hi
        have : p (j + 1) = p j + d := by
          by_contra hne
          have d0 : 0 < d := by have := hp i hi1.1; omega
          refine hfirst j hj1.1 (p j + d) (by omega) (by omega) ?_
          rw [hist j hj i hi, ← hs]
          exact hh _ hi1.1
        rw [this]
        exact h2 j hj i hi
      omega
    · push Not at hstop
      have h1' : ∀ i ∈ S, i + 1 < M ∧ p i + (d + 1) ≤ p (i + 1) ∧ p (i + 1) ≤ p i + L := by
        intro i hi
        have a := h1 i hi
        have b := hstop i hi
        exact ⟨a.1, by omega, a.2.2⟩
      -- the two branches
      have branch : ∀ c, ∀ i ∈ S.filter (fun i => k (p i + d) = c),
          ∀ j ∈ S.filter (fun i => k (p i + d) = c),
          seg (p i) (p i + (d + 1)) = seg (p j) (p j + (d + 1)) := by
        intro c i hi j hj
        rw [Finset.mem_filter] at hi hj
        rw [← add_assoc, ← add_assoc, seg_snoc (by omega), seg_snoc (by omega),
          h2 i hi.1 j hj.1, hi.2, hj.2]
      have mono : ∀ a b, a ≤ b → b < M → p a ≤ p b := by
        intro a b hab
        induction b, hab using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ b hb ih => intro hM; exact (ih (by omega)).trans (hp b hM).le
      have hsm : ∀ a b, a < b → b < M → p a < p b := fun a b hab hb =>
        (hp a (by omega)).trans_le (mono _ _ hab hb)
      obtain ⟨i0, hi0⟩ := hS
      have small : ∀ c, (S.filter fun i => k (p i + d) = c).card ≤
          (fibS n A N (phs n (p i0 + d)) c).card := by
        intro c
        refine Finset.card_le_card_of_injOn (fun i => p i + d) ?_ ?_
        · intro i hi
          rw [Finset.mem_coe, Finset.mem_filter] at hi
          have a := h1' i hi.1
          have b1 := hI i (by omega)
          have b2 := hI (i + 1) a.1
          simp only [fibS, Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq]
          exact ⟨by omega, hist i hi.1 i0 hi0, hi.2⟩
        · intro i hi j hj e
          rw [Finset.mem_coe, Finset.mem_filter] at hi hj
          have a := h1' i hi.1
          have b := h1' j hj.1
          dsimp at e
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with q | q
          · have := hsm i j q (by omega); omega
          · have := hsm j i q (by omega); omega
      have tot : S.card = (S.filter fun i => k (p i + d) = false).card +
          (S.filter fun i => k (p i + d) = true).card := by
        rw [← Finset.card_filter_add_card_filter_not (s := S) (fun i => k (p i + d) = false)]
        congr 2
        apply Finset.filter_congr; intro i _; simp
      have hm := le_mmax n A N (phs n (p i0 + d))
      have hIco : ∀ i, ((Finset.Ico (d + 1) L).filter fun l => RS (seg (p i) (p i + l))) ⊆
          ((Finset.Ico d L).filter fun l => RS (seg (p i) (p i + l))) := fun i =>
        Finset.filter_subset_filter _ (Finset.Ico_subset_Ico (by omega) le_rfl)
      -- keep the larger branch `c`; the other one is `!c`
      have go : ∀ c, (S.filter fun i => k (p i + d) = c).Nonempty →
          (S.filter fun i => k (p i + d) = !c).card ≤ (S.filter fun i => k (p i + d) = c).card →
          ∃ i ∈ S, S.card ≤ mmax n A N *
            ((Finset.Ico d L).filter fun l => RS (seg (p i) (p i + l))).card + (M - 1 + 1) / 2 := by
        intro c hc hle
        obtain ⟨i, hi, hb⟩ := ih (d + 1) (by omega) _ hc
          (fun i hi => h1' i (Finset.mem_filter.1 hi).1) (branch c)
        rw [Finset.mem_filter] at hi
        refine ⟨i, hi.1, ?_⟩
        have tot' : S.card = (S.filter fun i => k (p i + d) = !c).card +
            (S.filter fun i => k (p i + d) = c).card := by
          cases c
          · rw [tot, add_comm]; rfl
          · rw [tot]; rfl
        rcases (S.filter fun i => k (p i + d) = !c).eq_empty_or_nonempty with h0 | h0
        · rw [h0, Finset.card_empty] at tot'
          have := Nat.mul_le_mul_left (mmax n A N) (Finset.card_le_card (hIco i))
          omega
        · have sm : (S.filter fun i => k (p i + d) = !c).card ≤ mmax n A N := by
            have s1 := small c
            have s2 := small !c
            cases c <;> simp only [Bool.not_false, Bool.not_true] at * <;> omega
          have rsd : RS (seg (p i) (p i + d)) := by
            rw [rs_iff]
            intro q
            obtain ⟨j, hj⟩ := h0
            rw [Finset.mem_filter] at hj
            by_cases hq : q = c
            · exact ⟨p i, fun _ _ => rfl, hi.2.trans hq.symm⟩
            · refine ⟨p j, fun y hy => letters_eq (h2 i hi.1 j hj.1) hy, hj.2.trans ?_⟩
              cases q <;> cases c <;> simp_all
          have cd : ((Finset.Ico (d + 1) L).filter fun l => RS (seg (p i) (p i + l))).card + 1 ≤
              ((Finset.Ico d L).filter fun l => RS (seg (p i) (p i + l))).card := by
            have : insert d ((Finset.Ico (d + 1) L).filter fun l => RS (seg (p i) (p i + l))) ⊆
                ((Finset.Ico d L).filter fun l => RS (seg (p i) (p i + l))) := by
              rw [Finset.insert_subset_iff]
              refine ⟨?_, hIco i⟩
              rw [Finset.mem_filter, Finset.mem_Ico]
              exact ⟨by omega, rsd⟩
            have := Finset.card_le_card this
            rwa [Finset.card_insert_of_notMem (by simp)] at this
          have := Nat.mul_le_mul_left (mmax n A N) cd
          rw [Nat.mul_add, Nat.mul_one] at this
          omega
      have ne : ∀ c, (S.filter fun i => k (p i + d) = !c).card ≤
          (S.filter fun i => k (p i + d) = c).card →
          (S.filter fun i => k (p i + d) = c).Nonempty := by
        intro c hle
        rw [← Finset.card_pos]
        have : 0 < S.card := Finset.card_pos.2 ⟨i0, hi0⟩
        cases c <;> simp only [Bool.not_false, Bool.not_true] at hle <;> omega
      rcases le_total (S.filter fun i => k (p i + d) = false).card
        (S.filter fun i => k (p i + d) = true).card with q | q
      · exact go true (ne true q) q
      · exact go false (ne false q) q

/-- **Theorem 5.3, inequality (5.2)** (with 2 in place of the note's 3): for `n ≥ 2` and an
interval of `N` cuts whose largest fibre `q` is at least 2,
`q ≤ 2 + 4 m B(⌈4N/(q − 1)⌉)`. -/
theorem fibre_le' {n A N : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ qmax n A N) :
    qmax n A N ≤ 2 + 4 * mmax n A N * Bd ⌈(4 * N : ℝ) / (qmax n A N - 1 : ℕ)⌉₊ := by
  classical
  have hne : ((Finset.Ico A (A + N)).image (phs n)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    simp [qmax, h] at hq
  obtain ⟨t, -, e⟩ := Finset.exists_mem_eq_sup _ hne fun t => (fib n A N t).card
  set q := qmax n A N with hqdef
  have hc : (fib n A N t).card = q := e.symm
  set f := (fib n A N t).orderEmbOfFin hc
  let p : ℕ → ℕ := fun i => if h : i < q then f ⟨i, h⟩ else 0
  have pf : ∀ i (h : i < q), p i = f ⟨i, h⟩ := fun i h => dite_eq_left h
  have pm : ∀ i, i < q → p i ∈ fib n A N t := fun i h => by
    rw [pf i h]; exact Finset.orderEmbOfFin_mem _ hc _
  have hp : ∀ i, i + 1 < q → p i < p (i + 1) := by
    intro i hi
    rw [pf i (by omega), pf (i + 1) hi]
    exact f.strictMono (by simp [Fin.lt_def])
  have pt : ∀ i, i < q → phs n (p i) = t := fun i h => (Finset.mem_filter.1 (pm i h)).2
  have hI : ∀ i, i < q → A ≤ p i ∧ p i < A + N := fun i h =>
    Finset.mem_Ico.1 (Finset.mem_filter.1 (pm i h)).1
  have hh : ∀ i, i < q → phs n (p i) = phs n (p 0) := fun i h => by
    rw [pt i h, pt 0 (by omega)]
  have hfirst : ∀ i, i + 1 < q → ∀ y, p i < y → y < p (i + 1) → phs n y ≠ phs n (p 0) := by
    intro i hi y h1 h2 h3
    rw [pt 0 (by omega)] at h3
    have b1 := hI i (by omega)
    have b2 := hI (i + 1) hi
    have hy : y ∈ fib n A N t := by
      rw [fib, Finset.mem_filter, Finset.mem_Ico]; exact ⟨by omega, h3⟩
    have : y ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hy
    obtain ⟨⟨j, hj⟩, rfl⟩ := this
    rw [pf i (by omega), f.lt_iff_lt, Fin.lt_def] at h1
    rw [pf (i + 1) hi, f.lt_iff_lt, Fin.lt_def] at h2
    simp only at h1 h2; omega
  set L := ⌈(4 * N : ℝ) / (q - 1 : ℕ)⌉₊ with hL
  have hs : 0 < q - 1 := by omega
  have hLs : 4 * N ≤ L * (q - 1) := by
    have h1 := Nat.le_ceil ((4 * N : ℝ) / (q - 1 : ℕ))
    rw [div_le_iff₀ (by exact_mod_cast hs), ← hL] at h1
    exact_mod_cast h1
  have hN : 0 < N := by have := hI 0 (by omega); omega
  have hL1 : 1 ≤ L := by
    by_contra h
    have : L = 0 := by omega
    rw [this] at hLs; omega
  -- short returns
  set T := (Finset.range (q - 1)).filter fun i => p (i + 1) ≤ p i + L with hT
  have hsum : ∑ i ∈ Finset.range (q - 1), (p (i + 1) - p i) = p (q - 1) - p 0 := by
    have : ∀ m, m < q → p 0 ≤ p m ∧ ∑ i ∈ Finset.range m, (p (i + 1) - p i) = p m - p 0 := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        obtain ⟨i1, i2⟩ := ih (by omega)
        have := hp m hm
        rw [Finset.sum_range_succ, i2]; omega
    exact (this (q - 1) (by omega)).2
  have hlong : ((Finset.range (q - 1)).filter fun i => ¬ p (i + 1) ≤ p i + L).card * (L + 1) < N := by
    have b1 := hI 0 (by omega)
    have b2 := hI (q - 1) (by omega)
    calc _ ≤ ∑ i ∈ (Finset.range (q - 1)).filter (fun i => ¬ p (i + 1) ≤ p i + L),
          (p (i + 1) - p i) := by
          rw [← smul_eq_mul]
          refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ?_
          have := (Finset.mem_filter.1 hi).2
          omega
      _ ≤ ∑ i ∈ Finset.range (q - 1), (p (i + 1) - p i) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ < N := by rw [hsum]; omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range (q - 1))
    (fun i => p (i + 1) ≤ p i + L)
  rw [Finset.card_range, ← hT] at hsplit
  set lg := ((Finset.range (q - 1)).filter fun i => ¬ p (i + 1) ≤ p i + L).card
  have hlg : 4 * lg < q - 1 := by
    by_contra h
    push Not at h
    have h1 : L * (q - 1) ≤ L * (4 * lg) := Nat.mul_le_mul_left _ h
    nlinarith
  have hTne : T.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨i, hi, hb⟩ := walk (A := A) (N := N) (M := q) (L := L) hn hp hh hfirst hI L 0 (by omega) T hTne
    (fun i hi => by
      rw [hT, Finset.mem_filter, Finset.mem_range] at hi
      have := hp i (by omega)
      exact ⟨by omega, by omega, hi.2⟩)
    (fun i _ j _ => by simp [seg_self])
  have hrs := rs_count (p i) L hL1
  have : ((Finset.Ico 0 L).filter fun l => RS (seg (p i) (p i + l))).card ≤ rsN (p i) L := by
    refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
    intro x hx
    rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
  have h3 := Nat.mul_le_mul_left (mmax n A N) (this.trans hrs)
  have h4 : 4 * mmax n A N * Bd L = 4 * (mmax n A N * Bd L) := by ring
  rw [h4]
  omega

/-- **Theorem 5.3, inequality (5.2)** as stated in the note. -/
theorem fibre_le {n A N : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ qmax n A N) :
    qmax n A N ≤ 3 + 4 * mmax n A N * Bd ⌈(4 * N : ℝ) / (qmax n A N - 1 : ℕ)⌉₊ :=
  (fibre_le' hn hq).trans (by omega)

/-- **Theorem 5.3**, logarithmic form: `q = O(1 + m (1 + log (N / max(1, m))))`, with one
constant for all depths `n ≥ 2` and all intervals. -/
theorem fibre_log : ∃ C : ℝ, 0 < C ∧ ∀ n A N : ℕ, 2 ≤ n → 1 ≤ N →
    (qmax n A N : ℝ) ≤ C * (1 + mmax n A N * (1 + Real.log (N / max 1 (mmax n A N : ℝ)))) := by
  have l43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have l5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  set c := (Real.log (4 / 3))⁻¹ with hc
  have cp : 0 < c := inv_pos.2 l43
  refine ⟨2 + 4 * (4 + 2 * c * Real.log 5 + 2 * c), by positivity, ?_⟩
  intro n A N hn hN
  set q := qmax n A N
  set m := mmax n A N
  have hqm : 2 * m ≤ q := two_mmax_le n A N
  have hqN : q ≤ N := qmax_le n A N
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · have : q ≤ 2 := by
      rcases Nat.lt_or_ge q 2 with h | h
      · omega
      · have := fibre_le' hn h
        rw [show mmax n A N = 0 from h0] at this; simpa using this
    rw [h0]
    have : (q : ℝ) ≤ 2 := by exact_mod_cast this
    have : 0 ≤ 4 * (4 + 2 * c * Real.log 5 + 2 * c) := by positivity
    norm_num; linarith
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h0
    rw [max_eq_right hm1]
    have H := fibre_le' hn (show 2 ≤ qmax n A N by omega)
    set L := ⌈(4 * N : ℝ) / (q - 1 : ℕ)⌉₊ with hL
    have hNm : 1 ≤ (N : ℝ) / m := by
      rw [le_div_iff₀ (by linarith)]; rw [one_mul]; exact_mod_cast (by omega : m ≤ N)
    have hL5 : (L : ℝ) ≤ 5 * (N / m) := by
      have h1 : (L : ℝ) < (4 * N : ℝ) / (q - 1 : ℕ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (4 * N : ℝ) / (q - 1 : ℕ) ≤ 4 * N / m :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) (by exact_mod_cast (by omega : m ≤ q - 1))
      have h3 : (4 * N : ℝ) / m = 4 * (N / m) := mul_div_assoc _ _ _
      rw [h3] at h2; linarith
    have hLpos : (0 : ℝ) < L := by
      have : 0 < L := Nat.ceil_pos.2 (div_pos (by linarith) (by exact_mod_cast (by omega : 0 < q - 1)))
      exact_mod_cast this
    have hx : 0 ≤ Real.log (N / m) := Real.log_nonneg hNm
    have hB : (Bd L : ℝ) ≤ 4 + 2 * c * Real.log 5 + 2 * c * Real.log (N / m) := by
      have h1 : Real.logb (4 / 3) L ≤ c * Real.log 5 + c * Real.log (N / m) := by
        rw [Real.logb, div_eq_inv_mul, ← hc, ← mul_add, ← Real.log_mul (by norm_num) (by positivity)]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hLpos hL5) cp.le
      have h2 : (⌈Real.logb (4 / 3) L⌉₊ : ℝ) ≤ c * Real.log 5 + c * Real.log (N / m) + 1 := by
        refine (Nat.cast_le.2 (Nat.ceil_mono h1)).trans (Nat.ceil_lt_add_one (by positivity)).le
      unfold Bd; push_cast; linarith
    have H' : (q : ℝ) ≤ 2 + 4 * m * Bd L := by exact_mod_cast H
    have h3 : 4 * (m : ℝ) * Bd L ≤ 4 * m * (4 + 2 * c * Real.log 5 + 2 * c * Real.log (N / m)) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    refine H'.trans ((add_le_add_right h3 2).trans ?_)
    have p1 : 0 ≤ (m : ℝ) * Real.log (N / m) := by positivity
    have p2 : 0 ≤ (m : ℝ) * Real.log (N / m) * (c * Real.log 5) := by positivity
    have p3 : 0 ≤ (m : ℝ) * c := by positivity
    have p4 : 0 ≤ c * Real.log 5 := by positivity
    nlinarith

open Filter Topology in
/-- **Theorem 5.3**: on intervals of increasing length, `m = o(N)` if and only if `q = o(N)`. -/
theorem fibre_little_o {n A N : ℕ → ℕ} (hn : ∀ j, 2 ≤ n j) (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => (mmax (n j) (A j) (N j) : ℝ) / N j) atTop (𝓝 0) ↔
      Tendsto (fun j => (qmax (n j) (A j) (N j) : ℝ) / N j) atTop (𝓝 0) := by
  have hNr : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  constructor
  · intro hm
    obtain ⟨C, C0, hC⟩ := fibre_log
    have hinv : Tendsto (fun j => (1 : ℝ) / N j) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp hNr
    have hx : Tendsto (fun j => max 1 (mmax (n j) (A j) (N j) : ℝ) / N j) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun j => by positivity)
        (Eventually.of_forall fun j => ?_) (by simpa only [add_zero] using hinv.add hm)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (max_le (by simp) (by simp)) (by positivity)
    have hlim : Tendsto (fun j => C * ((1 : ℝ) / N j + (max 1 (mmax (n j) (A j) (N j) : ℝ) / N j +
        Real.negMulLog (max 1 (mmax (n j) (A j) (N j) : ℝ) / N j)))) atTop (𝓝 0) := by
      have h1 := (Real.continuous_negMulLog.tendsto 0).comp hx
      rw [Real.negMulLog_zero] at h1
      simpa using ((hinv.add (hx.add h1)).const_mul C)
    refine squeeze_zero' (Eventually.of_forall fun j => by positivity) ?_ hlim
    filter_upwards [hN.eventually_ge_atTop 1] with j hj
    have hp : (0 : ℝ) < N j := by exact_mod_cast hj
    have h := hC (n j) (A j) (N j) (hn j) hj
    set m : ℝ := ((mmax (n j) (A j) (N j) : ℕ) : ℝ) with hm'
    have mN : max 1 m ≤ N j := by
      refine max_le (by exact_mod_cast hj) ?_
      have := two_mmax_le (n j) (A j) (N j)
      have := qmax_le (n j) (A j) (N j)
      exact Nat.cast_le.2 (by omega : mmax (n j) (A j) (N j) ≤ N j)
    have M0 : 0 < max 1 m := by positivity
    have lg : 0 ≤ Real.log (N j / max 1 m) := Real.log_nonneg ((one_le_div M0).2 mN)
    have h2 : m * (1 + Real.log (N j / max 1 m)) ≤ max 1 m * (1 + Real.log (N j / max 1 m)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    rw [div_le_iff₀ hp]
    refine h.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C0.le
    have e : Real.negMulLog (max 1 m / N j) = max 1 m / N j * Real.log (N j / max 1 m) := by
      rw [Real.negMulLog, ← inv_div (N j : ℝ), Real.log_inv]; ring
    rw [e]
    refine (add_le_add_right h2 1).trans (le_of_eq ?_)
    field_simp
  · intro hq
    refine squeeze_zero' (Eventually.of_forall fun j => by positivity)
      (Eventually.of_forall fun j => ?_) hq
    have := two_mmax_le (n j) (A j) (N j)
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega :
      mmax (n j) (A j) (N j) ≤ qmax (n j) (A j) (N j))) (by positivity)

end SRB
end Kol
