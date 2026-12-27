import KolakoskiCore.FCThmB

/-!
# Exact prefix returns (published note `returns/prefix-returns`)

This file is 0-indexed: the note's `K_{i}` is `k (i - 1)`. The partial-sum map `P` is the same
(`P m = K₁ + … + K_m`). The note's offset set S(n) is `S n`: the `a ≥ 1` with
`K[a, a+n) = K[0, n)`.

* **Lemma 1.1** (`lemma11`) and **Theorem 1**, the exact return lemma (`thm1`):
  `S(n) = P(S(G(n)) ∩ 2ℕ)` for `n ≥ 5`.
* **Theorem 2**, the staircase (`thm2`, `thm2_min`), and the jump rule (`jump_even`, `jump_odd`).
* **Theorem 3 / Proposition 3.1**, the dichotomy (`prop31_12`, `prop31_21`, `prop31_13`,
  `prop31_31`, `prop31_15`, `prop31_41`).
* **Theorem 4**, conditional on the scan (`thm4a`), and with Lemma 4.2 as a hypothesis
  (`thm4b`, `thm4c`).
* **Theorem 5**: ice(K) = 16/9, attained only at L = 16 (`thm5`).
-/

namespace Kol
namespace PR

open List Kol.RO Kol.FC

/-! ### Definitions -/

/-- The length-`n` prefix occurs at offset `a`. -/
def ag (a n : ℕ) : Prop := ∀ i < n, k (a + i) = k i

/-- The note's S(n): positive offsets of the length-`n` prefix. -/
def S (n : ℕ) : Set ℕ := {a | 1 ≤ a ∧ ag a n}

/-- `F m = P m + 1`. -/
def F (m : ℕ) : ℕ := P m + 1

/-- `H j = F^j 2`: 2, 4, 7, 11, 18, … -/
def H (j : ℕ) : ℕ := F^[j] 2

lemma exG (n : ℕ) : ∃ m, n ≤ F m := ⟨n, by have := le_P n; simp [F]; omega⟩

/-- `G n = min {m : F m ≥ n}`. -/
noncomputable def G (n : ℕ) : ℕ := Nat.find (exG n)

/-- The note's A_j: cuts `m > 1` with next letter 2 whose first `j+1` column bits are 1. -/
def A (j : ℕ) : Set ℕ := {m | 1 < m ∧ k m = true ∧ ∀ i ≤ j, (P^[i] m).bodd = true}

lemma ag_mono {a n n' : ℕ} (h : ag a n) (hn : n' ≤ n) : ag a n' := fun i hi => h i (by omega)

lemma S_anti {n n' : ℕ} (hn : n' ≤ n) : S n ⊆ S n' := fun _ ha => ⟨ha.1, ag_mono ha.2 hn⟩

lemma A_anti {j j' : ℕ} (h : j' ≤ j) : A j ⊆ A j' :=
  fun _ hm => ⟨hm.1, hm.2.1, fun i hi => hm.2.2 i (by omega)⟩

lemma k_eq_pre {i n : ℕ} (h : i < n) : k i = (pre n).getD i false := by
  simp only [k]
  rw [pre_take (show i + 1 ≤ n by omega)]
  simp [List.getD_eq_getElem?_getD]

/-! ### Run facts -/

lemma run2 {c x : ℕ} (hc : P c = x) (h : k x = k (x + 1)) : k c = true ∧ P (c + 1) = x + 2 := by
  have hs := P_succ c
  cases e : k c
  · exfalso
    rw [e] at hs; simp [val] at hs
    have h1 : k (x + 1) = (c + 1).bodd := by rw [← k_P (c + 1), hs, hc]
    have h2 : k x = c.bodd := by rw [← hc, k_P]
    rw [h1, h2, Nat.bodd_succ] at h; cases c.bodd <;> simp at h
  · rw [e] at hs; simp [val] at hs; exact ⟨rfl, by omega⟩

lemma P_pred_odd {x : ℕ} (hx : 1 ≤ x) (ho : x.bodd = true) : P (P x - 1) + 1 = P (P x) := by
  have h := R2 (x - 1)
  rw [Nat.sub_add_cancel hx] at h
  have hb : (x - 1).bodd = false := by
    have e : x.bodd = !(x - 1).bodd := by
      conv_lhs => rw [← Nat.sub_add_cancel hx]
      exact Nat.bodd_succ _
    rw [ho] at e; cases hh : (x - 1).bodd
    · rfl
    · rw [hh] at e; simp at e
  have hP : 1 ≤ P x := le_trans hx (le_P x)
  have := P_succ (P x - 1)
  rw [Nat.sub_add_cancel hP, h, hb] at this
  simp [val] at this; omega

lemma val_of_true {x : Bool} (h : x = true) : val x = 2 := by rw [h]; rfl

lemma P_add3 (t : ℕ) : P t + 4 ≤ P (t + 3) := by
  have e1 := P_succ t; have e2 := P_succ (t + 1); have e3 := P_succ (t + 2)
  rw [show t + 1 + 1 = t + 2 by omega] at e2
  rw [show t + 2 + 1 = t + 3 by omega] at e3
  have v1 := val_pos (k t); have v2 := val_pos (k (t + 1)); have v3 := val_pos (k (t + 2))
  rcases no_111 t with e | e | e <;> have := val_of_true e <;> omega

lemma P_four (t : ℕ) : 4 * t ≤ 3 * P t + 2 := by
  have := P_growth (Nat.zero_le t); rw [P_zero] at this; simpa using this

lemma P_le_two (t : ℕ) : P t ≤ 2 * t := by
  have := P_sub_le (Nat.zero_le t); rw [P_zero] at this; simpa using this

lemma F_strictMono : StrictMono F := fun _ _ h => by simp only [F]; have := P_lt_iff.mpr h; omega

lemma H_succ (j : ℕ) : H (j + 1) = F (H j) := Function.iterate_succ_apply' F j 2

lemma H_strictMono : StrictMono H := strictMono_nat_of_lt_succ fun j => by
  rw [H_succ]; simp only [F]; have := le_P (H j); omega

lemma H_zero : H 0 = 2 := rfl

lemma H_one : H 1 = 4 := by rw [H_succ, H_zero]; simp [F, P_two]

/-! ### Lemma 1.1 and Theorem 1 -/

/-- The first 44 letters of K. -/
lemma pre44 : pre 44 = [false, true, true, false, false, true, false, true, true, false, true, true,
    false, false, true, false, false, true, true, false, true, false, false, true, false, true,
    true, false, false, true, false, false, true, false, true, true, false, true, true, false,
    false, true, false, true] := by decide

lemma k_small (i : ℕ) (h : i < 44) : k i = (pre 44).getD i false := k_eq_pre h

/-- **Lemma 1.1.** If the prefix 12211 occurs at offset `a ≥ 1`, then `K_a = 2` (the letter
before it is 2) and `a = P b` for an even `b ≥ 2`. -/
theorem lemma11 {a : ℕ} (ha : 1 ≤ a) (h : ag a 5) :
    k (a - 1) = true ∧ ∃ b, 2 ≤ b ∧ b.bodd = false ∧ a = P b := by
  have l0 : k a = false := by have := h 0 (by omega); simp only [add_zero] at this; rw [this]; decide
  have l1 : k (a + 1) = true := by have := h 1 (by omega); rw [this]; decide
  have l2 : k (a + 2) = true := by have := h 2 (by omega); rw [this]; decide
  have l3 : k (a + 3) = false := by have := h 3 (by omega); rw [this]; decide
  have l4 : k (a + 4) = false := by have := h 4 (by omega); rw [this]; decide
  have hprev : k (a - 1) = true := by
    by_contra hc
    simp only [Bool.not_eq_true] at hc
    -- a − 1 starts a run
    have hbd : bd (a - 1) := by
      rcases Nat.eq_zero_or_pos (a - 1) with h0 | h0
      · exact ⟨0, by rw [P_zero, h0]⟩
      · refine (bd_iff h0).mpr fun he => ?_
        have := no3 (a - 1 - 1) (by rw [he, show a - 1 - 1 + 1 = a - 1 by omega])
        rw [show a - 1 - 1 + 2 = a by omega, show a - 1 - 1 + 1 = a - 1 by omega, l0, hc] at this
        exact this rfl
    obtain ⟨c, hcP⟩ := hbd
    have r0 := run2 hcP (by rw [hc, show a - 1 + 1 = a by omega, l0])
    have r1 := run2 (c := c + 1) (x := a + 1) (by rw [r0.2]; omega) (by rw [l1, l2])
    have r2 := run2 (c := c + 1 + 1) (x := a + 3) (by rw [r1.2]) (by rw [l3, l4])
    rcases no_222 c with e | e | e
    · rw [r0.1] at e; exact absurd e (by simp)
    · rw [r1.1] at e; exact absurd e (by simp)
    · rw [show c + 2 = c + 1 + 1 by omega, r2.1] at e; exact absurd e (by simp)
  refine ⟨hprev, ?_⟩
  obtain ⟨b, hb⟩ : bd a := (bd_iff ha).mpr (by rw [hprev, l0]; simp)
  have hbo : b.bodd = false := by rw [← k_P, hb, l0]
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0, P_zero] at hb; omega
    · exact h0
  have hb2 : 2 ≤ b := by
    by_contra hc
    rw [show b = 1 by omega] at hbo; simp at hbo
  exact ⟨b, hb2, hbo, hb.symm⟩

/-- Expanding an agreement at an even cut `b`: `m` agreeing letters give `P m + 1`. -/
lemma ag_expand {b m : ℕ} (hb : b.bodd = false) (h : ag b m) : ag (P b) (P m + 1) := by
  have e1 := E_seg (show b ≤ b + m by omega)
  have e2 := E_seg (show 0 ≤ m by omega)
  have hseg : seg b (b + m) = seg 0 (0 + m) := by
    apply List.ext_getElem?
    intro i
    rcases Nat.lt_or_ge i m with hi | hi
    · rw [seg_get b m i hi, seg_get 0 m i hi, h i hi]; simp
    · rw [List.getElem?_eq_none (by rw [length_seg]; omega),
        List.getElem?_eq_none (by rw [length_seg]; omega)]
  rw [show (0 : ℕ).bodd = false from rfl, P_zero] at e2
  rw [hb, hseg, zero_add, e2] at e1
  have hl : P (b + m) = P b + P m := by
    have := congrArg List.length e1; rw [length_seg, length_seg] at this
    have := P_mono (show b ≤ b + m by omega); omega
  intro i hi
  rcases Nat.lt_or_ge i (P m) with hi' | hi'
  · have g1 := seg_get (P b) (P m) i hi'
    have g2 := seg_get 0 (P m) i hi'
    rw [← hl, ← e1, show P m = 0 + P m by omega] at g1
    rw [g1] at g2; simpa using g2
  · have hi'' : i = P m := by omega
    rw [hi'', ← hl, k_P, k_P, Nat.bodd_add, hb]; simp

lemma ag_len {b m : ℕ} (hb : b.bodd = false) (h : ag b m) : P (b + m) = P b + P m := by
  have := ag_expand hb h
  have e1 := E_seg (show b ≤ b + m by omega)
  have hseg : seg b (b + m) = seg 0 (0 + m) := by
    apply List.ext_getElem?
    intro i
    rcases Nat.lt_or_ge i m with hi | hi
    · rw [seg_get b m i hi, seg_get 0 m i hi, h i hi]; simp
    · rw [List.getElem?_eq_none (by rw [length_seg]; omega),
        List.getElem?_eq_none (by rw [length_seg]; omega)]
  have e2 := E_seg (show 0 ≤ m by omega)
  rw [show (0 : ℕ).bodd = false from rfl, P_zero] at e2
  rw [hb, hseg, zero_add, e2] at e1
  have := congrArg List.length e1; rw [length_seg, length_seg] at this
  have := P_mono (show b ≤ b + m by omega); omega

lemma k_after (x : ℕ) : k (P x + 1) = if k x then x.bodd else !x.bodd := by
  cases hx : k x
  · have := P_succ x; rw [hx] at this; simp [val] at this
    rw [← this, k_P, Nat.bodd_succ]; simp
  · rw [k_P_succ hx]; simp

/-- …and if the `m`-th letters differ, the expanded agreement stops exactly there. -/
lemma ag_expand_stop {b m : ℕ} (hb : b.bodd = false) (h : ag b m) (hne : k (b + m) ≠ k m) :
    k (P b + (P m + 1)) ≠ k (P m + 1) := by
  rw [← add_assoc, ← ag_len hb h, k_after, k_after, Nat.bodd_add, hb]
  revert hne; cases k (b + m) <;> cases k m <;> cases m.bodd <;> simp

/-- **Theorem 1 (exact return lemma).** For `n ≥ 5`, `S(n) = P(S(G(n)) ∩ 2ℕ)`. -/
theorem thm1 {n : ℕ} (hn : 5 ≤ n) (a : ℕ) :
    a ∈ S n ↔ ∃ b ∈ S (G n), b.bodd = false ∧ a = P b := by
  constructor
  · rintro ⟨ha, hag⟩
    obtain ⟨-, b, hb2, hbo, rfl⟩ := lemma11 ha (ag_mono hag hn)
    refine ⟨b, ⟨by omega, ?_⟩, hbo, rfl⟩
    by_contra hc
    have hex : ∃ m, m < G n ∧ k (b + m) ≠ k m := by
      by_contra h'; push Not at h'; exact hc fun i hi => h' i hi
    classical
    let m := Nat.find hex
    have hm : m < G n ∧ k (b + m) ≠ k m := Nat.find_spec hex
    have hagm : ag b m := fun i hi => by
      have := Nat.find_min hex hi; push Not at this
      exact this (by have := hm.1; omega)
    have hlt : P m + 1 < n := by
      have := Nat.find_min (exG n) hm.1; simp only [F, not_le] at this; exact this
    exact ag_expand_stop hbo hagm hm.2 (hag (P m + 1) hlt)
  · rintro ⟨b, ⟨hb1, hbag⟩, hbo, rfl⟩
    refine ⟨le_trans hb1 (le_P b), ?_⟩
    have := ag_expand hbo hbag
    exact ag_mono this (by have := Nat.find_spec (exG n); unfold G; simpa [F] using this)

/-! ### Theorem 2: the staircase -/

lemma G_band {j n : ℕ} (h1 : H (j + 1) < n) (h2 : n ≤ H (j + 2)) : H j < G n ∧ G n ≤ H (j + 1) := by
  have hs := Nat.find_spec (exG n)
  constructor
  · by_contra hc; push Not at hc
    have := F_strictMono.monotone hc
    rw [← H_succ] at this
    unfold G at hc; have := F_strictMono.monotone hc; rw [← H_succ] at this; omega
  · exact Nat.find_min' (exG n) (by rw [← H_succ]; exact h2)

lemma one_lt_P {m : ℕ} (h : 1 < m) : 1 < P m := by
  have := P_lt_iff.mpr h; rw [show P 1 = 1 by decide] at this; exact this

lemma iter_pos (i : ℕ) {m : ℕ} (h : 1 < m) : 1 < P^[i] m := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact one_lt_P ih

/-- The base band `n ∈ {3, 4}` (the note's base case). -/
lemma base_band {n : ℕ} (h1 : 3 ≤ n) (h2 : n ≤ 4) (a : ℕ) :
    a ∈ S n ↔ ∃ m ∈ A 0, a = P^[1] m - 1 := by
  simp only [Function.iterate_one]
  constructor
  · rintro ⟨ha, hag⟩
    have l0 : k a = false := by have := hag 0 (by omega); simp only [add_zero] at this; rw [this]; decide
    have l1 : k (a + 1) = true := by have := hag 1 (by omega); rw [this]; decide
    have l2 : k (a + 2) = true := by have := hag 2 (by omega); rw [this]; decide
    obtain ⟨c, hc⟩ : bd (a + 1) := (bd_iff (by omega)).mpr (by
      rw [show a + 1 - 1 = a by omega, l0, l1]; simp)
    have r := run2 hc (by rw [l1, show a + 1 + 1 = a + 2 by omega, l2])
    have hco : c.bodd = true := by rw [← k_P, hc, l1]
    have hc1 : 1 < c := by
      rcases Nat.lt_or_ge c 2 with h | h
      · interval_cases c
        · simp at hco
        · rw [show P 1 = 1 by decide] at hc; omega
      · omega
    exact ⟨c, ⟨hc1, r.1, fun i hi => by rw [show i = 0 by omega]; exact hco⟩, by omega⟩
  · rintro ⟨m, ⟨hm1, hmk, hmo⟩, rfl⟩
    have ho : m.bodd = true := hmo 0 le_rfl
    have hm3 : 3 ≤ m := by
      rcases Nat.lt_or_ge m 3 with h | h
      · interval_cases m; simp at ho
      · exact h
    have hP : 5 ≤ P m := by
      have := P_mono hm3; rw [show P 3 = 5 by decide] at this; exact this
    have hs := P_succ m; rw [hmk] at hs; simp [val] at hs
    have e0 : k (P m - 1) = false := by
      have := R2 (m - 1); rw [Nat.sub_add_cancel (by omega)] at this
      rw [this]
      have e : m.bodd = !(m - 1).bodd := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ m by omega)]
        exact Nat.bodd_succ _
      rw [ho] at e; cases hh : (m - 1).bodd
      · rfl
      · rw [hh] at e; simp at e
    have e1 : k (P m) = true := by rw [k_P, ho]
    have e2 : k (P m + 1) = true := by
      have := k_run (c := m) (i := P m + 1) (by omega) (by omega); rw [this, ho]
    have e3 : k (P m + 2) = false := by
      rw [← hs, k_P, Nat.bodd_succ, ho]; rfl
    refine ⟨by omega, fun i hi => ?_⟩
    have hi4 : i < 4 := by omega
    interval_cases i <;> simp only [add_zero, show P m - 1 + 1 = P m by omega,
      show P m - 1 + 2 = P m + 1 by omega, show P m - 1 + 3 = P m + 2 by omega] <;>
      first | (rw [e0]; decide) | (rw [e1]; decide) | (rw [e2]; decide) | (rw [e3]; decide)

/-- **Theorem 2 (staircase).** On band `j` (`H j < n ≤ H (j+1)`; band 0 is `{3, 4}`),
`S(n) = {P^{j+1}(m) − 1 : m ∈ A_j}`. -/
theorem thm2 (j : ℕ) {n : ℕ} (h1 : H j < n) (h2 : n ≤ H (j + 1)) (a : ℕ) :
    a ∈ S n ↔ ∃ m ∈ A j, a = P^[j + 1] m - 1 := by
  induction j generalizing n a with
  | zero => rw [H_zero] at h1; rw [H_one] at h2; exact base_band (by omega) h2 a
  | succ j ih =>
    have h5 : 5 ≤ n := by
      have := H_strictMono.monotone (show 1 ≤ j + 1 by omega); rw [H_one] at this; omega
    obtain ⟨g1, g2⟩ := G_band h1 h2
    rw [thm1 h5]
    constructor
    · rintro ⟨b, hb, hbo, rfl⟩
      obtain ⟨m, hm, rfl⟩ := (ih g1 g2 b).mp hb
      have hx := iter_pos (j + 1) hm.1
      have hxo : (P^[j + 1] m).bodd = true := by
        have e : (P^[j + 1] m).bodd = !(P^[j + 1] m - 1).bodd := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ P^[j + 1] m by omega)]
          exact Nat.bodd_succ _
        rw [e, hbo]; rfl
      refine ⟨m, ⟨hm.1, hm.2.1, fun i hi => ?_⟩, ?_⟩
      · rcases Nat.lt_or_ge i (j + 1) with h | h
        · exact hm.2.2 i (by omega)
        · rw [show i = j + 1 by omega]; exact hxo
      · have hjo := hm.2.2 j le_rfl
        have := P_pred_odd (x := P^[j] m) (by have := iter_pos j hm.1; omega) hjo
        rw [Function.iterate_succ_apply' P (j + 1), Function.iterate_succ_apply' P j]
        omega
    · rintro ⟨m, hm, rfl⟩
      refine ⟨P^[j + 1] m - 1, (ih g1 g2 _).mpr ⟨m, A_anti (by omega) hm, rfl⟩, ?_, ?_⟩
      · have hx := iter_pos (j + 1) hm.1
        have e : (P^[j + 1] m).bodd = !(P^[j + 1] m - 1).bodd := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ P^[j + 1] m by omega)]
          exact Nat.bodd_succ _
        rw [hm.2.2 (j + 1) le_rfl] at e
        cases hh : (P^[j + 1] m - 1).bodd
        · rfl
        · rw [hh] at e; simp at e
      · have hjo := hm.2.2 j (by omega)
        have := P_pred_odd (x := P^[j] m) (by have := iter_pos j hm.1; omega) hjo
        rw [Function.iterate_succ_apply' P (j + 1), Function.iterate_succ_apply' P j]
        omega

lemma iter_mono (i : ℕ) : Monotone (P^[i]) := by
  induction i with
  | zero => exact monotone_id
  | succ i ih => rw [Function.iterate_succ']; exact P_strictMono.monotone.comp ih

/-- `R(n) = P^{j+1}(a_j) − 1`: the least element of `A_j` gives the least offset on band `j`. -/
theorem thm2_min (j : ℕ) {n : ℕ} (h1 : H j < n) (h2 : n ≤ H (j + 1)) {m : ℕ}
    (hm : IsLeast (A j) m) : IsLeast (S n) (P^[j + 1] m - 1) :=
  ⟨(thm2 j h1 h2 _).mpr ⟨m, hm.1, rfl⟩, fun a ha => by
    obtain ⟨m', hm', rfl⟩ := (thm2 j h1 h2 a).mp ha
    have := iter_mono (j + 1) (hm.2 hm'); omega⟩

/-- **Jump rule, even case.** If the first offset on band `j` is even, `a_{j+1} = a_j`
(so `R_{j+1} = P(R_j)`). -/
theorem jump_even {j m : ℕ} (hm : IsLeast (A j) m) (he : (P^[j + 1] m - 1).bodd = false) :
    IsLeast (A (j + 1)) m ∧ P^[j + 2] m - 1 = P (P^[j + 1] m - 1) := by
  have hx := iter_pos (j + 1) hm.1.1
  have hxo : (P^[j + 1] m).bodd = true := by
    have e : (P^[j + 1] m).bodd = !(P^[j + 1] m - 1).bodd := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ P^[j + 1] m by omega)]
      exact Nat.bodd_succ _
    rw [e, he]; rfl
  refine ⟨⟨⟨hm.1.1, hm.1.2.1, fun i hi => ?_⟩, fun m' hm' => hm.2 (A_anti (by omega) hm')⟩, ?_⟩
  · rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact hm.1.2.2 i (by omega)
    · rw [show i = j + 1 by omega]; exact hxo
  · have := P_pred_odd (x := P^[j] m) (by have := iter_pos j hm.1.1; omega)
      (hm.1.2.2 j le_rfl)
    rw [Function.iterate_succ_apply' P (j + 1), Function.iterate_succ_apply' P j]
    omega

/-- **Jump rule, odd case.** If the first offset on band `j` is odd, every member of `A_{j+1}`
exceeds `a_j` (so `R_{j+1} > P(R_j)`, or `A_{j+1}` is empty). -/
theorem jump_odd {j m : ℕ} (hm : IsLeast (A j) m) (ho : (P^[j + 1] m - 1).bodd = true) :
    ∀ m' ∈ A (j + 1), m < m' := by
  intro m' hm'
  rcases (hm.2 (A_anti (by omega) hm')).lt_or_eq with h | h
  · exact h
  · subst h
    have hx := iter_pos (j + 1) hm.1.1
    have e : (P^[j + 1] m).bodd = !(P^[j + 1] m - 1).bodd := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ P^[j + 1] m by omega)]
      exact Nat.bodd_succ _
    rw [hm'.2.2 (j + 1) le_rfl, ho] at e; simp at e

/-! ### Scale comparison (3.1) -/

lemma H_two : H 2 = 7 := by rw [H_succ, H_one]; decide

lemma iter_succ (i x : ℕ) : P^[i + 1] x = P (P^[i] x) := Function.iterate_succ_apply' P i x

/-- (3.1), first half: `P^j(2) ≤ H_j`. -/
lemma scale1 (j : ℕ) : P^[j] 2 ≤ H j := by
  induction j with
  | zero => simp [H_zero]
  | succ j ih => rw [iter_succ, H_succ]; have := P_strictMono.monotone ih; simp only [F]; omega

/-- (3.1), second half: `H_{j+1} + 3 ≤ P^{j+3}(2)`. -/
lemma scale2 (j : ℕ) : H (j + 1) + 3 ≤ P^[j + 3] 2 := by
  induction j with
  | zero => rw [H_one]; decide
  | succ j ih =>
    rw [H_succ, show j + 1 + 3 = (j + 3) + 1 by omega, iter_succ]; simp only [F]
    have := P_add3 (H (j + 1)); have := P_strictMono.monotone ih; omega

lemma band_exists {n : ℕ} (hn : 2 < n) : ∃ j, H j < n ∧ n ≤ H (j + 1) := by
  have ex : ∃ j, n ≤ H (j + 1) := ⟨n, by
    have : ∀ j, j + 2 ≤ H j := fun j => by
      induction j with
      | zero => simp [H_zero]
      | succ j ih => have := H_strictMono (show j < j + 1 by omega); omega
    have := this (n + 1); omega⟩
  classical
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  rcases Nat.eq_zero_or_pos (Nat.find ex) with h | h
  · rw [h, H_zero]; exact hn
  · have := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
    rw [Nat.sub_add_cancel h] at this; omega

/-! ### Theorem 5: the initial critical exponent -/

lemma not_ag {a n : ℕ} (h : ¬ ∀ i < n, k (a + i) = k i) : ¬ ag a n := h

lemma S_small {n a : ℕ} (h : a ∈ S n) :
    (1 ≤ n → 3 ≤ a) ∧ (2 ≤ n → 4 ≤ a) ∧ (3 ≤ n → 6 ≤ a) ∧ (5 ≤ n → 9 ≤ a) := by
  refine ⟨fun hn => ?_, fun hn => ?_, fun hn => ?_, fun hn => ?_⟩
  · obtain ⟨ha, hg⟩ := S_anti hn h
    by_contra hc
    interval_cases a <;> exact not_ag (by decide) hg
  · obtain ⟨ha, hg⟩ := S_anti hn h
    by_contra hc
    interval_cases a <;> exact not_ag (by decide) hg
  · obtain ⟨ha, hg⟩ := S_anti hn h
    by_contra hc
    interval_cases a <;> exact not_ag (by decide) hg
  · obtain ⟨ha, hg⟩ := S_anti hn h
    by_contra hc
    interval_cases a <;> exact not_ag (by decide) hg

lemma A2_bound {m : ℕ} (hm : m ∈ A 2) : 37 ≤ P^[3] m := by
  rcases Nat.lt_or_ge m 11 with h | h
  · exfalso
    obtain ⟨h1, h2, h3⟩ := hm
    have o0 := h3 0 (by omega); have o1 := h3 1 (by omega); have o2 := h3 2 (by omega)
    interval_cases m <;> revert h2 o0 o1 o2 <;> decide
  · have := iter_mono 3 h; exact le_trans (by decide) this

/-- `R_j ≥ P²(H_{j+1} + 3)` for `j ≥ 2`, in the form: every `m ∈ A_j` has
`P^{j+1}(m) ≥ P²(H_{j+1} + 3) + 1`. -/
lemma Aj_bound (j : ℕ) (hj : 2 ≤ j) {m : ℕ} (hm : m ∈ A j) :
    P^[2] (H (j + 1) + 3) + 1 ≤ P^[j + 1] m := by
  induction j, hj using Nat.le_induction generalizing m with
  | base =>
    have := A2_bound hm
    have h : P^[2] (H 3 + 3) = 32 := by rw [H_succ, H_two]; decide
    rw [h]; exact le_trans (by norm_num : 32 + 1 ≤ 37) this
  | succ j hj ih =>
    have h1 := ih (A_anti (by omega) hm)
    rw [iter_succ (j + 1)]
    have e1 : P (P^[2] (H (j + 1) + 3) + 1) ≥ P (P^[2] (H (j + 1) + 3)) + 1 := by
      have := P_lt_succ (P^[2] (H (j + 1) + 3)); omega
    have e2 := P_strictMono.monotone h1
    have e3 : H (j + 1 + 1) + 3 ≤ P (H (j + 1) + 3) := by
      rw [H_succ]; simp only [F]; have := P_add3 (H (j + 1)); omega
    have e4 := iter_mono 2 e3
    have q1 : P (P^[2] (H (j + 1) + 3)) = P^[2] (P (H (j + 1) + 3)) := rfl
    omega

/-- `R(n) ≥ P²(n + 3) ≥ (16 n + 34) / 9` for `n ≥ 8`. -/
lemma R_large {n a : ℕ} (hn : 8 ≤ n) (ha : a ∈ S n) : 16 * n + 34 ≤ 9 * a := by
  obtain ⟨j, h1, h2⟩ := band_exists (show 2 < n by omega)
  have hj : 2 ≤ j := by
    by_contra hc
    have := H_strictMono.monotone (show j + 1 ≤ 2 by omega); rw [H_two] at this; omega
  obtain ⟨m, hm, rfl⟩ := (thm2 j h1 h2 a).mp ha
  have b1 := Aj_bound j hj hm
  have b2 := iter_mono 2 (show n + 3 ≤ H (j + 1) + 3 by omega)
  have g1 := P_four (n + 3)
  have g2 := P_four (P (n + 3))
  have : P^[2] (n + 3) = P (P (n + 3)) := rfl
  omega

/-- **Theorem 5.** For every prefix length `L` and every period `p` of the length-`L` prefix,
`L / p ≤ 16/9`, with equality only for `L = 16, p = 9`. -/
theorem thm5 {L p : ℕ} (hp : 1 ≤ p) (hpL : p ≤ L) (hper : ∀ i, i + p < L → k (i + p) = k i) :
    9 * L ≤ 16 * p ∧ (9 * L = 16 * p → L = 16 ∧ p = 9) := by
  rcases hpL.lt_or_eq with h | h
  · have hS : p ∈ S (L - p) := ⟨hp, fun i hi => by rw [add_comm]; exact hper i (by omega)⟩
    obtain ⟨s1, s2, s3, s5⟩ := S_small hS
    rcases Nat.lt_or_ge (L - p) 8 with hn | hn
    · have : 1 ≤ L - p := by omega
      by_cases h5 : 5 ≤ L - p
      · have := s5 h5; omega
      · by_cases h3 : 3 ≤ L - p
        · have := s3 h3; omega
        · by_cases h2 : 2 ≤ L - p
          · have := s2 h2; omega
          · have := s1 this; omega
    · have := R_large hn hS; omega
  · omega

/-- The bound is attained: `1221121221221121` (length 16) has period 9. -/
theorem thm5_attained : ∀ i, i + 9 < 16 → k (i + 9) = k i := by
  have h : ∀ i < 7, k (i + 9) = k i := by decide
  exact fun i hi => h i (by omega)

/-- …and 9 is its least period. -/
theorem thm5_least {p : ℕ} (hp : 1 ≤ p) (hpL : p ≤ 16)
    (hper : ∀ i, i + p < 16 → k (i + p) = k i) : 9 ≤ p := by
  have := (thm5 hp hpL hper).1; omega

/-! ### Proposition 3.1 and Theorem 3: the dichotomy -/

/-- Item 1: a cut `m > 1` of type `B_* = (2, 1^∞)`. -/
def allOne (m : ℕ) : Prop := 1 < m ∧ k m = true ∧ ∀ i, (P^[i] m).bodd = true

/-- Item 2: an infinitely regular prefix length `b > 0` (column `0^∞`). -/
def zeroCol (b : ℕ) : Prop := 0 < b ∧ ∀ i, (P^[i] b).bodd = false

/-- Item 3: the first returns eventually follow one `P`-orbit (`a_j` eventually constant). -/
def item3 : Prop := ∃ a, 1 < a ∧ ∃ J, ∀ j ≥ J, IsLeast (A j) a

/-- Item 5: `limsup R(n)/n < ∞`. -/
def item5 : Prop := ∃ C, ∀ n ≥ 1, ∃ a ∈ S n, a ≤ C * n

/-- Item 4: `liminf R(n)/n < ∞` (`R(n) = ∞` when `S(n)` is empty). -/
def item4 : Prop := ∃ C, ∀ N, ∃ n ≥ N, ∃ a ∈ S n, a ≤ C * n

lemma bodd_pred {x : ℕ} (hx : 1 ≤ x) : (x - 1).bodd = !x.bodd := by
  conv_rhs => rw [← Nat.sub_add_cancel hx]
  rw [Nat.bodd_succ]; simp

lemma allOne_iff {m : ℕ} : allOne m ↔ ∀ j, m ∈ A j :=
  ⟨fun h _ => ⟨h.1, h.2.1, fun i _ => h.2.2 i⟩,
   fun h => ⟨(h 0).1, (h 0).2.1, fun i => (h i).2.2 i le_rfl⟩⟩

theorem prop31_12 {m : ℕ} (h : allOne m) : zeroCol (P m - 1) := by
  obtain ⟨h1, -, h3⟩ := h
  have key : ∀ i, P^[i] (P m - 1) = P^[i + 1] m - 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iter_succ, ih, iter_succ (i + 1), iter_succ i]
      have := P_pred_odd (x := P^[i] m) (by have := iter_pos i h1; omega) (h3 i)
      omega
  refine ⟨by have := one_lt_P h1; omega, fun i => ?_⟩
  rw [key, bodd_pred (by have := iter_pos (i + 1) h1; omega), h3]; rfl

theorem prop31_21 {b : ℕ} (h : zeroCol b) : allOne (P (P b + 1)) := by
  obtain ⟨h1, h3⟩ := h
  have key : ∀ i, P^[i] (P b + 1) = P^[i + 1] b + 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iter_succ, ih, iter_succ (i + 1), P_succ, iter_succ i, k_P, ← iter_succ i, h3]
      rfl
  have hb : 1 ≤ P b := le_trans h1 (le_P b)
  refine ⟨one_lt_P (by omega), ?_, fun i => ?_⟩
  · rw [k_P, Nat.bodd_succ, show P b = P^[1] b from rfl, h3]; rfl
  · rw [show P^[i] (P (P b + 1)) = P^[i + 1] (P b + 1) from (Function.iterate_succ_apply P i _).symm,
      key, Nat.bodd_succ, h3]; rfl

theorem prop31_13 {m : ℕ} (h : allOne m) : item3 := by
  classical
  have ex : ∃ m, allOne m := ⟨m, h⟩
  let m0 := Nat.find ex
  have hm0 : allOne m0 := Nat.find_spec ex
  have hJ : ∀ m' < m0, ∃ j, m' ∉ A j := fun m' hm' => by
    by_contra hc; push Not at hc
    exact Nat.find_min ex hm' (allOne_iff.mpr hc)
  let J' : ℕ → ℕ := fun m' => if hm : m' < m0 then Classical.choose (hJ m' hm) else 0
  refine ⟨m0, hm0.1, (Finset.range m0).sup J', fun j hj => ⟨allOne_iff.mp hm0 j, fun m' hm' => ?_⟩⟩
  by_contra hc; push Not at hc
  have hle : J' m' ≤ j := le_trans (Finset.le_sup (Finset.mem_range.mpr hc)) hj
  have := Classical.choose_spec (hJ m' hc)
  simp only [J', hc, dite_true] at hle
  exact this (A_anti hle hm')

theorem prop31_31 (h : item3) : ∃ m, allOne m := by
  obtain ⟨a, -, J, hJ⟩ := h
  exact ⟨a, allOne_iff.mpr fun j => A_anti (le_max_left j J) (hJ _ (le_max_right j J)).1⟩

lemma P_iter_le (i t : ℕ) : P^[i] t ≤ 2 ^ i * t := by
  induction i with
  | zero => simp
  | succ i ih => rw [iter_succ, pow_succ]; have := P_le_two (P^[i] t); nlinarith

lemma P_gt {x : ℕ} (h : 2 ≤ x) : x < P x := by
  rcases Nat.lt_or_ge x 4 with h4 | h4
  · interval_cases x <;> decide
  · have := P_growth h; rw [P_two] at this; omega

lemma iter_ge (s : ℕ) : s + 2 ≤ P^[s] 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [iter_succ]; have := P_gt (show 2 ≤ P^[s] 2 by omega); omega

theorem prop31_35 {m : ℕ} (h : allOne m) : item5 := by
  have hA := allOne_iff.mp h
  refine ⟨max 4 (2 ^ (m + 1)), fun n hn => ?_⟩
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · refine ⟨4, ⟨by omega, fun i hi => ?_⟩,
      le_trans (le_max_left 4 (2 ^ (m + 1))) (Nat.le_mul_of_pos_right _ (by omega))⟩
    have : ∀ i < 2, k (4 + i) = k i := by decide
    exact this i (by omega)
  · obtain ⟨j, h1, h2⟩ := band_exists (show 2 < n by omega)
    refine ⟨P^[j + 1] m - 1, (thm2 j h1 h2 _).mpr ⟨m, hA j, rfl⟩, ?_⟩
    have e1 := iter_mono (j + 1) (show m ≤ P^[m] 2 from le_trans (by omega) (iter_ge m))
    have e2 : P^[j + 1] (P^[m] 2) = P^[m + 1] (P^[j] 2) := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        show j + 1 + m = m + 1 + j by omega]
    have e3 := P_iter_le (m + 1) (P^[j] 2)
    have e4 := scale1 j
    have e5 : 2 ^ (m + 1) * P^[j] 2 ≤ 2 ^ (m + 1) * n := Nat.mul_le_mul_left _ (by omega)
    have e6 : 2 ^ (m + 1) * n ≤ max 4 (2 ^ (m + 1)) * n := Nat.mul_le_mul_right _ (le_max_right _ _)
    omega

theorem prop31_54 (h : item5) : item4 := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun N => ⟨max N 1, le_max_left _ _, hC _ (le_max_right _ _)⟩⟩

lemma bern (k : ℕ) : (k + 3) * 3 ^ k ≤ 3 * 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have : (k + 1 + 3) * (3 ^ k * 3) ≤ 4 * ((k + 3) * 3 ^ k) := by
      have := Nat.zero_le (k * 3 ^ k); ring_nf; omega
    omega

lemma P_iter_zero (i : ℕ) : P^[i] 0 = 0 := Function.iterate_fixed P_zero i

/-- **Theorem 3, divergent half.** If no cut has type `B_*`, then `R(n)/n → ∞`:
for every `C`, eventually every return offset exceeds `C n`. -/
theorem thm3_div (h : ¬ ∃ m, allOne m) (C : ℕ) : ∃ N, ∀ n ≥ N, ∀ a ∈ S n, C * n < a := by
  classical
  set kk := 3 * (C + 2) with hkk
  have hb := bern kk
  set M := P^[kk + 2] 2 + 1
  have hJ : ∀ m' < M, ∃ j, m' ∉ A j := fun m' _ => by
    by_contra hc; push Not at hc; exact h ⟨m', allOne_iff.mpr hc⟩
  let J' : ℕ → ℕ := fun m' => if hm : m' < M then Classical.choose (hJ m' hm) else 0
  set J := (Finset.range M).sup J'
  refine ⟨H J + 1, fun n hn a ha => ?_⟩
  obtain ⟨j, h1, h2⟩ := band_exists (show 2 < n by
    have := H_strictMono.monotone (Nat.zero_le J); rw [H_zero] at this; omega)
  have hjJ : J ≤ j := by
    by_contra hc; push Not at hc
    have := H_strictMono.monotone (show j + 1 ≤ J by omega); omega
  obtain ⟨m, hm, rfl⟩ := (thm2 j h1 h2 a).mp ha
  have hmM : M ≤ m := by
    by_contra hc; push Not at hc
    have hle : J' m ≤ j := le_trans (Finset.le_sup (Finset.mem_range.mpr hc)) hjJ
    have := Classical.choose_spec (hJ m hc)
    simp only [J', hc, dite_true] at hle
    exact this (A_anti hle hm)
  have e1 := iter_mono (j + 1) (show P^[kk + 2] 2 ≤ m by omega)
  have e2 : P^[j + 1] (P^[kk + 2] 2) = P^[kk] (P^[j + 3] 2) := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show j + 1 + (kk + 2) = kk + (j + 3) by omega]
  have e3 := iter_mono kk (show n + 3 ≤ P^[j + 3] 2 by have := scale2 j; omega)
  have g := iter_growth kk (show 0 ≤ n + 3 by omega)
  rw [P_iter_zero] at g
  have hpos : (0 : ℤ) < 3 ^ kk := by positivity
  have hb' : ((kk : ℤ) + 3) * 3 ^ kk ≤ 3 * 4 ^ kk := by exact_mod_cast hb
  have hy : (4 : ℤ) ^ kk * ((n : ℤ) + 1) ≤ 3 ^ kk * ((P^[kk] (n + 3) : ℕ) - 2) := by
    push_cast at g ⊢; linarith
  have hz : ((P^[kk] (n + 3) : ℕ) : ℤ) ≤ (P^[j + 1] m : ℕ) := by exact_mod_cast (by omega : _)
  have hfin : ((C : ℤ) + 2) * ((n : ℤ) + 1) ≤ (P^[j + 1] m : ℕ) - 2 := by
    by_contra hc; push Not at hc
    have : (3 : ℤ) ^ kk * ((P^[kk] (n + 3) : ℕ) - 2) < 3 ^ kk * ((C + 2) * (n + 1)) :=
      mul_lt_mul_of_pos_left (by linarith) hpos
    have hkk' : (kk : ℤ) = 3 * (C + 2) := by rw [hkk]; push_cast; ring
    have q : (3 : ℤ) ^ kk * (C + 2) ≤ 4 ^ kk := by rw [hkk'] at hb'; nlinarith
    have q2 : (3 : ℤ) ^ kk * (C + 2) * (n + 1) ≤ 4 ^ kk * (n + 1) :=
      mul_le_mul_of_nonneg_right q (by positivity)
    nlinarith
  have : C * n + 2 < P^[j + 1] m - 1 + 1 := by
    have h3 := iter_pos (j + 1) (show 1 < m by have := hm.1; omega)
    zify [show 1 ≤ P^[j + 1] m by omega]; nlinarith
  omega

theorem prop31_41 (h : item4) : ∃ m, allOne m := by
  by_contra hc
  obtain ⟨C, hC⟩ := h
  obtain ⟨N, hN⟩ := thm3_div hc C
  obtain ⟨n, hn, a, ha, hle⟩ := hC N
  have := hN n hn a ha; omega

/-- **Proposition 3.1 / Theorem 3.** Items 1–5 are equivalent. -/
theorem prop31 :
    ((∃ m, allOne m) ↔ ∃ b, zeroCol b) ∧ ((∃ m, allOne m) ↔ item3) ∧
    ((∃ m, allOne m) ↔ item4) ∧ ((∃ m, allOne m) ↔ item5) :=
  ⟨⟨fun ⟨_, h⟩ => ⟨_, prop31_12 h⟩, fun ⟨_, h⟩ => ⟨_, prop31_21 h⟩⟩,
   ⟨fun ⟨_, h⟩ => prop31_13 h, prop31_31⟩,
   ⟨fun ⟨_, h⟩ => prop31_54 (prop31_35 h), prop31_41⟩,
   ⟨fun ⟨_, h⟩ => prop31_35 h, fun h => prop31_41 (prop31_54 h)⟩⟩

/-- Item 3 in the form of v1.1 of the note: the sequence `a_j = min A_j` is bounded (with
`min ∅ = ∞`). Since the `A_j` decrease, this is the same as `a_j` being eventually constant. -/
theorem item3_iff_bdd : item3 ↔ ∃ B, ∀ j, ∃ m ∈ A j, m ≤ B := by
  constructor
  · rintro ⟨a, -, J, hJ⟩
    exact ⟨a, fun j => ⟨a, A_anti (le_max_left j J) (hJ (max j J) (le_max_right _ _)).1, le_rfl⟩⟩
  · rintro ⟨B, hB⟩
    classical
    have hcap : ∃ m, ∀ j, m ∈ A j := by
      by_contra hc
      push Not at hc
      choose jf hjf using hc
      obtain ⟨m, hm, hmB⟩ := hB ((Finset.range (B + 1)).sup jf)
      exact hjf m (A_anti (Finset.le_sup (Finset.mem_range.mpr (by omega))) hm)
    have ha : ∀ j, Nat.find hcap ∈ A j := Nat.find_spec hcap
    have hlt : ∀ m, ∃ j, m < Nat.find hcap → m ∉ A j := by
      intro m
      by_cases hm : m < Nat.find hcap
      · have := Nat.find_min hcap hm
        push Not at this
        obtain ⟨j, hj⟩ := this
        exact ⟨j, fun _ => hj⟩
      · exact ⟨0, fun h => absurd h hm⟩
    choose jf hjf using hlt
    refine ⟨Nat.find hcap, (ha 0).1, (Finset.range (Nat.find hcap)).sup jf,
      fun j hj => ⟨ha j, fun m hm => ?_⟩⟩
    by_contra hma
    push Not at hma
    exact hjf m hma (A_anti (le_trans (Finset.le_sup (Finset.mem_range.mpr hma)) hj) hm)

/-! ### Theorem 4, conditional on the scan and on Lemma 4.2 -/

/-- The gap `P^{j+3}(2) − H_{j+1}` of (3.1). -/
def gapD (j : ℕ) : ℕ := P^[j + 3] 2 - H (j + 1)

lemma gapD_ge (j : ℕ) : 3 ≤ gapD j := by have := scale2 j; unfold gapD; omega

lemma gapD_succ (j : ℕ) : gapD j ≤ gapD (j + 1) := by
  have h2 := scale2 j
  have h3 := gapD_ge j
  have e1 : P^[j + 1 + 3] 2 = P (P^[j + 3] 2) := by
    rw [show j + 1 + 3 = (j + 3) + 1 by omega, iter_succ]
  have e2 : H (j + 1 + 1) = P (H (j + 1)) + 1 := by rw [H_succ]; rfl
  have hg := run_grow (H (j + 1)) (P^[j + 3] 2 - H (j + 1))
  rw [show H (j + 1) + (P^[j + 3] 2 - H (j + 1)) = P^[j + 3] 2 by omega] at hg
  unfold gapD at *
  rw [e1, e2]
  omega

lemma gapD_mono : Monotone gapD := monotone_nat_of_le_succ gapD_succ

/-- `gapD 16 = 4353 − 3885 = 468` (kernel evaluation, `decide +kernel`). -/
lemma gapD16 : gapD 16 = 468 := by decide +kernel

/-- The scan's conclusion, as a hypothesis: `A₂₅ ∩ (1, P⁴⁸(2)] = ∅`
(the note's `a₂₅ = 675,612,269 > P⁴⁸(2) = 556,582,010`, from `code/anchor.cpp`). -/
def ScanHyp : Prop := ∀ m ∈ A 25, P^[48] 2 < m

/-- Lemma 4.2, as a hypothesis: `P(t) ≥ (7499/5000) t − 184` (from `code/return_bound.cpp`). -/
def L42Hyp : Prop := ∀ t, 7499 * t ≤ 5000 * P t + 920000

/-- Generic form of (4.1): the scan at level `J` beyond `P^{s+2}(2)` gives
`R(n) + 1 ≥ P^s(n + gapD J)` for `n > H J`. -/
theorem thm4a_gen (J s : ℕ) (hs : ∀ m ∈ A J, P^[s + 2] 2 < m) {n : ℕ} (hn : H J < n) {a : ℕ}
    (ha : a ∈ S n) : P^[s] (n + gapD J) ≤ a + 1 := by
  obtain ⟨j, h1, h2⟩ := band_exists (show 2 < n by
    have := H_strictMono.monotone (Nat.zero_le J); rw [H_zero] at this; omega)
  have hj : J ≤ j := by
    by_contra hc; push Not at hc
    have := H_strictMono.monotone (show j + 1 ≤ J by omega); omega
  obtain ⟨m, hm, rfl⟩ := (thm2 j h1 h2 a).mp ha
  have hm25 := hs m (A_anti hj hm)
  have e1 := iter_mono (j + 1) hm25.le
  have e2 : P^[j + 1] (P^[s + 2] 2) = P^[s] (P^[j + 3] 2) := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show j + 1 + (s + 2) = s + (j + 3) by omega]
  have e3 : n + gapD J ≤ P^[j + 3] 2 := by
    have := gapD_mono hj; have := scale2 j; unfold gapD at *; omega
  have e4 := iter_mono s e3
  have := iter_pos (j + 1) hm.1
  omega

/-- **Theorem 4, first part, (4.1).** Given the scan, `R(n) + 1 ≥ P⁴⁶(n + D₂₅)` for every
`n > H₂₅` (the note: `D₂₅ = 17,857`, `H₂₅ = 99,667`). -/
theorem thm4a (hs : ScanHyp) {n : ℕ} (hn : H 25 < n) {a : ℕ} (ha : a ∈ S n) :
    P^[46] (n + gapD 25) ≤ a + 1 :=
  thm4a_gen 25 46 hs hn ha

lemma g_iter (hL : L42Hyp) (i n : ℕ) :
    ((7499 : ℚ) / 5000) ^ i * n + 400 ≤ (P^[i] (n + 400) : ℕ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iter_succ]
    have h := hL (P^[i] (n + 400))
    have h' : (7499 : ℚ) * (P^[i] (n + 400) : ℕ) ≤ 5000 * (P (P^[i] (n + 400)) : ℕ) + 920000 := by
      exact_mod_cast h
    rw [pow_succ]
    have hp : (0 : ℚ) ≤ ((7499 : ℚ) / 5000) ^ i * n := by positivity
    nlinarith

/-- **Theorem 4, second part.** Given the scan and Lemma 4.2, `R(n) > 125,179,746 · n`
for every `n > H₂₅`. -/
theorem thm4b (hs : ScanHyp) (hL : L42Hyp) {n : ℕ} (hn : H 25 < n) {a : ℕ} (ha : a ∈ S n) :
    125179746 * n < a := by
  have h1 := thm4a hs hn ha
  have hD : 400 ≤ gapD 25 := by have := gapD_mono (show 16 ≤ 25 by omega); rw [gapD16] at this; omega
  have h2 := iter_mono 46 (show n + 400 ≤ n + gapD 25 by omega)
  have h3 := g_iter hL 46 n
  have hg : (125179746 : ℚ) < (7499 / 5000) ^ 46 := by norm_num
  have h4 : ((P^[46] (n + 400) : ℕ) : ℚ) ≤ a + 1 := by exact_mod_cast le_trans h2 h1
  have h5 : (125179746 : ℚ) * n ≤ (7499 / 5000) ^ 46 * n :=
    mul_le_mul_of_nonneg_right hg.le (by positivity)
  have : (125179746 : ℚ) * n < a := by linarith
  exact_mod_cast this

/-- **Theorem 4, last part.** Given the scan and Lemma 4.2, every period `p` of the length-`L`
prefix with `L ≥ 125,179,747 · H₂₅` satisfies `L/p ≤ 1 + 1/125,179,746 < 1.000000008`. -/
theorem thm4c (hs : ScanHyp) (hL : L42Hyp) {L p : ℕ} (hLb : 125179747 * H 25 ≤ L) (hp : 1 ≤ p)
    (hpL : p ≤ L) (hper : ∀ i, i + p < L → k (i + p) = k i) :
    125179746 * L ≤ 125179747 * p ∧ (L : ℚ) / p < 1000000008 / 1000000000 := by
  have key : 125179746 * L ≤ 125179747 * p := by
    rcases hpL.lt_or_eq with h | h
    · have hS : p ∈ S (L - p) := ⟨hp, fun i hi => by rw [add_comm]; exact hper i (by omega)⟩
      rcases Nat.lt_or_ge (H 25) (L - p) with hn | hn
      · have := thm4b hs hL hn hS; omega
      · have : 125179747 * (L - p) ≤ 125179747 * H 25 := Nat.mul_le_mul_left _ hn
        omega
    · omega
  refine ⟨key, ?_⟩
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  rw [div_lt_div_iff₀ hp' (by norm_num)]
  have : (125179746 : ℚ) * L ≤ 125179747 * p := by exact_mod_cast key
  nlinarith

/-- `H₂₅ = 99,667` (kernel evaluation, `decide +kernel`; about 70 s). -/
lemma H25 : H 25 = 99667 := by decide +kernel

/-- **Theorem 4** with the note's constants: given the scan and Lemma 4.2,
`R(n) > 125,179,746 · n` for `n > 99,667`, and `L/p(L) < 1.000000008` for
`L ≥ 12,476,289,844,249`. -/
theorem thm4 (hs : ScanHyp) (hL : L42Hyp) :
    (∀ n, 99667 < n → ∀ a ∈ S n, 125179746 * n < a) ∧
    (∀ L p, 12476289844249 ≤ L → 1 ≤ p → p ≤ L → (∀ i, i + p < L → k (i + p) = k i) →
      (L : ℚ) / p < 1000000008 / 1000000000) :=
  ⟨fun n hn a ha => thm4b hs hL (by rw [H25]; exact hn) ha,
   fun L p hLb hp hpL hper => (thm4c hs hL (by rw [H25]; omega) hp hpL hper).2⟩

end PR
end Kol
