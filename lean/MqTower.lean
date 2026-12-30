/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FCTails
import KolakoskiCore.RangeK
import KolakoskiCore.RangeF4

/-!
# Aligned towers and the facts for one row

For `results/discrepancy/mean-square`, Section 7: the setting, facts (R1) to (R4), and the maps
between the rows. Letters are `Bool`, `false` is 1 and `true` is 2; places are counted from 0.
-/

namespace Kol
namespace Mq

open Finset

/-- `σ` of a one-sided word: the sum of its first `m` letters. -/
def sm (w : ℕ → Bool) (m : ℕ) : ℕ := ∑ i ∈ range m, Kol.val (w i)

/-- `w` is the right half of a two-sided smooth word. The cut may be anywhere, because the set
of smooth words is closed under translation. -/
def Half (w : ℕ → Bool) : Prop := ∃ y : ℤ → Bool, FC.InX y ∧ ∀ i : ℕ, w i = y i

/-- `v` consists of runs of lengths `w 0, w 1, …` with alternating letters. The first letter of
`v` is free. -/
def Runs (w v : ℕ → Bool) : Prop :=
  ∀ a i, i < Kol.val (w a) → v (sm w a + i) = (v 0 ^^ a.bodd)

/-- **An aligned tower.** -/
structure Tow where
  /-- The letter of row `j` at place `m`. -/
  x : ℕ → ℕ → Bool
  half : Half (x 0)
  runs : ∀ j, Runs (x j) (x (j+1))

lemma sm_zero (w : ℕ → Bool) : sm w 0 = 0 := by simp [sm]

lemma sm_succ (w : ℕ → Bool) (m : ℕ) : sm w (m+1) = sm w m + Kol.val (w m) := by
  simp [sm, sum_range_succ]

lemma val_ge (b : Bool) : 1 ≤ Kol.val b := by cases b <;> simp [Kol.val]
lemma val_le (b : Bool) : Kol.val b ≤ 2 := by cases b <;> simp [Kol.val]

lemma sm_strictMono (w : ℕ → Bool) : StrictMono (sm w) := strictMono_nat_of_lt_succ fun n => by
  rw [sm_succ]; have := val_ge (w n); omega

lemma sm_add (w : ℕ → Bool) (a t : ℕ) :
    sm w (a+t) = sm w a + ∑ i ∈ range t, Kol.val (w (a+i)) := by
  rw [sm, sum_range_add]; rfl

lemma sm_bounds (w : ℕ → Bool) {a b : ℕ} (h : a ≤ b) :
    b - a + sm w a ≤ sm w b ∧ sm w b ≤ sm w a + 2*(b-a) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  induction t with
  | zero => simp
  | succ t ih =>
    have := ih (by omega); have h1 := val_ge (w (a+t)); have h2 := val_le (w (a+t))
    rw [← add_assoc, sm_succ]; omega

/-- **(R2)** for one place: `2σ(m) = 3m + h(m)`. -/
lemma two_sm (w : ℕ → Bool) (m : ℕ) : 2*(sm w m : ℤ) = 3*m + RG.ht w m := by
  induction m with
  | zero => simp [sm, RG.ht]
  | succ m ih =>
    rw [sm_succ, RG.ht_succ]; push_cast
    cases w m <;> simp [Kol.val, RG.sgn] <;> omega

lemma exists_place (w : ℕ → Bool) (i : ℕ) : ∃ a, sm w a ≤ i ∧ i < sm w (a+1) := by
  have h : ∃ b, i < sm w b := ⟨i+1, lt_of_lt_of_le (Nat.lt_succ_self i) (sm_strictMono w).le_apply⟩
  have h0 : Nat.find h ≠ 0 := fun h0 => by
    have := Nat.find_spec h; rw [h0, sm_zero] at this; omega
  refine ⟨Nat.find h - 1, ?_, ?_⟩
  · have := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega); omega
  · rw [Nat.sub_add_cancel (by omega)]; exact Nat.find_spec h

lemma Runs.at {w v : ℕ → Bool} (h : Runs w v) {a i : ℕ} (h1 : sm w a ≤ i) (h2 : i < sm w (a+1)) :
    v i = (v 0 ^^ a.bodd) := by
  rw [sm_succ] at h2
  have := h a (i - sm w a) (by omega)
  rwa [Nat.add_sub_cancel' h1] at this

/-! ### No three equal letters, growth -/

/-- Among three consecutive letters both letters occur. -/
def NoT (w : ℕ → Bool) : Prop := ∀ i b, w i = b ∨ w (i+1) = b ∨ w (i+2) = b

lemma Half.noT {w : ℕ → Bool} (h : Half w) : NoT w := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨z, R, -, hz⟩ := hy.up
  intro i b
  have := hz.noT i
  have e1 : y ((i:ℤ)+1) = w (i+1) := by rw [e]; push_cast; rfl
  have e2 : y ((i:ℤ)+2) = w (i+2) := by rw [e]; push_cast; rfl
  rw [e1, e2, ← e] at this
  revert this; cases w i <;> cases w (i+1) <;> cases w (i+2) <;> cases b <;> simp

lemma count_ge {w : ℕ → Bool} (h : NoT w) (b : Bool) (a : ℕ) : ∀ t,
    t ≤ 3 * ∑ i ∈ range t, (if w (a+i) = b then 1 else 0) + 2 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.lt_or_ge t 3 with h3 | h3
    · omega
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' h3
      have := ih s (by omega)
      rw [sum_range_succ, sum_range_succ, sum_range_succ]
      have h1 : 1 ≤ (if w (a+s) = b then 1 else 0) + (if w (a+(s+1)) = b then 1 else 0)
          + (if w (a+(s+2)) = b then 1 else 0) := by
        rcases h (a+s) b with g | g | g
        · rw [ite_eq_left g]; omega
        · rw [show a+(s+1) = a+s+1 by ring, ite_eq_left g]; omega
        · rw [show a+(s+2) = a+s+2 by ring, ite_eq_left g]; omega
      omega

/-- **(R3)**: `t` consecutive letters have sum at least `(4t-2)/3` and at most `(5t+2)/3`. -/
lemma sm_growth {w : ℕ → Bool} (h : NoT w) {a b : ℕ} (hab : a ≤ b) :
    4*(b-a) ≤ 3*(sm w b - sm w a) + 2 ∧ 3*(sm w b - sm w a) ≤ 5*(b-a) + 2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
  have e1 : ∑ i ∈ range t, Kol.val (w (a+i)) =
      t + ∑ i ∈ range t, (if w (a+i) = true then 1 else 0) := by
    clear hab
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, sum_range_succ, ih]
      cases w (a+t) <;> simp [Kol.val] <;> omega
  have e2 : (∑ i ∈ range t, (if w (a+i) = true then 1 else 0)) +
      ∑ i ∈ range t, (if w (a+i) = false then 1 else 0) = t := by
    clear hab e1
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, sum_range_succ]
      have : (if w (a+t) = true then 1 else 0) + (if w (a+t) = false then 1 else 0) = 1 := by
        cases w (a+t) <;> simp
      omega
  have h1 := count_ge h true a t
  have h2 := count_ge h false a t
  rw [sm_add, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, e1]
  omega

/-! ### Every row is the right half of a smooth word -/

lemma PZ_eq {w : ℕ → Bool} {y : ℤ → Bool} (h : ∀ i : ℕ, w i = y i) (a : ℕ) :
    FC.PZ y a = sm w a := by
  induction a with
  | zero => simp [sm_zero]
  | succ a ih => rw [sm_succ]; push_cast; rw [FC.PZ_succ, ih, h a]

theorem Half.runs {w v : ℕ → Bool} (h : Half w) (r : Runs w v) : Half v := by
  obtain ⟨y, hy, e⟩ := h
  have E := (FC.expZ_Ex (v 0) y).translate (-1)
  refine ⟨_, hy.down E, fun i => ?_⟩
  obtain ⟨a, h1, h2⟩ := exists_place w i
  have g1 := PZ_eq e a
  have g2 := PZ_eq e (a+1)
  have := E.col (a := a) (i := i) (by omega)
    (by push_cast at g2; omega)
  rw [this, r.at h1 h2]
  simp only [FC.PZ_zero, zero_sub, sub_self, add_zero]
  rw [FC.Ex_neg_one, Int.bodd_coe]

theorem Tow.half_all (T : Tow) (j : ℕ) : Half (T.x j) := by
  induction j with
  | zero => exact T.half
  | succ j ih => exact ih.runs (T.runs j)

lemma Tow.noT (T : Tow) (j : ℕ) : NoT (T.x j) := (T.half_all j).noT

/-- The tower that begins at row `n`. -/
def Tow.up (T : Tow) (n : ℕ) : Tow where
  x j := T.x (n+j)
  half := T.half_all n
  runs j := T.runs (n+j)

/-! ### (R1): expansion -/

/-- **(R1)**: equal words with equal heights at their left ends give equal expanded words. -/
lemma Runs.agree' {w v : ℕ → Bool} (h : Runs w v) {a a' n : ℕ} (hg : RG.Agree w a a' n)
    (hh : a.bodd = a'.bodd) :
    sm w (a'+n) - sm w a' = sm w (a+n) - sm w a ∧
      RG.Agree v (sm w a) (sm w a') (sm w (a+n) - sm w a) := by
  have hlen : ∀ t ≤ n, sm w (a'+t) - sm w a' = sm w (a+t) - sm w a := by
    intro t ht
    rw [sm_add, sm_add, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    exact sum_congr rfl fun i hi => by rw [hg i (by have := mem_range.1 hi; omega)]
  refine ⟨hlen n le_rfl, fun i hi => ?_⟩
  obtain ⟨c, h1, h2⟩ := exists_place w (sm w a + i)
  have m := (sm_strictMono w)
  have c1 : a ≤ c := by have := m.lt_iff_lt.1 (show sm w a < sm w (c+1) by omega); omega
  have c2 : c < a+n := m.lt_iff_lt.1 (show sm w c < sm w (a+n) by omega)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le c1
  have l1 := hlen t (by omega)
  have l2 := hlen (t+1) (by omega)
  have u1 := m.monotone (show a ≤ a+t by omega)
  have u2 := m.monotone (show a' ≤ a'+t by omega)
  have u3 := m.monotone (show a ≤ a+(t+1) by omega)
  have u4 := m.monotone (show a' ≤ a'+(t+1) by omega)
  rw [add_assoc a t 1] at h2
  have q1 := h.at (a := a+t) h1 (by rw [add_assoc]; exact h2)
  have q2 := h.at (a := a'+t) (i := sm w a' + i) (by omega) (by rw [add_assoc a' t 1]; omega)
  rw [q1, q2]
  simp [Nat.bodd_add, hh]

lemma Runs.agree {w v : ℕ → Bool} (h : Runs w v) {a a' n : ℕ} (hg : RG.Agree w a a' n)
    (hh : RG.ht w a = RG.ht w a') :
    sm w (a'+n) - sm w a' = sm w (a+n) - sm w a ∧
      RG.Agree v (sm w a) (sm w a') (sm w (a+n) - sm w a) := by
  have p1 := RG.ht_parity w a
  have p2 := RG.ht_parity w a'
  exact h.agree' hg (RG.bodd_of_mod (by omega))

/-! ### The maps from row `0` to row `j` -/

/-- `F_j`: a place of row `0` goes to the place of row `j` where its expansion begins. -/
def Tow.F (T : Tow) : ℕ → ℕ → ℕ
  | 0, m => m
  | j+1, m => sm (T.x j) (T.F j m)

lemma Tow.F_strictMono (T : Tow) (j : ℕ) : StrictMono (T.F j) := by
  induction j with
  | zero => exact strictMono_id
  | succ j ih => exact (sm_strictMono _).comp ih

lemma Tow.F_zero (T : Tow) (j : ℕ) : T.F j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [Tow.F, ih, sm_zero]

lemma Tow.F_bounds (T : Tow) (j : ℕ) {a b : ℕ} (h : a ≤ b) :
    b - a + T.F j a ≤ T.F j b ∧ T.F j b ≤ T.F j a + 2^j*(b-a) := by
  induction j with
  | zero => simp only [Tow.F, pow_zero, one_mul]; omega
  | succ j ih =>
    have := sm_bounds (T.x j) ((T.F_strictMono j).monotone h)
    simp only [Tow.F]
    have e : 2^(j+1)*(b-a) = 2*(2^j*(b-a)) := by ring
    omega

lemma Tow.F_up (T : Tow) (k j m : ℕ) : (T.up k).F j (T.F k m) = T.F (k+j) m := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← add_assoc]; simp only [Tow.F]; rw [ih]; rfl

/-! ### (R4): the number of words -/

section tower
variable {N : ℕ} (t : FC.Tower N)

lemma tw_sm {n : ℕ} (hn : n < N) (a : ℕ) : t.Q n a = sm (t.w (n+1)) a := by
  induction a with
  | zero => rw [t.zero n hn, sm_zero]
  | succ a ih => rw [t.succ n hn, sm_succ, ih]

lemma tw_runs {n : ℕ} (hn : n < N) : Runs (t.w (n+1)) (t.w n) := fun a i hi => by
  rw [← tw_sm t hn]; exact t.run n hn a i hi

lemma runs_noT {w v : ℕ → Bool} (h : Runs w v) : NoT v := by
  intro i b
  obtain ⟨a, h1, h2⟩ := exists_place w i
  have e1 := sm_succ w a
  have e2 := sm_succ w (a+1)
  have v1 := val_le (w a)
  have v2 := val_ge (w (a+1))
  have p := h.at h1 h2
  rcases Nat.lt_or_ge (i+1) (sm w (a+1)) with g | g
  · have q := h.at (a := a+1) (i := i+2) (by omega) (by omega)
    rw [Nat.bodd_succ] at q
    rw [p, q]; cases v 0 <;> cases a.bodd <;> cases b <;> simp
  · have q := h.at (a := a+1) (i := i+1) (by omega) (by omega)
    rw [Nat.bodd_succ] at q
    rw [p, q]; cases v 0 <;> cases a.bodd <;> cases b <;> simp

/-- From level `n` down to level `0` of a finite tower. -/
def tG (t : FC.Tower N) : ℕ → ℕ → ℕ
  | 0, a => a
  | n+1, a => tG t n (sm (t.w (n+1)) a)

/-- Parities of the places met on the way down from place `a` of level `n`. -/
def tp (t : FC.Tower N) : (n : ℕ) → ℕ → Fin n → Bool
  | 0, _ => Fin.elim0
  | n+1, a => Fin.cons a.bodd (tp t n (sm (t.w (n+1)) a))

lemma tG_mono (n : ℕ) : StrictMono (tG t n) := by
  induction n with
  | zero => exact strictMono_id
  | succ n ih => exact ih.comp (sm_strictMono _)

lemma tG_le (n : ℕ) {a b : ℕ} (h : a ≤ b) : tG t n b ≤ tG t n a + 2^n*(b-a) := by
  induction n generalizing a b with
  | zero => simp only [tG, pow_zero, one_mul]; omega
  | succ n ih =>
    have h1 := sm_bounds (t.w (n+1)) h
    have h2 := ih (show sm (t.w (n+1)) a ≤ sm (t.w (n+1)) b by omega)
    simp only [tG]
    have : 2^n*(sm (t.w (n+1)) b - sm (t.w (n+1)) a) ≤ 2^n*(2*(b-a)) := by gcongr; omega
    have e : 2^(n+1)*(b-a) = 2^n*(2*(b-a)) := by ring
    omega

lemma tG_growth (n : ℕ) (hn : n < N) {a b : ℕ} (h : a ≤ b) :
    (4:ℤ)^n*((b:ℤ)-a-2) ≤ 3^n*((tG t n b : ℤ)-tG t n a-2) := by
  induction n generalizing a b with
  | zero => simp [tG]
  | succ n ih =>
    have h1 := (sm_growth (runs_noT (tw_runs t hn)) h).1
    have h0 := (sm_strictMono (t.w (n+1))).monotone h
    have h2 := ih (by omega) h0
    simp only [tG]
    have h3 : (4:ℤ)*((b:ℤ)-a-2) ≤ 3*((sm (t.w (n+1)) b:ℤ)-sm (t.w (n+1)) a-2) := by omega
    calc (4:ℤ)^(n+1)*((b:ℤ)-a-2) = 4^n*(4*((b:ℤ)-a-2)) := by ring
      _ ≤ 4^n*(3*((sm (t.w (n+1)) b:ℤ)-sm (t.w (n+1)) a-2)) := by gcongr
      _ = 3*(4^n*((sm (t.w (n+1)) b:ℤ)-sm (t.w (n+1)) a-2)) := by ring
      _ ≤ 3*(3^n*((tG t n (sm (t.w (n+1)) b) : ℤ)-tG t n (sm (t.w (n+1)) a)-2)) := by gcongr
      _ = _ := by ring

lemma tG_place (n i : ℕ) : ∃ a, tG t n a ≤ i ∧ i < tG t n (a+1) := by
  have h : ∃ b, i < tG t n b :=
    ⟨i+1, lt_of_lt_of_le (Nat.lt_succ_self i) (tG_mono t n).le_apply⟩
  have hz : tG t n 0 = 0 := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih => simp [tG, sm_zero, ih]
  have h0 : Nat.find h ≠ 0 := fun h0 => by
    have := Nat.find_spec h; rw [h0, hz] at this; omega
  refine ⟨Nat.find h - 1, ?_, ?_⟩
  · have := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega); omega
  · rw [Nat.sub_add_cancel (by omega)]; exact Nat.find_spec h

lemma tG_agree (n : ℕ) (hn : n ≤ N) {a a' m : ℕ} (hg : RG.Agree (t.w n) a a' m)
    (hp : tp t n a = tp t n a') :
    tG t n (a'+m) - tG t n a' = tG t n (a+m) - tG t n a ∧
      RG.Agree (t.w 0) (tG t n a) (tG t n a') (tG t n (a+m) - tG t n a) := by
  induction n generalizing a a' m with
  | zero => simp only [tG]; exact ⟨by omega, by rw [Nat.add_sub_cancel_left]; exact hg⟩
  | succ n ih =>
    simp only [tp] at hp
    obtain ⟨p1, p2⟩ := Fin.cons_inj.1 hp
    obtain ⟨g1, g2⟩ := (tw_runs t (show n < N by omega)).agree' hg p1
    have h1 := (sm_strictMono (t.w (n+1))).monotone (show a ≤ a+m by omega)
    have h2 := (sm_strictMono (t.w (n+1))).monotone (show a' ≤ a'+m by omega)
    have := ih (by omega) g2 p2
    rw [Nat.add_sub_cancel' h1, ← g1, Nat.add_sub_cancel' h2] at this
    exact this

lemma card_image_le_code {α β γ : Type*} [DecidableEq β] [Fintype γ] (s : Finset α)
    (f : α → β) (c : α → γ) (h : ∀ x ∈ s, ∀ y ∈ s, c x = c y → f x = f y) :
    (s.image f).card ≤ Fintype.card γ := by
  classical
  have e : ∀ b ∈ s.image f, ∃ x ∈ s, f x = b := fun b hb => by simpa using hb
  choose r r1 r2 using e
  rw [← card_univ, ← card_attach]
  refine card_le_card_of_injOn (fun b => c (r b.1 b.2)) (fun _ _ => mem_univ _)
    fun b _ b' _ g => Subtype.ext ?_
  rw [← r2 b.1 b.2, ← r2 b'.1 b'.2, h _ (r1 _ _) _ (r1 _ _) g]

end tower

/-- The word of length `ℓ` of `w` at place `m`. -/
def wd (w : ℕ → Bool) (ℓ m : ℕ) : Fin ℓ → Bool := fun i => w (m+i)

/-- **(R4)**: a right half of a smooth word has at most `64ℓ⁵` words of length `ℓ`. -/
theorem Half.count {w : ℕ → Bool} (h : Half w) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (S : Finset ℕ) :
    (S.image (wd w ℓ)).card ≤ 64*ℓ^5 := by
  obtain ⟨y, hy, e⟩ := h
  set s := Nat.find (exists_scale ℓ) with hsd
  have hs : ℓ*3^s ≤ 4^s := Nat.find_spec (exists_scale ℓ)
  obtain ⟨t, o, ho, ht⟩ := FC.exists_tower hy (s+1) 0
  have hw : ∀ m, w m = t.w 0 (m+(-o).toNat) := fun m => by
    rw [ht, e]; congr 1; push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
  choose a a1 a2 using fun m => tG_place t s (m+(-o).toNat)
  have hoff : ∀ m, m+(-o).toNat - tG t s (a m) < 2^s := fun m => by
    have := tG_le t s (show a m ≤ a m+1 by omega)
    have := a1 m; have := a2 m
    rw [Nat.add_sub_cancel_left, mul_one] at *; omega
  have hfar : ∀ m, m+(-o).toNat + ℓ ≤ tG t s (a m+4) := fun m => by
    have hg := tG_growth t s (by omega) (show a m+1 ≤ a m+4 by omega)
    have e' : ((a m + 4 : ℕ) : ℤ) - ((a m + 1 : ℕ) : ℤ) - 2 = 1 := by push_cast; ring
    rw [e', mul_one] at hg
    have hs' : (ℓ : ℤ) * 3 ^ s ≤ 4 ^ s := by exact_mod_cast hs
    have h3 : (0 : ℤ) < 3 ^ s := by positivity
    have : (ℓ : ℤ) ≤ (tG t s (a m+4) : ℤ) - tG t s (a m+1) - 2 := by
      by_contra hc; push Not at hc; nlinarith
    have := a2 m
    omega
  refine (card_image_le_code S (wd w ℓ) (fun m => ((fun i : Fin 4 => t.w s (a m+i)), tp t s (a m),
    (⟨_, hoff m⟩ : Fin (2^s)))) ?_).trans ?_
  · intro m _ m' _ g
    simp only [Prod.mk.injEq, Fin.mk.injEq] at g
    obtain ⟨g1, g2, g3⟩ := g
    have hag : RG.Agree (t.w s) (a m) (a m') 4 := fun i hi => (congrFun g1 ⟨i, hi⟩)
    obtain ⟨-, q⟩ := tG_agree t s (by omega) hag g2
    funext i
    have h1 := a1 m; have h2 := a1 m'; have h3 := hfar m; have h4 := i.2
    have := q (m+(-o).toNat - tG t s (a m) + i) (by omega)
    simp only [wd]
    rw [hw, hw, show m+(i:ℕ)+(-o).toNat = tG t s (a m) + (m+(-o).toNat - tG t s (a m) + i) by omega,
      show m'+(i:ℕ)+(-o).toNat = tG t s (a m') + (m+(-o).toNat - tG t s (a m) + i) by omega]
    exact this
  · calc _ = 16*4^s := by
          simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
          rw [← mul_pow]; norm_num
      _ ≤ _ := scale_bound ℓ hℓ

end Mq
end Kol
