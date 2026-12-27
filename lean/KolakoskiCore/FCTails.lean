/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FCSmooth

/-!
# Finite changes: bi-infinite words, cuts and the update rule (NOTE.md §2)

* `Ex c y`: the run expansion of a two-sided word `y`, normalised so that run `0` starts at site
  `-1` and has the letter `1 + c`; its run starts are `PZ y a - 1` (`expZ_Ex`).
* `ExpZ.refl`: reflection, so that left tails are handled by the right-tail lemmas.
* `no_right_period`, `no_left_period`: **no word of X has an ultimately periodic tail**.
* `BA x y a b`: a left-normalised bi-asymptotic pair with its two cuts.
* `BA.enc`, `BA.dec`: the update rule (1) in both directions.
-/

namespace Kol
namespace FC

/-! ### Basic facts on run expansions -/

lemma bodd_sub' (a b : ℤ) : (a - b).bodd = xor a.bodd b.bodd := by
  rw [sub_eq_add_neg, Int.bodd_add, Int.bodd_neg]

namespace ExpZ

variable {x y : ℤ → Bool} {R : ℤ → ℤ}

lemma lt_succ (h : ExpZ x y R) (a : ℤ) : R a < R (a + 1) := by
  have := h.succ a
  have : (1 : ℤ) ≤ val (y a) := by exact_mod_cast val_pos (y a)
  omega

lemma strictMono (h : ExpZ x y R) : StrictMono R := strictMono_int_of_lt_succ h.lt_succ

lemma exists_run (h : ExpZ x y R) (i : ℤ) : ∃ a, R a ≤ i ∧ i < R (a + 1) := by
  obtain ⟨a, ha, hm⟩ := Int.exists_greatest_of_bdd (P := fun a => R a ≤ i)
    ⟨max 0 (i - R 0), fun z hz => by
      by_contra hc
      have := h.mono (b := 0) (c := z) (by omega)
      omega⟩
    ⟨min 0 (i - R 0), by have := h.mono (b := min 0 (i - R 0)) (c := 0) (by omega); omega⟩
  refine ⟨a, ha, ?_⟩
  by_contra hc
  have := hm (a + 1) (by omega)
  omega

lemma col (h : ExpZ x y R) {a i : ℤ} (h1 : R a ≤ i) (h2 : i < R (a + 1)) :
    x i = xor (x (R 0)) a.bodd := by
  have := h.run a (i - R a).toNat (by have := h.succ a; omega)
  rwa [Int.toNat_of_nonneg (by omega), show R a + (i - R a) = i by ring] at this

lemma col_start (h : ExpZ x y R) (a : ℤ) : x (R a) = xor (x (R 0)) a.bodd :=
  h.col le_rfl (h.lt_succ a)

lemma col_last (h : ExpZ x y R) (a : ℤ) : x (R a - 1) = !x (R a) := by
  have h1 := h.lt_succ (a - 1)
  rw [sub_add_cancel] at h1
  rw [h.col (a := a - 1) (i := R a - 1) (by omega) (by rw [sub_add_cancel]; omega),
    h.col_start a, bodd_sub']
  cases x (R 0) <;> cases a.bodd <;> rfl

/-- A run start is a site whose letter differs from the previous one. -/
lemma bd_iff (h : ExpZ x y R) (i : ℤ) : (∃ a, R a = i) ↔ x (i - 1) ≠ x i := by
  constructor
  · rintro ⟨a, rfl⟩; rw [h.col_last]; cases x (R a) <;> simp
  · intro hne
    obtain ⟨a, h1, h2⟩ := h.exists_run i
    refine ⟨a, ?_⟩
    by_contra hc
    exact hne (by rw [h.col (a := a) (i := i - 1) (by omega) (by omega), h.col h1 h2])

/-- The length of run `a` is read off the first two sites from its start. -/
lemma val_start (h : ExpZ x y R) (a : ℤ) : y a = (x (R a) == x (R a + 1)) := by
  have hs := h.succ a
  cases hy : y a
  · rw [hy] at hs
    have : R (a + 1) = R a + 1 := by simpa [val] using hs
    have e := h.col_last (a + 1)
    rw [this, add_sub_cancel_right] at e
    rw [e]; cases x (R a + 1) <;> rfl
  · rw [hy] at hs
    have : R (a + 1) = R a + 2 := by simpa [val] using hs
    rw [h.col (a := a) (i := R a + 1) (by omega) (by omega), h.col_start a]; simp

/-- Relative colours. -/
lemma col_rel (h : ExpZ x y R) (a : ℤ) (s : ℕ) {i : ℤ} (h1 : R (a + s) ≤ i)
    (h2 : i < R (a + s + 1)) : x i = xor (x (R a)) s.bodd := by
  rw [h.col h1 h2, h.col_start a, Int.bodd_add, Int.bodd_coe]
  cases x (R 0) <;> cases a.bodd <;> cases s.bodd <;> rfl

/-- No three equal consecutive letters. -/
lemma noT (h : ExpZ x y R) (i : ℤ) (h1 : x i = x (i + 1)) : x (i + 2) ≠ x (i + 1) := by
  intro h2
  have n1 : ¬ ∃ a, R a = i + 1 := by rw [h.bd_iff, add_sub_cancel_right]; simpa using h1
  have n2 : ¬ ∃ a, R a = i + 2 := by
    rw [h.bd_iff, show i + 2 - 1 = i + 1 by ring]; simpa using h2.symm
  obtain ⟨a, ha, hb⟩ := h.exists_run i
  have hs := h.succ a
  have hv : (val (y a) : ℤ) ≤ 2 := by exact_mod_cast val_le' (y a)
  rcases (show R (a + 1) = i + 1 ∨ R (a + 1) = i + 2 by omega) with e | e
  · exact n1 ⟨_, e⟩
  · exact n2 ⟨_, e⟩

/-- Changing the origin of the upper word. -/
lemma reindex (h : ExpZ x y R) (j : ℤ) :
    ExpZ x (fun i => y (j + i)) (fun i => R (j + i)) where
  succ a := by rw [← add_assoc]; exact h.succ _
  run a i hi := by
    rw [h.run (j + a) i hi]
    show _ = xor (x (R (j + 0))) _
    rw [add_zero, h.col_start j, Int.bodd_add]
    cases x (R 0) <;> cases a.bodd <;> cases j.bodd <;> rfl

/-- Translating the lower word. -/
lemma translate (h : ExpZ x y R) (j : ℤ) :
    ExpZ (fun i => x (j + i)) y (fun i => R i - j) where
  succ a := by rw [h.succ a]; ring
  run a i hi := by
    have := h.run a i hi
    simp only [show j + (R a - j + i) = R a + i by ring, show j + (R 0 - j) = R 0 by ring]
    exact this

end ExpZ

/-! ### Reflection -/

/-- Reflection of a two-sided word about the cut before site `0`. -/
def rfl' (x : ℤ → Bool) : ℤ → Bool := fun i => x (-1 - i)

lemma rfl'_rfl' (x : ℤ → Bool) : rfl' (rfl' x) = x := by
  funext i; simp [rfl', show -1 - (-1 - i) = i by ring]

lemma ExpZ.refl {x y : ℤ → Bool} {R : ℤ → ℤ} (h : ExpZ x y R) :
    ExpZ (rfl' x) (rfl' y) (fun a => -R (-a)) where
  succ a := by
    have := h.succ (-a - 1)
    rw [sub_add_cancel] at this
    simp only [rfl', show -(a + 1) = -a - 1 by ring, show -1 - a = -a - 1 by ring]
    omega
  run a i hi := by
    have hs := h.succ (-a - 1)
    rw [sub_add_cancel] at hs
    have hi' : i < val (y (-a - 1)) := by simpa [rfl', show -1 - a = -a - 1 by ring] using hi
    show x (-1 - (-R (-a) + i)) = xor (x (-1 - -R (-0))) _
    rw [h.col (a := -a - 1) (by omega) (by rw [sub_add_cancel]; omega),
      show -1 - -R (-0) = R 0 - 1 by simp; ring, h.col_last 0, bodd_sub', Int.bodd_neg]
    cases x (R 0) <;> cases a.bodd <;> rfl

lemma InX.refl {x : ℤ → Bool} (h : InX x) : InX (rfl' x) := by
  obtain ⟨T, R, h0, hT⟩ := h
  exact ⟨fun n => rfl' (T n), fun n a => -R n (-a), by simp [h0], fun n => (hT n).refl⟩

lemma InX.translate {x : ℤ → Bool} (h : InX x) (j : ℤ) : InX fun i => x (j + i) := by
  obtain ⟨T, R, h0, hT⟩ := h
  refine ⟨fun n => match n with | 0 => fun i => x (j + i) | n + 1 => T (n + 1),
    fun n => match n with | 0 => fun i => R 0 i - j | n + 1 => R (n + 1), rfl, ?_⟩
  rintro (_ | n)
  · have := (hT 0).translate j; rw [h0] at this; exact this
  · exact hT (n + 1)

/-- One step up the tower: an `x ∈ X` is the expansion of some `y ∈ X`. -/
lemma InX.up {x : ℤ → Bool} (h : InX x) : ∃ y R, InX y ∧ ExpZ x y R := by
  obtain ⟨T, R, h0, hT⟩ := h
  exact ⟨T 1, R 0, ⟨fun n => T (n + 1), fun n => R (n + 1), rfl, fun n => hT (n + 1)⟩,
    h0 ▸ hT 0⟩

lemma InX.down {x y : ℤ → Bool} {R : ℤ → ℤ} (h : InX y) (e : ExpZ x y R) : InX x := by
  obtain ⟨T, S, h0, hT⟩ := h
  refine ⟨fun n => match n with | 0 => x | n + 1 => T n,
    fun n => match n with | 0 => R | n + 1 => S n, rfl, ?_⟩
  rintro (_ | n)
  · show ExpZ x (T 0) R; rw [h0]; exact e
  · exact hT n

/-! ### No periodic tails -/

/-- **No periodic tails**, right-hand version (NOTE.md §2): no word of X satisfies
`x (i + q) = x i` for all `i ≥ N`, for any `q ≥ 1`. -/
theorem no_right_period (q : ℕ) : ∀ {x : ℤ → Bool}, InX x → 1 ≤ q → ∀ N : ℤ,
    ¬ ∀ i, N ≤ i → x (i + q) = x i := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro x hx hq N hper
  obtain ⟨y, R, hy, e⟩ := hx.up
  obtain ⟨z, S, -, e'⟩ := hy.up
  -- a run start beyond `N`
  obtain ⟨a0, ha0⟩ : ∃ a0, N + 1 ≤ R a0 := by
    refine ⟨max 0 (N + 1 - R 0), ?_⟩
    have := e.mono (b := 0) (c := max 0 (N + 1 - R 0)) (by omega)
    omega
  have hbd : ∀ a, a0 ≤ a → ∃ b, R b = R a + q := by
    intro a ha
    have hm := e.strictMono.monotone ha
    rw [e.bd_iff, show R a + q - 1 = R a - 1 + q by ring, hper _ (by omega), hper _ (by omega)]
    exact (e.bd_iff _).1 ⟨a, rfl⟩
  obtain ⟨b0, hb0⟩ := hbd a0 le_rfl
  have hlt : a0 < b0 := e.strictMono.lt_iff_lt.1 (by omega)
  have hyper : ∀ s : ℕ, R (b0 + s) = R (a0 + s) + q ∧ y (b0 + s) = y (a0 + s) := by
    have hv : ∀ s : ℕ, R (b0 + s) = R (a0 + s) + q → y (b0 + s) = y (a0 + s) := by
      intro s hs
      have hm := e.strictMono.monotone (show a0 ≤ a0 + s by omega)
      rw [e.val_start, e.val_start, hs, hper _ (by omega),
        show R (a0 + s) + q + 1 = R (a0 + s) + 1 + q by ring, hper _ (by omega)]
    intro s
    induction s with
    | zero => have : R (b0 + (0 : ℕ)) = R (a0 + (0 : ℕ)) + q := by simpa using hb0
              exact ⟨this, hv 0 this⟩
    | succ s ihs =>
      have : R (b0 + (s + 1 : ℕ)) = R (a0 + (s + 1 : ℕ)) + q := by
        push_cast
        rw [← add_assoc, ← add_assoc, e.succ, e.succ, ihs.1, ihs.2]; ring
      exact ⟨this, hv _ this⟩
  have hgrow := e.mono hlt.le
  rcases lt_or_eq_of_le (show b0 - a0 ≤ q by omega) with hlt' | heq
  · refine ih (b0 - a0).toNat (by omega) hy (by omega) a0 fun i hi => ?_
    have := (hyper (i - a0).toNat).2
    rw [Int.toNat_of_nonneg (by omega)] at this
    rw [Int.toNat_of_nonneg (by omega), show i + (b0 - a0) = b0 + (i - a0) by ring, this]
    congr 1; ring
  · -- all runs in one period have length one, so `y` is eventually constant
    have hone : ∀ s : ℕ, a0 + s < b0 → y (a0 + s) = false := by
      intro s hs
      have h1 := e.mono (show a0 ≤ a0 + s by omega)
      have h2 := e.mono (show a0 + s + 1 ≤ b0 by omega)
      have h3 := e.succ (a0 + s)
      cases hc : y (a0 + s) with
      | false => rfl
      | true => rw [hc] at h3; simp only [val] at h3; norm_num at h3; omega
    have hall : ∀ s : ℕ, y (a0 + s) = false := by
      intro s
      induction s using Nat.strong_induction_on with
      | _ s ihs =>
        rcases lt_or_ge (a0 + s) b0 with h | h
        · exact hone s h
        · have := (hyper (s - q)).2
          rw [show b0 + ((s - q : ℕ) : ℤ) = a0 + s by omega, ihs (s - q) (by omega)] at this
          exact this
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
    push_cast at h0 h1 h2
    exact e'.noT (a0 + 0) (by rw [h0, show a0 + 0 + 1 = a0 + 1 by ring, h1])
      (by rw [show a0 + 0 + 2 = a0 + 2 by ring, show a0 + 0 + 1 = a0 + 1 by ring, h1, h2])

/-- **No periodic tails**, left-hand version. -/
theorem no_left_period {x : ℤ → Bool} (hx : InX x) (q : ℕ) (hq : 1 ≤ q) (N : ℤ) :
    ¬ ∀ i, i ≤ N → x (i - q) = x i := by
  intro h
  refine no_right_period q hx.refl hq (-1 - N) fun i hi => ?_
  simp only [rfl']
  rw [show -1 - (i + q) = -1 - i - q by ring]; exact h _ (by omega)

/-- The alignment of two agreeing right tails is unique. -/
lemma right_align_unique {x y : ℤ → Bool} (hy : InX y) {a b a' b' : ℤ}
    (h : ∀ t : ℕ, x (a + t) = y (b + t)) (h' : ∀ t : ℕ, x (a' + t) = y (b' + t)) :
    a - b = a' - b' := by
  have key : ∀ {a b a' b' : ℤ}, (∀ t : ℕ, x (a + t) = y (b + t)) →
      (∀ t : ℕ, x (a' + t) = y (b' + t)) → ¬ a - b < a' - b' := by
    intro a b a' b' h h' hlt
    refine no_right_period ((a' - b') - (a - b)).toNat hy (by omega)
      (max b' (a - a' + b')) fun i hi => ?_
    have e1 := h (i + (a' - b') - a).toNat
    have e2 := h' (i - b').toNat
    rw [Int.toNat_of_nonneg (by omega)] at e1 e2 ⊢
    rw [show b' + (i - b') = i by ring, show a' + (i - b') = i + (a' - b') by ring] at e2
    rw [show a + (i + (a' - b') - a) = i + (a' - b') by ring] at e1
    rw [← e2, e1]; congr 1; ring
  have h1 := key h h'; have h2 := key h' h
  omega

/-- The alignment of two agreeing left tails is unique. -/
lemma left_align_unique {x y : ℤ → Bool} (hy : InX y) {a b a' b' : ℤ}
    (h : ∀ t : ℕ, x (a - t) = y (b - t)) (h' : ∀ t : ℕ, x (a' - t) = y (b' - t)) :
    a - b = a' - b' := by
  have := right_align_unique (x := rfl' x) hy.refl (a := -1 - a) (b := -1 - b) (a' := -1 - a')
    (b' := -1 - b') (fun t => by simp only [rfl']; convert h t using 2 <;> ring)
    (fun t => by simp only [rfl']; convert h' t using 2 <;> ring)
  omega

/-! ### Transfer of agreement between levels -/

section transfer

variable {x1 x2 y1 y2 : ℤ → Bool} {R1 R2 : ℤ → ℤ}

/-- Decoding a common right tail that starts at run starts. -/
lemma right_dec (h1 : ExpZ x1 y1 R1) (h2 : ExpZ x2 y2 R2) {a b : ℤ}
    (h : ∀ t : ℕ, x1 (R1 a + t) = x2 (R2 b + t)) (t : ℕ) : y1 (a + t) = y2 (b + t) := by
  have hv : ∀ t : ℕ, R1 (a + t) - R1 a = R2 (b + t) - R2 b → y1 (a + t) = y2 (b + t) := by
    intro t ht
    have g1 := h1.add_le a t
    have e := h (R1 (a + t) - R1 a).toNat
    have e' := h ((R1 (a + t) - R1 a).toNat + 1)
    push_cast at e e'
    rw [Int.toNat_of_nonneg (by omega)] at e e'
    rw [show R1 a + (R1 (a + t) - R1 a) = R1 (a + t) by ring, ht,
      show R2 b + (R2 (b + t) - R2 b) = R2 (b + t) by ring] at e
    rw [show R1 a + (R1 (a + t) - R1 a + 1) = R1 (a + t) + 1 by ring, ht,
      show R2 b + (R2 (b + t) - R2 b + 1) = R2 (b + t) + 1 by ring] at e'
    rw [h1.val_start, h2.val_start, e, e']
  refine hv t ?_
  induction t with
  | zero => simp
  | succ t ih =>
    have := hv t ih
    push_cast
    rw [← add_assoc, ← add_assoc, h1.succ, h2.succ, this]; omega

/-- Expanding a common window to the right of two cuts. -/
lemma right_enc (h1 : ExpZ x1 y1 R1) (h2 : ExpZ x2 y2 R2) {a b : ℤ} {m : ℕ}
    (hc : x1 (R1 a) = x2 (R2 b)) (h : ∀ t : ℕ, t < m → y1 (a + t) = y2 (b + t)) :
    R1 (a + m) - R1 a = R2 (b + m) - R2 b ∧
    ∀ t : ℕ, (t : ℤ) < R1 (a + m) - R1 a → x1 (R1 a + t) = x2 (R2 b + t) := by
  have hR : ∀ s : ℕ, s ≤ m → R1 (a + s) - R1 a = R2 (b + s) - R2 b := by
    intro s hs
    induction s with
    | zero => simp
    | succ s ih =>
      have := ih (by omega)
      push_cast
      rw [← add_assoc, ← add_assoc, h1.succ, h2.succ, h s (by omega)]; omega
  refine ⟨hR m le_rfl, fun t ht => ?_⟩
  obtain ⟨j, hj1, hj2⟩ := h1.exists_run (R1 a + t)
  have hja : a ≤ j := by
    have := h1.strictMono.lt_iff_lt.1 (show R1 a < R1 (j + 1) by omega); omega
  have hjm : j < a + m := h1.strictMono.lt_iff_lt.1 (show R1 j < R1 (a + m) by omega)
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, j = a + s := ⟨(j - a).toNat, by omega⟩
  have e1 := hR s (by omega)
  have e2 := hR (s + 1) (by omega)
  push_cast at e2
  rw [← add_assoc, ← add_assoc] at e2
  rw [h1.col_rel a s hj1 hj2, h2.col_rel b s (by omega) (by omega), hc]

lemma right_enc_all (h1 : ExpZ x1 y1 R1) (h2 : ExpZ x2 y2 R2) {a b : ℤ}
    (hc : x1 (R1 a) = x2 (R2 b)) (h : ∀ t : ℕ, y1 (a + t) = y2 (b + t)) (t : ℕ) :
    x1 (R1 a + t) = x2 (R2 b + t) := by
  refine (right_enc h1 h2 (m := t + 1) hc fun t _ => h t).2 t ?_
  have := h1.add_le a (t + 1); push_cast at this ⊢; omega

lemma left_dec (h1 : ExpZ x1 y1 R1) (h2 : ExpZ x2 y2 R2) {a b : ℤ}
    (h : ∀ t : ℕ, x1 (R1 a - 1 - t) = x2 (R2 b - 1 - t)) (t : ℕ) :
    y1 (a - 1 - t) = y2 (b - 1 - t) := by
  have := right_dec h1.refl h2.refl (a := -a) (b := -b) (fun t => by
    simp only [rfl', neg_neg]; convert h t using 2 <;> ring) t
  simp only [rfl'] at this
  convert this using 2 <;> ring

lemma left_enc (h1 : ExpZ x1 y1 R1) (h2 : ExpZ x2 y2 R2) {a b : ℤ} {m : ℕ}
    (hc : x1 (R1 a - 1) = x2 (R2 b - 1))
    (h : ∀ t : ℕ, t < m → y1 (a - 1 - t) = y2 (b - 1 - t)) :
    R1 a - R1 (a - m) = R2 b - R2 (b - m) ∧
    ∀ t : ℕ, (t : ℤ) < R1 a - R1 (a - m) → x1 (R1 a - 1 - t) = x2 (R2 b - 1 - t) := by
  have := right_enc h1.refl h2.refl (a := -a) (b := -b) (m := m)
    (by simp only [rfl', neg_neg]; convert hc using 2 <;> ring)
    (fun t ht => by simp only [rfl']; convert h t ht using 2 <;> ring)
  simp only [neg_neg, show -(-a + (m : ℤ)) = a - m by ring,
    show -(-b + (m : ℤ)) = b - m by ring] at this
  refine ⟨by omega, fun t ht => ?_⟩
  have := this.2 t (by omega)
  simp only [rfl'] at this
  convert this using 2 <;> ring

lemma left_enc_all (h1 : ExpZ x1 y1 R1) (h2 : ExpZ x2 y2 R2) {a b : ℤ}
    (hc : x1 (R1 a - 1) = x2 (R2 b - 1)) (h : ∀ t : ℕ, y1 (a - 1 - t) = y2 (b - 1 - t)) (t : ℕ) :
    x1 (R1 a - 1 - t) = x2 (R2 b - 1 - t) := by
  refine (left_enc h1 h2 (m := t + 1) hc fun t _ => h t).2 t ?_
  have := h1.mono (b := a - (t + 1 : ℕ)) (c := a) (by push_cast; omega)
  push_cast at this ⊢; omega

end transfer

/-! ### The canonical expansion -/

/-- The signed prefix sum `P_y(a)` of the note. -/
def PZ (y : ℤ → Bool) : ℤ → ℤ
  | Int.ofNat n => ∑ i ∈ Finset.range n, (val (y i) : ℤ)
  | Int.negSucc n => -∑ i ∈ Finset.range (n + 1), (val (y (Int.negSucc i)) : ℤ)

@[simp] lemma PZ_zero (y : ℤ → Bool) : PZ y 0 = 0 := by
  show PZ y (Int.ofNat 0) = 0; simp [PZ]

lemma PZ_succ (y : ℤ → Bool) (a : ℤ) : PZ y (a + 1) = PZ y a + val (y a) := by
  rcases a with n | n
  · show PZ y (Int.ofNat (n + 1)) = PZ y (Int.ofNat n) + _
    simp [PZ, Finset.sum_range_succ]
  · rcases n with _ | n
    · show PZ y 0 = PZ y (Int.negSucc 0) + _
      simp [PZ]
    · show PZ y (Int.negSucc n) = PZ y (Int.negSucc (n + 1)) + _
      simp only [PZ]
      rw [Finset.sum_range_succ _ (n + 1)]; ring

private lemma PZ_lt (y : ℤ → Bool) (a : ℤ) : PZ y a < PZ y (a + 1) := by
  rw [PZ_succ]; have : (1 : ℤ) ≤ val (y a) := by exact_mod_cast val_pos (y a)
  omega

/-- The colour-free skeleton: an alternating word along the runs of `PZ y - 1`. -/
private lemma exists_run_PZ (y : ℤ → Bool) (i : ℤ) : ∃ a, PZ y a - 1 ≤ i ∧ i < PZ y (a + 1) - 1 := by
  have hm : StrictMono (PZ y) := strictMono_int_of_lt_succ (PZ_lt y)
  have hge : ∀ n : ℕ, (n : ℤ) ≤ PZ y n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => have := PZ_lt y n; push_cast; omega
  have hle : ∀ n : ℕ, PZ y (-n) ≤ -n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have := PZ_lt y (-(n + 1 : ℕ))
      rw [show -((n + 1 : ℕ) : ℤ) + 1 = -n by push_cast; ring] at this
      push_cast at this ⊢; omega
  obtain ⟨a, ha, hmax⟩ := Int.exists_greatest_of_bdd (P := fun a => PZ y a - 1 ≤ i)
    ⟨(i + 1).toNat, fun z hz => by
      by_contra hc
      have h1 := hm (show ((i + 1).toNat : ℤ) < z by omega)
      have := hge (i + 1).toNat
      omega⟩
    ⟨-((-i).toNat : ℤ), by have := hle (-i).toNat; omega⟩
  refine ⟨a, ha, ?_⟩
  by_contra hc
  have := hmax (a + 1) (by omega)
  omega

/-- **The run expansion** `E_c` of a two-sided word: run `0` starts at site `-1` with letter
`1 + c`. -/
noncomputable def Ex (c : Bool) (y : ℤ → Bool) : ℤ → Bool :=
  fun i => xor c (exists_run_PZ y i).choose.bodd

private lemma Ex_run (c : Bool) (y : ℤ → Bool) {a i : ℤ} (h1 : PZ y a - 1 ≤ i)
    (h2 : i < PZ y (a + 1) - 1) : Ex c y i = xor c a.bodd := by
  have hm : StrictMono (PZ y) := strictMono_int_of_lt_succ (PZ_lt y)
  obtain ⟨g1, g2⟩ := (exists_run_PZ y i).choose_spec
  have : (exists_run_PZ y i).choose = a := by
    have l1 := hm.lt_iff_lt.1 (show PZ y a < PZ y ((exists_run_PZ y i).choose + 1) by omega)
    have l2 := hm.lt_iff_lt.1 (show PZ y (exists_run_PZ y i).choose < PZ y (a + 1) by omega)
    omega
  unfold Ex; rw [this]

lemma Ex_neg_one (c : Bool) (y : ℤ → Bool) : Ex c y (-1) = c := by
  rw [Ex_run c y (a := 0) (by simp) (by have := PZ_lt y 0; simp at this ⊢; omega)]; simp

lemma expZ_Ex (c : Bool) (y : ℤ → Bool) : ExpZ (Ex c y) y (fun a => PZ y a - 1) where
  succ a := by rw [PZ_succ]; ring
  run a i hi := by
    have := PZ_succ y a
    rw [Ex_run c y (a := a) (by omega) (by omega)]
    simp only [PZ_zero, zero_sub]; rw [Ex_neg_one]

/-- An expansion whose run `0` starts at `-1` is `Ex`. -/
lemma ExpZ.eq_Ex {x y : ℤ → Bool} {R : ℤ → ℤ} (h : ExpZ x y R) (h0 : R 0 = -1) :
    x = Ex (x (-1)) y ∧ ∀ a, R a = PZ y a - 1 := by
  have hR : ∀ a, R a = PZ y a - 1 := by
    intro a
    induction a using Int.induction_on with
    | zero => simp [h0]
    | succ n ih => rw [h.succ, PZ_succ, ih]; ring
    | pred n ih =>
      have e1 := h.succ (-n - 1); have e2 := PZ_succ y (-n - 1)
      rw [sub_add_cancel] at e1 e2; omega
  refine ⟨?_, hR⟩
  funext i
  obtain ⟨a, h1, h2⟩ := h.exists_run i
  rw [h.col h1 h2, h0, Ex_run _ y (a := a) (by rw [← hR]; exact h1) (by rw [← hR]; exact h2)]

/-- The expansion determines the word expanded and the colour. -/
lemma Ex_injective {c c' : Bool} {y y' : ℤ → Bool} (h : Ex c y = Ex c' y') : c = c' ∧ y = y' := by
  have hc : c = c' := by have := congrFun h (-1); rwa [Ex_neg_one, Ex_neg_one] at this
  subst hc
  refine ⟨rfl, ?_⟩
  have e := expZ_Ex c y
  have e' := expZ_Ex c y'
  funext i
  rcases le_or_gt 0 i with hi | hi
  · have := right_dec e e' (a := 0) (b := 0) (fun t => by simp [h]) i.toNat
    simpa [Int.toNat_of_nonneg hi] using this
  · have := left_dec e e' (a := 0) (b := 0) (fun t => by simp [h]) (-i - 1).toNat
    rw [Int.toNat_of_nonneg (by omega)] at this
    simpa [show -1 - (-i - 1) = i by ring] using this

lemma InX_Ex {c : Bool} {y : ℤ → Bool} (h : InX y) : InX (Ex c y) := h.down (expZ_Ex c y)

/-! ### Bi-asymptotic pairs and the update rule -/

/-- A left-normalised bi-asymptotic pair with its cuts: `x` and `y` agree on all sites `< 0` and
differ at site `0`; from the cuts `a` and `b` on they agree, and `a`, `b` are the first cuts with
this property. The cuts may be nonpositive. -/
structure BA (x y : ℤ → Bool) (a b : ℤ) : Prop where
  left : ∀ t : ℕ, x (-1 - t) = y (-1 - t)
  ne0 : x 0 ≠ y 0
  right : ∀ t : ℕ, x (a + t) = y (b + t)
  neR : x (a - 1) ≠ y (b - 1)

lemma BA.swap {x y : ℤ → Bool} {a b : ℤ} (h : BA x y a b) : BA y x b a :=
  ⟨fun t => (h.left t).symm, h.ne0.symm, fun t => (h.right t).symm, h.neR.symm⟩

/-- **Uniqueness of the cuts.** -/
lemma BA.cuts_unique {x y : ℤ → Bool} (hy : InX y) {a b a' b' : ℤ} (h : BA x y a b)
    (h' : BA x y a' b') : a = a' ∧ b = b' := by
  have hd := right_align_unique hy h.right h'.right
  have key : ∀ {a b a' b' : ℤ}, a - b = a' - b' → BA x y a b → BA x y a' b' → ¬ a < a' := by
    intro a b a' b' hd h h' hlt
    refine h'.neR ?_
    have := h.right (a' - 1 - a).toNat
    rw [Int.toNat_of_nonneg (by omega)] at this
    convert this using 2 <;> omega
  have k1 := key hd h h'; have k2 := key hd.symm h' h
  omega

/-- **The update rule, expansion**: equal parities of the cuts allow a common expansion, whose
cuts are `P_x(a) - 2` and `P_y(b) - 2`. -/
theorem BA.enc {x y : ℤ → Bool} {a b : ℤ} (h : BA x y a b) (hp : a.bodd = b.bodd) (c : Bool) :
    BA (Ex c x) (Ex c y) (PZ x a - 2) (PZ y b - 2) := by
  have e1 := expZ_Ex c x
  have e2 := expZ_Ex c y
  have hcol : Ex c x (PZ x a - 1) = Ex c y (PZ y b - 1) := by
    have c1 := e1.col_start a; have c2 := e2.col_start b
    simp only [PZ_zero, zero_sub, Ex_neg_one] at c1 c2
    rw [c1, c2, hp]
  have hr := right_enc_all e1 e2 (a := a) (b := b) hcol h.right
  have hl := left_enc_all e1 e2 (a := 0) (b := 0)
    (by have c1 := e1.col_last 0; have c2 := e2.col_last 0
        simp only [PZ_zero, zero_sub, Ex_neg_one] at c1 c2 ⊢
        rw [c1, c2]) (fun t => by simpa using h.left t)
  have v1 := e1.val_start 0; have v2 := e2.val_start 0
  simp only [PZ_zero, zero_sub, Ex_neg_one, neg_add_cancel] at v1 v2
  -- the last unequal runs
  have w1 := e1.refl.val_start (-a); have w2 := e2.refl.val_start (-b)
  simp only [rfl', neg_neg] at w1 w2
  rw [show -1 - -a = a - 1 by ring, show -1 - -(PZ x a - 1) = PZ x a - 1 - 1 by ring,
    show -1 - (-(PZ x a - 1) + 1) = PZ x a - 2 - 1 by ring] at w1
  rw [show -1 - -b = b - 1 by ring, show -1 - -(PZ y b - 1) = PZ y b - 1 - 1 by ring,
    show -1 - (-(PZ y b - 1) + 1) = PZ y b - 2 - 1 by ring] at w2
  have l1 := e1.col_last a; have l2 := e2.col_last b
  refine ⟨fun t => ?_, ?_, fun t => ?_, ?_⟩
  · rcases t with _ | t
    · simp [Ex_neg_one]
    · have := hl t
      simp only [PZ_zero, zero_sub] at this
      convert this using 2 <;> push_cast <;> ring
  · intro hh
    exact h.ne0 (by rw [v1, v2, hh])
  · rcases t with _ | t
    · rw [show PZ x a - 2 + ((0 : ℕ) : ℤ) = PZ x a - 1 - 1 by push_cast; ring,
        show PZ y b - 2 + ((0 : ℕ) : ℤ) = PZ y b - 1 - 1 by push_cast; ring, l1, l2, hcol]
    · have := hr t
      convert this using 2 <;> push_cast <;> ring
  · intro hh
    exact h.neR (by rw [w1, w2, hh, l1, l2, hcol])

/-- **The update rule, decoding**: every left-normalised bi-asymptotic pair of X is the common
expansion of a left-normalised bi-asymptotic pair of X whose cuts have equal parity. -/
theorem BA.dec {x y : ℤ → Bool} {a b : ℤ} (h : BA x y a b) (hx : InX x) (hy : InX y) :
    ∃ x' y' a' b', InX x' ∧ InX y' ∧ BA x' y' a' b' ∧ a'.bodd = b'.bodd ∧
      x = Ex (x (-1)) x' ∧ y = Ex (x (-1)) y' ∧ a = PZ x' a' - 2 ∧ b = PZ y' b' - 2 := by
  obtain ⟨X, R, hX, e⟩ := hx.up
  obtain ⟨Y, S, hY, f⟩ := hy.up
  have l0 := h.left 0; have l1 := h.left 1
  norm_num at l0 l1
  -- the run through `-1` starts at `-1` in both words
  have hb : x (-2) ≠ x (-1) := by
    intro hc
    have n1 := e.noT (-2) (by norm_num; exact hc)
    have n2 := f.noT (-2) (by norm_num; rw [← l0, ← l1]; exact hc)
    norm_num at n1 n2
    rw [← l0] at n2
    have := h.ne0
    revert n1 n2 this
    cases x 0 <;> cases y 0 <;> cases x (-1) <;> simp
  obtain ⟨j, hj⟩ := (e.bd_iff (-1)).2 (by norm_num; exact hb)
  obtain ⟨k, hk⟩ := (f.bd_iff (-1)).2 (by norm_num; rw [← l0, ← l1]; exact hb)
  -- the run through the last mismatch ends one past the cut in both words
  have r0 := h.right 0; have r1 := h.right 1
  push_cast at r0 r1
  rw [add_zero, add_zero] at r0
  have hB : x a ≠ x (a + 1) := by
    intro hc
    have n1 := e.noT (a - 1); have n2 := f.noT (b - 1)
    rw [sub_add_cancel, show a - 1 + 2 = a + 1 by ring] at n1
    rw [sub_add_cancel, show b - 1 + 2 = b + 1 by ring, ← r0, ← r1] at n2
    have := h.neR
    revert n1 n2 this hc
    cases x (a - 1) <;> cases y (b - 1) <;> cases x a <;> cases x (a + 1) <;> simp
  obtain ⟨A, hA⟩ := (e.bd_iff (a + 1)).2 (by rw [add_sub_cancel_right]; exact hB)
  obtain ⟨B, hB'⟩ := (f.bd_iff (b + 1)).2 (by rw [add_sub_cancel_right, ← r0, ← r1]; exact hB)
  have e' := e.reindex j
  have f' := f.reindex k
  obtain ⟨x1, x2⟩ := e'.eq_Ex (by simpa using hj)
  obtain ⟨y1, y2⟩ := f'.eq_Ex (by simpa using hk)
  have hA2 := x2 (A - j); have hB2 := y2 (B - k)
  simp only [show j + (A - j) = A by ring, show k + (B - k) = B by ring, hA, hB'] at hA2 hB2
  refine ⟨fun i => X (j + i), fun i => Y (k + i), A - j, B - k, hX.translate j, hY.translate k,
    ⟨fun t => ?_, ?_, fun t => ?_, ?_⟩, ?_, x1, by rw [l0]; exact y1, by omega, by omega⟩
  · have := left_dec e' f' (a := 0) (b := 0) (fun t => by
      simp only [add_zero, hj, hk]
      have := h.left (t + 1)
      convert this using 2 <;> push_cast <;> ring) t
    simpa using this
  · have v1 := e.val_start j; have v2 := f.val_start k
    rw [hj, neg_add_cancel] at v1; rw [hk, neg_add_cancel, ← l0] at v2
    simp only [add_zero]
    rw [v1, v2]
    have := h.ne0
    revert this; cases x 0 <;> cases y 0 <;> cases x (-1) <;> simp
  · have := right_dec e f (a := A) (b := B) (fun t => by
      rw [hA, hB']; have := h.right (t + 1)
      convert this using 2 <;> push_cast <;> ring) t
    simpa [show j + (A - j + (t : ℤ)) = A + t by ring,
      show k + (B - k + (t : ℤ)) = B + t by ring] using this
  · have w1 := e.refl.val_start (-A); have w2 := f.refl.val_start (-B)
    simp only [rfl', neg_neg] at w1 w2
    rw [hA, show -1 - -A = A - 1 by ring, show -1 - -(a + 1) = a by ring,
      show -1 - (-(a + 1) + 1) = a - 1 by ring] at w1
    rw [hB', show -1 - -B = B - 1 by ring, show -1 - -(b + 1) = b by ring,
      show -1 - (-(b + 1) + 1) = b - 1 by ring, ← r0] at w2
    simp only [show j + (A - j - 1) = A - 1 by ring, show k + (B - k - 1) = B - 1 by ring]
    rw [w1, w2]
    have := h.neR
    revert this; cases x (a - 1) <;> cases y (b - 1) <;> cases x a <;> simp
  · have c1 := e'.col_start (A - j); have c2 := f'.col_start (B - k)
    simp only [show j + (A - j) = A by ring, show k + (B - k) = B by ring, add_zero, hA, hB', hj,
      hk] at c1 c2
    rw [r1, c2, ← l0] at c1
    revert c1; cases (A - j).bodd <;> cases (B - k).bodd <;> cases x (-1) <;> simp

end FC
end Kol
