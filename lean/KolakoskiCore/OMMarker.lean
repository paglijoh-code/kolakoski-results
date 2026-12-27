/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.OMRank
import KolakoskiCore.FCCorY

/-!
# Omission markers: a parity marker from bounded rank (omission-markers NOTE.md §4, Steps 1–2)

* `Lg Y`: the language of a set of two-sided words; `Marker Y w`: `w` is a parity marker of `Y`.
* `dependent_returns` (**Step 1**): if the language of `Z` is directed (any two words lie in a common
  word, which is what ergodicity gives for a support) then the returns of a word of maximal rank are
  pairwise dependent.
* `exists_functional`: they are killed by the length, by `#₁` or by `#₂`.
* `marker_of_rank` (**Step 2**): `Y` or its derivative `Z = D(Y ∩ B)` has a parity marker.
-/

namespace Kol
namespace OM

open List TT

/-- The language of a set of two-sided words. -/
def Lg (Y : Set (ℤ → Bool)) : Set (List Bool) := {w | ∃ x ∈ Y, ∃ a : ℤ, wd x a w.length = w}

/-- `w` is a parity marker of `Y`: it occurs in `Y`, and any two of its occurrences in the same
point are at even displacement. -/
def Marker (Y : Set (ℤ → Bool)) (w : List Bool) : Prop :=
  w ∈ Lg Y ∧ ∀ x ∈ Y, ∀ a b : ℤ, wd x a w.length = w → wd x b w.length = w → Even (b - a)

/-- Any two words of the language lie in a common word of the language. -/
def Directed (Z : Set (ℤ → Bool)) : Prop :=
  ∀ u ∈ Lg Z, ∀ v ∈ Lg Z, ∃ V ∈ Lg Z, u <:+: V ∧ v <:+: V

lemma wd_mem_Lg {Y : Set (ℤ → Bool)} {x : ℤ → Bool} (hx : x ∈ Y) (a : ℤ) (n : ℕ) :
    wd x a n ∈ Lg Y := ⟨x, hx, a, by simp⟩

lemma wd_take (x : ℤ → Bool) (a : ℤ) {m n : ℕ} (h : m ≤ n) : (wd x a n).take m = wd x a m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [wd_add]; exact take_left' (length_wd _ _ _)

lemma wd_drop (x : ℤ → Bool) (a : ℤ) (m n : ℕ) : (wd x a (m + n)).drop m = wd x (a + m) n := by
  rw [wd_add]; exact drop_left' (length_wd _ _ _)

/-! ### Step 1 -/

/-- The return vectors of the word `v` in points of `Z`. -/
def Ret (Z : Set (ℤ → Bool)) (v : List Bool) : Set (Bool × Bool) :=
  {r | ∃ z ∈ Z, ∃ (a : ℤ) (n : ℕ), wd z a v.length = v ∧ wd z (a + n) v.length = v ∧
    r = dv (wd z a n)}

/-- **Step 1.** Two independent returns of `v` give a word of higher rank. -/
lemma dependent_returns {Z : Set (ℤ → Bool)} (hZ : Directed Z) {v : List Bool} {s : ℕ}
    (hv : InB s v) (hmax : ∀ V ∈ Lg Z, ¬ InB (s + 1) V) {r r' : Bool × Bool}
    (hr : r ∈ Ret Z v) (hr' : r' ∈ Ret Z v) : ¬ indep r r' := by
  intro hd
  obtain ⟨z, hz, a, n, h1, h2, rfl⟩ := hr
  obtain ⟨z', hz', a', n', h1', h2', rfl⟩ := hr'
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [dv, indep] at hd
    · exact h
  have hn' : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with rfl | h
    · simp [dv, indep] at hd
    · exact h
  obtain ⟨V, hV, ⟨A, B, e⟩, ⟨A', B', e'⟩⟩ := hZ _ (wd_mem_Lg hz a (n + v.length)) _
    (wd_mem_Lg hz' a' (n' + v.length))
  have key : ∀ (z : ℤ → Bool) (a : ℤ) (n : ℕ), wd z a v.length = v → wd z (a + n) v.length = v →
      Occ v (wd z a (n + v.length)) 0 ∧ Occ v (wd z a (n + v.length)) n ∧
        slice (wd z a (n + v.length)) 0 n = wd z a n := by
    intro z a n h1 h2
    refine ⟨⟨[], wd z (a + v.length) n, ?_, rfl⟩, ⟨wd z a n, [], ?_, by simp⟩, ?_⟩
    · rw [add_comm, wd_add, h1]; rfl
    · rw [wd_add, h2]; simp
    · rw [slice, drop_zero, wd_take _ _ (by omega)]
  obtain ⟨o1, o2, o3⟩ := key z a n h1 h2
  obtain ⟨o1', o2', o3'⟩ := key z' a' n' h1' h2'
  refine hmax V hV ⟨v, A.length + 0, A.length + n, v, A'.length + 0, A'.length + n', by omega,
    by omega, hv, hv, e ▸ o1.append A B, e ▸ o2.append A B, e' ▸ o1'.append A' B',
    e' ▸ o2'.append A' B', ?_⟩
  have s1 : slice V (A.length + 0) (A.length + n) = wd z a n := by
    rw [← e, slice_append _ _ _ (by simp), o3]
  have s2 : slice V (A'.length + 0) (A'.length + n') = wd z' a' n' := by
    rw [← e', slice_append _ _ _ (by simp), o3']
  rw [s1, s2]; exact hd

/-- A pairwise dependent set of vectors of `F₂²` is killed by `#₁ + #₂`, by `#₁` or by `#₂`. -/
lemma exists_functional {R : Set (Bool × Bool)} (h : ∀ r ∈ R, ∀ r' ∈ R, ¬ indep r r') :
    (∀ r ∈ R, (r.1 ^^ r.2) = false) ∨ (∀ r ∈ R, r.1 = false) ∨ (∀ r ∈ R, r.2 = false) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩, ⟨c, hc, h3⟩⟩ := hc
  have e1 := h a ha b hb; have e2 := h a ha c hc; have e3 := h b hb c hc
  clear ha hb hc
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
  revert a1 a2 b1 b2 c1 c2; unfold indep; decide

/-! ### Step 2 -/

/-- `E c v` followed by the first letter of the next run. -/
def Fx (c : Bool) (v : List Bool) : List Bool := E c v ++ [c ^^ v.length.bodd]

lemma Fx_cons (c x : Bool) (v : List Bool) :
    Fx c (x :: v) = replicate (val x) c ++ Fx (!c) v := by
  simp only [Fx, E, append_assoc, length_cons, Nat.bodd_succ]
  congr 3; cases c <;> cases v.length.bodd <;> rfl

lemma Fx_head (c : Bool) (v : List Bool) : ∃ t, Fx c v = c :: t := by
  cases v with
  | nil => exact ⟨[], by simp [Fx, E]⟩
  | cons x v => rw [Fx_cons]; cases x <;> exact ⟨_, rfl⟩

/-- The framed expansion determines the run lengths. -/
lemma Fx_unique {c : Bool} {u v L : List Bool} (hl : u.length = v.length) (hu : Fx c u <+: L)
    (hv : Fx c v <+: L) : u = v := by
  induction u generalizing c v L with
  | nil => exact (length_eq_zero_iff.1 hl.symm).symm
  | cons x u ih =>
    obtain _ | ⟨y, v⟩ := v
    · simp at hl
    have hl' : u.length = v.length := by simpa using hl
    rw [Fx_cons] at hu hv
    obtain ⟨tu, eu⟩ := Fx_head (!c) u
    obtain ⟨tv, ev⟩ := Fx_head (!c) v
    have hxy : x = y := by
      obtain ⟨a, ha⟩ := hu; obtain ⟨b, hb⟩ := hv
      rw [← hb, eu, ev] at ha
      cases x <;> cases y <;> simp [val, replicate_succ] at ha ⊢
    subst hxy
    obtain ⟨a, ha⟩ := hu; obtain ⟨b, hb⟩ := hv
    have hab : Fx (!c) u ++ a = Fx (!c) v ++ b := by
      rw [← hb, append_assoc, append_assoc] at ha; exact append_cancel_left ha
    rw [ih hl' (L := Fx (!c) u ++ a) ⟨a, rfl⟩ ⟨b, hab.symm⟩]

lemma wd_Fx {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (n : ℕ) :
    wd x 0 ((rs x n).toNat + 1) = Fx (x 0) (wd (Dz x) 0 n) := by
  rw [wd_succ, wd_rs hx h0, Fx, length_wd, ← letter_rs hx h0]
  have := rs_nonneg hx h0 n
  congr 3; omega

/-- Reading `v` on the runs is reading its framed expansion. -/
lemma wd_Dz_iff {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (v : List Bool) :
    wd (Dz x) 0 v.length = v ↔ wd x 0 (Fx (x 0) v).length = Fx (x 0) v := by
  constructor
  · intro h
    have := wd_Fx hx h0 v.length
    rw [h] at this
    rw [← this, length_wd]
  · intro h
    set N := max (Fx (x 0) v).length ((rs x v.length).toNat + 1)
    refine Fx_unique (c := x 0) (L := wd x 0 N) (by simp) ?_ ?_
    · rw [← wd_Fx hx h0, ← wd_take x 0 (le_max_right _ _)]; exact take_prefix _ _
    · rw [← h, ← wd_take x 0 (le_max_left _ _)]; exact take_prefix _ _

/-- The framed expansion `c̄ · E_c(v) · c̄'`. -/
def Fr (c : Bool) (v : List Bool) : List Bool := (!c) :: Fx c v

/-- Occurrences of the framed expansion are the run starts of colour `c` at which the derivative
starts with `v`. -/
lemma wd_Fr_iff {x : ℤ → Bool} (hx : NoTri x) (c : Bool) (v : List Bool) (a : ℤ) :
    wd x a (Fr c v).length = Fr c v ↔
      IsRS (zsh (a + 1) x) 0 ∧ x (a + 1) = c ∧ wd (Dz (zsh (a + 1) x)) 0 v.length = v := by
  have e : wd x a (Fr c v).length = x a :: wd (zsh (a + 1) x) 0 (Fx c v).length := by
    rw [Fr, length_cons, add_comm, wd_add, wd_one, wd_zsh]; simp
  have hrs : IsRS (zsh (a + 1) x) 0 ↔ x a ≠ x (a + 1) := by simp [IsRS]
  have h0 : zsh (a + 1) x 0 = x (a + 1) := by simp
  rw [e, Fr, cons.injEq, hrs]
  constructor
  · rintro ⟨h1, h2⟩
    have hc : x (a + 1) = c := by
      obtain ⟨t, ht⟩ := Fx_head c v
      rw [ht, length_cons, add_comm t.length, wd_add, wd_one] at h2
      have h3 := congrArg List.head? h2
      simpa using h3
    have hr : x a ≠ x (a + 1) := by rw [h1, hc]; cases c <;> decide
    refine ⟨hr, hc, ?_⟩
    rw [wd_Dz_iff (hx.zsh _) (hrs.2 hr), h0, hc]; exact h2
  · rintro ⟨h1, h2, h3⟩
    rw [wd_Dz_iff (hx.zsh _) (hrs.2 h1), h0, h2] at h3
    refine ⟨?_, h3⟩
    rw [h2] at h1; exact Bool.eq_not.2 h1

lemma length_E_count (c : Bool) (v : List Bool) :
    (E c v).length = v.count false + 2 * v.count true := by
  induction v generalizing c with
  | nil => simp [E]
  | cons x v ih => cases x <;> simp [E, ih, val] <;> ring

lemma length_count (v : List Bool) : v.length = v.count false + v.count true := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    rw [length_cons, ih]
    cases x
    · rw [count_cons_self, count_cons_of_ne (by decide)]; ring
    · rw [count_cons_self, count_cons_of_ne (by decide)]; ring

lemma bodd_even {n : ℕ} : n.bodd = false ↔ Even n := by
  rw [Nat.even_iff, Nat.mod_two_of_bodd]; cases n.bodd <;> simp

/-- **Steps 1–2 of Theorem C.** Let `Y` be a shift-invariant set of words without `aaa`, such that
the language of its derivative `Z = D(Y ∩ B)` is directed, contains a word with both letters, and
has bounded rank. Then `Y` or `Z` has a parity marker. -/
theorem marker_of_rank {Y : Set (ℤ → Bool)} (hN : ∀ x ∈ Y, NoTri x)
    (hS : ∀ x ∈ Y, ∀ k, zsh k x ∈ Y) (hZ : Directed (Dz '' (Y ∩ Bs)))
    (h0 : ∃ v ∈ Lg (Dz '' (Y ∩ Bs)), InB 0 v) {S : ℕ}
    (hrank : ∀ V ∈ Lg (Dz '' (Y ∩ Bs)), ¬ InB S V) :
    (∃ w, Marker Y w) ∨ ∃ w, Marker (Dz '' (Y ∩ Bs)) w := by
  classical
  set Z := Dz '' (Y ∩ Bs) with hZdef
  -- a word of maximal rank
  have hex : ∃ s, ∀ V ∈ Lg Z, ¬ InB s V := ⟨S, hrank⟩
  obtain ⟨s, hs⟩ : ∃ s, Nat.find hex = s + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    obtain ⟨v, hv, h1⟩ := h0
    have := Nat.find_spec hex; rw [h] at this; exact this v hv h1
  have hmax : ∀ V ∈ Lg Z, ¬ InB (s + 1) V := hs ▸ Nat.find_spec hex
  obtain ⟨v, hvL, hv⟩ : ∃ v ∈ Lg Z, InB s v := by
    have := Nat.find_min hex (m := s) (by omega); push Not at this; exact this
  -- a point of `Y` whose derivative starts with `v`
  obtain ⟨_, ⟨x, ⟨hxY, hxB⟩, rfl⟩, p, hp⟩ := hvL
  have hvL : v ∈ Lg Z := ⟨_, ⟨x, ⟨hxY, hxB⟩, rfl⟩, p, hp⟩
  rcases exists_functional fun r hr r' hr' => dependent_returns hZ hv hmax hr hr' with h | h
  · -- the length is even: `v` marks `Z`
    right
    refine ⟨v, hvL, ?_⟩
    have key : ∀ z ∈ Z, ∀ (a : ℤ) (n : ℕ), wd z a v.length = v → wd z (a + n) v.length = v →
        Even n := by
      intro z hz a n h1 h2
      have := h _ ⟨z, hz, a, n, h1, h2, rfl⟩
      rw [dv, ← Nat.bodd_add, ← length_count, length_wd] at this
      exact bodd_even.1 this
    intro z hz a b h1 h2
    rcases le_total a b with hab | hab
    · have := key z hz a (b - a).toNat h1 (by
        rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel])
      have := (Int.even_natCast _).2 this
      rwa [Int.toNat_of_nonneg (by omega)] at this
    · have := key z hz b (a - b).toNat h2 (by
        rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel])
      have := (Int.even_natCast _).2 this
      rw [Int.toNat_of_nonneg (by omega)] at this
      rwa [← neg_sub, even_neg]
  · -- lift `v` to its framed expansion
    left
    have hxN := hN x hxY
    have hx0 := mem_Bs_iff.1 hxB
    set y := zsh (rs x p) x
    have hyY : y ∈ Y := hS x hxY _
    have hy0 : IsRS y 0 := isRS_zsh.2 (by simpa using isRS_rs hxN hx0 p)
    have hyD : wd (Dz y) 0 v.length = v := by
      rw [Dz_shift hxN hx0, wd_zsh, zero_add]; exact hp
    refine ⟨Fr (y 0) v, ⟨y, hyY, -1, ?_⟩, ?_⟩
    · rw [wd_Fr_iff (hN y hyY)]; simpa using ⟨hy0, hyD⟩
    set c := y 0
    -- a return of the framed word is a return of `v` over an even number of runs
    have key : ∀ u ∈ Y, ∀ (a : ℤ) (m : ℕ), wd u a (Fr c v).length = Fr c v →
        wd u (a + m) (Fr c v).length = Fr c v → Even m := by
      intro u hu a m h1 h2
      have hNu := hN u hu
      rw [wd_Fr_iff hNu] at h1 h2
      obtain ⟨b1, b2, b3⟩ := h1
      obtain ⟨c1, c2, c3⟩ := h2
      set t := zsh (a + 1) u
      have htN : NoTri t := hNu.zsh _
      have hsh : zsh (a + m + 1) u = zsh m t := by
        simp only [t, zsh_zsh]; congr 1; ring
      rw [hsh] at c1 c3
      have hm : IsRS t m := by simpa using isRS_zsh.1 c1
      obtain ⟨n, -, hn⟩ : ∃ n < m + 1, (m : ℤ) = rs t n := by
        refine exists_rs_of_isRS htN b1 hm (by omega) (m + 1) ?_
        have : ∀ j : ℕ, (j : ℤ) ≤ rs t j := by
          intro j
          induction j with
          | zero => simp
          | succ j ih => have := rs_lt_succ htN b1 j; push_cast; omega
        have := this (m + 1); push_cast at this ⊢; omega
      rw [hn, Dz_shift htN b1, wd_zsh] at c3
      have ht0 : t 0 = c := by simpa [t] using b2
      have hneven : n.bodd = false := by
        have h1 := letter_rs htN b1 n
        rw [← hn, ht0] at h1
        have : t m = c := by rw [← c2]; simp only [t, zsh_apply]; congr 1; ring
        rw [this] at h1; revert h1; cases c <;> cases n.bodd <;> simp
      have hret : dv (wd (Dz t) 0 n) ∈ Ret Z v :=
        ⟨_, ⟨t, ⟨hS u hu _, mem_Bs_iff.2 b1⟩, rfl⟩, 0, n, b3, by rw [zero_add] at c3 ⊢; exact c3, rfl⟩
      have hmc : m = (wd (Dz t) 0 n).count false + 2 * (wd (Dz t) 0 n).count true := by
        rw [← length_E_count (t 0), ← wd_rs htN b1, length_wd]; omega
      have hnc : n = (wd (Dz t) 0 n).count false + (wd (Dz t) 0 n).count true := by
        rw [← length_count, length_wd]
      have h1e : Even ((wd (Dz t) 0 n).count false) := by
        rcases h with h | h
        · exact bodd_even.1 (h _ hret)
        · have h2 := bodd_even.1 (h _ hret)
          have := bodd_even.1 hneven
          rw [hnc] at this
          exact (Nat.even_add.1 this).2 h2
      rw [hmc]; exact h1e.add (even_two_mul _)
    intro u hu a b h1 h2
    rcases le_total a b with hab | hab
    · have := key u hu a (b - a).toNat h1 (by
        rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel])
      have := (Int.even_natCast _).2 this
      rwa [Int.toNat_of_nonneg (by omega)] at this
    · have := key u hu b (a - b).toNat h2 (by
        rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel])
      have := (Int.even_natCast _).2 this
      rw [Int.toNat_of_nonneg (by omega)] at this
      rwa [← neg_sub, even_neg]

end OM
end Kol
