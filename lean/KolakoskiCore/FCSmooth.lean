/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FCThmBX

/-!
# Finite changes: the two-sided smooth shift X

The note `structure/finite-changes` defines X as the set of two-sided words over `{1, 2}` whose
run-length word, and every iterated run-length word, is again a two-sided word over `{1, 2}`;
run-length words are defined up to a choice of origin. Here a two-sided word is `ℤ → Bool`
(`false` = 1, `true` = 2), and `InX x` says that `x` has a two-sided tower: words `T n` with
`T 0 = x` and run starts `R n` such that `T n` is the run expansion of `T (n + 1)` (`ExpZ`).

`exists_tower` cuts a two-sided tower into a one-sided `Tower N` of any finite depth whose
bottom word is a suffix of `x` starting at or before any given site. With the tower form of
Theorem B (`thmB_tower`, in `FCThmBX`) this gives **Theorem B for factors of words in X**
(`thmB_X`): `x` and `y` need not be the same word.
-/

namespace Kol
namespace FC

/-- `x` is the run expansion of `y`: run `a` of `x` starts at `R a`, has length `val (y a)`, and
the run letters alternate. -/
structure ExpZ (x y : ℤ → Bool) (R : ℤ → ℤ) : Prop where
  succ : ∀ a, R (a + 1) = R a + val (y a)
  run : ∀ a (i : ℕ), i < val (y a) → x (R a + i) = xor (x (R 0)) a.bodd

/-- The two-sided smooth shift X: words with a two-sided tower of run-length words. -/
def InX (x : ℤ → Bool) : Prop :=
  ∃ (T : ℕ → ℤ → Bool) (R : ℕ → ℤ → ℤ), T 0 = x ∧ ∀ n, ExpZ (T n) (T (n + 1)) (R n)

/-- The factor `x[p, p + L)` of a two-sided word. -/
def zseg (x : ℤ → Bool) (p : ℤ) (L : ℕ) : List Bool := (List.range L).map fun i : ℕ => x (p + i)

lemma val_pos (b : Bool) : 1 ≤ val b := by cases b <;> simp [val]

lemma ExpZ.add_le {x y : ℤ → Bool} {R : ℤ → ℤ} (h : ExpZ x y R) (b : ℤ) (m : ℕ) :
    R b + m ≤ R (b + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e := h.succ (b + m)
    have := val_pos (y (b + m))
    push_cast
    rw [show b + ((m : ℤ) + 1) = b + m + 1 by ring, e]
    have : (1 : ℤ) ≤ (val (y (b + m)) : ℤ) := by exact_mod_cast this
    omega

lemma ExpZ.mono {x y : ℤ → Bool} {R : ℤ → ℤ} (h : ExpZ x y R) {b c : ℤ} (hbc : b ≤ c) :
    R b + (c - b) ≤ R c := by
  have := h.add_le b (c - b).toNat
  rw [Int.toNat_of_nonneg (by omega), show b + (c - b) = c by omega] at this
  exact this

/-- Anchors: run starts `o n` at every height below `N`, nested (`o n = R n (o (n + 1))`), with
the bottom one at or before `p`. -/
lemma exists_anchor (N : ℕ) : ∀ (T : ℕ → ℤ → Bool) (R : ℕ → ℤ → ℤ),
    (∀ n, ExpZ (T n) (T (n + 1)) (R n)) → ∀ p : ℤ,
    ∃ o : ℕ → ℤ, (∀ n < N, o n = R n (o (n + 1))) ∧ o 0 ≤ p := by
  induction N with
  | zero => intro T R _ p; exact ⟨fun _ => p, fun n hn => absurd hn (by omega), le_rfl⟩
  | succ N ih =>
    intro T R hT p
    obtain ⟨o', ho', hle⟩ := ih (fun n => T (n + 1)) (fun n => R (n + 1)) (fun n => hT (n + 1))
      (min 0 (p - R 0 0))
    refine ⟨fun n => match n with | 0 => R 0 (o' 0) | n + 1 => o' n, ?_, ?_⟩
    · intro n hn
      rcases n with _ | n
      · rfl
      · exact ho' n (by omega)
    · have := (hT 0).mono (show o' 0 ≤ 0 by omega)
      show R 0 (o' 0) ≤ p
      omega

/-- **Cutting a two-sided tower.** For `x ∈ X`, every depth `N` and every site `p`, there is a
one-sided tower of depth `N` whose bottom word is `x` read from some `o ≤ p`. -/
theorem exists_tower {x : ℤ → Bool} (hx : InX x) (N : ℕ) (p : ℤ) :
    ∃ (T : Tower N) (o : ℤ), o ≤ p ∧ ∀ i : ℕ, T.w 0 i = x (o + i) := by
  obtain ⟨Tz, R, h0, hT⟩ := hx
  obtain ⟨o, ho, hle⟩ := exists_anchor N Tz R hT p
  have hge : ∀ n < N, ∀ a : ℕ, o n ≤ R n (o (n + 1) + a) := fun n hn a => by
    have := (hT n).add_le (o (n + 1)) a
    rw [← ho n hn] at this; omega
  refine ⟨{ w := fun n i => Tz n (o n + i)
            Q := fun n a => (R n (o (n + 1) + a) - o n).toNat
            zero := ?_, succ := ?_, run := ?_ }, o 0, hle, fun i => by simp [h0]⟩
  · intro n hn; simp [← ho n hn]
  · intro n hn a
    have e := (hT n).succ (o (n + 1) + a)
    have g := hge n hn a
    rw [show o (n + 1) + ↑(a + 1) = o (n + 1) + ↑a + 1 by push_cast; ring, e]
    omega
  · intro n hn a i hi
    have g := hge n hn a
    have e1 := (hT n).run (o (n + 1) + a) i hi
    have e0 := (hT n).run (o (n + 1)) 0 (by have := val_pos (Tz (n + 1) (o (n + 1) + 0)); simpa)
    rw [show o n + ↑((R n (o (n + 1) + ↑a) - o n).toNat + i) = R n (o (n + 1) + ↑a) + ↑i by
      push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring, e1]
    rw [show o n + ((0 : ℕ) : ℤ) = R n (o (n + 1)) + ((0 : ℕ) : ℤ) by rw [← ho n hn], e0,
      Int.bodd_add, Int.bodd_coe]
    cases Tz n (R n 0) <;> cases (o (n + 1)).bodd <;> cases a.bodd <;> rfl

/-- A factor of `x` at a site `p ≥ o` is a factor of the cut word `i ↦ x (o + i)`. -/
lemma wseg_cut {w : ℕ → Bool} {x : ℤ → Bool} {o p : ℤ} (hw : ∀ i : ℕ, w i = x (o + i))
    (hop : o ≤ p) (L : ℕ) :
    wseg w (p - o).toNat ((p - o).toNat + L) = zseg x p L := by
  simp only [wseg, zseg, Nat.add_sub_cancel_left]
  apply List.map_congr_left
  intro i _
  rw [hw]; congr 1; push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring

/-- **Factors of X sit in towers.** A factor of `x ∈ X` is, for every depth `N`, a factor of the
bottom word of a one-sided tower of depth `N`. -/
theorem factor_tower {x : ℤ → Bool} (hx : InX x) (N : ℕ) (p : ℤ) (L : ℕ) :
    ∃ (T : Tower N) (q : ℕ), wseg (T.w 0) q (q + L) = zseg x p L := by
  obtain ⟨T, o, hop, hw⟩ := exists_tower hx N p
  exact ⟨T, (p - o).toNat, wseg_cut hw hop L⟩

/-- **Theorem B for factors of words in X.** If `AuB` is a factor of `x ∈ X` and `AvB` a factor
of `y ∈ X` (possibly `x ≠ y`), with `u, v` nonempty and differing in their first and last
letters, `h ≥ 1` with `b_h > max(|u|, |v|)`, and `|A|, |B| ≥ f_{h+5}`, then `(u, v)`
is the pair of one of the records, with lengths `|u|, |v|`. -/
theorem thmB_X {x y : ℤ → Bool} (hx : InX x) (hy : InX y) (p q : ℤ) (h : ℕ)
    (A B u v : List Bool) (hu : u ≠ []) (hv : v ≠ [])
    (h1 : zseg x p (A ++ u ++ B).length = A ++ u ++ B)
    (h2 : zseg y q (A ++ v ++ B).length = A ++ v ++ B)
    (hfirst : u.head? ≠ v.head?) (hlast : u.getLast? ≠ v.getLast?)
    (hh : 1 ≤ h) (hd : max u.length v.length < bseq h)
    (hA : fseq (h + 5) ≤ A.length) (hB : fseq (h + 5) ≤ B.length) :
    ∃ r ∈ records, r.z = (u, v) ∧ r.a = u.length ∧ r.b = v.length := by
  obtain ⟨T1, p', e1⟩ := factor_tower hx (h + 6) p (A ++ u ++ B).length
  obtain ⟨T2, q', e2⟩ := factor_tower hy (h + 6) q (A ++ v ++ B).length
  exact thmB_tower T1 T2 p' q' h A B u v hu hv (e1.trans h1) (e2.trans h2) hfirst hlast hh hd
    hA hB le_rfl

/-- Theorem B for X, numerical form: `d ≤ 36`, lag in {0, 1, 2, 4, 5, 7}, and for `|u| = |v|`:
`d ≤ 25`, at most 9 differences, numbers of 2s within one. -/
theorem thmB_X_bounds {x y : ℤ → Bool} (hx : InX x) (hy : InX y) (p q : ℤ) (h : ℕ)
    (A B u v : List Bool) (hu : u ≠ []) (hv : v ≠ [])
    (h1 : zseg x p (A ++ u ++ B).length = A ++ u ++ B)
    (h2 : zseg y q (A ++ v ++ B).length = A ++ v ++ B)
    (hfirst : u.head? ≠ v.head?) (hlast : u.getLast? ≠ v.getLast?)
    (hh : 1 ≤ h) (hd : max u.length v.length < bseq h)
    (hA : fseq (h + 5) ≤ A.length) (hB : fseq (h + 5) ≤ B.length) :
    u.length ≤ 36 ∧ v.length ≤ 36 ∧
      ((u.length : ℤ) - v.length).natAbs ∈ [0, 1, 2, 4, 5, 7] ∧
      (u.length = v.length → u.length ≤ 25 ∧
        ((u.zip v).filter fun x => x.1 != x.2).length ≤ 9 ∧
        -1 ≤ (v.count true : ℤ) - u.count true ∧ (v.count true : ℤ) - u.count true ≤ 1) := by
  obtain ⟨T1, p', e1⟩ := factor_tower hx (h + 6) p (A ++ u ++ B).length
  obtain ⟨T2, q', e2⟩ := factor_tower hy (h + 6) q (A ++ v ++ B).length
  exact thmB_tower_bounds T1 T2 p' q' h A B u v hu hv (e1.trans h1) (e2.trans h2) hfirst hlast
    hh hd hA hB le_rfl

/-- Theorem B for X: the record has both lengths positive, so `(u, v)` is one of the 520. -/
theorem thmB_X_positive {x y : ℤ → Bool} (hx : InX x) (hy : InX y) (p q : ℤ) (h : ℕ)
    (A B u v : List Bool) (hu : u ≠ []) (hv : v ≠ [])
    (h1 : zseg x p (A ++ u ++ B).length = A ++ u ++ B)
    (h2 : zseg y q (A ++ v ++ B).length = A ++ v ++ B)
    (hfirst : u.head? ≠ v.head?) (hlast : u.getLast? ≠ v.getLast?)
    (hh : 1 ≤ h) (hd : max u.length v.length < bseq h)
    (hA : fseq (h + 5) ≤ A.length) (hB : fseq (h + 5) ≤ B.length) :
    ∃ r ∈ records.filter (fun r => 1 ≤ r.a && 1 ≤ r.b), r.z = (u, v) := by
  obtain ⟨T1, p', e1⟩ := factor_tower hx (h + 6) p (A ++ u ++ B).length
  obtain ⟨T2, q', e2⟩ := factor_tower hy (h + 6) q (A ++ v ++ B).length
  exact thmB_tower_positive T1 T2 p' q' h A B u v hu hv (e1.trans h1) (e2.trans h2) hfirst
    hlast hh hd hA hB le_rfl

end FC
end Kol
