/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FCThmACount
import KolakoskiCore.FCHull
import KolakoskiCore.TileThmCor

/-!
# Finite changes: Corollary C as published (NOTE.md §1)

`corollaryC`: under a parity lock, every pair of bi-asymptotic words of the two-sided hull `Y` of
K in distinct orbits has, after normalising, one of the listed pairs of central strings: lag 0 and
122 / 221, 11212 / 21211 or 12112 / 21121, or lag 2 and 212 / 11221 or 212 / 12211 (either order).
No positivity of the cuts is assumed: the lock gives them equal parity, and a record with cuts of
equal parity has both cuts positive.

`InX_of_mem_Xs`: a word all of whose windows are smooth has a two-sided tower (`InX_of_mem_Xs`), so `Y ⊆ X`
(`InX_of_mem_Yh`).
-/

namespace Kol
namespace FC

open List

lemma expZ_rs {x : ℤ → Bool} (hx : TT.NoTri x) (h0 : TT.IsRS x 0) :
    ExpZ x (TT.Dz x) (TT.rs x) where
  succ a := TT.rs_succ_eq hx h0 a
  run a i hi := by
    have hrs : ∀ a : ℤ, x (TT.rs x a) = xor (x (TT.rs x 0)) a.bodd := by
      intro a
      induction a using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [TT.letter_rs_succ hx h0, ih, Int.bodd_add]
        cases x (TT.rs x 0) <;> cases (n : ℤ).bodd <;> rfl
      | pred n ih =>
        have := TT.letter_rs_succ hx h0 (-(n : ℤ) - 1)
        rw [sub_add_cancel, ih] at this
        rw [bodd_sub']
        revert this
        cases x (TT.rs x 0) <;> cases (-(n : ℤ)).bodd <;> cases x (TT.rs x (-(n : ℤ) - 1)) <;> simp
    rw [← hrs a]
    unfold TT.Dz at hi
    by_cases h : x (TT.rs x a) = x (TT.rs x a + 1)
    · simp only [h, decide_true, val_true] at hi
      interval_cases i
      · simp
      · simpa using h.symm
    · simp only [h, decide_false, val_false] at hi
      interval_cases i; simp

lemma exists_isRS {x : ℤ → Bool} (hx : TT.NoTri x) : ∃ p, TT.IsRS x p := by
  by_contra h
  push Not at h
  have h1 := h 1; have h2 := h 2
  simp only [TT.IsRS, ne_eq, not_not] at h1 h2
  norm_num at h1 h2
  exact hx 0 ⟨by simpa using h1, by simpa using h2⟩

lemma Xs_up {x : ℤ → Bool} (hx : x ∈ TT.Xs) : ∃ y R, y ∈ TT.Xs ∧ ExpZ x y R := by
  obtain ⟨p, hp⟩ := exists_isRS (TT.noTri_of_mem_Xs hx)
  have h0 : TT.IsRS (TT.zsh p x) 0 := by rw [TT.isRS_zsh, zero_add]; exact hp
  have hX := TT.zsh_mem_Xs hx p
  have e := (expZ_rs (TT.noTri_of_mem_Xs hX) h0).translate (-p)
  have : (fun i => TT.zsh p x (-p + i)) = x := by funext i; simp [TT.zsh]
  rw [this] at e; exact ⟨_, _, TT.Dz_mem_Xs hX h0, e⟩

/-- A word all of whose windows are smooth has a two-sided tower of run-length words. -/
theorem InX_of_mem_Xs {x : ℤ → Bool} (hx : x ∈ TT.Xs) : InX x := by
  choose! up R h1 h2 using fun (x : ℤ → Bool) (hx : x ∈ TT.Xs) => Xs_up hx
  have hm : ∀ n, up^[n] x ∈ TT.Xs := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact h1 _ ih
  exact ⟨fun n => up^[n] x, fun n => R (up^[n] x), rfl, fun n => by
    simp only [Function.iterate_succ_apply']; exact h2 _ (hm n)⟩

/-- `Y ⊆ X`. -/
theorem InX_of_mem_Yh {x : ℤ → Bool} (hx : x ∈ Yh) : InX x := by
  refine InX_of_mem_Xs fun a n => ?_
  obtain ⟨p, hp⟩ := hx a n
  rw [hp, ← TT.ofFn_k]
  exact TT.smooth_window p n

lemma Yh_sh {x : ℤ → Bool} (hx : x ∈ Yh) (m : ℤ) : sh m x ∈ Yh := by
  intro a n
  obtain ⟨p, hp⟩ := hx (m + a) n
  exact ⟨p, by rw [← hp]; exact wd_congr n fun i _ => by simp [sh, add_assoc]⟩

lemma Yh_window {x : ℤ → Bool} (hx : x ∈ Yh) (a : ℤ) (n : ℕ) :
    ∃ p : ℕ, ∀ i < n, x (a + i) = k (p + i) := by
  obtain ⟨p, hp⟩ := hx a n
  refine ⟨p, fun i hi => ?_⟩
  have := congrArg (fun l => l.getD i false) hp
  beta_reduce at this
  rw [seg_getD (by omega)] at this
  rw [← this]
  simp [TT.wd, hi]

/-- **The lock fixes the parity of the cuts** of a bi-asymptotic pair in `Y`. -/
lemma lock_cuts {H : ℕ} (hL : PL.Lock H) {x y : ℤ → Bool} (hx : x ∈ Yh) (hy : y ∈ Yh) {a b : ℤ}
    (h : BA x y a b) : (a - b) % 2 = 0 := by
  set M : ℕ := H + a.natAbs + b.natAbs with hM
  obtain ⟨p, hp⟩ := Yh_window hx (-M) (M + M + H)
  obtain ⟨q, hq⟩ := Yh_window hy (-M) (M + M + H)
  have h1 : p.bodd = q.bodd := lock_pt hL fun i hi => by
    rw [← hp i (by omega), ← hq i (by omega)]
    have := h.left (M - 1 - i)
    rwa [show -1 - ((M - 1 - i : ℕ) : ℤ) = -M + i by omega] at this
  have h2 : (p + (M + a).toNat).bodd = (q + (M + b).toNat).bodd := lock_pt hL fun i hi => by
    rw [add_assoc, add_assoc, ← hp _ (by omega), ← hq _ (by omega)]
    have := h.right i
    rwa [show -(M : ℤ) + (((M + a).toNat + i : ℕ) : ℤ) = a + i by omega,
      show -(M : ℤ) + (((M + b).toNat + i : ℕ) : ℤ) = b + i by omega]
  have m1 := mod_of_bodd h1; have m2 := mod_of_bodd h2
  omega

lemma wd_cs (x : ℤ → Bool) (a : ℤ) : TT.wd x 0 a.toNat = cs x a := by
  apply List.ext_getElem (by simp [cs])
  intro i h1 h2; simp [TT.wd, cs, zseg]

/-- A normalised pair in `Y` is a core state, under a lock; both cuts are positive. -/
theorem corC_normal {H : ℕ} (hL : PL.Lock H) {x y : ℤ → Bool} (hx : x ∈ Yh) (hy : y ∈ Yh)
    {a b : ℤ} (h : BA x y a b) : 0 < a ∧ 0 < b ∧ inCore (cs x a, cs y b) = true := by
  obtain ⟨r, hr, ha, hb, -⟩ := rec_of_BA (InX_of_mem_Yh hx) (InX_of_mem_Yh hy) h
  obtain ⟨pa, pb⟩ := (rec_fact hr).2.2.1 (by rw [ha, hb]; exact lock_cuts hL hx hy h)
  rw [ha] at pa; rw [hb] at pb
  have la : (cs x a).length = a.toNat := by simp [cs]
  have lb : (cs y b).length = b.toNat := by simp [cs]
  refine ⟨pa, pb, corC_hull hL hx hy (a := 0) (List.ne_nil_of_length_pos (by omega))
    (List.ne_nil_of_length_pos (by omega)) (by rw [la, wd_cs]) (by rw [lb, wd_cs])
    (fun z hz => ?_) (fun t => ?_) ?_ ?_⟩
  · have := h.left (-1 - z).toNat
    rwa [Int.toNat_of_nonneg (by omega), show -1 - (-1 - z) = z by ring] at this
  · have := h.right t
    rwa [la, lb, zero_add, zero_add, Int.toNat_of_nonneg pa.le, Int.toNat_of_nonneg pb.le]
  · rw [List.head?_eq_getElem?, List.head?_eq_getElem?, Anc.getD_cs (by omega),
      Anc.getD_cs (by omega)]
    simpa using h.ne0
  · rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, la, lb, Anc.getD_cs (by omega),
      Anc.getD_cs (by omega), show ((a.toNat - 1 : ℕ) : ℤ) = a - 1 by omega,
      show ((b.toNat - 1 : ℕ) : ℤ) = b - 1 by omega]
    simpa using h.neR

/-- The core states, by lag (kernel `decide`). -/
theorem core_lists : ∀ e ∈ coreTable,
    (e.1.1.length = e.1.2.length ∧ e.1 ∈ [(w "122", w "221"), (w "221", w "122"),
      (w "11212", w "21211"), (w "21211", w "11212"), (w "12112", w "21121"),
      (w "21121", w "12112")]) ∨
    ((e.1.1.length + 2 = e.1.2.length ∨ e.1.2.length + 2 = e.1.1.length) ∧
      e.1 ∈ [(w "212", w "11221"), (w "11221", w "212"), (w "212", w "12211"),
        (w "12211", w "212")]) := by decide

/-- **Corollary C.** Suppose K has a parity lock. Let `x, y` be bi-asymptotic words of the
two-sided hull `Y` of K in distinct shift orbits: `x` agrees with `y` translated by `j` on a left
tail and by `k` on a right tail. Then, after a common translation by `m`, the first mismatch is at
site `0`, the maximal right agreement starts at positive cuts `a, b` with `b - a = k - j`, and
either `a = b` and the central strings are 122 / 221, 11212 / 21211 or 12112 / 21121, or
`|a - b| = 2` and they are 212 / 11221 or 212 / 12211 (either order). -/
theorem corollaryC {H : ℕ} (hL : PL.Lock H) {x y : ℤ → Bool} (hx : x ∈ Yh) (hy : y ∈ Yh)
    (hne : orb x ≠ orb y) {j k : ℤ} (hB : BiAs x y j k) :
    ∃ m a b, 0 < a ∧ 0 < b ∧ b - a = k - j ∧ BA (sh m x) (sh (j + m) y) a b ∧
      ((a = b ∧ (cs (sh m x) a, cs (sh (j + m) y) b) ∈
          [(w "122", w "221"), (w "221", w "122"), (w "11212", w "21211"),
            (w "21211", w "11212"), (w "12112", w "21121"), (w "21121", w "12112")]) ∨
        (|a - b| = 2 ∧ (cs (sh m x) a, cs (sh (j + m) y) b) ∈
          [(w "212", w "11221"), (w "11221", w "212"), (w "212", w "12211"),
            (w "12211", w "212")])) := by
  obtain ⟨N, hl, hr⟩ := hB
  have e1 : ∀ d, x ≠ sh d (sh j y) := fun d hd => hne (by
    rw [hd, sh_sh]; exact (orb_eq.2 ⟨_, rfl⟩).symm)
  obtain ⟨m, a, hh⟩ := exists_normal (x := x) (y := sh j y) (d := k - j) (N := N)
    (by simpa [sh_zero] using e1 0) (e1 _) hl
    (fun i hi => by rw [hr i hi]; simp only [sh]; congr 1; ring)
  rw [sh_sh] at hh
  obtain ⟨pa, pb, hc⟩ := corC_normal hL (Yh_sh hx m) (Yh_sh hy (j + m)) hh
  refine ⟨m, a, a + (k - j), pa, pb, by ring, hh, ?_⟩
  obtain ⟨e, he, hee⟩ := mem_of_inCore hc
  have hcl := core_lists e he
  rw [hee] at hcl
  have la : (cs (sh m x) a).length = a.toNat := by simp [cs]
  have lb : (cs (sh (j + m) y) (a + (k - j))).length = (a + (k - j)).toNat := by simp [cs]
  simp only [la, lb] at hcl
  rcases hcl with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by omega, h2⟩
  · refine Or.inr ⟨?_, h2⟩
    rcases h1 with h1 | h1
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega

end FC
end Kol
