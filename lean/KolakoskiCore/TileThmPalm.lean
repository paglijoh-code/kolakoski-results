import Foundations
import KolakoskiCore.TileThm
import KolakoskiCore.DensityBound

/-!
# Published note `density/tile-theorem`: Theorem T

The note's §2 proves `2ĝ ≤ F_j / (1.5 − ĝ)ʲ` by a Palm derivative chain on the space `X` of
smooth bi-infinite sequences. This file formalizes that proof.

* Sequences are `x : ℤ → Bool` (`false` = 1, `true` = 2), and `X = Xs` is the set of sequences
  every finite factor of which is finite smooth (`Kol.DB.Smooth`, the note's definition).
* `rs x k` is the `k`-th run start of `x` (`rs x 0 = 0` when a run starts at `0`), and `Dz x` is
  the two-sided run-length sequence, aligned so that the run starting at `0` gives letter `0`.
  For `x ∈ X` with a run start at `0`, `Dz x ∈ X` (`Dz_mem_Xs`).
* `blk j x` is the level-`j` block at `0` and `Aset j` the set of level-`j` block starts. Every
  block is a tile `W c ts` of depth `j` (`blk_eq_W`); the block at a block start is the word
  read from `0`, the next block start is at its length, and none lies in between (`block`).
* `Palm μ` is the normalised run-start measure pushed forward by `Dz` (the note's `μ_i`). It is
  again a shift-invariant probability measure on `X` (`Palm_mem_MX`), and Kac's identity
  `μ(run starts) · (1 + Palm μ [2]) = 1` holds (`kac`).
* The tower identity over `Aset j` (from `MeasureTheory.lintegral_hitSet_eq_tsum`), and
  `μ(Aset j) = Π μ_i(run starts)`, give `2|μ[2] − ½| ≤ F_j / Π (1 + μ_i[2])` for every
  `μ ∈ M(X)` (`thmT_measure`), hence **Theorem T** (`thmT`).
-/

namespace Kol.TT

open Kol List

/-! ### Shifts, run starts and the two-sided derivative -/

/-- The shift by `k`: `zsh k x z = x (z + k)`. -/
def zsh (k : ℤ) (x : ℤ → Bool) : ℤ → Bool := fun z => x (z + k)

@[simp] lemma zsh_apply (k : ℤ) (x : ℤ → Bool) (z : ℤ) : zsh k x z = x (z + k) := rfl

lemma zsh_zsh (a b : ℤ) (x : ℤ → Bool) : zsh a (zsh b x) = zsh (a + b) x := by
  funext z; simp only [zsh_apply]; congr 1; ring

@[simp] lemma zsh_zero (x : ℤ → Bool) : zsh 0 x = x := by funext z; simp

/-- No three equal consecutive letters. -/
def NoTri (x : ℤ → Bool) : Prop := ∀ z, ¬ (x z = x (z + 1) ∧ x (z + 1) = x (z + 2))

lemma NoTri.zsh {x : ℤ → Bool} (hx : NoTri x) (k : ℤ) : NoTri (zsh k x) := by
  intro z h
  apply hx (z + k)
  simp only [zsh_apply] at h
  rw [show z + k + 1 = z + 1 + k by ring, show z + k + 2 = z + 2 + k by ring]
  exact h

/-- A run of `x` starts at `p`. -/
def IsRS (x : ℤ → Bool) (p : ℤ) : Prop := x (p - 1) ≠ x p

lemma isRS_zsh {x : ℤ → Bool} {k p : ℤ} : IsRS (zsh k x) p ↔ IsRS x (p + k) := by
  simp only [IsRS, zsh_apply]
  rw [show p - 1 + k = p + k - 1 by ring]

/-- The next run start after the run start `p`. -/
def nxt (x : ℤ → Bool) (p : ℤ) : ℤ := p + if x p = x (p + 1) then 2 else 1

/-- The run start before the run start `p`. -/
def prv (x : ℤ → Bool) (p : ℤ) : ℤ := p - if x (p - 2) = x (p - 1) then 2 else 1

lemma nxt_zsh (x : ℤ → Bool) (k p : ℤ) : nxt (zsh k x) p = nxt x (p + k) - k := by
  simp only [nxt, zsh_apply, show p + 1 + k = p + k + 1 by ring]
  split_ifs <;> ring

lemma prv_zsh (x : ℤ → Bool) (k p : ℤ) : prv (zsh k x) p = prv x (p + k) - k := by
  simp only [prv, zsh_apply, show p - 2 + k = p + k - 2 by ring,
    show p - 1 + k = p + k - 1 by ring]
  split_ifs <;> ring

section RunStarts

variable {x : ℤ → Bool} (hx : NoTri x)
include hx

lemma isRS_nxt {p : ℤ} : IsRS x (nxt x p) := by
  unfold nxt IsRS
  split_ifs with h
  · rw [show p + 2 - 1 = p + 1 by ring]
    intro h'
    exact hx p ⟨h, h'⟩
  · rw [show p + 1 - 1 = p by ring]; exact h

lemma isRS_prv {p : ℤ} : IsRS x (prv x p) := by
  unfold prv IsRS
  split_ifs with h
  · rw [show p - 2 - 1 = p - 3 by ring]
    intro h'
    exact hx (p - 3) ⟨by rw [show p - 3 + 1 = p - 2 by ring]; exact h',
      by rw [show p - 3 + 1 = p - 2 by ring, show p - 3 + 2 = p - 1 by ring]; exact h⟩
  · rw [show p - 1 - 1 = p - 2 by ring]; exact h

omit hx in
lemma prv_nxt {p : ℤ} (hp : IsRS x p) : prv x (nxt x p) = p := by
  by_cases h : x p = x (p + 1)
  · have e : nxt x p = p + 2 := by simp [nxt, h]
    rw [e]; unfold prv
    rw [ite_eq_left (by
      rw [show p + 2 - 2 = p by ring, show p + 2 - 1 = p + 1 by ring]; exact h)]
    ring
  · have e : nxt x p = p + 1 := by simp [nxt, h]
    rw [e]; unfold prv
    rw [ite_eq_right (by
      rw [show p + 1 - 2 = p - 1 by ring, show p + 1 - 1 = p by ring]; exact hp)]
    ring

omit hx in
lemma nxt_prv {p : ℤ} (hp : IsRS x p) : nxt x (prv x p) = p := by
  by_cases h : x (p - 2) = x (p - 1)
  · have e : prv x p = p - 2 := by simp [prv, h]
    rw [e]; unfold nxt
    rw [ite_eq_left (by rw [show p - 2 + 1 = p - 1 by ring]; exact h)]
    ring
  · have e : prv x p = p - 1 := by simp [prv, h]
    rw [e]; unfold nxt
    rw [ite_eq_right (by rw [show p - 1 + 1 = p by ring]; exact hp)]
    ring

end RunStarts

/-- The `k`-th run start, counted from `0` (meaningful when a run starts at `0`). -/
def rs (x : ℤ → Bool) (k : ℤ) : ℤ :=
  if 0 ≤ k then (nxt x)^[k.toNat] 0 else (prv x)^[(-k).toNat] 0

@[simp] lemma rs_zero (x : ℤ → Bool) : rs x 0 = 0 := by simp [rs]

lemma isRS_nxt_iterate {x : ℤ → Bool} (hx : NoTri x) {p : ℤ} (hp : IsRS x p) (n : ℕ) :
    IsRS x ((nxt x)^[n] p) := by
  induction n with
  | zero => exact hp
  | succ n ih => rw [Function.iterate_succ_apply']; exact isRS_nxt hx

lemma isRS_prv_iterate {x : ℤ → Bool} (hx : NoTri x) {p : ℤ} (hp : IsRS x p) (n : ℕ) :
    IsRS x ((prv x)^[n] p) := by
  induction n with
  | zero => exact hp
  | succ n ih => rw [Function.iterate_succ_apply']; exact isRS_prv hx

lemma isRS_rs {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (k : ℤ) : IsRS x (rs x k) := by
  unfold rs; split_ifs
  · exact isRS_nxt_iterate hx h0 _
  · exact isRS_prv_iterate hx h0 _

lemma rs_succ {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (k : ℤ) :
    rs x (k + 1) = nxt x (rs x k) := by
  rcases le_or_gt 0 k with hk | hk
  · simp only [rs, hk, show (0 : ℤ) ≤ k + 1 by omega, ↓reduceIte]
    rw [show (k + 1).toNat = k.toNat + 1 by omega, Function.iterate_succ_apply']
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -k = m + 1 := ⟨(-k - 1).toNat, by omega⟩
    have e1 : rs x k = prv x ((prv x)^[m] 0) := by
      simp only [rs, show ¬ (0 : ℤ) ≤ k by omega, ↓reduceIte]
      rw [show (-k).toNat = m + 1 by omega, Function.iterate_succ_apply']
    have e2 : rs x (k + 1) = (prv x)^[m] 0 := by
      unfold rs
      split_ifs with h
      · have : m = 0 := by omega
        subst this
        simp [show (k + 1).toNat = 0 by omega]
      · rw [show (-(k + 1)).toNat = m by omega]
    rw [e1, e2, nxt_prv (isRS_prv_iterate hx h0 m)]

lemma rs_pred {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (k : ℤ) :
    rs x (k - 1) = prv x (rs x k) := by
  have := rs_succ hx h0 (k - 1)
  rw [sub_add_cancel] at this
  rw [this, prv_nxt (isRS_rs hx h0 _)]

lemma rs_shift {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (a k : ℤ) :
    rs (zsh (rs x a) x) k = rs x (a + k) - rs x a := by
  have hy : NoTri (zsh (rs x a) x) := hx.zsh _
  have hy0 : IsRS (zsh (rs x a) x) 0 := isRS_zsh.mpr (by simpa using isRS_rs hx h0 a)
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [rs_succ hy hy0, nxt_zsh, ih, sub_add_cancel, ← add_assoc, rs_succ hx h0]
  | pred k ih =>
      rw [rs_pred hy hy0, prv_zsh, ih, sub_add_cancel, add_sub_assoc', rs_pred hx h0]

/-- The two-sided run-length sequence, aligned at the run starting at `0`
(`true` = a run of length 2). -/
def Dz (x : ℤ → Bool) : ℤ → Bool := fun k => decide (x (rs x k) = x (rs x k + 1))

lemma Dz_shift {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (a : ℤ) :
    Dz (zsh (rs x a) x) = zsh a (Dz x) := by
  funext k
  simp only [Dz, zsh_apply, rs_shift hx h0]
  rw [sub_add_cancel, show rs x (a + k) - rs x a + 1 + rs x a = rs x (a + k) + 1 by ring,
    add_comm a k]

lemma rs_succ_eq {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (k : ℤ) :
    rs x (k + 1) = rs x k + (val (Dz x k) : ℤ) := by
  rw [rs_succ hx h0, nxt, Dz]
  by_cases h : x (rs x k) = x (rs x k + 1) <;> simp [h, val]

lemma rs_lt_succ {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (k : ℤ) :
    rs x k < rs x (k + 1) := by
  rw [rs_succ_eq hx h0]; have : 0 < val (Dz x k) := by cases Dz x k <;> simp [val]
  omega

lemma rs_nonneg {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (n : ℕ) : 0 ≤ rs x n := by
  induction n with
  | zero => simp
  | succ n ih => have := rs_lt_succ hx h0 n; push_cast; omega

lemma letter_rs_succ {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (k : ℤ) :
    x (rs x (k + 1)) = !x (rs x k) := by
  have hrs := isRS_rs hx h0 (k + 1)
  unfold IsRS at hrs
  have : x (rs x (k + 1) - 1) = x (rs x k) := by
    rw [rs_succ_eq hx h0]
    unfold Dz
    by_cases h : x (rs x k) = x (rs x k + 1)
    · simp only [h, decide_true, val_true]
      rw [show rs x k + ((2 : ℕ) : ℤ) - 1 = rs x k + 1 by push_cast; ring]
    · simp only [h, decide_false, val_false]
      rw [show rs x k + ((1 : ℕ) : ℤ) - 1 = rs x k by push_cast; ring]
  rw [this] at hrs
  cases h1 : x (rs x (k + 1)) <;> cases h2 : x (rs x k) <;> simp_all

lemma letter_rs {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (n : ℕ) :
    x (rs x n) = (x 0 ^^ n.bodd) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, letter_rs_succ hx h0, ih,
        Nat.bodd_succ]
      cases x 0 <;> cases n.bodd <;> rfl

/-! ### Words read from a sequence -/

/-- The word of length `n` read from position `a`. -/
def wd (x : ℤ → Bool) (a : ℤ) (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n => x (a + i)

@[simp] lemma length_wd (x : ℤ → Bool) (a : ℤ) (n : ℕ) : (wd x a n).length = n := by
  simp [wd]

lemma wd_succ (x : ℤ → Bool) (a : ℤ) (n : ℕ) : wd x a (n + 1) = wd x a n ++ [x (a + n)] := by
  rw [wd, wd, List.ofFn_succ_last]; simp

lemma wd_add (x : ℤ → Bool) (a : ℤ) (m n : ℕ) :
    wd x a (m + n) = wd x a m ++ wd x (a + m) n := by
  induction n with
  | zero => simp [wd]
  | succ n ih =>
      rw [← add_assoc, wd_succ, ih, wd_succ, append_assoc]
      congr 3; push_cast; ring_nf

lemma wd_zsh (x : ℤ → Bool) (k a : ℤ) (n : ℕ) : wd (zsh k x) a n = wd x (a + k) n := by
  simp only [wd, zsh_apply]
  congr 1; funext i; congr 1; ring

@[simp] lemma wd_zero (x : ℤ → Bool) (a : ℤ) : wd x a 0 = [] := by simp [wd]

lemma wd_one (x : ℤ → Bool) (a : ℤ) : wd x a 1 = [x a] := by
  simp [wd]

/-- Between consecutive run starts the letters repeat. -/
lemma wd_run (x : ℤ → Bool) (k : ℤ) :
    wd x (rs x k) (val (Dz x k)) = replicate (val (Dz x k)) (x (rs x k)) := by
  unfold Dz
  by_cases h : x (rs x k) = x (rs x k + 1)
  · simp only [h, decide_true, val_true]
    rw [show (2 : ℕ) = 1 + 1 from rfl, wd_succ, wd_one]
    simp [h]
  · simp only [h, decide_false, val_false, wd_one, replicate_one]

/-- The word over the first `n` runs is the expansion of the first `n` run lengths. -/
lemma wd_rs {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (n : ℕ) :
    wd x 0 (rs x n).toNat = E (x 0) (wd (Dz x) 0 n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hn := rs_nonneg hx h0 n
      have e : (rs x ((n + 1 : ℕ) : ℤ)).toNat = (rs x n).toNat + val (Dz x n) := by
        rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, rs_succ_eq hx h0]; omega
      rw [e, wd_add, ih, wd_succ, E_append, length_wd,
        show (0 : ℤ) + ((rs x n).toNat : ℤ) = rs x n by omega, wd_run, letter_rs hx h0]
      simp [E, zero_add]

/-- Run starts in `[0, rs x n)` are among `rs x 0, …, rs x (n - 1)`. -/
lemma exists_rs_of_isRS {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) {k : ℤ}
    (hk : IsRS x k) (hk0 : 0 ≤ k) (n : ℕ) (hkn : k < rs x n) : ∃ m < n, k = rs x m := by
  induction n with
  | zero => simp at hkn; omega
  | succ n ih =>
      by_cases hlt : k < rs x n
      · obtain ⟨m, hm, rfl⟩ := ih hlt; exact ⟨m, by omega, rfl⟩
      · rcases eq_or_lt_of_le (not_lt.mp hlt) with heq | hgt
        · exact ⟨n, by omega, heq.symm⟩
        · exfalso
          rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, rs_succ_eq hx h0] at hkn
          unfold Dz at hkn
          by_cases h : x (rs x n) = x (rs x n + 1)
          · simp only [h, decide_true, val_true] at hkn
            have hk1 : k = rs x n + 1 := by push_cast at hkn; omega
            subst hk1; apply hk; rw [add_sub_cancel_right]; exact h
          · simp only [h, decide_false, val_false] at hkn; push_cast at hkn; omega

/-! ### Smooth sequences -/

/-- The note's `X`: every finite factor is finite smooth. -/
def Xs : Set (ℤ → Bool) := {x | ∀ (a : ℤ) (n : ℕ), DB.Smooth (wd x a n)}

lemma zsh_mem_Xs {x : ℤ → Bool} (hx : x ∈ Xs) (k : ℤ) : zsh k x ∈ Xs := fun a n => by
  rw [wd_zsh]; exact hx _ _

lemma noTri_of_mem_Xs {x : ℤ → Bool} (hx : x ∈ Xs) : NoTri x := by
  rintro z ⟨h1, h2⟩
  have hs := hx z 3
  have e : wd x z 3 = [x z, x (z + 1), x (z + 2)] := by
    rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, wd_succ, wd_succ, wd_one]
    norm_num
  rw [e, ← h2, ← h1] at hs
  have := hs 0 3 (by cases x z <;> decide)
  omega

lemma getLast?_E_ne (b : Bool) (v : List Bool) :
    (E b v).getLast? ≠ some (b ^^ v.length.bodd) := by
  induction v using List.reverseRecOn with
  | nil => simp [E]
  | append_singleton v y _ =>
      rw [E_append]
      have hy : 0 < val y := by cases y <;> simp [val]
      have hne : E (b ^^ v.length.bodd) [y] ≠ [] := by
        simp only [E, append_nil, ne_eq, replicate_eq_nil_iff]; omega
      rw [getLast?_append_of_ne_nil _ hne]
      simp only [E, append_nil, getLast?_replicate, length_append, length_singleton,
        Nat.bodd_succ]
      rw [ite_eq_right (by omega)]
      cases b <;> cases v.length.bodd <;> simp

/-- The factor around the first `n` runs, with one letter on each side, has derivative equal
to the first `n` run lengths. -/
lemma Dw_wd {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (n : ℕ) :
    DB.Dw (wd x (-1) ((rs x n).toNat + 2)) = wd (Dz x) 0 n := by
  set v := wd (Dz x) 0 n with hv
  have hw : wd x (-1) ((rs x n).toNat + 2) =
      (!x 0) :: (E (x 0) v ++ [x 0 ^^ v.length.bodd]) := by
    rw [show (rs x n).toNat + 2 = 1 + ((rs x n).toNat + 1) by ring, wd_add, wd_one, wd_succ,
      show (-1 : ℤ) + ((1 : ℕ) : ℤ) = 0 by norm_num, wd_rs hx h0, length_wd,
      show (0 : ℤ) + ((rs x n).toNat : ℤ) = rs x n by have := rs_nonneg hx h0 n; omega,
      letter_rs hx h0]
    have : x (-1) = !x 0 := by
      have := h0; unfold IsRS at this; simp only [zero_sub] at this
      cases h : x 0 <;> simp_all
    simp [this, hv]
  have hrl : DB.rl (E (x 0) v ++ [x 0 ^^ v.length.bodd]) = v.map val ++ [1] := by
    rw [DB.rl_snoc, ite_eq_right (getLast?_E_ne _ _), DB.rl_E]
  have hhead : (E (x 0) v ++ [x 0 ^^ v.length.bodd]).head? ≠ some (!x 0) := by
    rcases v with _ | ⟨y, v⟩
    · simp [E]
    · rw [head?_append_of_ne_nil]
      · exact DB.head?_E _ _
      · have : 0 < val y := by cases y <;> simp [val]
        obtain ⟨n, hn⟩ : ∃ n, val y = n + 1 := ⟨val y - 1, by omega⟩
        simp [E, hn, replicate_succ]
  rw [hw, DB.Dw, DB.rl_cons, ite_eq_right hhead, hrl]
  simp only [DB.d1, head?_cons, ↓reduceIte, tail_cons, DB.dl, getLast?_append,
    getLast?_singleton, Option.some_or]
  simp only [dropLast_concat, map_map]
  conv_rhs => rw [← map_id v]
  congr 1; funext c; cases c <;> rfl

lemma smooth_Dw {w : List Bool} (h : DB.Smooth w) : DB.Smooth (DB.Dw w) := fun k => by
  have := h (k + 1); rwa [Function.iterate_succ_apply] at this

/-- **The derivative of a smooth sequence is smooth** (the note's §1). -/
theorem Dz_mem_Xs {x : ℤ → Bool} (hx : x ∈ Xs) (h0 : IsRS x 0) : Dz x ∈ Xs := by
  intro a n
  have hT := (noTri_of_mem_Xs hx)
  set y := zsh (rs x a) x
  have hy : NoTri y := hT.zsh _
  have hy0 : IsRS y 0 := isRS_zsh.mpr (by simpa using isRS_rs hT h0 a)
  have e : wd (Dz x) a n = wd (Dz y) 0 n := by
    rw [Dz_shift hT h0, wd_zsh, zero_add]
  rw [e, ← Dw_wd hy hy0]
  exact smooth_Dw ((zsh_mem_Xs hx _) _ _)

/-! ### Blocks -/

/-- The run starts at `0`. -/
def Bs : Set (ℤ → Bool) := {x | x (-1) ≠ x 0}

lemma mem_Bs_iff {x : ℤ → Bool} : x ∈ Bs ↔ IsRS x 0 := by
  simp [Bs, IsRS]

/-- The level-`j` block at `0`. -/
def blk : ℕ → (ℤ → Bool) → List Bool
  | 0, x => [x 0]
  | j + 1, x => E (x 0) (blk j (Dz x))

/-- The level-`j` block starts at `0`. -/
def Aset : ℕ → Set (ℤ → Bool)
  | 0 => Set.univ
  | j + 1 => Bs ∩ Dz ⁻¹' Aset j

/-- Every block is a tile of the same depth. -/
lemma blk_eq_W (j : ℕ) (x : ℤ → Bool) : ∃ c ts, ts.length = j ∧ blk j x = W c ts := by
  induction j generalizing x with
  | zero => exact ⟨x 0, [], rfl, rfl⟩
  | succ j ih =>
      obtain ⟨c, ts, hl, he⟩ := ih (Dz x)
      exact ⟨c, ts ++ [x 0], by simp [hl], by rw [blk, he, W, W, Wf_snoc]⟩

/-- **Blocks.** At a level-`j` block start of a smooth sequence, the block is the word read from
`0`, the next block start is at its length, and there is none in between. -/
theorem block (j : ℕ) {x : ℤ → Bool} (hx : x ∈ Xs) (hA : x ∈ Aset j) :
    wd x 0 (blk j x).length = blk j x ∧
      (∀ k : ℕ, 0 < k → k < (blk j x).length → zsh k x ∉ Aset j) ∧
      zsh (blk j x).length x ∈ Aset j := by
  induction j generalizing x with
  | zero => exact ⟨by simp [blk, wd_one], fun k h1 h2 => by simp [blk] at h2; omega, trivial⟩
  | succ j ih =>
      obtain ⟨hB, hD⟩ := hA
      have h0 : IsRS x 0 := mem_Bs_iff.mp hB
      have hT := (noTri_of_mem_Xs hx)
      obtain ⟨ha, hb, hc⟩ := ih (Dz_mem_Xs hx h0) hD
      set ℓ := (blk j (Dz x)).length
      have hw := wd_rs hT h0 ℓ
      rw [ha] at hw
      have hlen : (blk (j + 1) x).length = (rs x ℓ).toNat := by
        rw [blk, ← hw, length_wd]
      have hL : (((blk (j + 1) x).length : ℕ) : ℤ) = rs x ℓ := by
        rw [hlen]; have := rs_nonneg hT h0 ℓ; omega
      refine ⟨by rw [hlen, hw, blk], ?_, ?_⟩
      · intro k hk0 hk hkA
        obtain ⟨hkB, hkD⟩ := hkA
        have hkRS : IsRS x k := by
          have := mem_Bs_iff.mp hkB; rwa [isRS_zsh, zero_add] at this
        obtain ⟨m, hm, hkm⟩ := exists_rs_of_isRS hT h0 hkRS (by omega) ℓ (by omega)
        have hm0 : 0 < m := by
          rcases Nat.eq_zero_or_pos m with rfl | h
          · simp at hkm; omega
          · exact h
        apply hb m hm0 hm
        rw [← Dz_shift hT h0, ← hkm]; exact hkD
      · rw [hL]
        refine ⟨mem_Bs_iff.mpr (isRS_zsh.mpr (by simpa using isRS_rs hT h0 ℓ)), ?_⟩
        show Dz (zsh (rs x ℓ) x) ∈ Aset j
        rw [Dz_shift hT h0]; exact hc

/-- Every smooth sequence reaches a level-`j` block start. -/
theorem exists_zsh_mem_Aset (j : ℕ) {x : ℤ → Bool} (hx : x ∈ Xs) :
    ∃ n : ℕ, zsh n x ∈ Aset j := by
  induction j generalizing x with
  | zero => exact ⟨0, trivial⟩
  | succ j ih =>
      obtain ⟨p, hp, hpB⟩ : ∃ p : ℕ, p ≤ 1 ∧ zsh p x ∈ Bs := by
        by_cases h : x ∈ Bs
        · exact ⟨0, by omega, by simpa using h⟩
        · refine ⟨1, le_rfl, ?_⟩
          simp only [Bs, Set.mem_ofPred_eq, not_not] at h
          simp only [Bs, Set.mem_ofPred_eq, zsh_apply, Nat.cast_one]
          norm_num
          intro h'
          exact (noTri_of_mem_Xs hx) (-1) ⟨h, by norm_num; exact h'⟩
      set z := zsh p x
      have hz : z ∈ Xs := zsh_mem_Xs hx _
      have hz0 : IsRS z 0 := mem_Bs_iff.mp hpB
      obtain ⟨n, hn⟩ := ih (Dz_mem_Xs hz hz0)
      have hnn := rs_nonneg (noTri_of_mem_Xs hz) hz0 n
      refine ⟨(rs z n).toNat + p, ?_⟩
      have e : zsh (((rs z n).toNat + p : ℕ) : ℤ) x = zsh (rs z n) z := by
        rw [zsh_zsh]; congr 1; push_cast; omega
      rw [e]
      refine ⟨mem_Bs_iff.mpr (isRS_zsh.mpr (by simpa using isRS_rs (noTri_of_mem_Xs hz) hz0 n)), ?_⟩
      show Dz (zsh (rs z n) z) ∈ Aset j
      rw [Dz_shift (noTri_of_mem_Xs hz) hz0]; exact hn

lemma length_E_le (b : Bool) (w : List Bool) : (E b w).length ≤ 2 * w.length := by
  induction w generalizing b with
  | nil => simp [E]
  | cons c w ih =>
      have := ih (!b)
      have : val c ≤ 2 := by cases c <;> simp [val]
      simp only [E, length_append, length_replicate, length_cons]; omega

lemma one_le_length_E (b : Bool) {w : List Bool} (hw : 1 ≤ w.length) : 1 ≤ (E b w).length := by
  rcases w with _ | ⟨c, w⟩
  · simp at hw
  · have : 1 ≤ val c := by cases c <;> simp [val]
    simp only [E, length_append, length_replicate]; omega

lemma length_blk_le (j : ℕ) (x : ℤ → Bool) : (blk j x).length ≤ 2 ^ j := by
  induction j generalizing x with
  | zero => simp [blk]
  | succ j ih =>
      rw [blk, pow_succ]
      have := length_E_le (x 0) (blk j (Dz x)); have := ih (Dz x); omega

lemma one_le_length_blk (j : ℕ) (x : ℤ → Bool) : 1 ≤ (blk j x).length := by
  induction j generalizing x with
  | zero => simp [blk]
  | succ j ih => exact one_le_length_E _ (ih _)

/-- Every block has `|δ| ≤ F_j`. -/
lemma abs_d_blk_le {j : ℕ} {m : ℤ} (hF : IsF j m) (x : ℤ → Bool) : |d (blk j x)| ≤ m := by
  obtain ⟨c, ts, hl, he⟩ := blk_eq_W j x
  rw [he]
  rcases j with _ | j
  · rw [length_eq_zero_iff] at hl; subst hl
    have h1 := hF.1 true [] rfl
    cases c <;> simpa [W, Wf, d] using h1
  · exact F_abs hF c ts hl

/-! ### Measurability -/

open MeasureTheory Set
open scoped ENNReal

lemma measurable_two {β : Type*} [MeasurableSpace β] (φ : Bool × Bool → β) (p q : ℤ) :
    Measurable fun x : ℤ → Bool => φ (x p, x q) :=
  (measurable_of_countable φ).comp ((measurable_pi_apply p).prodMk (measurable_pi_apply q))

lemma measurable_at {β : Type*} [MeasurableSpace β] {F : ℤ → (ℤ → Bool) → β}
    (hF : ∀ p, Measurable (F p)) {g : (ℤ → Bool) → ℤ} (hg : Measurable g) :
    Measurable fun x => F (g x) x := by
  have : Measurable fun q : (ℤ → Bool) × ℤ => F q.2 q.1 :=
    measurable_from_prod_countable_left fun p => hF p
  exact this.comp (measurable_id.prodMk hg)

lemma measurable_zsh (k : ℤ) : Measurable (zsh k) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

lemma measurable_rs (k : ℤ) : Measurable fun x => rs x k := by
  have hn : ∀ n : ℕ, Measurable fun x => (nxt x)^[n] 0 := fun n => by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
        simp_rw [Function.iterate_succ_apply']
        exact measurable_at (F := fun p x => nxt x p)
          (fun p => measurable_two (fun q => p + if q.1 = q.2 then 2 else 1) p (p + 1)) ih
  have hp : ∀ n : ℕ, Measurable fun x => (prv x)^[n] 0 := fun n => by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
        simp_rw [Function.iterate_succ_apply']
        exact measurable_at (F := fun p x => prv x p)
          (fun p => measurable_two (fun q => p - if q.1 = q.2 then 2 else 1) (p - 2) (p - 1)) ih
  unfold rs; split_ifs
  · exact hn _
  · exact hp _

lemma measurable_Dz : Measurable Dz :=
  measurable_pi_iff.mpr fun k =>
    measurable_at (F := fun p x => decide (x p = x (p + 1)))
      (fun p => measurable_two (fun q => decide (q.1 = q.2)) p (p + 1)) (measurable_rs k)

lemma measurableSet_wd (a : ℤ) (n : ℕ) (P : List Bool → Prop) :
    MeasurableSet {x : ℤ → Bool | P (wd x a n)} := by
  have hm : Measurable fun x : ℤ → Bool => fun i : Fin n => x (a + i) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  exact hm (Set.to_countable {g : Fin n → Bool | P (List.ofFn g)}).measurableSet

lemma measurableSet_Xs : MeasurableSet Xs := by
  have : Xs = ⋂ a : ℤ, ⋂ n : ℕ, {x | DB.Smooth (wd x a n)} := by ext; simp [Xs]
  rw [this]
  exact .iInter fun a => .iInter fun n => measurableSet_wd a n _

lemma measurableSet_two (P : Bool → Bool → Prop) (p q : ℤ) :
    MeasurableSet {x : ℤ → Bool | P (x p) (x q)} :=
  measurable_two id p q (Set.to_countable {r : Bool × Bool | P r.1 r.2}).measurableSet

lemma measurableSet_Bs : MeasurableSet Bs := measurableSet_two (· ≠ ·) (-1) 0

lemma measurableSet_Aset (j : ℕ) : MeasurableSet (Aset j) := by
  induction j with
  | zero => exact MeasurableSet.univ
  | succ j ih => exact measurableSet_Bs.inter (measurable_Dz ih)

/-! ### Invariant measures and the Palm chain -/

/-- The note's `M(X)`: shift-invariant probability measures carried by `X`. -/
def MX : Set (Measure (ℤ → Bool)) :=
  {μ | IsProbabilityMeasure μ ∧ MeasurePreserving (zsh 1) μ μ ∧ μ Xsᶜ = 0}

/-- The frequency `μ[2]` of the letter `2` (`true`). -/
noncomputable def freq (μ : Measure (ℤ → Bool)) : ℝ := μ.real {x | x 0 = true}

/-- The Palm derivative: the normalised run-start measure pushed forward by `Dz`. -/
noncomputable def Palm (μ : Measure (ℤ → Bool)) : Measure (ℤ → Bool) :=
  (μ Bs)⁻¹ • (μ.restrict Bs).map Dz

lemma Palm_apply (μ : Measure (ℤ → Bool)) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    Palm μ S = (μ Bs)⁻¹ * μ (Bs ∩ Dz ⁻¹' S) := by
  rw [Palm, smul_apply, Measure.map_apply measurable_Dz hS,
    Measure.restrict_apply (measurable_Dz hS), inter_comm, smul_eq_mul]

lemma zsh_one_iterate (n : ℕ) : (zsh 1)^[n] = zsh n := by
  induction n with
  | zero => funext x; simp
  | succ n ih =>
      rw [Function.iterate_succ', ih]; funext x; simp only [Function.comp_apply, zsh_zsh]
      congr 1; push_cast; ring

section MX

variable {μ : Measure (ℤ → Bool)} (hμ : μ ∈ MX)
include hμ

lemma MX.prob : IsProbabilityMeasure μ := hμ.1

lemma MX.preimage {n : ℕ} {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    μ (zsh n ⁻¹' S) = μ S := by
  rw [← zsh_one_iterate]; exact (hμ.2.1.iterate n).measure_preimage hS.nullMeasurableSet

lemma MX.null_of_subset {S : Set (ℤ → Bool)} (h : S ∩ Xs = ∅) : μ S = 0 := by
  refine measure_mono_null (fun x hx => ?_) hμ.2.2
  intro hX; exact (Set.eq_empty_iff_forall_notMem.mp h) x ⟨hx, hX⟩

/-- Kac at level one: `μ(B) + μ(B ∩ {x₀ = x₁}) = 1`. -/
lemma MX.kac : μ Bs + μ (Bs ∩ {x | x 0 = x 1}) = 1 := by
  have := MX.prob hμ
  have hC : MeasurableSet {x : ℤ → Bool | x 0 = x 1} := measurableSet_two (· = ·) 0 1
  have e1 : μ {x : ℤ → Bool | x 0 = x 1} = μ Bsᶜ := by
    rw [← MX.preimage hμ (n := 1) measurableSet_Bs.compl]
    congr 1; ext x; simp [Bs]
  have e2 : μ (Bs ∩ {x | x 0 = x 1}) = μ {x : ℤ → Bool | x 0 = x 1} := by
    have h := measure_inter_add_sdiff (μ := μ) {x : ℤ → Bool | x 0 = x 1} measurableSet_Bs
    rw [MX.null_of_subset hμ (S := {x : ℤ → Bool | x 0 = x 1} \ Bs), add_zero, inter_comm] at h
    · exact h
    ext x
    simp only [mem_inter_iff, mem_sdiff, Set.mem_ofPred_eq, Bs, ne_eq, not_not,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    exact noTri_of_mem_Xs h2 (-1) ⟨h1.2, by norm_num; exact h1.1⟩
  rw [e2, e1, measure_add_measure_compl measurableSet_Bs, measure_univ]

lemma MX.Bs_pos : μ Bs ≠ 0 := by
  intro h
  have := MX.kac hμ
  rw [h, zero_add, measure_mono_null inter_subset_left h] at this
  exact zero_ne_one this

omit hμ in
lemma Dz_preimage_zero : Dz ⁻¹' {y | y 0 = true} = {x : ℤ → Bool | x 0 = x 1} := by
  ext x; simp [Dz]

/-- **Kac's identity** `μ(B) (1 + μ₁[2]) = 1`. -/
theorem MX.kac_real : μ.real Bs * (1 + freq (Palm μ)) = 1 := by
  have := MX.prob hμ
  have hC : MeasurableSet {y : ℤ → Bool | y 0 = true} :=
    measurableSet_two (fun a _ => a = true) 0 0
  have hk : μ.real Bs + μ.real (Bs ∩ {x | x 0 = x 1}) = 1 := by
    rw [measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), MX.kac hμ,
      ENNReal.toReal_one]
  rw [freq, measureReal_def (Palm μ), Palm_apply μ hC, Dz_preimage_zero, ENNReal.toReal_mul,
    ENNReal.toReal_inv, mul_add, mul_one, ← mul_assoc, ← measureReal_def,
    mul_inv_cancel₀ (show μ.real Bs ≠ 0 by
      rw [measureReal_def]; exact ENNReal.toReal_ne_zero.mpr ⟨MX.Bs_pos hμ, measure_ne_top _ _⟩),
    one_mul,
    ← measureReal_def]
  exact hk

/-- The first-return map to the run starts preserves `μ` on run starts. -/
lemma MX.first_return {U : Set (ℤ → Bool)} (hU : MeasurableSet U) (hUB : U ⊆ Bs) :
    μ ((Bs ∩ {x | x 0 ≠ x 1} ∩ zsh 1 ⁻¹' U) ∪ ({x | x 0 = x 1} ∩ zsh 2 ⁻¹' U)) = μ U := by
  have hD : MeasurableSet {y : ℤ → Bool | y (-2) = y (-1)} := measurableSet_two (· = ·) (-2) (-1)
  have e1 : Bs ∩ {x | x 0 ≠ x 1} ∩ zsh 1 ⁻¹' U =
      zsh ((1 : ℕ) : ℤ) ⁻¹' (U \ {y | y (-2) = y (-1)}) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_sdiff, Set.mem_ofPred_eq, Bs, Nat.cast_one]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h3, by simpa using h1⟩
    · rintro ⟨h3, h4⟩
      have h5 := hUB h3
      simp only [Bs, Set.mem_ofPred_eq, zsh_apply] at h5
      norm_num at h5
      exact ⟨⟨by simpa using h4, h5⟩, h3⟩
  have e2 : {x | x 0 = x 1} ∩ zsh 2 ⁻¹' U = zsh ((2 : ℕ) : ℤ) ⁻¹' (U ∩ {y | y (-2) = y (-1)}) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, zsh_apply, Nat.cast_ofNat]
    norm_num; tauto
  have hdisj : Disjoint (Bs ∩ {x | x 0 ≠ x 1} ∩ zsh 1 ⁻¹' U) ({x | x 0 = x 1} ∩ zsh 2 ⁻¹' U) :=
    Set.disjoint_left.mpr fun x h1 h2 => h1.1.2 h2.1
  rw [measure_union hdisj ((measurableSet_two (· = ·) 0 1).inter (measurable_zsh 2 hU)), e1, e2,
    MX.preimage hμ (hU.diff hD), MX.preimage hμ (hU.inter hD), add_comm,
    measure_inter_add_sdiff _ hD]

omit hμ in
lemma rs_one {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) :
    rs x 1 = if x 0 = x 1 then 2 else 1 := by
  have := rs_succ hx h0 0
  simp only [zero_add, rs_zero] at this
  rw [this, nxt]; simp

/-- The Palm derivative of a measure in `M(X)` is in `M(X)`. -/
theorem MX.palm_mem : Palm μ ∈ MX := by
  have := MX.prob hμ
  have hB0 := MX.Bs_pos hμ
  refine ⟨⟨?_⟩, ⟨measurable_zsh 1, Measure.ext fun S hS => ?_⟩, ?_⟩
  · rw [Palm_apply μ MeasurableSet.univ, preimage_univ, inter_univ,
      ENNReal.inv_mul_cancel hB0 (measure_ne_top _ _)]
  · rw [Measure.map_apply (measurable_zsh 1) hS, Palm_apply μ (measurable_zsh 1 hS),
      Palm_apply μ hS]
    congr 1
    have hU : MeasurableSet (Bs ∩ Dz ⁻¹' S) := measurableSet_Bs.inter (measurable_Dz hS)
    rw [← MX.first_return hμ hU inter_subset_left, ← measure_inter_conull (t := Xs) hμ.2.2,
      ← measure_inter_conull (s := _ ∪ _) (t := Xs) hμ.2.2]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_union, mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hB, hS'⟩, hX⟩
      have hT := noTri_of_mem_Xs hX
      have h0 := mem_Bs_iff.mp hB
      have hsh := Dz_shift hT h0 1
      have h1 := isRS_rs hT h0 1
      rw [rs_one hT h0] at hsh h1
      refine ⟨?_, hX⟩
      by_cases h : x 0 = x 1
      · simp only [h, ↓reduceIte] at hsh h1
        refine Or.inr ⟨h, mem_Bs_iff.mpr (isRS_zsh.mpr (by simpa using h1)), ?_⟩
        rw [hsh]; exact hS'
      · simp only [h, ↓reduceIte] at hsh h1
        refine Or.inl ⟨⟨hB, h⟩, mem_Bs_iff.mpr (isRS_zsh.mpr (by simpa using h1)), ?_⟩
        rw [hsh]; exact hS'
    · rintro ⟨h | h, hX⟩
      · obtain ⟨⟨hB, h01⟩, -, hS'⟩ := h
        have hT := noTri_of_mem_Xs hX
        have h0 := mem_Bs_iff.mp hB
        have hsh := Dz_shift hT h0 1
        rw [rs_one hT h0] at hsh
        simp only [h01, ↓reduceIte] at hsh
        exact ⟨⟨hB, by rw [← hsh]; exact hS'⟩, hX⟩
      · obtain ⟨h01, -, hS'⟩ := h
        have hT := noTri_of_mem_Xs hX
        have hB : x ∈ Bs := fun h' => hT (-1) ⟨h', by norm_num; exact h01⟩
        have h0 := mem_Bs_iff.mp hB
        have hsh := Dz_shift hT h0 1
        rw [rs_one hT h0] at hsh
        simp only [h01, ↓reduceIte] at hsh
        exact ⟨⟨hB, by rw [← hsh]; exact hS'⟩, hX⟩
  · rw [Palm_apply μ measurableSet_Xs.compl, MX.null_of_subset hμ (S := Bs ∩ Dz ⁻¹' Xsᶜ), mul_zero]
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro h hX
    exact h.2 (Dz_mem_Xs hX (mem_Bs_iff.mp h.1))

lemma MX.Aset_succ (j : ℕ) : μ.real (Aset (j + 1)) = μ.real Bs * (Palm μ).real (Aset j) := by
  have := MX.prob hμ
  rw [measureReal_def (Palm μ), Palm_apply μ (measurableSet_Aset j), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, mul_inv_cancel_left₀]
  · rfl
  · rw [measureReal_def]; exact ENNReal.toReal_ne_zero.mpr ⟨MX.Bs_pos hμ, measure_ne_top _ _⟩

end MX

lemma MX.iterate_palm {μ : Measure (ℤ → Bool)} (hμ : μ ∈ MX) (i : ℕ) : Palm^[i] μ ∈ MX := by
  induction i with
  | zero => exact hμ
  | succ i ih => rw [Function.iterate_succ_apply']; exact MX.palm_mem ih

/-- `μ(A_j) = Π_{i<j} μ_i(B)`. -/
theorem MX.Aset_real {μ : Measure (ℤ → Bool)} (hμ : μ ∈ MX) (j : ℕ) :
    μ.real (Aset j) = ∏ i ∈ Finset.range j, (Palm^[i] μ).real Bs := by
  induction j generalizing μ with
  | zero =>
      have := MX.prob hμ
      simp [Aset]
  | succ j ih =>
      rw [MX.Aset_succ hμ, ih (MX.palm_mem hμ), Finset.prod_range_succ', mul_comm]
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id]

/-! ### The tower identity -/

lemma returnTime_Aset {j : ℕ} {x : ℤ → Bool} (hx : x ∈ Xs) (hA : x ∈ Aset j) :
    returnTime (zsh 1) (Aset j) x = ((blk j x).length : ℕ∞) := by
  obtain ⟨-, hb, hc⟩ := block j hx hA
  have hL := one_le_length_blk j x
  obtain ⟨n, hn⟩ : ∃ n, (blk j x).length = n + 1 := ⟨(blk j x).length - 1, by omega⟩
  rw [hn, returnTime_eq_succ_iff]
  refine ⟨?_, ?_⟩
  · intro i hi hA'
    rw [← Function.iterate_succ_apply, zsh_one_iterate] at hA'
    exact hb (i + 1) (by omega) (by omega) hA'
  · rw [zsh_one_iterate, ← hn]; exact hc

lemma mem_kacLevel_iff {j n : ℕ} {x : ℤ → Bool} (hx : x ∈ Xs) :
    x ∈ kacLevel (zsh 1) (Aset j) n ↔ x ∈ Aset j ∧ n < (blk j x).length := by
  constructor
  · rintro ⟨hA, hav⟩
    have := lt_returnTime_iff.mpr hav
    rw [returnTime_Aset hx hA] at this
    exact ⟨hA, by exact_mod_cast this⟩
  · rintro ⟨hA, hn⟩
    refine ⟨hA, lt_returnTime_iff.mp ?_⟩
    rw [returnTime_Aset hx hA]; exact_mod_cast hn

lemma sum_count (x : ℤ → Bool) (b : Bool) (L N : ℕ) :
    (∑ n ∈ Finset.range N, if n < L ∧ x n = b then 1 else 0) = (wd x 0 (min N L)).count b := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases h : N < L
      · rw [min_eq_left h.le, min_eq_left (by omega : N + 1 ≤ L), wd_succ, count_append,
          zero_add]
        by_cases hb : x N = b
        · simp [h, hb]
        · simp [h, hb]
      · rw [min_eq_right (by omega), min_eq_right (by omega)]; simp [h]

/-- **The tower bound** `|μ[2] − μ[1]| ≤ F_j μ(A_j)`. -/
theorem MX.tower {μ : Measure (ℤ → Bool)} (hμ : μ ∈ MX) {j : ℕ} {m : ℤ} (hF : IsF j m) :
    |2 * freq μ - 1| ≤ m * μ.real (Aset j) := by
  have := MX.prob hμ
  have hA := measurableSet_Aset j
  have hf : MeasurePreserving (zsh 1) μ μ := hμ.2.1
  have hK : ∀ n, MeasurableSet (kacLevel (zsh 1) (Aset j) n) :=
    measurableSet_kacLevel (measurable_zsh 1) hA
  have hT : ∀ (n : ℕ) (b : Bool), MeasurableSet {x : ℤ → Bool | x n = b} :=
    fun n b => measurableSet_two (fun a _ => a = b) n n
  have hT0 : ∀ b : Bool, MeasurableSet {x : ℤ → Bool | x 0 = b} :=
    fun b => measurableSet_two (fun a _ => a = b) 0 0
  have hsum : ∀ b, μ {x | x 0 = b} =
      ∑ n ∈ Finset.range (2 ^ j), μ (kacLevel (zsh 1) (Aset j) n ∩ {x | x n = b}) := by
    intro b
    have h := tsum_measure_kacLevel_inter hf hA (hT0 b)
    have hpre : ∀ n : ℕ, (zsh 1)^[n] ⁻¹' {x : ℤ → Bool | x 0 = b} = {x | x n = b} := by
      intro n; rw [zsh_one_iterate]; ext; simp
    simp_rw [hpre] at h
    rw [tsum_eq_sum (s := Finset.range (2 ^ j)) ?_, measure_inter_conull] at h
    · simpa using h.symm
    · refine measure_mono_null (t := Xsᶜ) (fun x hx => ?_) hμ.2.2
      intro hX
      apply hx
      obtain ⟨n, hn⟩ := exists_zsh_mem_Aset j hX
      exact mem_iUnion.2 ⟨n, by rw [mem_preimage, zsh_one_iterate]; exact hn⟩
    · intro n hn
      refine MX.null_of_subset hμ (Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_)
      obtain ⟨⟨hxK, -⟩, hX⟩ := hx
      have := ((mem_kacLevel_iff hX).mp hxK).2
      have := length_blk_le j x
      simp only [Finset.mem_range] at hn; omega
  let c : Bool → (ℤ → Bool) → ℝ≥0∞ := fun b x =>
    ∑ n ∈ Finset.range (2 ^ j), (kacLevel (zsh 1) (Aset j) n ∩ {x | x n = b}).indicator 1 x
  have hc_int : ∀ b, ∫⁻ x, c b x ∂μ = μ {x | x 0 = b} := by
    intro b
    rw [lintegral_finsetSum _ fun n _ => measurable_one.indicator ((hK n).inter (hT n b)), hsum b]
    exact Finset.sum_congr rfl fun n _ => lintegral_indicator_one ((hK n).inter (hT n b))
  have hc_val : ∀ b, ∀ x ∈ Xs,
      c b x = (Aset j).indicator (fun x => ((blk j x).count b : ℝ≥0∞)) x := by
    intro b x hX
    by_cases hxA : x ∈ Aset j
    · rw [indicator_of_mem hxA]
      have e : ∀ n : ℕ, (kacLevel (zsh 1) (Aset j) n ∩ {x | x n = b}).indicator
          (1 : (ℤ → Bool) → ℝ≥0∞) x =
          ((if n < (blk j x).length ∧ x n = b then 1 else 0 : ℕ) : ℝ≥0∞) := by
        intro n
        by_cases hn : n < (blk j x).length ∧ x n = b
        · have hm : x ∈ kacLevel (zsh 1) (Aset j) n ∩ {x | x n = b} :=
            ⟨(mem_kacLevel_iff hX).mpr ⟨hxA, hn.1⟩, hn.2⟩
          rw [Set.indicator_of_mem hm]; simp [hn]
        · have hm : x ∉ kacLevel (zsh 1) (Aset j) n ∩ {x | x n = b} :=
            fun h => hn ⟨((mem_kacLevel_iff hX).mp h.1).2, h.2⟩
          rw [Set.indicator_of_notMem hm]
          simp [hn]
      simp only [c, e]
      rw [← Nat.cast_sum, sum_count, min_eq_right (length_blk_le j x), (block j hX hxA).1]
    · rw [indicator_of_notMem hxA]
      refine Finset.sum_eq_zero fun n _ => indicator_of_notMem (fun h => hxA ?_) _
      exact h.1.1
  have hm0 : 0 ≤ m := le_trans (abs_nonneg _) (abs_d_blk_le hF (fun _ => true))
  have key : ∀ b, μ {x | x 0 = b} ≤ μ {x | x 0 = !b} + (m.toNat : ℝ≥0∞) * μ (Aset j) := by
    intro b
    rw [← hc_int b, ← hc_int (!b), ← lintegral_indicator_const hA,
      ← lintegral_add_right _ (measurable_const.indicator hA)]
    apply lintegral_mono_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμ.2.2] with x hx
    have hX : x ∈ Xs := by simpa using hx
    rw [hc_val b x hX, hc_val (!b) x hX]
    by_cases hxA : x ∈ Aset j
    · simp only [indicator_of_mem hxA]
      have hd := abs_le.mp (abs_d_blk_le hF x)
      unfold d at hd
      have : (blk j x).count b ≤ (blk j x).count (!b) + m.toNat := by
        cases b <;> simp only [Bool.not_false, Bool.not_true] <;> omega
      exact_mod_cast this
    · simp [indicator_of_notMem hxA]
  have hcompl : μ.real {x : ℤ → Bool | x 0 = false} = 1 - freq μ := by
    rw [freq, ← probReal_compl_eq_one_sub (hT0 true)]
    congr 1; ext x; simp
  have hreal : ∀ b, μ.real {x : ℤ → Bool | x 0 = b} ≤
      μ.real {x | x 0 = !b} + m * μ.real (Aset j) := by
    intro b
    have h := ENNReal.toReal_mono (by finiteness) (key b)
    rw [ENNReal.toReal_add (measure_ne_top _ _) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ← measureReal_def, ← measureReal_def, ← measureReal_def] at h
    have : ((m.toNat : ℕ) : ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg hm0
    rw [this] at h; exact h
  have h1 := hreal true
  have h2 := hreal false
  simp only [Bool.not_true, Bool.not_false] at h1 h2
  rw [hcompl] at h1 h2
  rw [freq] at *
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Theorem T -/

/-- The note's `ĝ = sup_{μ ∈ M(X)} |μ[2] − ½|`. -/
noncomputable def ghat : ℝ := sSup ((fun μ => |freq μ - 1 / 2|) '' MX)

lemma freq_mem_Icc {μ : Measure (ℤ → Bool)} [IsProbabilityMeasure μ] : freq μ ∈ Set.Icc 0 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

lemma abs_freq_le {μ : Measure (ℤ → Bool)} (hμ : μ ∈ MX) : |freq μ - 1 / 2| ≤ 1 / 2 := by
  have := MX.prob hμ
  obtain ⟨h0, h1⟩ := freq_mem_Icc (μ := μ)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma bddAbove_ghat : BddAbove ((fun μ => |freq μ - 1 / 2|) '' MX) :=
  ⟨1 / 2, by rintro _ ⟨μ, hμ, rfl⟩; exact abs_freq_le hμ⟩

lemma le_ghat {μ : Measure (ℤ → Bool)} (hμ : μ ∈ MX) : |freq μ - 1 / 2| ≤ ghat :=
  le_csSup bddAbove_ghat ⟨μ, hμ, rfl⟩

lemma ghat_le : ghat ≤ 1 / 2 :=
  Real.sSup_le (by rintro _ ⟨μ, hμ, rfl⟩; exact abs_freq_le hμ) (by norm_num)

/-- **Theorem T** (published note `density/tile-theorem`): for every depth `j`,
`2ĝ ≤ F_j / (3/2 − ĝ)ʲ`. -/
theorem thmT {j : ℕ} {m : ℤ} (hF : IsF j m) : 2 * ghat ≤ m / (3 / 2 - ghat) ^ j := by
  have hg := ghat_le
  have hpos : 0 < 3 / 2 - ghat := by linarith
  have hm0 : (0 : ℝ) ≤ m := by
    exact_mod_cast le_trans (abs_nonneg _) (abs_d_blk_le hF (fun _ => true))
  have per : ∀ μ ∈ MX, |freq μ - 1 / 2| ≤ m / (3 / 2 - ghat) ^ j / 2 := by
    intro μ hμ
    have ht := MX.tower hμ hF
    rw [MX.Aset_real hμ] at ht
    have hprod : ∏ i ∈ Finset.range j, (Palm^[i] μ).real Bs ≤ (1 / (3 / 2 - ghat)) ^ j := by
      rw [← Finset.card_range j, ← Finset.prod_const, Finset.card_range]
      apply Finset.prod_le_prod₀ (fun i _ => measureReal_nonneg)
      · intro i _
        have hk := MX.kac_real (MX.iterate_palm hμ i)
        have hnext := le_ghat (MX.iterate_palm hμ (i + 1))
        rw [Function.iterate_succ_apply'] at hnext
        have hle : 3 / 2 - ghat ≤ 1 + freq (Palm (Palm^[i] μ)) := by
          have := (abs_le.mp hnext).1; linarith
        rw [le_div_iff₀ hpos]
        calc (Palm^[i] μ).real Bs * (3 / 2 - ghat)
            ≤ (Palm^[i] μ).real Bs * (1 + freq (Palm (Palm^[i] μ))) :=
              mul_le_mul_of_nonneg_left hle measureReal_nonneg
          _ = 1 := hk
    have h2 : |2 * freq μ - 1| = 2 * |freq μ - 1 / 2| := by
      rw [show 2 * freq μ - 1 = 2 * (freq μ - 1 / 2) by ring, abs_mul, abs_two]
    rw [h2] at ht
    have h3 := ht.trans (mul_le_mul_of_nonneg_left hprod hm0)
    rw [one_div_pow, mul_one_div] at h3
    linarith
  have hsup : ghat ≤ m / (3 / 2 - ghat) ^ j / 2 :=
    Real.sSup_le (by rintro _ ⟨μ, hμ, rfl⟩; exact per μ hμ)
      (div_nonneg (div_nonneg hm0 (pow_pos hpos j).le) (by norm_num))
  linarith

lemma ghat_nonneg : 0 ≤ ghat :=
  Real.sSup_nonneg (by rintro _ ⟨μ, -, rfl⟩; exact abs_nonneg _)

/-- **The §3 Corollary, instantiated.** Given the imported bound (N) `ĝ ≤ 0.00008` and
`liminf F_j / 1.49992ʲ = 0`, every shift-invariant probability measure on the smooth sequences
gives the letter 2 frequency exactly `½`. -/
theorem freq_eq_half_of_criterion (F : ℕ → ℤ) (hF : ∀ j, IsF j (F j))
    (hN : ghat ≤ 8 / 100000)
    (hlim : ∀ ε > 0, ∀ J, ∃ j ≥ J, (F j : ℝ) < ε * (149992 / 100000) ^ j)
    {μ : Measure (ℤ → Bool)} (hμ : μ ∈ MX) : freq μ = 1 / 2 := by
  have h0 := corollary (fun j => (F j : ℝ)) ghat ghat_nonneg hN (fun j => thmT (hF j)) hlim
  have := le_ghat hμ
  rw [h0] at this
  linarith [abs_nonneg (freq μ - 1 / 2), abs_le.mp this]

end Kol.TT
