/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.OMThm

/-!
# The nested tiles around a site of a two-sided smooth word

`DD x` is the derivative of `x` read from the run containing the origin, `dig x` the digit of the
origin in its run (`0`: singleton, `1`: first of two, `2`: second of two), and `addr m x` the first
`m` digits along `x, DD x, DD (DD x), …`. The `m`-tile of the origin is `[tl m x, th m x)`.

* `tl_zsh`, `th_zsh`: shifting the origin inside the tile shifts the tile.
* `addr_eq`: the address determines the tile, and the word on it up to complement.
* `addr_zsh`: the address determines the addresses of the other sites of the tile.
* `tl_mem_Aset`, `th_mem_Aset`: the ends of the tile are level-`m` boundaries.
-/

namespace Kol
namespace TZ

open TT Set
open OM (cpl)

/-- Start of the run containing the origin (`-1` or `0`). -/
def st (x : ℤ → Bool) : ℤ := if x (-1) = x 0 then -1 else 0

/-- `x` read from the start of the run containing the origin. -/
def hd (x : ℤ → Bool) : ℤ → Bool := zsh (st x) x

/-- The derivative, pointed at the run containing the origin. -/
def DD (x : ℤ → Bool) : ℤ → Bool := Dz (hd x)

/-- Digit of the origin in its run. -/
def dig (x : ℤ → Bool) : Fin 3 := if x (-1) = x 0 then 2 else if x 0 = x 1 then 1 else 0

/-- The unlabelled `m`-address. -/
def addr (m : ℕ) (x : ℤ → Bool) : Fin m → Fin 3 := fun i => dig (DD^[i] x)

/-- Left end of the `m`-tile. -/
def tl : ℕ → (ℤ → Bool) → ℤ
  | 0, _ => 0
  | m + 1, x => st x + rs (hd x) (tl m (DD x))

/-- Right end of the `m`-tile. -/
def th : ℕ → (ℤ → Bool) → ℤ
  | 0, _ => 1
  | m + 1, x => st x + rs (hd x) (th m (DD x))

lemma st_cases (x : ℤ → Bool) : st x = -1 ∧ x (-1) = x 0 ∨ st x = 0 ∧ x (-1) ≠ x 0 := by
  by_cases h : x (-1) = x 0 <;> simp [st, h]

lemma addr_succ (m : ℕ) (x : ℤ → Bool) :
    addr (m + 1) x = Fin.cons (dig x) (addr m (DD x)) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [addr, Function.iterate_succ_apply]

variable {x y : ℤ → Bool}

lemma noTri_hd (hx : NoTri x) : NoTri (hd x) := hx.zsh _

lemma isRS_hd (hx : NoTri x) : IsRS (hd x) 0 := by
  rw [hd, isRS_zsh, zero_add, IsRS]
  rcases st_cases x with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [h]
  · intro h2; exact hx (-1 - 1) ⟨by rw [h2]; congr 1, by
      rw [show (-1 - 1 + 1 : ℤ) = -1 by ring, show (-1 - 1 + 2 : ℤ) = 0 by ring]; exact e⟩
  · exact e

lemma DD_mem_Xs (hx : x ∈ Xs) : DD x ∈ Xs :=
  Dz_mem_Xs (zsh_mem_Xs hx _) (isRS_hd (noTri_of_mem_Xs hx))

lemma strictMono_rs (hx : NoTri x) (h0 : IsRS x 0) : StrictMono (rs x) :=
  strictMono_int_of_lt_succ (rs_lt_succ hx h0)

lemma rs_succ_le (hx : NoTri x) (h0 : IsRS x 0) (k : ℤ) : rs x (k + 1) ≤ rs x k + 2 := by
  rw [rs_succ_eq hx h0]; cases Dz x k <;> simp [val]

lemma exists_idx {P : ℤ → ℤ} (hP : ∀ k, P k < P (k + 1)) (z : ℤ) :
    ∃ k, P k ≤ z ∧ z < P (k + 1) := by
  induction z using Int.inductionOn' (b := P 0) with
  | zero => exact ⟨0, le_rfl, by simpa using hP 0⟩
  | succ z _ ih =>
    obtain ⟨k, h1, h2⟩ := ih
    rcases lt_or_ge (z + 1) (P (k + 1)) with h | h
    · exact ⟨k, by omega, h⟩
    · exact ⟨k + 1, h, by have := hP (k + 1); omega⟩
  | pred z _ ih =>
    obtain ⟨k, h1, h2⟩ := ih
    rcases le_or_gt (P k) (z - 1) with h | h
    · exact ⟨k, h, by omega⟩
    · exact ⟨k - 1, by have := hP (k - 1); rw [sub_add_cancel] at this; omega,
        by rw [sub_add_cancel]; omega⟩

/-- The run of `x` containing the site `z` has index `k`. -/
def InRun (x : ℤ → Bool) (z k : ℤ) : Prop :=
  st x + rs (hd x) k ≤ z ∧ z < st x + rs (hd x) (k + 1)

lemma exists_inRun (hx : NoTri x) (z : ℤ) : ∃ k, InRun x z k := by
  obtain ⟨k, h1, h2⟩ := exists_idx (rs_lt_succ (noTri_hd hx) (isRS_hd hx)) (z - st x)
  exact ⟨k, by omega, by omega⟩

lemma InRun.cases (hx : NoTri x) {z k : ℤ} (h : InRun x z k) :
    z = st x + rs (hd x) k ∨
      (z = st x + rs (hd x) k + 1 ∧ hd x (rs (hd x) k) = hd x (rs (hd x) k + 1)) := by
  obtain ⟨h1, h2⟩ := h
  rw [rs_succ (noTri_hd hx) (isRS_hd hx), nxt] at h2
  split_ifs at h2 with h3
  · rcases (show z = st x + rs (hd x) k ∨ z = st x + rs (hd x) k + 1 by omega) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, h3⟩
  · exact Or.inl (by omega)

lemma InRun.st_eq (hx : NoTri x) {z k : ℤ} (h : InRun x z k) :
    st (zsh z x) = st x + rs (hd x) k - z := by
  have hr := isRS_rs (noTri_hd hx) (isRS_hd hx) k
  rcases h.cases hx with h1 | ⟨h1, h2⟩
  · have : zsh z x (-1) ≠ zsh z x 0 := by
      rw [IsRS] at hr
      have a1 : zsh z x (-1) = hd x (rs (hd x) k - 1) := by
        change x _ = x _; congr 1; omega
      have a2 : zsh z x 0 = hd x (rs (hd x) k) := by
        change x _ = x _; congr 1; omega
      rwa [a1, a2]
    rw [st, ite_eq_right this]; omega
  · have : zsh z x (-1) = zsh z x 0 := by
      have a1 : zsh z x (-1) = hd x (rs (hd x) k) := by
        change x _ = x _; congr 1; omega
      have a2 : zsh z x 0 = hd x (rs (hd x) k + 1) := by
        change x _ = x _; congr 1; omega
      rwa [a1, a2]
    rw [st, ite_eq_left this]; omega

lemma InRun.hd_eq (hx : NoTri x) {z k : ℤ} (h : InRun x z k) :
    hd (zsh z x) = zsh (rs (hd x) k) (hd x) := by
  rw [hd, h.st_eq hx, zsh_zsh]; conv_rhs => rw [hd, zsh_zsh]
  congr 1; simp only [hd]; ring

lemma InRun.DD_eq (hx : NoTri x) {z k : ℤ} (h : InRun x z k) : DD (zsh z x) = zsh k (DD x) := by
  rw [DD, h.hd_eq hx, Dz_shift (noTri_hd hx) (isRS_hd hx)]; rfl

lemma inRun_zero (hx : NoTri x) : InRun x 0 0 := by
  refine ⟨by rw [rs_zero]; rcases st_cases x with h | h <;> omega, ?_⟩
  rw [rs_succ (noTri_hd hx) (isRS_hd hx), rs_zero, nxt]
  rcases st_cases x with ⟨h, e⟩ | ⟨h, e⟩
  · have : hd x 0 = hd x (0 + 1) := by simpa [hd, h] using e
    rw [ite_eq_left this]; omega
  · split_ifs <;> omega

/-! ### The tile contains the origin, grows, and moves with the origin -/

lemma tl_nonpos_th_pos (m : ℕ) (hx : x ∈ Xs) : tl m x ≤ 0 ∧ 0 < th m x := by
  induction m generalizing x with
  | zero => simp [tl, th]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (DD_mem_Xs hx)
    have hN := noTri_of_mem_Xs hx
    have hm := (strictMono_rs (noTri_hd hN) (isRS_hd hN)).monotone
    obtain ⟨h3, h4⟩ := inRun_zero hN
    constructor
    · exact (add_le_add_right (hm h1) _).trans h3
    · exact h4.trans_le (add_le_add_right (hm (by omega)) _)

lemma tl_nonpos (m : ℕ) (hx : x ∈ Xs) : tl m x ≤ 0 := (tl_nonpos_th_pos m hx).1
lemma th_pos (m : ℕ) (hx : x ∈ Xs) : 0 < th m x := (tl_nonpos_th_pos m hx).2

lemma rs_bounds (hx : NoTri x) (h0 : IsRS x 0) (n : ℕ) :
    rs x n ≤ 2 * n ∧ -(2 * n) ≤ rs x (-(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := rs_succ_le hx h0 n
    have h2 := rs_succ_le hx h0 (-((n + 1 : ℕ) : ℤ))
    rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring] at h2
    push_cast at *; omega

lemma tile_bounds (m : ℕ) (hx : x ∈ Xs) : -(2 ^ m : ℤ) < tl m x ∧ th m x ≤ 2 ^ m := by
  induction m generalizing x with
  | zero => simp [tl, th]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (DD_mem_Xs hx)
    have hN := noTri_of_mem_Xs hx
    have a := tl_nonpos m (DD_mem_Xs hx)
    have b := th_pos m (DD_mem_Xs hx)
    have r1 := (rs_bounds (noTri_hd hN) (isRS_hd hN) (-tl m (DD x)).toNat).2
    have r2 := (rs_bounds (noTri_hd hN) (isRS_hd hN) (th m (DD x)).toNat).1
    rw [show -(((-tl m (DD x)).toNat : ℕ) : ℤ) = tl m (DD x) by omega] at r1
    rw [show (((th m (DD x)).toNat : ℕ) : ℤ) = th m (DD x) by omega] at r2
    have : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by ring
    simp only [tl, th]
    rcases st_cases x with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega

/-- A site of the `m + 1`-tile lies in a run whose index is in the `m`-tile of the derivative. -/
lemma idx_mem {m : ℕ} (hx : x ∈ Xs) {z k : ℤ} (hk : InRun x z k)
    (hz : tl (m + 1) x ≤ z ∧ z < th (m + 1) x) : tl m (DD x) ≤ k ∧ k < th m (DD x) := by
  have hN := noTri_of_mem_Xs hx
  have hm := strictMono_rs (noTri_hd hN) (isRS_hd hN)
  obtain ⟨h1, h2⟩ := hk
  simp only [tl, th] at hz
  constructor
  · have := hm.lt_iff_lt.mp (show rs (hd x) (tl m (DD x)) < rs (hd x) (k + 1) by omega); omega
  · exact hm.lt_iff_lt.mp (by omega)

lemma tile_zsh (m : ℕ) (hx : x ∈ Xs) {z : ℤ} (hz : tl m x ≤ z ∧ z < th m x) :
    tl m (zsh z x) = tl m x - z ∧ th m (zsh z x) = th m x - z := by
  induction m generalizing x z with
  | zero => simp only [tl, th] at *; omega
  | succ m ih =>
    have hN := noTri_of_mem_Xs hx
    obtain ⟨k, hk⟩ := exists_inRun hN z
    obtain ⟨h1, h2⟩ := ih (DD_mem_Xs hx) (idx_mem hx hk hz)
    simp only [tl, th]
    rw [hk.st_eq hN, hk.hd_eq hN, hk.DD_eq hN, h1, h2, rs_shift (noTri_hd hN) (isRS_hd hN),
      rs_shift (noTri_hd hN) (isRS_hd hN)]
    constructor
    · rw [add_sub_cancel]; ring
    · rw [add_sub_cancel]; ring

lemma mem_tile_zsh_neg (m : ℕ) (hx : x ∈ Xs) (z : ℤ) :
    (tl m (zsh z x) ≤ -z ∧ -z < th m (zsh z x)) ↔ (tl m x ≤ z ∧ z < th m x) := by
  have key : ∀ {x : ℤ → Bool} {z : ℤ}, x ∈ Xs → (tl m x ≤ z ∧ z < th m x) →
      (tl m (zsh z x) ≤ -z ∧ -z < th m (zsh z x)) := fun {x z} hx hz => by
    obtain ⟨h1, h2⟩ := tile_zsh m hx hz
    have := tl_nonpos_th_pos m hx
    omega
  refine ⟨fun h => ?_, key hx⟩
  have := key (zsh_mem_Xs hx z) h
  simpa [zsh_zsh] using this

lemma tile_mono (m : ℕ) (hx : x ∈ Xs) : tl (m + 1) x ≤ tl m x ∧ th m x ≤ th (m + 1) x := by
  induction m generalizing x with
  | zero => have := tl_nonpos_th_pos 1 hx; simp only [tl, th] at *; omega
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (DD_mem_Xs hx)
    have hN := noTri_of_mem_Xs hx
    have hm := (strictMono_rs (noTri_hd hN) (isRS_hd hN)).monotone
    exact ⟨add_le_add_right (hm h1) _, add_le_add_right (hm h2) _⟩

/-! ### Boundaries -/

lemma ends_mem_Aset (m : ℕ) (hx : x ∈ Xs) :
    zsh (tl m x) x ∈ Aset m ∧ zsh (th m x) x ∈ Aset m := by
  induction m generalizing x with
  | zero => exact ⟨trivial, trivial⟩
  | succ m ih =>
    have hN := noTri_of_mem_Xs hx
    have hN' := noTri_hd hN
    have h0' := isRS_hd hN
    obtain ⟨h1, h2⟩ := ih (DD_mem_Xs hx)
    have key : ∀ k, zsh k (DD x) ∈ Aset m → zsh (st x + rs (hd x) k) x ∈ Aset (m + 1) := by
      intro k hk
      rw [show zsh (st x + rs (hd x) k) x = zsh (rs (hd x) k) (hd x) by
        conv_rhs => rw [hd, zsh_zsh]
        rw [add_comm]; rfl]
      refine ⟨mem_Bs_iff.mpr (isRS_zsh.mpr (by simpa using isRS_rs hN' h0' k)), ?_⟩
      rw [mem_preimage, Dz_shift hN' h0']; exact hk
    exact ⟨key _ h1, key _ h2⟩

/-! ### The address determines the tile -/

lemma dig_eq_two_iff : dig x = 2 ↔ st x = -1 := by
  unfold dig st; split_ifs <;> simp

lemma DD_zero (_hx : NoTri x) : DD x 0 = decide (dig x ≠ 0) := by
  have : DD x 0 = decide (hd x 0 = hd x 1) := by simp [DD, Dz]
  rw [this]
  rcases st_cases x with ⟨h, e⟩ | ⟨h, e⟩
  · simp [hd, h, dig, e]
  · rw [show hd x 0 = x 0 by simp [hd, h], show hd x 1 = x 1 by simp [hd, h], dig,
      ite_eq_right e]
    by_cases h2 : x 0 = x 1
    · rw [ite_eq_left h2]; simp [h2]
    · rw [ite_eq_right h2]; simp [h2]

lemma dig_eq_of (hx : NoTri x) (hy : NoTri y) (h : st x = st y) (h' : DD x 0 = DD y 0) :
    dig x = dig y := by
  rw [DD_zero hx, DD_zero hy, decide_eq_decide] at h'
  have a := dig_eq_two_iff (x := x)
  have b := dig_eq_two_iff (x := y)
  rw [h, ← b] at a
  revert a h'; generalize dig x = u; generalize dig y = v; revert u v; decide

lemma rs_congr (hx : NoTri x) (h0 : IsRS x 0) (hy : NoTri y) (h0' : IsRS y 0) {a b : ℤ}
    (h : ∀ k, a ≤ k → k < b → Dz x k = Dz y k) {k : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) (h1 : a ≤ k)
    (h2 : k ≤ b) : rs x k = rs y k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [rs_succ_eq hx h0, rs_succ_eq hy h0', ih (by omega) (by omega),
      h k (by omega) (by omega)]
  | pred k ih =>
    have e1 := rs_succ_eq hx h0 (-(k : ℤ) - 1)
    have e2 := rs_succ_eq hy h0' (-(k : ℤ) - 1)
    rw [sub_add_cancel] at e1 e2
    have := ih (by omega) (by omega)
    rw [h _ h1 (by omega)] at e1
    omega

lemma letter_rsZ (hx : NoTri x) (h0 : IsRS x 0) (k : ℤ) : x (rs x k) = (x 0 ^^ k.bodd) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [letter_rs_succ hx h0, ih]; cases x 0 <;> cases h : (k : ℤ).bodd <;>
      simp [Int.bodd_add, h]
  | pred k ih =>
    have := letter_rs_succ hx h0 (-(k : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    have e : (-(k : ℤ) - 1).bodd = !(-(k : ℤ)).bodd := by
      rw [sub_eq_add_neg, Int.bodd_add]; cases (-(k : ℤ)).bodd <;> rfl
    rw [e]; revert this
    cases x 0 <;> cases (-(k : ℤ)).bodd <;> cases x (rs x (-(k : ℤ) - 1)) <;> simp

lemma InRun.letter (hx : NoTri x) {z k : ℤ} (h : InRun x z k) : x z = (x 0 ^^ k.bodd) := by
  have hN := noTri_hd hx
  have h0 := isRS_hd hx
  have key : ∀ {z k}, InRun x z k → x z = (hd x 0 ^^ k.bodd) := fun {z k} h => by
    rw [← letter_rsZ hN h0]
    rcases h.cases hx with h1 | ⟨h1, h2⟩
    · rw [h1]; simp only [hd, zsh_apply]; congr 1; ring
    · rw [h2, h1]; simp only [hd, zsh_apply]; congr 1; ring
  have := key (inRun_zero hx)
  rw [key h, this]; simp

/-- **The address determines the tile**, and the word on the tile up to complement. -/
theorem addr_eq (m : ℕ) (hx : x ∈ Xs) (hy : y ∈ Xs) (h : addr m x = addr m y) :
    tl m x = tl m y ∧ th m x = th m y ∧
      ∀ z, tl m x ≤ z → z < th m x → (x z ^^ x 0) = (y z ^^ y 0) := by
  induction m generalizing x y with
  | zero =>
    refine ⟨rfl, rfl, fun z h1 h2 => ?_⟩
    obtain rfl : z = 0 := by simp only [tl, th] at h1 h2; omega
    simp
  | succ m ih =>
    rw [addr_succ, addr_succ, Fin.cons_inj] at h
    obtain ⟨hd', ha⟩ := h
    have hNx := noTri_of_mem_Xs hx
    have hNy := noTri_of_mem_Xs hy
    obtain ⟨h1, h2, h3⟩ := ih (DD_mem_Xs hx) (DD_mem_Xs hy) ha
    have hD0 : DD x 0 = DD y 0 := by rw [DD_zero hNx, DD_zero hNy, hd']
    have hst : st x = st y := by
      have a := dig_eq_two_iff (x := x)
      have b := dig_eq_two_iff (x := y)
      rw [hd', b] at a
      rcases st_cases x with ⟨u, -⟩ | ⟨u, -⟩ <;> rcases st_cases y with ⟨v, -⟩ | ⟨v, -⟩ <;> omega
    have hag : ∀ k, tl m (DD x) ≤ k → k < th m (DD x) → Dz (hd x) k = Dz (hd y) k :=
      fun k a b => by
        have := h3 k a b
        rw [hD0] at this
        exact (Bool.xor_left_inj).mp this
    have a0 := tl_nonpos m (DD_mem_Xs hx)
    have b0 := th_pos m (DD_mem_Xs hx)
    have hrs : ∀ k, tl m (DD x) ≤ k → k ≤ th m (DD x) → rs (hd x) k = rs (hd y) k :=
      fun k a b => rs_congr (noTri_hd hNx) (isRS_hd hNx) (noTri_hd hNy) (isRS_hd hNy) hag
        a0 b0.le a b
    refine ⟨?_, ?_, fun z hz1 hz2 => ?_⟩
    · simp only [tl]; rw [← h1, hst, hrs _ le_rfl (by omega)]
    · simp only [th]; rw [← h2, hst, hrs _ (by omega) le_rfl]
    · obtain ⟨k, hk⟩ := exists_inRun hNx z
      obtain ⟨k1, k2⟩ := idx_mem hx hk ⟨hz1, hz2⟩
      have hk' : InRun y z k := by
        rw [InRun, ← hst, ← hrs _ k1 k2.le, ← hrs _ (by omega) (by omega)]; exact hk
      rw [hk.letter hNx, hk'.letter hNy]
      cases x 0 <;> cases y 0 <;> cases k.bodd <;> rfl

/-- **The address determines the addresses of the other sites of the tile.** -/
theorem addr_zsh (m : ℕ) (hx : x ∈ Xs) (hy : y ∈ Xs) (h : addr m x = addr m y) {z : ℤ}
    (hz : tl m x ≤ z ∧ z < th m x) : addr m (zsh z x) = addr m (zsh z y) := by
  induction m generalizing x y z with
  | zero => funext i; exact i.elim0
  | succ m ih =>
    have hNx := noTri_of_mem_Xs hx
    have hNy := noTri_of_mem_Xs hy
    obtain ⟨e1, e2, -⟩ := addr_eq (m + 1) hx hy h
    rw [addr_succ, addr_succ, Fin.cons_inj] at h
    obtain ⟨hd', ha⟩ := h
    obtain ⟨h1, h2, h3⟩ := addr_eq m (DD_mem_Xs hx) (DD_mem_Xs hy) ha
    have hD0 : DD x 0 = DD y 0 := by rw [DD_zero hNx, DD_zero hNy, hd']
    have hst : st x = st y := by
      have a := dig_eq_two_iff (x := x)
      have b := dig_eq_two_iff (x := y)
      rw [hd', b] at a
      rcases st_cases x with ⟨u, -⟩ | ⟨u, -⟩ <;> rcases st_cases y with ⟨v, -⟩ | ⟨v, -⟩ <;> omega
    have hag : ∀ k, tl m (DD x) ≤ k → k < th m (DD x) → Dz (hd x) k = Dz (hd y) k :=
      fun k a b => by
        have := h3 k a b
        rw [hD0] at this
        exact (Bool.xor_left_inj).mp this
    have a0 := tl_nonpos m (DD_mem_Xs hx)
    have b0 := th_pos m (DD_mem_Xs hx)
    have hrs : ∀ k, tl m (DD x) ≤ k → k ≤ th m (DD x) → rs (hd x) k = rs (hd y) k :=
      fun k a b => rs_congr (noTri_hd hNx) (isRS_hd hNx) (noTri_hd hNy) (isRS_hd hNy) hag
        a0 b0.le a b
    obtain ⟨k, hk⟩ := exists_inRun hNx z
    obtain ⟨k1, k2⟩ := idx_mem hx hk hz
    have hk' : InRun y z k := by
      rw [InRun, ← hst, ← hrs _ k1 k2.le, ← hrs _ (by omega) (by omega)]; exact hk
    rw [addr_succ, addr_succ, Fin.cons_inj]
    refine ⟨dig_eq_of (hNx.zsh _) (hNy.zsh _) ?_ ?_, ?_⟩
    · rw [hk.st_eq hNx, hk'.st_eq hNy, hst, hrs _ k1 k2.le]
    · rw [hk.DD_eq hNx, hk'.DD_eq hNy, zsh_apply, zsh_apply, zero_add]; exact hag k k1 k2
    · rw [hk.DD_eq hNx, hk'.DD_eq hNy]
      exact ih (DD_mem_Xs hx) (DD_mem_Xs hy) ha ⟨k1, k2⟩

/-! ### Complement -/

lemma st_cpl (x : ℤ → Bool) : st (cpl x) = st x := by simp [st, cpl]

lemma hd_cpl (x : ℤ → Bool) : hd (cpl x) = cpl (hd x) := by rw [hd, st_cpl]; rfl

lemma DD_cpl (x : ℤ → Bool) : DD (cpl x) = DD x := by rw [DD, hd_cpl, OM.Dz_cpl]; rfl

lemma dig_cpl (x : ℤ → Bool) : dig (cpl x) = dig x := by simp [dig, cpl]

/-- Complementing a word leaves its addresses unchanged. -/
theorem addr_cpl (m : ℕ) (x : ℤ → Bool) : addr m (cpl x) = addr m x := by
  cases m with
  | zero => funext i; exact i.elim0
  | succ m => rw [addr_succ, addr_succ, dig_cpl, DD_cpl]

lemma addr_restrict (m : ℕ) (x : ℤ → Bool) (i : Fin m) :
    addr m x i = addr (m + 1) x i.castSucc := rfl

/-! ### Checks on a window of the Kolakoski word -/

/-- The first 400 letters of `K`, extended by junk. -/
private def kz (o : ℤ) : ℤ → Bool :=
  let a := (List.range 260).foldl (fun (a : Array Bool) i =>
    let c := !(a.back!)
    if a[i + 2]! then (a.push c).push c else a.push c) #[false, true, true]
  fun z => if 0 ≤ z + o then a.getD (z + o).toNat false else decide ((z + o) % 2 = 0)

#guard (List.finRange 3).map (addr 3 (kz 100)) = [0, 1, 2] ∧ tl 3 (kz 100) = -4 ∧ th 3 (kz 100) = 2
#guard (List.finRange 3).map (addr 3 (kz 109)) = [1, 1, 0] ∧ tl 3 (kz 109) = 0 ∧ th 3 (kz 109) = 4
-- tiles are consistent along their sites, and the complement has the same address
#guard (List.range 20).all fun i => (List.range 8).all fun j =>
  let x := kz (100 + i); let z := tl 3 x + j
  (th 3 x ≤ z) || (tl 3 (zsh z x) = tl 3 x - z && th 3 (zsh z x) = th 3 x - z)
#guard (List.range 20).all fun i => (List.finRange 3).all fun k =>
  addr 3 (cpl (kz (100 + i))) k = addr 3 (kz (100 + i)) k

end TZ
end Kol
