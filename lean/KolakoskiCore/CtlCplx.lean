/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.CtlLocal
import KolakoskiCore.SRCplx

/-!
# The self-reader over `{5, 10, 15}` has polynomial factor complexity

A height-`n` tile is decided by `640 · 4^(n+1)` data, so `X` has at most `A (l + 1)^3` factors of
length `l`.
-/

namespace Kol
namespace CT
open Finset
open SR (Fac ncard_range_le)

/-- Patterns that start at or above the height `k` over a history of length `k` below `i`. -/
def Up (i k N : ℕ) : ℕ := ((range N).filter fun j => k ≤ 4 ^ (j + 1) ∧
  ∀ m ∈ Finset.Icc (4 ^ (j + 1) - k) (2 * 4 ^ (j + 1) - k), φ i m = true).card

lemma Up_stable {i k N : ℕ} (hN : i + k + 1 ≤ N) : Up i k N = Up i k (i + k + 1) := by
  unfold Up; congr 1; ext j
  simp only [mem_filter, mem_range]
  refine ⟨fun ⟨_, h1, h2⟩ => ⟨?_, h1, h2⟩, fun ⟨h, h1⟩ => ⟨by omega, h1⟩⟩
  by_contra hc
  have := h2 (4 ^ (j + 1) - k) (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
  rw [φ_high (by have := lt_four_pow j; omega)] at this; exact absurd this (by simp)

/-- The finite data of a tile. -/
abbrev DT (n : ℕ) : Type := Fin 16 × Fin 5 × (Fin 2 × Fin 2 × Fin 2) ×
  (Fin (n + 1) → Bool) × (Fin (n + 1) → Fin 2)

def dat (n i : ℕ) : DT n :=
  (Fin.ofNat _ (X i), Fin.ofNat _ i, (Fin.ofNat _ (SR.P X i + i), Fin.ofNat _ (SR.P X (SR.P X i) + SR.P X i),
    Fin.ofNat _ (i / 5)), fun k => decide (∀ m ≤ (k : ℕ), φ i m = true),
    fun k => Fin.ofNat _ (Up i k (i + k + 1)))

lemma card_DT (n : ℕ) : Fintype.card (DT n) = 640 * 4 ^ (n + 1) := by
  simp only [DT, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
  rw [show 4 = 2 * 2 by norm_num, mul_pow]; ring

lemma Zn_split {i k N : ℕ} {ψ : ℕ → Bool} (h : ∀ m, ψ (k + m) = φ i m) :
    Zn N ψ = ((range N).filter fun j => ¬ k ≤ 4 ^ (j + 1) ∧ pat j ψ).card + Up i k N := by
  unfold Zn Up
  rw [← card_filter_add_card_filter_not (s := (range N).filter fun j => pat j ψ)
    (fun j => ¬ k ≤ 4 ^ (j + 1)), filter_filter, filter_filter]
  congr 2
  · ext j; simp only [mem_filter]; tauto
  · ext j
    simp only [mem_filter, not_not, and_congr_right_iff]
    intro _
    refine ⟨fun ⟨h1, h2⟩ => ⟨h2, fun m hm => ?_⟩, fun ⟨h1, h2⟩ => ⟨fun m hm => ?_, h1⟩⟩
    · have := Finset.mem_Icc.1 hm
      rw [← h]; exact h1 _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    · have := Finset.mem_Icc.1 hm
      have e := h (m - k)
      rw [show k + (m - k) = m by omega] at e
      rw [e]; exact h2 _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)

lemma low_pat {i i' k j : ℕ} {ψ ψ' : ℕ → Bool} (hk : 4 ^ (j + 1) < k)
    (hc : ∀ l ≤ k, (∀ m ≤ l, φ i m = true) → ∀ m ≤ l, φ i' m = true)
    (h1 : ∀ m < k, ψ m = ψ' m) (h2 : ∀ m, ψ (k + m) = φ i m) (h3 : ∀ m, ψ' (k + m) = φ i' m)
    (hp : pat j ψ) : pat j ψ' := by
  intro m hm
  have hm' := Finset.mem_Icc.1 hm
  rcases Nat.lt_or_ge m k with g | g
  · rw [← h1 m g]; exact hp m hm
  · have := h3 (m - k)
    rw [show k + (m - k) = m by omega] at this
    rw [this]
    refine hc (2 * 4 ^ (j + 1) - k) (by omega) (fun l hl => ?_) _ (by omega)
    rw [← h2]; exact hp _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)

lemma ofNat_inj {m a b : ℕ} [NeZero m] (h : Fin.ofNat m a = Fin.ofNat m b) : a % m = b % m :=
  congrArg Fin.val h

/-- Equal data give similar tiles. -/
theorem Sim_of_dat {n i i' : ℕ} (h : dat n i = dat n i') : Sim n i i' := by
  unfold dat at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨e1, e2, ⟨e3, e4, e5⟩, e6, e7⟩ := h
  have e1 := ofNat_inj e1
  have := X_le i; have := X_le i'
  have hc : ∀ l ≤ n, ((∀ m ≤ l, φ i m = true) ↔ ∀ m ≤ l, φ i' m = true) := fun l hl => by
    have := congrFun e6 ⟨l, by omega⟩
    simpa using this
  refine ⟨by omega, ofNat_inj e2, ofNat_inj e3, ofNat_inj e4, i + i' + n + 1, ?_⟩
  intro N hN k hk ψ ψ' h1 h2 h3
  have u := ofNat_inj (congrFun e7 ⟨k, by omega⟩)
  simp only at u
  have e5 := ofNat_inj e5
  rw [Zn_split h2, Zn_split h3, Up_stable (by omega), Up_stable (i := i') (by omega)]
  have : ((range N).filter fun j => ¬ k ≤ 4 ^ (j + 1) ∧ pat j ψ) =
      (range N).filter fun j => ¬ k ≤ 4 ^ (j + 1) ∧ pat j ψ' := by
    refine filter_congr fun j _ => and_congr_right fun hj => ⟨fun hp => ?_, fun hp => ?_⟩
    · exact low_pat (by omega) (fun l hl => (hc l (by omega)).1) h1 h2 h3 hp
    · exact low_pat (by omega) (fun l hl => (hc l (by omega)).2) (fun m hm => (h1 m hm).symm) h3 h2 hp
  rw [this]; omega

/-- A window shorter than the tiles is decided by two tiles and an offset. -/
lemma card_fac {n l : ℕ} (hl : l ≤ 9 ^ n) :
    (Fac X l).ncard ≤ (640 * 4 ^ (n + 3)) * (640 * 4 ^ (n + 3)) * (225 * 9 ^ n + 1) := by
  have := ncard_range_le (fun x : ℕ => fun i : Fin l => X (x + i))
    (fun x => ((dat (n + 2) (par^[n + 2] x), dat (n + 2) (par^[n + 2] x + 1)),
      Fin.ofNat (225 * 9 ^ n + 1) (x - (SR.P X)^[n + 2] (par^[n + 2] x)))) ?_
  · rw [Fintype.card_prod, Fintype.card_prod, card_DT, Fintype.card_fin] at this; exact this
  intro x y e
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨e1, e2⟩, e3⟩ := e
  have e3 := ofNat_inj e3
  have a := mem_tile (n + 2) x; have b := mem_tile (n + 2) y
  set i := par^[n + 2] x; set i' := par^[n + 2] y
  have a2 := (tile_len n i).2; have b2 := (tile_len n i').2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e3
  obtain ⟨s1, s2⟩ := (Sim_of_dat e1).tile
  obtain ⟨t1, t2⟩ := (Sim_of_dat e2).tile
  have a3 := (tile_len n (i + 1)).1
  funext u
  have hu := u.2
  by_cases g : x + u < (SR.P X)^[n + 2] (i + 1)
  · have := s2 (x + u - (SR.P X)^[n + 2] i) (by omega)
    rw [show (SR.P X)^[n + 2] i + (x + u - (SR.P X)^[n + 2] i) = x + u by omega,
      show (SR.P X)^[n + 2] i' + (x + u - (SR.P X)^[n + 2] i) = y + u by omega] at this
    exact this
  · have := t2 (x + u - (SR.P X)^[n + 2] (i + 1)) (by omega)
    rw [show (SR.P X)^[n + 2] (i + 1) + (x + u - (SR.P X)^[n + 2] (i + 1)) = x + u by omega,
      show (SR.P X)^[n + 2] (i' + 1) + (x + u - (SR.P X)^[n + 2] (i + 1)) = y + u by omega] at this
    exact this

/-- **Polynomial complexity**: at most `A (l + 1)^3` factors of length `l`. -/
theorem complexity : ∃ A : ℕ, 0 < A ∧ ∀ l, (Fac X l).ncard ≤ A * (l + 1) ^ 3 := by
  refine ⟨(640 * 64) ^ 2 * 226 * 9 ^ 3, by norm_num, fun l => ?_⟩
  obtain ⟨n, h1, h2⟩ : ∃ n, l ≤ 9 ^ n ∧ 9 ^ n ≤ 9 * (l + 1) := by
    refine ⟨Nat.clog 9 l, Nat.le_pow_clog (by norm_num) l, ?_⟩
    rcases Nat.lt_or_ge 1 l with h | h
    · have := (Nat.pow_pred_clog_lt_self 9 h).le
      have p := Nat.clog_pos (b := 9) (by norm_num) h
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt p
      rw [hm] at this ⊢
      simp only [zero_add, Nat.pred_eq_sub_one, Nat.add_sub_cancel] at this ⊢
      rw [pow_succ]; omega
    · rw [Nat.clog_of_right_le_one h]; omega
  have h9 : 1 ≤ 9 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have h16 : 4 ^ n * 4 ^ n ≤ 9 ^ n * 9 ^ n := by
    have := Nat.pow_le_pow_left (show 4 ≤ 9 by norm_num) n; exact Nat.mul_le_mul this this
  calc _ ≤ (640 * 4 ^ (n + 3)) * (640 * 4 ^ (n + 3)) * (225 * 9 ^ n + 1) := card_fac h1
    _ ≤ (640 * 4 ^ (n + 3)) * (640 * 4 ^ (n + 3)) * (226 * 9 ^ n) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = (640 * 64) ^ 2 * 226 * (4 ^ n * 4 ^ n * 9 ^ n) := by ring
    _ ≤ (640 * 64) ^ 2 * 226 * (9 ^ n * 9 ^ n * 9 ^ n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h16)
    _ = (640 * 64) ^ 2 * 226 * (9 ^ n) ^ 3 := by ring
    _ ≤ (640 * 64) ^ 2 * 226 * (9 * (l + 1)) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 3)
    _ = _ := by ring

end CT
end Kol
