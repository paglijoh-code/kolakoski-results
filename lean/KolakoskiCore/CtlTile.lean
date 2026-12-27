/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.CtlWord

/-!
# The self-reader over `{5, 10, 15}`: tiles

The height-`n` tile of `i` is `[P^n i, P^n (i+1))`. `Sim n i i'` is a finite condition under
which the two tiles carry the same word (`Sim.tile`). `both` : below every site whose high
patterns are absent, the prefix tile occurs at both parities.
-/

namespace Kol
namespace CT
open Finset
open SR (P P_succ P_zero)

/-! ### Parents -/

lemma par_ex (t : ℕ) : ∃ i, P X i ≤ t ∧ t < P X (i + 1) := by
  obtain ⟨i, -, h⟩ := SR.exists_par X_pos t; exact ⟨i, h⟩

/-- The run containing `t`. -/
noncomputable def par (t : ℕ) : ℕ := (par_ex t).choose

lemma par_le (t : ℕ) : P X (par t) ≤ t := (par_ex t).choose_spec.1
lemma lt_par (t : ℕ) : t < P X (par t + 1) := (par_ex t).choose_spec.2

lemma par_eq {t i : ℕ} (h1 : P X i ≤ t) (h2 : t < P X (i + 1)) : par t = i :=
  SR.par_unique X_pos (par_le t) (lt_par t) h1 h2

lemma par_child {i d : ℕ} (hd : d < X i) : par (P X i + d) = i :=
  par_eq (by omega) (by rw [P_succ]; omega)

lemma exists_child (t : ℕ) : ∃ d < X (par t), t = P X (par t) + d :=
  ⟨t - P X (par t), by have := lt_par t; have := par_le t; rw [P_succ] at *; omega,
    by have := par_le t; omega⟩

lemma φ_succ (t m : ℕ) : φ t (m + 1) = φ (par t) m := by
  obtain ⟨d, hd, h⟩ := exists_child t
  conv_lhs => rw [h]
  exact φ_child_succ hd m

lemma φ_add (h t m : ℕ) : φ t (h + m) = φ (par^[h] t) m := by
  induction h generalizing t with
  | zero => simp
  | succ h ih => rw [show h + 1 + m = (h + m) + 1 by ring, φ_succ, ih, Function.iterate_succ_apply]

lemma P_iter_mono (n : ℕ) : StrictMono (P X)^[n] := (SR.P_strictMono X_pos).iterate n

/-- `t` lies in the height-`n` tile of its `n`-th ancestor. -/
lemma mem_tile (n t : ℕ) : (P X)^[n] (par^[n] t) ≤ t ∧ t < (P X)^[n] (par^[n] t + 1) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply par, Function.iterate_succ_apply' (P X),
      Function.iterate_succ_apply' (P X)]
    obtain ⟨h1, h2⟩ := ih (par t)
    refine ⟨((SR.P_mono X_pos) h1).trans (par_le t), (lt_par t).trans_le ((SR.P_mono X_pos) ?_)⟩
    omega

lemma par_iter_eq {n t i : ℕ} (h1 : (P X)^[n] i ≤ t) (h2 : t < (P X)^[n] (i + 1)) :
    par^[n] t = i := by
  obtain ⟨h3, h4⟩ := mem_tile n t
  have a := (P_iter_mono n).lt_iff_lt.1 (h1.trans_lt h4)
  have b := (P_iter_mono n).lt_iff_lt.1 (h3.trans_lt h2)
  omega

/-! ### Tiles with the same word -/

/-- Finite data that determine the height-`n` tile. The last clause: for every history `u` of
length `k ≤ n` below the two indices, mark plus block parity agree. -/
structure Sim (n i i' : ℕ) : Prop where
  hX : X i = X i'
  h5 : i % 5 = i' % 5
  hx : (P X i + i) % 2 = (P X i' + i') % 2
  hy : (P X (P X i) + P X i) % 2 = (P X (P X i') + P X i') % 2
  hz : ∃ N₀, ∀ N ≥ N₀, ∀ k ≤ n, ∀ ψ ψ' : ℕ → Bool, (∀ m < k, ψ m = ψ' m) →
    (∀ m, ψ (k + m) = φ i m) → (∀ m, ψ' (k + m) = φ i' m) →
    (Zn N ψ + i / 5) % 2 = (Zn N ψ' + i' / 5) % 2

lemma col_congr {c e e' : ℕ} (h : e % 2 = e' % 2) : col c e = col c e' := by
  unfold col; rw [h]

lemma Sim.cl {n i i' : ℕ} (h : Sim n i i') : cl i = cl i' := by
  obtain ⟨N₀, hN⟩ := h.hz
  have := hN (N₀ + i + i') (by omega) 0 (by omega) (φ i) (φ i') (by simp) (by simp) (by simp)
  rw [← Z_eq (k := i) (by omega), ← Z_eq (k := i') (by omega)] at this
  unfold CT.cl; rw [h.h5]; exact col_congr (by omega)

/-- The clause for the children, without the square condition. -/
lemma Sim.child_hz {n i i' d : ℕ} (h : Sim (n + 1) i i') (hd : d < X i) :
    ∃ N₀, ∀ N ≥ N₀, ∀ k ≤ n, ∀ ψ ψ' : ℕ → Bool, (∀ m < k, ψ m = ψ' m) →
    (∀ m, ψ (k + m) = φ (P X i + d) m) → (∀ m, ψ' (k + m) = φ (P X i' + d) m) →
    (Zn N ψ + (P X i + d) / 5) % 2 = (Zn N ψ' + (P X i' + d) / 5) % 2 := by
  obtain ⟨N₀, hN⟩ := h.hz
  have hd' : d < X i' := h.hX ▸ hd
  refine ⟨N₀, fun N hN' k hk ψ ψ' h1 h2 h3 => ?_⟩
  have := hN N hN' (k + 1) (by omega) ψ ψ' ?_ ?_ ?_
  · obtain ⟨a, ha⟩ := five_dvd_P i
    obtain ⟨b, hb⟩ := five_dvd_P i'
    have := h.hx; have := h.h5
    omega
  · intro m hm
    rcases Nat.lt_or_ge m k with h4 | h4
    · exact h1 m h4
    · obtain rfl : m = k := by omega
      have a := h2 0; have b := h3 0
      rw [add_zero, φ_child_zero hd] at a; rw [add_zero, φ_child_zero hd'] at b
      rw [a, b, h.hX]
  · intro m; rw [show k + 1 + m = k + (m + 1) by ring, h2, φ_child_succ hd]
  · intro m; rw [show k + 1 + m = k + (m + 1) by ring, h3, φ_child_succ hd']

lemma Sim.child {n i i' d : ℕ} (h : Sim (n + 1) i i') (hd : d < X i) :
    Sim n (P X i + d) (P X i' + d) := by
  have hd' : d < X i' := h.hX ▸ hd
  have hcl : ∀ e < X i, CT.cl (P X i + e) = CT.cl (P X i' + e) := by
    intro e he
    have he' : e < X i' := h.hX ▸ he
    obtain ⟨N₀, hN⟩ := h.child_hz he
    have := hN (N₀ + (P X i + e) + (P X i' + e)) (by omega) 0 (by omega) (φ (P X i + e))
      (φ (P X i' + e)) (by simp) (by simp) (by simp)
    rw [← Z_eq (k := P X i + e) (by omega), ← Z_eq (k := P X i' + e) (by omega)] at this
    unfold CT.cl
    rw [show (P X i + e) % 5 = (P X i' + e) % 5 by
      have := five_dvd_P i; have := five_dvd_P i'; omega]
    exact col_congr (by omega)
  have hsum : ∀ e ≤ X i, P X (P X (P X i + e)) + P X (P X (P X i')) =
      P X (P X (P X i' + e)) + P X (P X (P X i)) := by
    intro e; induction e with
    | zero => intro _; simp [add_comm]
    | succ e ih =>
      intro he
      have := ih (by omega)
      rw [← add_assoc, ← add_assoc, PP_succ, PP_succ, hcl e (by omega), X_run (by omega),
        X_run (h.hX ▸ (by omega : e < X i)), h.cl]
      omega
  refine ⟨by rw [X_run hd, X_run hd', h.cl], ?_, ?_, ?_, h.child_hz hd⟩
  · have := five_dvd_P i; have := five_dvd_P i'; omega
  · rw [P_run hd.le, P_run hd'.le, h.cl]; have := h.hy; omega
  · have a := hsum d hd.le
    have b := P_run hd.le
    have c := P_run hd'.le
    rw [PPP, PPP] at a
    rw [h.cl] at b
    omega

/-- **Tiles with the same data carry the same word.** -/
theorem Sim.tile {n i i' : ℕ} (h : Sim n i i') :
    (P X)^[n] (i + 1) + (P X)^[n] i' = (P X)^[n] (i' + 1) + (P X)^[n] i ∧
    ∀ q, (P X)^[n] i + q < (P X)^[n] (i + 1) → X ((P X)^[n] i + q) = X ((P X)^[n] i' + q) := by
  induction n generalizing i i' with
  | zero =>
    refine ⟨by simp; omega, fun q hq => ?_⟩
    simp only [Function.iterate_zero, id] at hq ⊢
    obtain rfl : q = 0 := by omega
    exact h.hX
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    have key : ∀ d ≤ X i, (P X)^[n] (P X i + d) + (P X)^[n] (P X i') =
        (P X)^[n] (P X i' + d) + (P X)^[n] (P X i) := by
      intro d; induction d with
      | zero => intro _; simp [add_comm]
      | succ d ihd =>
        intro hd
        have a := ihd (by omega)
        have b := (ih (h.child (d := d) (by omega))).1
        rw [← add_assoc, ← add_assoc]; omega
    refine ⟨by rw [P_succ, P_succ, ← h.hX]; exact key _ le_rfl, fun q hq => ?_⟩
    set t := (P X)^[n] (P X i) + q with ht
    obtain ⟨h1, h2⟩ := mem_tile n t
    have h3 : P X i < par^[n] t + 1 := (P_iter_mono n).lt_iff_lt.1 (by omega)
    have h4 : par^[n] t < P X (i + 1) := (P_iter_mono n).lt_iff_lt.1 (by omega)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show P X i ≤ par^[n] t by omega)
    rw [P_succ] at h4
    rw [hd] at h1 h2
    have hd2 : d < X i := by omega
    obtain ⟨q', hq'⟩ := Nat.exists_eq_add_of_le h1
    have a := key d hd2.le
    have b := (ih (h.child hd2)).2 q' (by omega)
    rw [hq', b]; congr 1; omega

/-! ### Reaching the state of index 0 -/

/-- The parity of the number of odd letters among the first `d` runs from a block start. -/
def B (d : ℕ) : ℕ := 3 * (d / 5) + (if d % 5 = 0 then 0 else if d % 5 ≤ 2 then 1 else if d % 5 = 3 then 2 else 3)

lemma cl_odd (i : ℕ) : cl i % 2 = if i % 5 = 1 ∨ i % 5 = 4 then 0 else 1 := by
  unfold cl col
  have : i % 5 < 5 := Nat.mod_lt _ (by norm_num)
  split_ifs <;> omega

lemma PP_par (i d : ℕ) (hd : d ≤ X i) :
    P X (P X (P X i + d)) % 2 = (P X (P X i) + cl i * B d) % 2 := by
  have h5 := five_dvd_P i
  induction d with
  | zero => rw [add_zero, PPP]; simp [B]; omega
  | succ d ih =>
    rw [← add_assoc, PP_succ, X_run (by omega), Nat.add_mod, ih (by omega), Nat.mul_mod (cl i)
      (cl (P X i + d)), cl_odd (P X i + d)]
    have hB : B (d + 1) % 2 = (B d + if (P X i + d) % 5 = 1 ∨ (P X i + d) % 5 = 4 then 0 else 1) % 2 := by
      unfold B; split_ifs <;> omega
    rw [Nat.add_mod (P X (P X i)) (cl i * B (d + 1)), Nat.mul_mod (cl i) (B (d + 1)), hB]
    rcases Nat.mod_two_eq_zero_or_one (cl i) with e | e <;> rw [e] <;> split_ifs <;>
      simp [Nat.add_mod, Nat.mul_mod, e]; omega

/-- `Sta i a c x y p`: the local state of `i`. -/
def Sta (i a c x y p : ℕ) : Prop := X i = a ∧ i % 5 = c ∧ (P X i + i) % 2 = x ∧
  (P X (P X i) + P X i) % 2 = y ∧ i / 5 % 2 = p

lemma Sta.child {i a c x y p d : ℕ} (h : Sta i a c x y p) (hd : d < a) :
    Sta (P X i + d) (col c (p + Z i % 2)) (d % 5) ((y + d * (col c (p + Z i % 2) + 1)) % 2)
      (col c (p + Z i % 2) * (B d + d) % 2) ((x + p + c + d / 5) % 2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hd' : d < X i := h1 ▸ hd
  have hc : col c (p + Z i % 2) = cl i := by
    unfold cl; rw [h2]; exact col_congr (by omega)
  rw [hc]
  have h6 := five_dvd_P i
  refine ⟨X_run hd', by omega, ?_, ?_, by omega⟩
  · rw [P_run hd'.le, mul_add]; omega
  · have a := PP_par i d hd'.le
    rw [P_run hd'.le, mul_add]
    rw [P_run hd'.le] at a
    have : d * cl i = cl i * d := mul_comm _ _
    omega

/-- In `k` steps with digits that are never last, whatever the marks, the state of index 0 with
block parity `q` is reached. -/
def Win (q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | 0, a, c, x, y, p => a = 5 ∧ c = 0 ∧ x = 0 ∧ y = 0 ∧ p = q
  | k + 1, a, c, x, y, p => ∀ z < 2, ∃ d < 14, d + 1 < a ∧
      Win q k (col c (p + z)) (d % 5) ((y + d * (col c (p + z) + 1)) % 2)
      (col c (p + z) * (B d + d) % 2) ((x + p + c + d / 5) % 2)

instance decWin (q : ℕ) : ∀ k a c x y p, Decidable (Win q k a c x y p)
  | 0, _, _, _, _, _ => by unfold Win; infer_instance
  | k + 1, a, c, x, y, p => by
    unfold Win
    have := decWin q k
    infer_instance

lemma win3 : ∀ q < 2, ∀ a < 3, ∀ c < 5, ∀ x < 2, ∀ y < 2, ∀ p < 2,
    Win q 3 (5 * a + 5) c x y p := by decide +kernel

lemma win_desc {q k : ℕ} : ∀ {i a c x y p : ℕ}, Sta i a c x y p → Win q k a c x y p →
    ∃ j, par^[k] j = i ∧ Sta j 5 0 0 0 q ∧ ∀ m < k, φ j m = false := by
  induction k with
  | zero =>
    rintro i a c x y p h ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨i, rfl, h, by simp⟩
  | succ k ih =>
    intro i a c x y p h hw
    obtain ⟨d, -, hd, hw⟩ := hw (Z i % 2) (Nat.mod_lt _ (by norm_num))
    have hd' : d < X i := by rw [h.1]; omega
    obtain ⟨j, h1, h2, h3⟩ := ih (h.child (d := d) (by omega)) hw
    refine ⟨j, by rw [Function.iterate_succ_apply', h1, par_child hd'], h2, fun m hm => ?_⟩
    rcases Nat.lt_or_ge m k with h4 | h4
    · exact h3 m h4
    · obtain rfl : m = k := by omega
      have := φ_add m j 0
      rw [add_zero] at this
      rw [this, h1, φ_child_zero hd', h.1]; simp; omega

/-- Below every index, in 3 steps, there is an index in the state of 0 with any block parity. -/
lemma reach3 (r : ℕ) {q : ℕ} (hq : q < 2) :
    ∃ j, par^[3] j = r ∧ Sta j 5 0 0 0 q ∧ ∀ m < 3, φ j m = false := by
  have hX := X_val r
  refine win_desc (i := r) (a := X r) ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_
  have := win3 q hq (X r / 5 - 1) (by omega) (r % 5) (Nat.mod_lt _ (by norm_num)) ((P X r + r) % 2)
    (Nat.mod_lt _ (by norm_num)) ((P X (P X r) + P X r) % 2) (Nat.mod_lt _ (by norm_num))
    (r / 5 % 2) (Nat.mod_lt _ (by norm_num))
  rwa [show 5 * (X r / 5 - 1) + 5 = X r by omega] at this

/-- And in any larger number of steps. -/
lemma reach (g : ℕ) (r : ℕ) {q : ℕ} (hq : q < 2) :
    ∃ j, par^[3 + g] j = r ∧ Sta j 5 0 0 0 q ∧ ∀ m < 3 + g, φ j m = false := by
  induction g with
  | zero => exact reach3 r hq
  | succ g ih =>
    obtain ⟨j, h1, h2, h3⟩ := ih
    have hd : 0 < X j := X_pos j
    have hs := h2.child (d := 0) (by norm_num)
    have e : (col 0 (q + Z j % 2)) = 5 := rfl
    rw [e] at hs
    refine ⟨P X j + 0, ?_, ?_, fun m hm => ?_⟩
    · rw [show 3 + (g + 1) = (3 + g) + 1 by ring, Function.iterate_succ_apply, par_child hd, h1]
    · simpa [B, Nat.mod_eq_of_lt hq] using hs
    · rcases m with _ | m
      · rw [φ_child_zero hd, h2.1]; simp
      · rw [φ_child_succ hd]; exact h3 m (by omega)

/-- Below every index, any number of last children. -/
lemma lasts (g : ℕ) (r : ℕ) : ∃ j, par^[g] j = r ∧ ∀ m < g, φ j m = true := by
  induction g with
  | zero => exact ⟨r, rfl, by simp⟩
  | succ g ih =>
    obtain ⟨j, h1, h2⟩ := ih
    have h := X_pos j
    refine ⟨P X j + (X j - 1), ?_, fun m hm => ?_⟩
    · rw [Function.iterate_succ_apply, par_child (by omega), h1]
    · rcases m with _ | m
      · rw [φ_child_zero (by omega)]; simp; omega
      · rw [φ_child_succ (by omega)]; exact h2 m (by omega)

/-! ### Both parities -/

/-- `t` has a pattern of index above `J`, seen from one of the heights `0, …, n`. -/
def Bad (J n t : ℕ) : Prop := ∃ j > J, ∃ h ≤ n, ∀ m ∈ Finset.Icc (4 ^ (j + 1)) (2 * 4 ^ (j + 1)),
  φ t (h + m) = true

lemma par_zero : par 0 = 0 := par_eq (by simp) (by rw [P_succ, X_zero]; simp)
lemma P_iter_zero (n : ℕ) : (P X)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, P_zero]

/-- **Both parities.** If no pattern of index above `J` is seen from `t`, then in the tile of
height `2w + n + 1` around `t`, `w = 4^(J+1)`, the prefix tile of height `n` occurs at both
parities. -/
theorem both {J n t : ℕ} (hJ : 2 * n + 10 < 4 ^ (J + 1)) (hn : 2 ≤ n) (ht : ¬ Bad J n t)
    {q : ℕ} (hq : q < 2) :
    ∃ i, par^[2 * 4 ^ (J + 1) + 1] i = par^[n + (2 * 4 ^ (J + 1) + 1)] t ∧
      (P X)^[n] i % 2 = q ∧ Sim n 0 i := by
  set w := 4 ^ (J + 1) with hw
  set r := par^[n + (2 * w + 1)] t with hr
  -- the descent
  obtain ⟨i, h1, h2, h3, h4⟩ : ∃ i, par^[2 * w + 1] i = r ∧ Sta i 5 0 0 0 q ∧
      (∀ m < w - n, φ i m = false) ∧ (∀ m, w - n ≤ m → m < 2 * w + 1 → φ i m = decide (q = 1)) := by
    obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    · obtain ⟨i, h1, h2, h3⟩ := reach (2 * w + 1 - 3) r hq
      rw [show 3 + (2 * w + 1 - 3) = 2 * w + 1 by omega] at h1 h3
      exact ⟨i, h1, h2, fun m hm => h3 m (by omega), fun m _ hm => by rw [h3 m hm]; simp⟩
    · obtain ⟨j, g1, g2⟩ := lasts (w + n + 1) r
      obtain ⟨i, h1, h2, h3⟩ := reach (w - n - 3) j hq
      rw [show 3 + (w - n - 3) = w - n by omega] at h1 h3
      refine ⟨i, ?_, h2, h3, fun m hm hm' => ?_⟩
      · rw [show 2 * w + 1 = (w + n + 1) + (w - n) by omega, Function.iterate_add_apply, h1, g1]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
        rw [φ_add, h1, g2 m (by omega)]; simp
  have h5 : ∀ m, φ i (2 * w + 1 + m) = φ t (n + (2 * w + 1) + m) := fun m => by
    rw [φ_add, φ_add, h1]
  obtain ⟨s1, s2, s3, s4, s5⟩ := h2
  refine ⟨i, h1, ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 2 n, P_iter, Nat.mul_mod, Nat.pow_mod]
    norm_num; omega
  · refine ⟨by rw [X_zero, s1], by omega, by simpa using s3.symm, by simpa using s4.symm,
      J + 1, fun N hN k hk ψ ψ' e1 e2 e3 => ?_⟩
    have e2' : ∀ m, ψ (k + m) = false := fun m => by rw [e2, φ_zero]
    have other : ∀ j, j ≠ J → (pat j ψ ↔ pat j ψ') := by
      intro j hj
      rcases Nat.lt_or_gt_of_ne hj with hj | hj
      · have hv : 4 * 4 ^ (j + 1) ≤ w := by
          rw [hw, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        by_cases hc : 2 * 4 ^ (j + 1) < k
        · exact forall₂_congr fun m hm => by
            rw [e1 m (by have := (Finset.mem_Icc.1 hm).2; omega)]
        · have hm : max k (4 ^ (j + 1)) ∈ Finset.Icc (4 ^ (j + 1)) (2 * 4 ^ (j + 1)) :=
            Finset.mem_Icc.2 ⟨le_max_right _ _, by omega⟩
          obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le (le_max_left k (4 ^ (j + 1)))
          refine iff_of_false (fun h => ?_) (fun h => ?_)
          · have := h _ hm; rw [hm', e2'] at this; exact absurd this (by simp)
          · have := h _ hm; rw [hm', e3, h3 m (by omega)] at this; exact absurd this (by simp)
      · have hv : 4 * w ≤ 4 ^ (j + 1) := by
          rw [hw, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        refine iff_of_false (fun h => ?_) (fun h => ht ⟨j, hj, n - k, by omega, fun m hm => ?_⟩)
        · have := h _ (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
          obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le (show k ≤ 4 ^ (j + 1) by omega)
          rw [hm', e2'] at this; exact absurd this (by simp)
        · have h6 := (Finset.mem_Icc.1 hm).1
          have := h m hm
          obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show k + (2 * w + 1) ≤ m by omega)
          rw [ha, add_assoc, e3, h5] at this
          rw [← this]; congr 1; omega
    have own : ¬ pat J ψ ∧ (pat J ψ' ↔ q = 1) := by
      refine ⟨fun h => ?_, fun h => ?_, fun h m hm => ?_⟩
      · have := h _ (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
        obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le (show k ≤ 4 ^ (J + 1) by omega)
        rw [hm', e2'] at this; exact absurd this (by simp)
      · have := h _ (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
        obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le (show k ≤ 4 ^ (J + 1) by omega)
        rw [hm', e3, h4 m (by omega) (by omega)] at this; simpa using this
      · have := Finset.mem_Icc.1 hm
        obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ m by omega)
        rw [e3, h4 a (by omega) (by omega)]; simpa using h
    have hJN : J ∈ range N := mem_range.2 (by omega)
    have hZ : Zn N ψ' = Zn N ψ + q := by
      unfold Zn
      rw [← Finset.insert_erase hJN, filter_insert, filter_insert, ite_eq_right own.1]
      have hf : ((range N).erase J).filter (fun j => pat j ψ') =
          ((range N).erase J).filter (fun j => pat j ψ) :=
        filter_congr fun j hj => (other j (Finset.ne_of_mem_erase hj)).symm
      rw [hf]
      obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
      · rw [ite_eq_right (by rw [own.2]; norm_num)]; rfl
      · rw [ite_eq_left (own.2.2 rfl), card_insert_of_notMem (by simp)]
    rw [hZ]; simp only [Nat.zero_div]; omega

end CT
end Kol
