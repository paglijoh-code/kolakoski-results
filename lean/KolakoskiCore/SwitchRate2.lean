/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.SwitchRate

/-!
# Two exact identities used by the dichotomy theorems

The pairing fraction is `p(W,h) = Σ_y L_y min(C_y, C_{y*}) / |W|`, `y*` = `y` with its last phase toggled.

Conventions as in `SwitchRate.lean`: a full typed `n`-key is a list of length `n + 1` (seed,
then `n` phases from the source toward the terminal word), `L_n(y) = Lty y`,
`e_n(y) = d (Wty y) / Lty y`, and `H_n(y) = L_n(y) / (2·3^n)`.

Headline results: `tilt_int`, `length_tilt` (item 1); `pair_cauchy`, `pairing_tile`,
`pairing_row` (item 2).
-/

namespace Kol

open List

/-- The fair `n`-key law `H_n(y) = L_n(y)/(2·3^n)`. -/
def Hk (n : ℕ) (y : List Bool) : ℚ := (Lty y : ℚ) / (2 * 3 ^ n)

/-- The signed mean `e(y) = (#2 − #1)/L` of the tile of a key. -/
def ek (y : List Bool) : ℚ := (d (Wty y) : ℚ) / Lty y

/-- `TV(H_{m+1}, H_m × fair last bit)`. -/
def tvTilt (m : ℕ) : ℚ :=
  (1 / 2) * ∑ y ∈ keysF m, ∑ b : Bool, |Hk (m + 1) (y ++ [b]) - Hk m y / 2|

/-- The children (`n`-tiles, any `n`) of the parent cut `z`, `k` levels up. -/
def kidsOf (k z : ℕ) : Finset ℕ := Finset.Ico (P^[k] z) (P^[k] (z + 1))

/-- `C_y` for `y = t ++ [b]`: the number of children of `z` with depth-`(n+1)` key `y`. -/
def kidCnt (n k z : ℕ) (t : List Bool) (b : Bool) : ℕ :=
  ((kidsOf k z).filter fun x => keyK n x = t ∧ hb n x = b).card

/-- `Σ_y L_y min(C_y, C_{y*})`: the paired length of the parent `z` at age `h = n + 1`. -/
def pairLen (n k z : ℕ) : ℕ :=
  ∑ t ∈ keysF n, ∑ b : Bool, Lty (t ++ [b]) * min (kidCnt n k z t b) (kidCnt n k z t (!b))

/-- `p(W_m, h)` for the parent `z`, `h = n + 1`, `m = n + 1 + k`. -/
def pW (n k z : ℕ) : ℚ := (pairLen n k z : ℚ) / TL (n + 1 + k) z

-- item 1, the length tilt, `n = m + 1 ≤ 7`
#guard (List.range 7).all fun m =>
  tvTilt m == ∑ y ∈ keysF m, Hk m y * |ek y| / 6
-- item 2, the pairing inequality summed over a row, `h = n + 1`, `m = h + k`
#guard (List.range 3).all fun n => (List.range 4).all fun k => (List.range 5).all fun q =>
  decide (∑ z ∈ row q, pW n k z * tQ (n + 1 + k) z ≤ Ent (n + 1) (q + k) - Ent (n + 1 + k) q)
-- and it is not vacuous: some parent has a positive paired fraction
#guard decide (0 < ∑ z ∈ row 4, pW 1 3 z * tQ 5 z)

/-! ### Item 1: the length tilt -/

lemma keysF_ne_nil {m : ℕ} {y : List Bool} (hy : y ∈ keysF m) : y ≠ [] := by
  intro h; rw [mem_keysF, h] at hy; simp at hy

/-- `2 L_n(y,b) − 3 L_{n−1}(y) = D_{n−1}(y)`: `L_n = (3/2) L_{n−1} (1 + e_{n−1}/3)`. -/
lemma tilt_point {y : List Bool} (hy : y ≠ []) (b : Bool) :
    2 * (Lty (y ++ [b]) : ℤ) - 3 * Lty y = d (Wty y) := by
  rw [Lty_snoc hy, valsum_eq, Lty, d]
  have := count_true_false (Wty y)
  push_cast; omega

/-- **Item 1, integer form.** `Σ_{y,b} |2 L_n(y,b) − 3 L_{n−1}(y)| = 2 Σ_y |D_{n−1}(y)|`;
multiplied by `3/2` this is `(6·2·3^n)·TV = (6·2·3^n)·Σ_y H_{n−1}(y)|e_{n−1}(y)|/6 = 3 Σ_y |D|`. -/
theorem tilt_int (m : ℕ) :
    ∑ y ∈ keysF m, ∑ b : Bool, |2 * (Lty (y ++ [b]) : ℤ) - 3 * Lty y|
      = 2 * ∑ y ∈ keysF m, |d (Wty y)| := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [tilt_point (keysF_ne_nil hy), Fintype.sum_bool]
  ring

/-- **Item 1, the length tilt.** `TV(H_n, H_{n−1} × fair last bit) = E_{H_{n−1}} |e_{n−1}| / 6`,
with `n = m + 1`. -/
theorem length_tilt (m : ℕ) : tvTilt m = ∑ y ∈ keysF m, Hk m y * |ek y| / 6 := by
  unfold tvTilt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hne := keysF_ne_nil hy
  have hb : ∀ b : Bool,
      Hk (m + 1) (y ++ [b]) - Hk m y / 2 = (d (Wty y) : ℚ) / (4 * 3 ^ (m + 1)) := by
    intro b
    have h := tilt_point hne b
    have h' : (Lty (y ++ [b]) : ℚ) = (3 * Lty y + d (Wty y)) / 2 := by
      have : (2 : ℚ) * Lty (y ++ [b]) - 3 * Lty y = d (Wty y) := by exact_mod_cast h
      linarith
    unfold Hk
    rw [h']
    field_simp
    ring
  simp only [hb, Fintype.sum_bool]
  unfold Hk ek
  rcases eq_or_ne (Lty y : ℚ) 0 with h0 | h0
  · have : d (Wty y) = 0 := by
      have := abs_d_le (Wty y)
      have h0' : Lty y = 0 := by exact_mod_cast h0
      rw [Lty] at h0'; rw [h0'] at this; simpa using this
    simp [this, h0]
  · rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 4 * 3 ^ (m + 1)),
      abs_of_nonneg (by positivity : (0 : ℚ) ≤ Lty y)]
    field_simp
    ring

/-! ### Item 2: the pairing inequality -/

/-- **Abstract pairing inequality.** Children grouped by key `i`, with counts `w i`, of which
`w i − c i` are paired; lengths `L i`, charges `D i`. If the paired copies cancel, then with
`L_T = Σ w L`, `D_T = Σ w D`, `P_T = Σ (w − c) L`:
`(P_T/L_T) · D_T²/L_T ≤ Σ w D²/L − D_T²/L_T`. -/
theorem pair_cauchy {ι : Type*} (Y : Finset ι) (w c L D : ι → ℚ) (hc0 : ∀ i ∈ Y, 0 ≤ c i)
    (hcw : ∀ i ∈ Y, c i ≤ w i) (hL0 : ∀ i ∈ Y, 0 ≤ L i) (hL : ∀ i ∈ Y, 0 < c i → 0 < L i)
    (hpair : ∑ i ∈ Y, (w i - c i) * D i = 0) :
    (∑ i ∈ Y, (w i - c i) * L i) / (∑ i ∈ Y, w i * L i) *
        ((∑ i ∈ Y, w i * D i) ^ 2 / ∑ i ∈ Y, w i * L i)
      ≤ ∑ i ∈ Y, w i * (D i ^ 2 / L i) - (∑ i ∈ Y, w i * D i) ^ 2 / ∑ i ∈ Y, w i * L i := by
  set LT := ∑ i ∈ Y, w i * L i
  set PT := ∑ i ∈ Y, (w i - c i) * L i
  set DT := ∑ i ∈ Y, w i * D i
  set B := ∑ i ∈ Y, w i * (D i ^ 2 / L i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i hi =>
    mul_nonneg ((hc0 i hi).trans (hcw i hi)) (div_nonneg (sq_nonneg _) (hL0 i hi))
  have hPT : 0 ≤ PT := Finset.sum_nonneg fun i hi =>
    mul_nonneg (by linarith [hcw i hi]) (hL0 i hi)
  have hDT : DT = ∑ i ∈ Y, c i * D i := by
    have : DT = ∑ i ∈ Y, (w i - c i) * D i + ∑ i ∈ Y, c i * D i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hpair, zero_add]
  -- weighted Cauchy over the unpaired copies
  have hX : LT - PT = ∑ i ∈ Y, c i * L i := by
    simp only [LT, PT, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hCS : DT ^ 2 ≤ (LT - PT) * B := by
    set Z := Y.filter fun i => 0 < c i
    have hZ1 : ∑ i ∈ Y, c i * D i = ∑ i ∈ Z, c i * D i :=
      (Finset.sum_filter_of_ne fun i hi h => lt_of_le_of_ne (hc0 i hi)
        (fun h' => h (by rw [← h', zero_mul]))).symm
    have hZ2 : ∑ i ∈ Y, c i * L i = ∑ i ∈ Z, c i * L i :=
      (Finset.sum_filter_of_ne fun i hi h => lt_of_le_of_ne (hc0 i hi)
        (fun h' => h (by rw [← h', zero_mul]))).symm
    have hA : ∑ i ∈ Z, c i * (D i ^ 2 / L i) ≤ B := by
      calc ∑ i ∈ Z, c i * (D i ^ 2 / L i) ≤ ∑ i ∈ Y, c i * (D i ^ 2 / L i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun i hi _ => mul_nonneg (hc0 i hi) (div_nonneg (sq_nonneg _) (hL0 i hi))
        _ ≤ B := Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_right (hcw i hi) (div_nonneg (sq_nonneg _) (hL0 i hi))
    rw [hDT, hX, hZ1, hZ2]
    rcases Z.eq_empty_or_nonempty with he | hne
    · simp [he]
    have hpos : ∀ i ∈ Z, 0 < c i * L i := fun i hi => by
      obtain ⟨hi, h⟩ := Finset.mem_filter.1 hi
      exact mul_pos h (hL i hi h)
    have h := Finset.sq_sum_div_le_sum_sq_div Z (fun i => c i * D i) hpos
    have hS : 0 < ∑ i ∈ Z, c i * L i := Finset.sum_pos hpos hne
    have heq : ∑ i ∈ Z, (c i * D i) ^ 2 / (c i * L i) = ∑ i ∈ Z, c i * (D i ^ 2 / L i) :=
      Finset.sum_congr rfl fun i hi => by
        have := hpos i hi
        have hc := (Finset.mem_filter.1 hi).2
        have hl := hL i (Finset.mem_filter.1 hi).1 hc
        field_simp
    rw [heq, div_le_iff₀ hS] at h
    nlinarith
  rcases eq_or_lt_of_le (show 0 ≤ LT from Finset.sum_nonneg fun i hi =>
    mul_nonneg ((hc0 i hi).trans (hcw i hi)) (hL0 i hi)) with h0 | hpos
  · rw [← h0]; simp [hB]
  have key : PT * DT ^ 2 + DT ^ 2 * LT ≤ B * LT ^ 2 := by
    nlinarith [sq_nonneg PT, mul_nonneg hB (sq_nonneg PT), sq_nonneg DT]
  rw [div_mul_div_comm, le_sub_iff_add_le, div_add_div _ _ (by positivity) hpos.ne',
    div_le_iff₀ (by positivity)]
  nlinarith


/-- Keys of depth `n + 1`, split as (prefix type, last phase). -/
abbrev keyPairs (n : ℕ) : Finset (List Bool × Bool) := keysF n ×ˢ Finset.univ

/-- Group a sum over the children by their depth-`(n+1)` keys. -/
lemma sum_kids_group (n k z : ℕ) (f : List Bool → Bool → ℚ) :
    ∑ x ∈ kidsOf k z, f (keyK n x) (hb n x)
      = ∑ i ∈ keyPairs n, (kidCnt n k z i.1 i.2 : ℚ) * f i.1 i.2 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => (keyK n x, hb n x)) (t := keyPairs n)
    (fun x _ => by simp [mem_keysF, length_keyK])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f i.1 i.2) (fun x hx => by
    rw [← (Finset.mem_filter.1 hx).2]), Finset.sum_const, nsmul_eq_mul, kidCnt]
  congr 3

lemma TD_snoc (n x : ℕ) : TD (n + 1) x = d (Wty (keyK n x ++ [hb n x])) := by
  rw [TD, keyK_snoc]

lemma TL_snoc (n x : ℕ) : TL (n + 1) x = Lty (keyK n x ++ [hb n x]) := by
  rw [TL, keyK_snoc]

/-- The charge and length of a parent are the sums over its children. -/
lemma parent_sums (h k z : ℕ) :
    (TD (h + k) z : ℚ) = ∑ x ∈ kidsOf k z, (TD h x : ℚ) ∧
      (TL (h + k) z : ℚ) = ∑ x ∈ kidsOf k z, (TL h x : ℚ) := by
  have hz : P^[k] z ≤ P^[k] (z + 1) := P_iter_mono k (by omega)
  constructor
  · rw [TD_eq, Function.iterate_add_apply, Function.iterate_add_apply, d_seg_split h hz]
    push_cast; rfl
  · rw [TL_eq, Function.iterate_add_apply, Function.iterate_add_apply, len_split h hz]
    push_cast; rfl

/-- **Item 2, one `m`-tile.** With `h = n + 1`, `m = h + k` and `p = p(W_m, h)`:
`p · L_m e_m² ≤ Σ_{h-tiles} L_h e_h² − L_m e_m²`, i.e. `E[e_h² | W_m] − e_m² ≥ p e_m²`. -/
theorem pairing_tile (n k z : ℕ) :
    pW n k z * tQ (n + 1 + k) z ≤ ∑ x ∈ kidsOf k z, tQ (n + 1) x - tQ (n + 1 + k) z := by
  set w : List Bool × Bool → ℚ := fun i => (kidCnt n k z i.1 i.2 : ℚ)
  set mn : List Bool × Bool → ℚ :=
    fun i => (min (kidCnt n k z i.1 i.2) (kidCnt n k z i.1 (!i.2)) : ℕ)
  set L : List Bool × Bool → ℚ := fun i => (Lty (i.1 ++ [i.2]) : ℚ)
  set D : List Bool × Bool → ℚ := fun i => (d (Wty (i.1 ++ [i.2])) : ℚ)
  obtain ⟨hD, hL⟩ := parent_sums (n + 1) k z
  have hDT : (TD (n + 1 + k) z : ℚ) = ∑ i ∈ keyPairs n, w i * D i := by
    rw [hD]
    simpa only [TD_snoc, w, D] using sum_kids_group n k z fun t b => (d (Wty (t ++ [b])) : ℚ)
  have hLT : (TL (n + 1 + k) z : ℚ) = ∑ i ∈ keyPairs n, w i * L i := by
    rw [hL]
    simpa only [TL_snoc, w, L] using sum_kids_group n k z fun t b => (Lty (t ++ [b]) : ℚ)
  have hB : ∑ x ∈ kidsOf k z, tQ (n + 1) x = ∑ i ∈ keyPairs n, w i * (D i ^ 2 / L i) := by
    have := sum_kids_group n k z fun t b => (d (Wty (t ++ [b])) : ℚ) ^ 2 / Lty (t ++ [b])
    simpa only [tQ, TD_snoc, TL_snoc, w, D, L] using this
  have hPT : (pairLen n k z : ℚ) = ∑ i ∈ keyPairs n, (w i - (w i - mn i)) * L i := by
    rw [pairLen, Finset.sum_product]
    push_cast
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [w, mn, L]; push_cast; ring
  have hpair : ∑ i ∈ keyPairs n, (w i - (w i - mn i)) * D i = 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_eq_zero fun t ht => ?_
    have hne := keysF_ne_nil ht
    simp only [Fintype.sum_bool, w, mn, D, Bool.not_true, Bool.not_false, d_flip hne]
    rw [min_comm (kidCnt n k z t false)]
    push_cast; ring
  have hmn : ∀ i, (0 : ℚ) ≤ mn i := fun i => by positivity
  have hmain := pair_cauchy (keyPairs n) w (fun i => w i - mn i) L D
    (fun i _ => sub_nonneg.2 (by simp only [w, mn]; exact_mod_cast min_le_left _ _))
    (fun i _ => by linarith [hmn i])
    (fun i _ => by positivity)
    (fun i _ hc => by
      have hw : 0 < kidCnt n k z i.1 i.2 := by
        have : (0 : ℚ) < w i := by linarith [hmn i]
        simp only [w] at this
        exact_mod_cast this
      obtain ⟨x, hx⟩ := Finset.card_pos.1 hw
      obtain ⟨-, h1, h2⟩ := by simpa [kidCnt] using hx
      have := TL_pos (n + 1) x
      rw [TL_snoc, h1, h2] at this
      simp only [L]
      exact_mod_cast this)
    hpair
  rw [← hPT, ← hLT, ← hDT, ← hB] at hmain
  exact hmain

/-- **Item 2, the pairing inequality (6) of §2b**, summed over the parents of one row:
`N_r (V_h − V_m) ≥ N_r E_{Q_r}[p(W_m,h) e_m²]`, with `h = n + 1`, `m = h + k`, `r = q + m`. -/
theorem pairing_row (n k q : ℕ) :
    ∑ z ∈ row q, pW n k z * tQ (n + 1 + k) z ≤ Ent (n + 1) (q + k) - Ent (n + 1 + k) q := by
  have hle : u q ≤ u (q + 1) := (u_lt_succ q).le
  have : Ent (n + 1) (q + k) - Ent (n + 1 + k) q
      = ∑ z ∈ row q, (∑ x ∈ kidsOf k z, tQ (n + 1) x - tQ (n + 1 + k) z) := by
    unfold Ent kidsOf
    rw [row_eq_Ico, sum_Ico_split _ (P_iter_mono k) _ hle, ← row, ← Finset.sum_sub_distrib]
  rw [this]
  exact Finset.sum_le_sum fun z _ => pairing_tile n k z


end Kol
