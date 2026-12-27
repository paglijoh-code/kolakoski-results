import KolakoskiCore.RangeK
import KolakoskiCore.RangeF4
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The range theorem with the published parameters, and the rate log₂log₂N / 6150

Published note `discrepancy/range-theorem`, Theorem 1 and §5. This file is the (C) route, with the
complexity bound F4 (`RangeF4.lean`) in the counting of Lemma 6.

- Scales: `u₀ = ⌈log₂ m₀⌉`, `m₀ = 16(B+1)`, `u_{i+1} = 64 u_i + 2`, `I_i = 32 u_i`,
  `m_{i+1} = 4 T_i² = 2^{2 + 64 u_i}`, `s = 1024 B`, `J = I_{s−1}`, `M₀ = 4 m_s = 2^{2J+4}`,
  `N_B = 2^{4J+6}`.
- `Sys.range_note`: for any system with (S), (E) and factor complexity `p(ℓ) ≤ 64 ℓ⁵`,
  the range of h on `[0, N_B]` exceeds `B` (for `B ≥ 1`).
- `Sys.rate`: for every `N ≥ 2` there are `p, q ≤ N` with `log₂log₂N < 6150 (h p − h q)`,
  i.e. `W(N) > log₂log₂N / 6150`.
- `K_range_note`, `K_rate`: the same for K.
-/

namespace Kol
namespace RG

open Finset

/-! ### Scales -/

def uu (B : ℕ) : ℕ → ℕ
  | 0 => Nat.clog 2 (16 * (B + 1))
  | i + 1 => 64 * uu B i + 2

def mm (B : ℕ) : ℕ → ℕ
  | 0 => 16 * (B + 1)
  | i + 1 => 2 ^ (2 + 64 * uu B i)

def sc (B : ℕ) : ℕ := 1024 * B

def JJ (B : ℕ) : ℕ := 32 * uu B (sc B - 1)

def MM0 (B : ℕ) : ℕ := 2 ^ (2 * JJ B + 4)

/-- `N_B = 2^{4J+6}`. -/
def NB (B : ℕ) : ℕ := 2 ^ (4 * JJ B + 6)

lemma mm_le_pow (B i : ℕ) : mm B i ≤ 2 ^ uu B i := by
  cases i with
  | zero => exact Nat.le_pow_clog (by norm_num) _
  | succ i => simp only [mm, uu]; exact le_of_eq (by ring_nf)

lemma uu_pos (B i : ℕ) : 1 ≤ uu B i := by
  cases i with
  | zero => exact Nat.clog_pos (by norm_num) (by omega)
  | succ i => simp only [uu]; omega

lemma uu_mono (B : ℕ) : Monotone (uu B) :=
  monotone_nat_of_le_succ fun i => by simp only [uu]; omega

lemma uu_ge (B i : ℕ) : i ≤ uu B i := by
  induction i with
  | zero => omega
  | succ i ih => simp only [uu]; omega

lemma mm_ge (B i : ℕ) : 16 * (B + 1) ≤ mm B i := by
  induction i with
  | zero => simp [mm]
  | succ i ih =>
    have a := mm_le_pow B i
    have b : 2 ^ uu B i ≤ 2 ^ (2 + 64 * uu B i) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [mm]; omega

lemma mm_succ (B i : ℕ) : mm B (i + 1) = 4 * (2 ^ (32 * uu B i)) ^ 2 := by
  simp only [mm]; rw [← pow_mul, pow_add]; ring_nf

lemma mm_sc (B : ℕ) (hB : 1 ≤ B) : mm B (sc B) = 2 ^ (2 * JJ B + 2) := by
  have : sc B = (sc B - 1) + 1 := by simp only [sc]; omega
  rw [this, mm]; simp only [JJ]; ring_nf

lemma MM0_eq (B : ℕ) (hB : 1 ≤ B) : MM0 B = 4 * mm B (sc B) := by
  rw [mm_sc B hB, MM0, pow_add, pow_add]; ring

/-! ### The counting condition of Lemma 6 with F4 -/

lemma frac_le : ((16 : ℚ) / 15) ^ 32 ≤ 8 := by norm_num

/-- Lemma 6's count with I = 32u, threshold I/16 = 2u, and a word count ≤ 64 (3m)⁵. -/
lemma count_note {m u Wc : ℕ} (hm : 16 ≤ m) (hmu : m ≤ 2 ^ u) (hW : Wc ≤ 64 * (3 * m) ^ 5) :
    (2 : ℚ) * (Wc * (16 ^ (2 * u) * (16 / 15) ^ (32 * u))) < 2 ^ (32 * u) := by
  have hu : 4 ≤ u := by
    by_contra h; push Not at h
    have : 2 ^ u ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have w1 : 64 * (3 * m) ^ 5 ≤ m ^ 9 := by
    have : 16 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
    have e : 64 * (3 * m) ^ 5 = 15552 * m ^ 5 := by ring
    have e2 : m ^ 9 = m ^ 4 * m ^ 5 := by ring
    rw [e, e2]; exact Nat.mul_le_mul_right _ (by norm_num at this ⊢; omega)
  have w2 : m ^ 9 ≤ 2 ^ (9 * u) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hmu 9
  have hWq : (Wc : ℚ) ≤ 2 ^ (9 * u) := by exact_mod_cast hW.trans (w1.trans w2)
  have h16 : (16 : ℚ) ^ (2 * u) = 2 ^ (8 * u) := by
    rw [show (16 : ℚ) = 2 ^ 4 by norm_num, ← pow_mul]; ring_nf
  have hf : ((16 : ℚ) / 15) ^ (32 * u) ≤ 2 ^ (3 * u) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) u
  calc (2 : ℚ) * (Wc * (16 ^ (2 * u) * (16 / 15) ^ (32 * u)))
      ≤ 2 * (2 ^ (9 * u) * (2 ^ (8 * u) * 2 ^ (3 * u))) := by
        rw [h16]; gcongr
    _ = 2 ^ (20 * u + 1) := by ring
    _ < 2 ^ (32 * u) := pow_lt_pow_right₀ (by norm_num) (by omega)

namespace Sys

variable {S : Sys}

/-- The complexity hypothesis (C) with C = 64, κ = 5, as F4 gives it for K. -/
def Cplx (S : Sys) : Prop :=
  ∀ ℓ N, 1 ≤ ℓ → ((range N).image fun x => (fun i : Fin ℓ => S.x (x + i))).card ≤ 64 * ℓ ^ 5

/-- The scale-i increment at the l-th iterate of M₀ (published parameters). -/
def Dn (S : Sys) (B i l : ℕ) : ℚ :=
  S.F (mm B (i + 1)) (S.it l (MM0 B)) - S.F (mm B i) (S.it l (MM0 B))

/-- **Theorem 1, first part** (abstract, with (C)). For `B ≥ 1` the range of h on `[0, N_B]`,
`N_B = 2^{4J+6}`, exceeds `B`. -/
theorem range_note (hC : S.Cplx) (B : ℕ) (hB : 1 ≤ B) :
    ∃ p ≤ NB B, ∃ q ≤ NB B, (B : ℤ) < S.h p - S.h q := by
  by_contra hcon
  push Not at hcon
  set s := sc B
  set J := JJ B
  set N := NB B
  have hJe : J = 32 * uu B (s - 1) := rfl
  have hs1 : 1 ≤ s := by simp only [s, sc]; omega
  have hNdef : N = 2 ^ (4 * J + 6) := rfl
  have hM0def : MM0 B = 2 ^ (2 * J + 4) := rfl
  have hJ : 32 ≤ J := by have := uu_pos B (s - 1); omega
  have hms : mm B s = 2 ^ (2 * J + 2) := mm_sc B hB
  -- everything is below N
  have hbelow : ∀ l ≤ 2 * J, S.it l (MM0 B) + mm B s ≤ N := by
    intro l hl
    have a := it_le_pow (S := S) l (MM0 B)
    have b : 2 ^ l * MM0 B ≤ 2 ^ (4 * J + 4) := by
      rw [hM0def, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have c : 2 ^ (2 * J + 2) ≤ 2 ^ (4 * J + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have d : 2 ^ (4 * J + 6) = 4 * 2 ^ (4 * J + 4) := by rw [show 4 * J + 6 = 4 * J + 4 + 2 by omega, pow_add]; ring
    rw [hNdef, hms]; omega
  have hD0 : ∀ i l, 0 ≤ S.Dn B i l := fun i l => by
    unfold Dn
    have : mm B i ≤ mm B (i + 1) := by
      have a := mm_le_pow B i
      have b : 2 ^ uu B i ≤ 2 ^ (2 + 64 * uu B i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [mm] at *; omega
    linarith [F_mono (S := S) this (S.it l (MM0 B))]
  -- each scale
  have stepB : ∀ i < s, (J : ℚ) / 256 ≤ ∑ l ∈ range (2 * J), S.Dn B i l := by
    intro i hi
    set mi := mm B i
    set ui := uu B i
    set Ii := 32 * ui
    have hmi : 16 * (B + 1) ≤ mi := mm_ge B i
    have hmu : mi ≤ 2 ^ ui := mm_le_pow B i
    have hu1 : 1 ≤ ui := uu_pos B i
    have hIJ : Ii ≤ J := by
      have := uu_mono B (show i ≤ s - 1 by omega); omega
    have h3 : 3 * mi ≤ 2 ^ Ii := by
      have : 2 ^ ui * 4 ≤ 2 ^ Ii := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hR : (2 ^ Ii) ^ 2 ≤ mm B (i + 1) := by
      rw [mm_succ]; have : (2 ^ Ii) ^ 2 = (2 ^ (32 * uu B i)) ^ 2 := rfl; omega
    have per : ∀ k < J, ((Ii : ℕ) : ℚ) / 256 ≤ ∑ j ∈ range Ii, S.Dn B i (j + k) := by
      intro k hk
      set M := S.it k (MM0 B)
      have hM : 4 * 2 ^ Ii ≤ M := by
        have a : 2 ^ Ii ≤ 2 ^ (2 * J) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have b := le_it (S := S) k (MM0 B)
        have c : 16 * 2 ^ (2 * J) = MM0 B := by rw [hM0def, pow_add]; ring
        omega
      have hW : ∀ p ≤ S.it (Ii - 1) M, ∀ q ≤ S.it (Ii - 1) M, S.h p - S.h q ≤ B := by
        have e : S.it (Ii - 1) M ≤ N := by
          simp only [M]; rw [it_add]
          have := it_le_it (S := S) (MM0 B) (show Ii - 1 + k ≤ 2 * J by omega)
          have := hbelow (2 * J) le_rfl
          omega
        exact fun p hp q hq => hcon p (hp.trans e) q (hq.trans e)
      have hWc := hC (3 * mi) M (by omega)
      have l7 := lemma7_gen (S := S) B mi Ii (mm B (i + 1)) M (2 * ui)
        ((range M).image (S.window mi)) (by omega) (by omega) h3 hR hM
        (fun x hx => mem_image_of_mem _ (mem_range.mpr hx))
        (count_note (by omega) hmu hWc) hW
      have e : ∑ j ∈ range Ii, (S.F (mm B (i + 1)) (S.it j M) - S.F mi (S.it j M)) =
          ∑ j ∈ range Ii, S.Dn B i (j + k) := by
        refine sum_congr rfl fun j _ => ?_
        simp only [Dn, M, it_add, mi]
      rw [e] at l7
      refine le_trans ?_ l7
      have : ((Ii : ℕ) : ℚ) / 256 ≤ ((2 * ui + 1 : ℕ) : ℚ) / 16 := by
        simp only [Ii]; push_cast; linarith
      exact this
    have h1 : ∑ k ∈ range J, ((Ii : ℕ) : ℚ) / 256 ≤ ∑ k ∈ range J, ∑ j ∈ range Ii, S.Dn B i (j + k) :=
      sum_le_sum fun k hk => per k (mem_range.mp hk)
    rw [sum_comm] at h1
    have h3' : ∀ j ∈ range Ii, ∑ k ∈ range J, S.Dn B i (j + k) ≤ ∑ l ∈ range (2 * J), S.Dn B i l := by
      intro j hj
      have : ∑ k ∈ range J, S.Dn B i (j + k) = ∑ l ∈ Ico j (j + J), S.Dn B i l := by
        rw [sum_Ico_eq_sum_range, show j + J - j = J by omega]
      rw [this]
      refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => hD0 i l
      simp only [mem_Ico, mem_range] at hl hj ⊢; omega
    have h4 := sum_le_sum h3'
    simp only [sum_const, card_range, nsmul_eq_mul] at h1 h4
    have hIq : (0 : ℚ) < Ii := by exact_mod_cast (show 0 < Ii by omega)
    have : (Ii : ℚ) * (J / 256) ≤ Ii * ∑ l ∈ range (2 * J), S.Dn B i l := by
      linarith
    exact le_of_mul_le_mul_left this hIq
  -- telescope
  have tele : ∑ i ∈ range s, ∑ l ∈ range (2 * J), S.Dn B i l =
      ∑ l ∈ range (2 * J), (S.F (mm B s) (S.it l (MM0 B)) - S.F (mm B 0) (S.it l (MM0 B))) := by
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    exact sum_range_sub (fun i => S.F (mm B i) (S.it l (MM0 B))) s
  have upper : ∑ l ∈ range (2 * J), (S.F (mm B s) (S.it l (MM0 B)) - S.F (mm B 0) (S.it l (MM0 B))) ≤
      ∑ l ∈ range (2 * J), (B : ℚ) := by
    refine sum_le_sum fun l hl => ?_
    have hy := hbelow l (by simp at hl; omega)
    exact_mod_cast F_sub_le (S := S) (B : ℤ) hy hcon
  have lower := sum_le_sum fun i hi => stepB i (mem_range.mp hi)
  rw [tele] at lower
  have := lower.trans upper
  rw [sum_const, sum_const, card_range, card_range, nsmul_eq_mul, nsmul_eq_mul] at this
  have hJq : (32 : ℚ) ≤ J := by exact_mod_cast hJ
  have hBq : (1 : ℚ) ≤ B := by exact_mod_cast hB
  simp only [s, sc] at this
  push_cast at this
  nlinarith

/-! ### The rate -/

lemma u0_le (B : ℕ) : uu B 0 ≤ B + 4 := by
  simp only [uu]
  apply Nat.clog_le_of_le_pow
  have : B + 1 ≤ 2 ^ B := Nat.lt_two_pow_self
  rw [pow_add]; omega

lemma uu_le (B i : ℕ) : uu B i + 1 ≤ 64 ^ i * (uu B 0 + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show uu B (i + 1) = 64 * uu B i + 2 from rfl, pow_succ]; nlinarith

lemma pow64 (B : ℕ) (hB : 1 ≤ B) : 2 * B + 16 ≤ 2 ^ (6 * B) := by
  induction B, hB using Nat.le_induction with
  | base => norm_num
  | succ B hB ih =>
    rw [show 6 * (B + 1) = 6 * B + 6 by ring, pow_add]; omega

/-- Rate step 1–2: `log₂ N_B = 4J + 6 ≤ 2^{6150 B}`. -/
lemma log_NB (B : ℕ) (hB : 1 ≤ B) : 4 * JJ B + 6 ≤ 2 ^ (6150 * B) := by
  have h1 := uu_le B (sc B - 1)
  have h2 := u0_le B
  have h3 := pow64 B hB
  have e : 64 ^ (sc B - 1) * 64 = 2 ^ (6144 * B) := by
    rw [← pow_succ, show sc B - 1 + 1 = 1024 * B by simp only [sc]; omega,
      show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul]; ring_nf
  have e2 : 2 ^ (6150 * B) = 2 ^ (6144 * B) * 2 ^ (6 * B) := by rw [← pow_add]; ring_nf
  have hp : 1 ≤ 2 ^ (6144 * B) := Nat.one_le_two_pow
  simp only [JJ]
  -- 4J + 6 = 128 u + 6 ≤ 2·64^s·(B+5) + 6 ≤ 2^{6144B}(2B+16)
  have k1 : 128 * uu B (sc B - 1) ≤ 2 * (64 ^ (sc B - 1) * 64) * (B + 5) := by nlinarith
  rw [e] at k1
  rw [e2]
  nlinarith

lemma NB_eq (B : ℕ) : NB B = 2 ^ (4 * JJ B + 6) := rfl

lemma NB_gt (B : ℕ) : B < NB B := by
  have a : B ≤ JJ B := by
    have := uu_ge B (sc B - 1); simp only [JJ, sc] at *; omega
  have b := Nat.lt_two_pow_self (n := 4 * JJ B + 6)
  simp only [NB]; omega

lemma logb_lt_of_lt_pow {y : ℝ} (hy : 0 < y) {k : ℕ} (h : y < 2 ^ k) : Real.logb 2 y < k := by
  have := Real.logb_lt_logb (b := 2) (by norm_num) hy h
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this

lemma loglog_lt {N a c : ℕ} (hN : 2 ≤ N) (h1 : N < 2 ^ a) (h2 : a ≤ 2 ^ c) :
    Real.logb 2 (Real.logb 2 N) < c := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have l1 : Real.logb 2 (N : ℝ) < a := logb_lt_of_lt_pow (by linarith) (by exact_mod_cast h1)
  have l0 : 0 < Real.logb 2 (N : ℝ) := Real.logb_pos (by norm_num) (by linarith)
  have l2 : Real.logb 2 (N : ℝ) < 2 ^ c := by
    have : (a : ℝ) ≤ 2 ^ c := by exact_mod_cast h2
    linarith
  exact logb_lt_of_lt_pow l0 l2

/-- **Theorem 1, rate.** `W(N) > log₂log₂N / 6150` for every `N ≥ 2`: there are `p, q ≤ N`
with `log₂log₂N < 6150 (h p − h q)`. -/
theorem rate (hC : S.Cplx) (N : ℕ) (hN : 2 ≤ N) :
    ∃ p ≤ N, ∃ q ≤ N, Real.logb 2 (Real.logb 2 N) < 6150 * ((S.h p - S.h q : ℤ) : ℝ) := by
  have hex : ∃ B, N < NB (B + 1) := ⟨N, by have := NB_gt (N + 1); omega⟩
  set B0 := Nat.find hex
  have hlt : N < NB (B0 + 1) := Nat.find_spec hex
  rcases hB0 : B0 with _ | B
  · -- small N: W(N) ≥ 1
    rw [hB0, zero_add, NB_eq] at hlt
    have hl := loglog_lt hN hlt (log_NB 1 le_rfl)
    have h01 : S.h 1 - S.h 0 = 1 ∨ S.h 0 - S.h 1 = 1 := by
      have := h_succ (S := S) 0
      rw [zero_add] at this
      unfold sgn at this
      split_ifs at this <;> [left; right] <;> omega
    rcases h01 with e | e
    · exact ⟨1, by omega, 0, by omega, by rw [e]; push_cast at hl ⊢; linarith⟩
    · exact ⟨0, by omega, 1, by omega, by rw [e]; push_cast at hl ⊢; linarith⟩
  · -- N_{B+1} ≤ N < N_{B+2}
    have hge : NB (B + 1) ≤ N := by
      have := Nat.find_min hex (show B < B0 by omega)
      omega
    rw [hB0, NB_eq] at hlt
    obtain ⟨p, hp, q, hq, hpq⟩ := range_note hC (B + 1) (by omega)
    refine ⟨p, hp.trans hge, q, hq.trans hge, ?_⟩
    have hl := loglog_lt hN hlt (log_NB (B + 1 + 1) (by omega))
    have : ((B + 2 : ℕ) : ℝ) ≤ ((S.h p - S.h q : ℤ) : ℝ) := by
      have : ((B + 2 : ℕ) : ℤ) ≤ S.h p - S.h q := by push_cast at hpq ⊢; omega
      exact_mod_cast this
    push_cast at hl this ⊢
    linarith

end Sys

/-! ### K -/

lemma getD_seg (n ℓ i : ℕ) (hi : i < ℓ) : (seg n (n + ℓ)).getD i false = k (n + i) := by
  rw [← ofFn_seg]; simp [List.getD_eq_getElem?_getD, hi]

/-- F4 in the form `Sys.Cplx` for K. -/
theorem K_cplx : KSys.Cplx := by
  intro ℓ N hℓ
  have e : ((range N).image fun x => (fun i : Fin ℓ => KSys.x (x + i))) =
      ((range N).image fun n => seg n (n + ℓ)).image fun w => (fun i : Fin ℓ => w.getD i false) := by
    rw [image_image]
    refine image_congr fun n _ => ?_
    funext i
    simp only [Function.comp]
    rw [getD_seg n ℓ i i.2]; rfl
  rw [e]
  exact (card_image_le).trans (F4 ℓ N hℓ)

/-- **Theorem 1 for K** (published parameters). For `B ≥ 1`, the range of the discrepancy on
`[0, N_B]`, `N_B = 2^{4J+6}`, exceeds `B`. -/
theorem K_range_note (B : ℕ) (hB : 1 ≤ B) : ∃ p ≤ NB B, ∃ q ≤ NB B, (B : ℤ) < D p - D q :=
  Sys.range_note (S := KSys) K_cplx B hB

/-- **Theorem 1, rate, for K.** For every `N ≥ 2`, `W(N) > log₂log₂N / 6150`. -/
theorem K_rate (N : ℕ) (hN : 2 ≤ N) :
    ∃ p ≤ N, ∃ q ≤ N, Real.logb 2 (Real.logb 2 N) < 6150 * ((D p - D q : ℤ) : ℝ) :=
  Sys.rate (S := KSys) K_cplx N hN

end RG
end Kol
