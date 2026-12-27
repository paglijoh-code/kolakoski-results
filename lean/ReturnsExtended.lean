import ReturnsRun.Main
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Order.LiminfLimsup

/-! Prefix returns v2, Theorem 4′. Keep the new long scan explicit. -/
namespace Kol.RN
open Kol.PR Kol.FC Kol.RO

def check36 : Option ByteArray → Bool
  | none => false
  | some a => hiter a 36 2 == 8622646 && hiter a 37 2 == 12933971 &&
      piter a 39 2 == 14478573

theorem run36 : check36 (kbytes 14478573) = true := by native_decide

theorem constants36 : PR.H 36 = 8622646 ∧ PR.H 37 = 12933971 ∧ P^[39] 2 = 14478573 := by
  have h := run36
  generalize e : kbytes 14478573 = o at h
  cases o with
  | none => exact absurd h (by simp [check36])
  | some a =>
    simp only [check36, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨ha,hb⟩,hc⟩ := h
    have hk := kbytes_sound e
    exact ⟨(hiter_sound hk 36 2 (by omega)).symm.trans ha,
      (hiter_sound hk 37 2 (by omega)).symm.trans hb,
      (piter_sound hk 39 2 (by omega)).symm.trans hc⟩

theorem gap36 : gapD 36 = 1544602 := by
  rw [gapD, show 36 + 3 = 39 from rfl, show 36 + 1 = 37 from rfl,
    constants36.2.2, constants36.2.1]

/-- Only the initial exclusion up to P^60(2) is needed for the return bounds. -/
def NoEarly : Prop := ∀ b : ℕ, 1 ≤ b → b ≤ P^[60] 2 →
  ¬ (∀ i < 36, (P^[i] b).bodd = false)

lemma noA (h : NoEarly) (m : ℕ) (hm : m ∈ A 36) : P^[57+2] 2 < m := by
  obtain ⟨h1, -, h3⟩ := hm
  by_contra! bad
  have hpm := P_strictMono.monotone bad
  rw [← iter_succ, show 57+2+1 = 60 by decide] at hpm
  apply h (P m - 1) (by have := one_lt_P h1; omega) (by omega)
  have key : ∀ i < 36, P^[i] (P m - 1) = P^[i+1] m - 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [iter_succ, ih (by omega), iter_succ (i+1), iter_succ i]
      have := P_pred_odd (x := P^[i] m) (by have := iter_pos i h1; omega) (h3 i (by omega))
      omega
  intro i hi
  rw [key i hi, bodd_pred (by have := iter_pos (i+1) h1; omega), h3 _ (by omega)]
  rfl

theorem return_bounds (h : NoEarly) {n a : ℕ} (hn : 8622646 < n) (ha : a ∈ S n) :
    P^[57] (n + 3) ≤ a ∧ 10811872312 * n < a := by
  have h1 := thm4a_gen 36 57 (noA h) (by rw [constants36.1]; exact hn) ha
  rw [gap36] at h1
  have h2 := iter_mono 57 (show n + 400 ≤ n + 1544602 by omega)
  have h3 := g_iter lemma42_K 57 n
  have hg : (10811872312 : ℚ) < (7499 / 5000) ^ 57 := by norm_num
  have h4 : ((P^[57] (n + 400) : ℕ) : ℚ) ≤ a + 1 := by exact_mod_cast le_trans h2 h1
  have h5 : (10811872312 : ℚ) * n ≤ (7499 / 5000) ^ 57 * n :=
    mul_le_mul_of_nonneg_right hg.le (by positivity)
  have hs : StrictMono (P^[57]) := P_strictMono.iterate 57
  have h6 := hs (show n + 3 < n + 400 by omega)
  exact ⟨by omega, by exact_mod_cast (show (10811872312 : ℚ) * n < a by linarith)⟩

theorem period_bound (h : NoEarly) {L p : ℕ} (hL : 93226947552200198 ≤ L)
    (hp : 1 ≤ p) (hpL : p ≤ L) (hper : ∀ i, i + p < L → k (i+p) = k i) :
    10811872312 * L ≤ 10811872313 * p ∧ (L : ℚ) / p < 10000000001 / 10000000000 := by
  have key : 10811872312 * L ≤ 10811872313 * p := by
    by_cases hn : 8622646 < L-p
    · have hS : p ∈ S (L-p) := ⟨hp, fun i hi => by rw [add_comm]; exact hper i (by omega)⟩
      have := (return_bounds h hn hS).2
      omega
    · omega
  refine ⟨key, ?_⟩
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  rw [div_lt_div_iff₀ hp' (by norm_num)]
  have : (10811872312 : ℚ) * L ≤ 10811872313 * p := by exact_mod_cast key
  linarith

/-- The stated uniqueness and exact leading zero count suffice for the last clause. -/
def LongScan : Prop :=
  (∀ b : ℕ, 1 ≤ b → b ≤ 99012092369 →
    (∀ i < 36, (P^[i] b).bodd = false) → b = 79161021730) ∧
  (∀ i < 40, (P^[i] 79161021730).bodd = false) ∧ (P^[40] 79161021730).bodd = true

theorem noEarly_of_scan (h : LongScan) (h60 : P^[60] 2 = 72214051912) : NoEarly := by
  intro b hb hle hz
  rw [h60] at hle
  have := h.1 b hb (by omega) hz
  omega

theorem no_zero_column (h : LongScan) {b : ℕ} (hb : b ≤ 99012092369) : ¬ zeroCol b := by
  intro hz
  have he := h.1 b hz.1 hb (fun i _ => hz.2 i)
  have hn := hz.2 40
  rw [he, h.2.2] at hn
  contradiction

/-- Infimum of the positive return offsets, with top for a missing return. -/
noncomputable def firstOffset (n : ℕ) : ENNReal := ⨅ a ∈ S n, (a : ENNReal)

open Filter in
theorem return_liminf (h : NoEarly) :
    (10800000000 : ENNReal) < liminf (fun n : ℕ => firstOffset n / n) atTop := by
  refine lt_of_lt_of_le (show (10800000000 : ENNReal) < 10811872312 by
    exact_mod_cast (by decide : (10800000000 : ℕ) < 10811872312)) ?_
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le _ fun _ => le_top) ?_
  filter_upwards [eventually_gt_atTop (8622646 : ℕ)] with n hn
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast (by omega : n ≠ 0)))
    (Or.inl (by simp))).mpr
  refine le_iInf fun a => le_iInf fun ha => ?_
  exact_mod_cast (return_bounds h hn ha).2.le

#print axioms return_liminf
#print axioms return_bounds
#print axioms period_bound
#print axioms no_zero_column

#print axioms constants36
#print axioms noA
end Kol.RN
