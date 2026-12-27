import MorThm
import ChFiveB
import CxSeven
import CxRows
import KolakoskiCore.ReversalThm

/-! "K is morphic" in place of "K has a parity lock" in the notes finitely-many-subsystems,
complexity-exponent and reversal-obstruction. -/
namespace Kol.Mor
open List Set Filter Topology Function Kol.TT Kol.TZ Kol.FG Kol.DZ Kol.FS Kol.CX Kol.CH
open Kol.OM (CondII MinSub)

theorem morphic_iff : PL.Morphic k ↔ CondII :=
  ⟨lock_of_morphic,fun ⟨_,h⟩ => morphic_of_lock h⟩

/-- finitely-many-subsystems, Proposition 1(b): the three cases. -/
theorem one_b (fin : Finite (Ms FC.Yh)) :
    (PL.Morphic k ∧ ∀ A : Ms FC.Yh, flip A.1 ≠ A.1) ∨
    (¬ PL.Morphic k ∧ FC.Yh = Xs ∧ MinSub Xs) ∨
    (¬ PL.Morphic k ∧ FC.Yh ≠ Xs ∧ (∃ A : Ms FC.Yh, flip A.1 = A.1) ∧
      ∀ A : Ms FC.Yh, flip A.1 = A.1 → ∀ n > 0, IsPeriodicPt (der (dc_base BY)) n A →
        3 ≤ n ∧ 1 ≤ FS.free A n ∧ 2*FS.free A n < n) := by
  rw [morphic_iff]; exact proposition_one_b fin

/-- Corollary 5, first sentence, with the bound p_K(n) = O(n log 2n). -/
theorem five_morphic (h : PL.Morphic k) : Finite (Ms FC.Yh) ∧ dK = 0 ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (pc n : ℝ) ≤ C*(n*Real.log (2*n)) :=
  five_lock (morphic_iff.1 h)

/-- In the finite case K is morphic if and only if d_K = 0. -/
theorem five_iff (fin : Finite (Ms FC.Yh)) : PL.Morphic k ↔ dK = 0 := by
  have := Fintype.ofFinite (Ms FC.Yh)
  rw [morphic_iff,five_zero fin]

/-- In the finite case, if K is not morphic, some cycle has a free step. -/
theorem five_free (fin : Finite (Ms FC.Yh)) (h : ¬ PL.Morphic k) :
    ∃ Y : Ms FC.Yh, flip Y.1 = Y.1 ∧ Loose Y := by
  have := Fintype.ofFinite (Ms FC.Yh)
  exact some_loose fin fun c => h (morphic_iff.2 c)

/-- Corollary 7(a). -/
theorem seven_a (A : Ms FC.Yh) (s : flip A.1 ⊆ FC.Yh) (p : Per (dc_base BY) A)
    (q : Per (dc_base BY) (neg A s)) : flip A.1 = A.1 ∧ ¬ PL.Morphic k ∧ 0 < dK ∧
    (Tgt.Dekking ∨ ∀ n > 0, IsPeriodicPt (der (dc_base BY)) n A →
      3 ≤ n ∧ 1 ≤ FS.free A n ∧ 2*FS.free A n < n) := by
  have h := corollary_seven_a A s p q
  exact ⟨h.1,fun m => h.2.1 (morphic_iff.1 m),CH.seven_a A s p q,h.2.2⟩

/-- Corollary 7(b). -/
theorem seven_b (h : ¬ PL.Morphic k) (d : dK = 0) : Infinite (Ms FC.Yh) ∧
    ∀ A : Ms FC.Yh, flip A.1 = A.1 → ¬ Per (dc_base BY) A :=
  CH.seven_b (fun c => h (morphic_iff.2 c)) d

/-- Theorem 8: under a uniform frequency φ of the letter 2, K is morphic if and only if φ ≠ 1/2. -/
theorem eight_iff {φ : ℝ} (h : UFreq φ) : PL.Morphic k ↔ φ ≠ 1/2 := by
  refine ⟨fun m e => ?_,fun n => morphic_iff.2 (theorem_eight_a h n).2.1⟩
  subst e
  exact (theorem_eight_b h).1 (morphic_iff.1 m)

/-- The bound for a morphic K that complexity-exponent quotes as (In7). -/
theorem morphic_bound (h : PL.Morphic k) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (pc n : ℝ) ≤ C*(n*Real.log n) := by
  obtain ⟨-,-,C,C0,hC⟩ := five_morphic h
  refine ⟨2*C,?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine (hC n (by omega)).trans ?_
  have l : Real.log (2*n) ≤ 2*Real.log n := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (by norm_num) n2]
  calc C*(n*Real.log (2*n)) ≤ C*(n*(2*Real.log n)) := by gcongr
    _ = _ := by ring

/-- complexity-exponent, Remark 2 of §4.5: if d_K > 0, then K is not morphic. -/
theorem not_morphic (h : 0 < dK) : ¬ PL.Morphic k := CX.not_morphic morphic_bound h

/-- complexity-exponent, Theorem 6(c), without a hypothesis. -/
theorem six_c (h0 : 0 < dK) (h1 : dK < 1/12000) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (pc n : ℝ) ≤ C*(n : ℝ)^(1+1/12000 : ℝ)) ∧
    (0 < lm RK 0 ∧ lm RK 0 < 5/10^5) ∧ (∃ w, DB.Smooth w ∧ ∀ a, seg a (a+w.length) ≠ w) ∧
    ¬ PL.Morphic k := by
  have h := theorem_six_c h0 h1
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2 morphic_bound⟩

/-- complexity-exponent, Corollary 7, without a hypothesis. -/
theorem cx_seven (fin : Finite (Ms FC.Yh)) :
    PL.Morphic k ∨ ∃ A : Ms FC.Yh, flip A.1 = A.1 ∧
      0 < 1/(minimalPeriod (FS.step fin) A : ℝ) ∧ 1/(minimalPeriod (FS.step fin) A : ℝ) ≤ dK := by
  by_cases m : PL.Morphic k
  · exact Or.inl m
  have := Fintype.ofFinite (Ms FC.Yh)
  obtain ⟨A,hA,-⟩ := five_free fin m
  have p : 0 < minimalPeriod (FS.step fin) A :=
    minimalPeriod_pos_of_mem_periodicPts ((FS.step fin).injective.mem_periodicPts A)
  have q : IsPeriodicPt (der (dc_base BY)) (minimalPeriod (FS.step fin) A) A :=
    isPeriodicPt_minimalPeriod (FS.step fin) A
  have f := (loose_free p q).1 ⟨0,hA⟩
  have b := ((CH.five_a fin ⟨A,0,hA⟩).2.1 A _ p q f).2
  have p' : (0 : ℝ) < minimalPeriod (FS.step fin) A := by exact_mod_cast p
  refine Or.inr ⟨A,hA,by positivity,le_trans ?_ b⟩
  have l0 : 0 < Real.log (5/3) := Real.log_pos (by norm_num)
  have l : 1 ≤ Real.log 2/Real.log (5/3) := by
    rw [one_le_div l0]; exact Real.log_le_log (by norm_num) (by norm_num)
  have f' : (1 : ℝ) ≤ FS.free A (minimalPeriod (FS.step fin) A) := by exact_mod_cast f
  have := div_le_div_of_nonneg_right f' p'.le
  exact this.trans (le_mul_of_one_le_right (by positivity) l)

/-- K is morphic if and only if only finitely many parity columns occur. -/
theorem columns_iff : PL.Morphic k ↔ (Set.range PL.col).Finite := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · obtain ⟨n,hn⟩ := lock_of_morphic h
    exact PL.lock_finite_cols hn
  by_contra m
  have w := RO.remark1.2 fun N => by
    by_contra! q
    refine m (morphic_iff.2 ⟨N,fun i j e => ?_⟩)
    by_contra ne
    exact q i j N le_rfl ne e
  exact RO.corollary (fun N => by
    obtain ⟨u,hu,h1,h2⟩ := w N
    exact ⟨u,hu,h1,Or.inr h2⟩) h

/-- reversal-obstruction, Corollary. -/
theorem reversal (h : ∀ N, ∃ w : List Bool, N ≤ w.length ∧ RO.IsFactor w ∧
    (RO.IsFactor (comp w.reverse) ∨ RO.IsFactor (comp w))) : ¬ PL.Morphic k :=
  fun m => RO.corollary h (columns_iff.1 m)

end Kol.Mor
#print axioms Kol.Mor.one_b
#print axioms Kol.Mor.five_morphic
#print axioms Kol.Mor.five_iff
#print axioms Kol.Mor.seven_a
#print axioms Kol.Mor.seven_b
#print axioms Kol.Mor.eight_iff
#print axioms Kol.Mor.six_c
#print axioms Kol.Mor.cx_seven
#print axioms Kol.Mor.columns_iff
#print axioms Kol.Mor.reversal
