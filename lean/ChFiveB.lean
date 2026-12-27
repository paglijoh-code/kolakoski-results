import ChFive
import FinUni

/-! finitely-many-subsystems, Corollary 5(a) and (b), and Corollary 7. -/
namespace Kol.CH
open List Set TT TZ OM FG DZ Function Filter Topology
open Kol.ReturnGaps Kol.CX Kol.FS
set_option linter.concreteInstances false
variable (fin : Finite (Ms FC.Yh)) [Fintype (Ms FC.Yh)] {n : ℕ} {Y : Ms FC.Yh}

lemma sum_later (g : Ms FC.Yh → ℕ) (i : ℕ) : ∑ Y, g ((plus fin)^[i] Y) = ∑ Y, g Y := by
  have : (plus fin)^[i] = ⇑((step fin)⁻¹^i) := by
    change (⇑(step fin)⁻¹)^[i] = _
    rw [Equiv.Perm.iterate_eq_pow]
  rw [this]; exact Equiv.sum_comp _ g

include fin in
/-- (5.12), with the number of words that both letters can follow. -/
lemma differences (o : ∃ Y : Ms FC.Yh, Loose Y) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (two LK n : ℝ) ≤ C*(∑ Y : Ms FC.Yh, two (Lg Y.1) n : ℕ) := by
  classical
  obtain ⟨Z,hZ⟩ := o
  obtain ⟨L,F⟩ := the_family fin
  obtain ⟨C,hC⟩ := F.lengths
  have H (Y : Ms FC.Yh) : Chain (lang fin Y) (turns fin) L := (F.ch Y).toChain
  have b2 (Y : Ms FC.Yh) (i n : ℕ) : bn (lang fin Y) i n ≤ two (Lg ((plus fin)^[i] Y).1) n := by
    have a := (H Y).diff_ge i n
    have b := cx_diff (Y := ((plus fin)^[i] Y).1) n
    change cx ((plus fin)^[i] Y).1 n+_ ≤ cx ((plus fin)^[i] Y).1 (n+1) at a
    omega
  have B (n : ℕ) : Bsum (lang fin) (fun _ => turns fin) n ≤
      turns fin*∑ Y : Ms FC.Yh, two (Lg Y.1) n := by
    calc _ ≤ ∑ Y : Ms FC.Yh, ∑ i ∈ Finset.range (turns fin), two (Lg ((plus fin)^[i] Y).1) n := by
          refine Finset.sum_le_sum fun Y _ => ?_
          split_ifs
          · exact Finset.sum_le_sum fun i _ => b2 Y i n
          · exact Nat.zero_le _
      _ = ∑ i ∈ Finset.range (turns fin), ∑ Y : Ms FC.Yh, two (Lg Y.1) n := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => sum_later fin (fun Y => two (Lg Y.1) n) i
      _ = _ := by rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
  obtain ⟨j,hj⟩ := (loose_iff fin).1 hZ
  obtain ⟨c,c0,hc⟩ := (H Z).bn_lower hj 0
  have s0 : 0 < ex (H Z).dict := rt_pos fin hZ
  set s := ex (H Z).dict
  set K := 1+(Real.log 2+1/s)/Real.log (4/3)
  have l : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have K0 : 0 < K := by positivity
  refine ⟨4*((C+1)*(K/c+turns fin)),by positivity,fun n hn => ?_⟩
  set D := ∑ Y : Ms FC.Yh, two (Lg Y.1) n
  have a : (two LK n : ℝ) ≤ 4*(short RK n).card := by
    have a := right_special hn
    rw [pc_diff] at a
    exact_mod_cast Nat.le_of_add_le_add_left a
  have low : c*(n : ℝ)^s ≤ D := (hc n hn).trans (by
    exact_mod_cast (b2 Z 0 n).trans (Finset.single_le_sum (f := fun Y : Ms FC.Yh => two (Lg Y.1) n)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ Z)))
  have g : 1+Real.log (2*n)/Real.log (4/3) ≤ K/c*D := by
    refine (log_two_n hn s0).trans ?_
    calc K*(n : ℝ)^s = K/c*(c*(n : ℝ)^s) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)
  have b : (Bsum (lang fin) (fun _ => turns fin) n : ℝ) ≤ turns fin*D := by exact_mod_cast B n
  have e : ((short RK n).card : ℝ) ≤ C*((K/c+turns fin)*D) := (hC n hn).trans
    (mul_le_mul_of_nonneg_left (by rw [add_mul]; exact add_le_add g b) (Nat.cast_nonneg C))
  have f : (0 : ℝ) ≤ (K/c+turns fin)*D := by positivity
  calc _ ≤ _ := a
    _ ≤ 4*(C*((K/c+turns fin)*D)+(K/c+turns fin)*D) := by linarith
    _ = _ := by ring

include fin in
/-- Corollary 5(b). -/
theorem five_b (o : ∃ Y : Ms FC.Yh, Loose Y) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ((CX.pc (n+1) : ℝ)-CX.pc n ≤ C*∑ Y : Ms FC.Yh, ((cx Y.1 (n+1) : ℝ)-cx Y.1 n) ∧
    ∑ Y : Ms FC.Yh, ((cx Y.1 (n+1) : ℝ)-cx Y.1 n) ≤
      Fintype.card (Ms FC.Yh)*((pp (n+1) : ℝ)-pp n) ∧
    (pp (n+1) : ℝ)-pp n ≤ (CX.pc (n+1) : ℝ)-CX.pc n) ∧
    (pp n : ℝ) ≤ CX.pc n ∧ (CX.pc n : ℝ) ≤ C*pp n := by
  classical
  obtain ⟨C,C0,hC⟩ := differences fin o
  have m0 : 0 < Fintype.card (Ms FC.Yh) := Fintype.card_pos_iff.2 ⟨o.choose⟩
  set m := Fintype.card (Ms FC.Yh)
  have s1 (n : ℕ) : ∑ Y : Ms FC.Yh, two (Lg Y.1) n ≤ m*two LP n := by
    refine (Finset.sum_le_card_nsmul _ _ (two LP n) fun Y _ =>
      two_mono (words_LP Y.2.2 Y.2.1) n).trans (by rw [Finset.card_univ,smul_eq_mul])
  have e1 (n : ℕ) : (CX.pc (n+1) : ℝ)-CX.pc n = two LK n := by rw [pc_diff]; push_cast; ring
  have e2 (n : ℕ) : (pp (n+1) : ℝ)-pp n = two LP n := by rw [pp_diff]; push_cast; ring
  have e3 (n : ℕ) : ∑ Y : Ms FC.Yh, ((cx Y.1 (n+1) : ℝ)-cx Y.1 n) =
      (∑ Y : Ms FC.Yh, two (Lg Y.1) n : ℕ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun Y _ => by rw [cx_diff]; push_cast; ring
  have st (n : ℕ) (hn : 1 ≤ n) : (two LK n : ℝ) ≤ C*m*two LP n := by
    refine (hC n hn).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast s1 n) C0.le
  have D0 : 0 < C*m+CX.pc 1+C := by positivity
  refine ⟨C*m+CX.pc 1+C,D0,fun n hn => ⟨⟨?_,?_,?_⟩,?_,?_⟩⟩
  · rw [e1,e3]
    refine (hC n hn).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have : (0 : ℝ) ≤ C*m+CX.pc 1 := by positivity
    linarith
  · rw [e2,e3]; exact_mod_cast s1 n
  · rw [e1,e2]; exact_mod_cast two_mono LP_sub n
  · exact_mod_cast wn_mono LP_sub n
  · induction n, hn using Nat.le_induction with
    | base =>
      have a : (1 : ℝ) ≤ pp 1 := by exact_mod_cast pp_pos 1
      have b : (0 : ℝ) ≤ C*m+C := by positivity
      nlinarith [mul_le_mul_of_nonneg_left a D0.le]
    | succ n hn ih =>
      have a := st n hn
      have b : C*m*(two LP n : ℝ) ≤ (C*m+CX.pc 1+C)*two LP n :=
        mul_le_mul_of_nonneg_right (by have := Nat.cast_nonneg (α := ℝ) (CX.pc 1); linarith)
          (Nat.cast_nonneg _)
      rw [pc_diff,pp_diff]; push_cast
      rw [mul_add]; linarith

omit [Fintype (Ms FC.Yh)] in
/-- The exponent of one member whose cycle has a free step. -/
lemma rt_limit (h : Loose Y) :
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c*(n : ℝ)^(1+rt fin Y) ≤ cx Y.1 n) ∧
    Tendsto (fun n : ℕ => Real.log (cx Y.1 n)/Real.log n) atTop (𝓝 (1+rt fin Y)) := by
  obtain ⟨L,H⟩ := lang_chain fin Y
  obtain ⟨j,hj⟩ := (loose_iff fin).1 h
  have := H.theorem_four hj 0
  exact ⟨this.1,this.2.2⟩

include fin in
/-- Corollary 5(a): d_K is the largest of the numbers a of Theorem 4, and it is attained. -/
theorem five_a (o : ∃ Y : Ms FC.Yh, Loose Y) :
    IsGreatest {a : ℝ | ∃ Y : Ms FC.Yh, Loose Y ∧
      Tendsto (fun n : ℕ => Real.log (cx Y.1 n)/Real.log n) atTop (𝓝 (1+a))} dK ∧
    (∀ Y : Ms FC.Yh, ∀ p > 0, IsPeriodicPt (der (dc_base BY)) p Y → 1 ≤ free Y p →
      0 < (free Y p : ℝ)/p*(Real.log 2/Real.log (5/3)) ∧
      (free Y p : ℝ)/p*(Real.log 2/Real.log (5/3)) ≤ dK) ∧
    ∃ A : Ms FC.Yh, Loose A ∧ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c*(n : ℝ)^(1+dK) ≤ cx A.1 n ∧ c*(n : ℝ)^(1+dK) ≤ pp n := by
  classical
  obtain ⟨Z,hZ⟩ := o
  obtain ⟨A,hA,mx⟩ := Finset.exists_max_image (Finset.univ.filter fun Y : Ms FC.Yh => Loose Y)
    (rt fin) ⟨Z,Finset.mem_filter.2 ⟨Finset.mem_univ _,hZ⟩⟩
  have hA := (Finset.mem_filter.1 hA).2
  have e : dK = rt fin A := le_antisymm (le_of_forall_pos_le_add fun s s0 =>
    dK_le fin (by linarith [rt_pos fin hA]) fun Y hY => by
      have := mx Y (Finset.mem_filter.2 ⟨Finset.mem_univ _,hY⟩); linarith) (rt_le fin A)
  refine ⟨⟨⟨A,hA,e ▸ (rt_limit fin hA).2⟩,?_⟩,fun Y p p0 q f => ⟨?_,(rt_size fin p0 q).1.trans (rt_le fin Y)⟩,
    A,hA,?_⟩
  · rintro a ⟨Y,hY,t⟩
    have := tendsto_nhds_unique t (rt_limit fin hY).2
    linarith [rt_le fin Y]
  · have f : (0 : ℝ) < free Y p := Nat.cast_pos.2 f
    have p1 : (0 : ℝ) < p := Nat.cast_pos.2 p0
    have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have l5 : 0 < Real.log (5/3) := Real.log_pos (by norm_num)
    positivity
  · obtain ⟨c,c0,hc⟩ := (rt_limit fin hA).1
    refine ⟨c,c0,fun n hn => ?_⟩
    have := hc n hn
    rw [e]
    exact ⟨this,this.trans (by exact_mod_cast wn_mono (words_LP A.2.2 A.2.1) n)⟩

omit [Fintype (Ms FC.Yh)]

/-- Corollary 5, first sentence, with the parity lock for "K is morphic". -/
theorem five_lock (c : CondII) : Finite (Ms FC.Yh) ∧ dK = 0 ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (CX.pc n : ℝ) ≤ C*(n*Real.log (2*n)) := by
  have fin := lock_finite c
  have := Fintype.ofFinite (Ms FC.Yh)
  exact ⟨fin,tight fin fun Y ⟨i,h⟩ => lock_no_free c _ (h.subset.trans
    ((der (dc_base BY))^[i] Y).2.1)⟩

/-- In the finite case d_K = 0 exactly if K has a parity lock. -/
theorem five_zero (fin : Finite (Ms FC.Yh)) : dK = 0 ↔ CondII := by
  refine ⟨fun h => ?_,fun c => (five_lock c).2.1⟩
  by_contra c
  obtain ⟨Y,-,hY⟩ := some_loose fin c
  have := rt_pos fin hY
  linarith [rt_le fin Y]

/-- Corollary 7(a), the exponent. Finiteness is not used. -/
theorem seven_a (A : Ms FC.Yh) (s : flip A.1 ⊆ FC.Yh) (p : Per (dc_base BY) A)
    (q : Per (dc_base BY) (neg A s)) : 0 < dK := by
  have t := per_neg (dc_base BY) A s p q
  obtain ⟨n,n0,h⟩ := p
  obtain ⟨a,a0,-,-,-,-,-,-,le,-⟩ := theorem_four n0 h ((loose_free n0 h).1 ⟨0,t⟩)
  exact a0.trans_le le

/-- Corollary 7(b), with "no parity lock" for "not morphic". -/
theorem seven_b (c : ¬ CondII) (d : dK = 0) : Infinite (Ms FC.Yh) ∧
    ∀ A : Ms FC.Yh, flip A.1 = A.1 → ¬ Per (dc_base BY) A := by
  refine ⟨not_finite_iff_infinite.1 fun fin => c ((five_zero fin).1 d),fun A s p => ?_⟩
  have n : neg A (s.subset.trans A.2.1) = A := Subtype.ext s
  exact (seven_a A (s.subset.trans A.2.1) p (n.symm ▸ p)).ne' d

end Kol.CH
#print axioms Kol.CH.five_b
#print axioms Kol.CH.five_a
#print axioms Kol.CH.five_lock
#print axioms Kol.CH.five_zero
#print axioms Kol.CH.seven_a
#print axioms Kol.CH.seven_b
