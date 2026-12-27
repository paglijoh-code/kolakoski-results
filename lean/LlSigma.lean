import LlMain
import DkTree
import KolakoskiCore.DZCycle

/-! limit-laws, Proposition 2: expansion lengths. -/
namespace Kol.Ll
open List Set MeasureTheory Filter Topology SymbolicDynamics Kol.TT Kol.TZ Kol.FG
open Kol.DZ hiding lp st_of_isRS
open scoped ENNReal
open scoped Classical
open Kol.DZ.Ray (lp lm Sig)
open Kol.FS (Ms der dc_base law_MX emb emb_iter eq_of_mem)

variable {μ : Measure (ℤ → Bool)} {A S : Set (ℤ → Bool)}

lemma Bs_DD (S : Set (ℤ → Bool)) : Bs ∩ DD ⁻¹' S = Bs ∩ Dz ⁻¹' S := by
  ext x
  refine and_congr_right fun h => ?_
  rw [mem_preimage,mem_preimage,DD_of_isRS (mem_Bs_iff.1 h)]

lemma Sn_clopen (hS : IsClopen S) (n : ℕ) : IsClopen (Sn S n) := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    change IsClopen (Bs ∩ DD ⁻¹' Sn S n)
    rw [Bs_DD]; exact OM.isClopen_Bs.inter (ih.preimage OM.continuous_Dz)

lemma A_iter (hS : MeasurableSet S) (n : ℕ) (μ : Measure (ℤ → Bool)) :
    (BD.A^[n] μ) S = μ (Sn S n) := by
  induction n generalizing μ with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,A_cyl (meas_Sn hS n),← Bs_DD]; rfl

/-- A block of m letters expands n times to at most m·ℓ₊(n) letters. -/
lemma P_iter_le (n a m : ℕ) : P^[n] (a+m) ≤ P^[n] a+m*lp n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e := Lty_keyK n (a+m)
    have l : Lty (keyK n (a+m)) ≤ lp n := by
      have w : (W true (phs n (a+m))).length ≤ lp n := by
        have := Ray.le_lp (phs n (a+m)); rwa [length_phs] at this
      change (W (k (a+m)) (phs n (a+m))).length ≤ _
      cases k (a+m)
      · exact (Dk.W_false_le _).trans w
      · exact w
    rw [← Nat.add_assoc,Nat.succ_mul]; omega

lemma N_iter_le (r n : ℕ) : N (r+n) ≤ N r*lp n := by
  have e (r : ℕ) : u (r+n) = P^[n] (u r) := by
    rw [u,u,Nat.add_comm,Function.iterate_add_apply]
  have h := P_iter_le n (u r) (N r)
  have i : u r+N r = u (r+1) := by have := u_lt_succ r; rw [N]; omega
  rw [i,← e,← e] at h
  have : r+1+n = r+n+1 := by omega
  rw [this] at h
  rw [N]; omega

lemma rho_iter (r n : ℕ) (hS : MeasurableSet S) :
    (rho (r+n)).real (Sn S n) = (N r : ℝ)/N (r+n)*(rho r).real S := by
  induction n with
  | zero => rw [Nat.add_zero,div_self (N_real_pos r).ne',one_mul]; rfl
  | succ n ih =>
    change (rho (r+n+1)).real (Bs ∩ DD ⁻¹' Sn S n) = _
    rw [Bs_DD,rho_step _ (meas_Sn hS n),ih]
    have := (N_real_pos (r+n)).ne'
    have := (N_real_pos (r+n+1)).ne'
    rw [← Nat.add_assoc]; field_simp

lemma mn_shift {f g : ℕ → ℝ} {c : ℝ} (n : ℕ) (g0 : ∀ r, 0 ≤ g r) (g1 : ∀ r, g r ≤ 1)
    (h : ∀ r, c*f r ≤ g (r+n)) (q : ℕ × ℕ) : c*mn f q ≤ mn g q+n/((q.2+1 : ℕ) : ℝ) := by
  have p : (0 : ℝ) < ((q.2+1 : ℕ) : ℝ) := by positivity
  rw [mn,mn,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ p.le
  have a := Finset.sum_range_add (fun i => g (q.1+i)) (q.2+1) n
  have b := Finset.sum_range_add (fun i => g (q.1+i)) n (q.2+1)
  rw [Nat.add_comm n] at b
  have x : ∑ i ∈ Finset.range n, g (q.1+(q.2+1+i)) ≤ n := by
    refine (Finset.sum_le_sum fun i _ => g1 _).trans ?_
    simp
  have y : 0 ≤ ∑ i ∈ Finset.range n, g (q.1+i) := Finset.sum_nonneg fun i _ => g0 _
  have z : c*∑ i ∈ Finset.range (q.2+1), f (q.1+i) ≤
      ∑ i ∈ Finset.range (q.2+1), g (q.1+(n+i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (h _).trans (le_of_eq (congrArg g ?_))
    omega
  linarith

/-- Λⁿλ ≥ λ/ℓ₊(n) for every row average λ. -/
theorem RA_iter (h : μ ∈ RA) (n : ℕ) {G : Set (ℤ → Bool)} (hG : MeasurableSet G) :
    μ.real G/lp n ≤ μ.real (Sn G n) := by
  have hp := (RA_law h).1
  obtain ⟨U,hU,ht⟩ := RA_tables h
  have l0 : (0 : ℝ) < lp n := by exact_mod_cast Ray.one_le_lp n
  have i2 : 0 ≤ 1/(lp n : ℝ) := by positivity
  have cl {S : Set (ℤ → Bool)} (hS : IsClopen S) : 1/(lp n : ℝ)*μ.real S ≤ μ.real (Sn S n) := by
    have t := (ht _ (Sn_clopen hS n)).add ((tend_len n).mono_left hU)
    rw [add_zero] at t
    refine le_of_tendsto_of_tendsto' ((ht S hS).const_mul (1/(lp n : ℝ))) t
      (mn_shift n (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one) fun r => ?_)
    rw [rho_iter r n hS.isOpen.measurableSet]
    refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    rw [div_le_div_iff₀ l0 (N_real_pos _),one_mul]
    exact_mod_cast N_iter_le r n
  have fin : IsFiniteMeasure (ENNReal.ofReal (1/(lp n : ℝ)) • μ) := ⟨by
    rw [smul_apply,smul_eq_mul,measure_univ,mul_one]; exact ENNReal.ofReal_lt_top⟩
  have fA : IsFiniteMeasure (BD.A^[n] μ) := ⟨by rw [A_iter .univ]; exact measure_lt_top _ _⟩
  have val' (S : Set (ℤ → Bool)) :
      (ENNReal.ofReal (1/(lp n : ℝ)) • μ) S = ENNReal.ofReal (1/(lp n : ℝ)*μ.real S) := by
    rw [smul_apply,smul_eq_mul,ENNReal.ofReal_mul i2,ofReal_measureReal]
  have lo : ENNReal.ofReal (1/(lp n : ℝ)) • μ ≤ BD.A^[n] μ := by
    refine TwoSided.le_of_forall_segCylinder_le fun a m w => ?_
    rw [val',A_iter (TwoSided.measurableSet_segCylinder a w),← ofReal_measureReal (μ := μ)]
    exact ENNReal.ofReal_le_ofReal (cl (TwoSided.isClopen_segCylinder a w))
  have x := lo G
  rw [val',A_iter hG,← ofReal_measureReal (μ := μ) (s := Sn G n),
    ENNReal.ofReal_le_ofReal_iff measureReal_nonneg] at x
  rwa [div_eq_mul_one_div,mul_comm]

lemma tl_start {n : ℕ} {x : ℤ → Bool} (h : x ∈ Sn A n) : tl n x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have r := mem_Bs_iff.1 h.1
    rw [tl,ih h.2,st_of_isRS r,rs_zero]; rfl

lemma pull_of_Sn {n : ℕ} {x : ℤ → Bool} (hx : x ∈ Xs) (h : x ∈ Sn A n) : x ∈ pull^[n] A := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨hx,ih (DD_mem_Xs hx) h.2⟩

lemma inv_iter (h : FG.Inv A) (n : ℕ) : FG.Inv (pull^[n] A) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.pull

lemma Sn_mono {A B : Set (ℤ → Bool)} (h : A ⊆ B) (n : ℕ) : Sn A n ⊆ Sn B n := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun x hx => ⟨hx.1,ih hx.2⟩

/-- Each n-start whose letter is 2 stands for at least ℓ₋(n) places. -/
lemma places (hμ : μ ∈ MX) (hA : FG.Inv A) (n : ℕ) :
    lm n*μ.real (Sn (A ∩ {x | x 0 = true}) n) ≤ μ.real (pull^[n] A) := by
  have := hμ.1
  have hI := inv_iter hA n
  rw [← sum_kz n (pull^[n] A),← sum_kz n (Sn (A ∩ {x | x 0 = true}) n),Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [mass_key hμ hI n y]
  by_cases c : ∃ ts, y = true :: ts ∧ ts.length = n
  · obtain ⟨ts,rfl,l⟩ := c
    refine mul_le_mul ?_ ?_ measureReal_nonneg (Nat.cast_nonneg _)
    · have := Ray.lm_le ts; rw [l] at this; exact Nat.cast_le.2 this
    · refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [ae_Xs hμ] with x hx h
      have s : x ∈ Sn A n := Sn_mono inter_subset_left n h.1
      exact ⟨pull_of_Sn hx s,h.2,by change tl n x = _; rw [tl_start s]; simp⟩
  · rw [show Sn (A ∩ {x | x 0 = true}) n ∩ {x | kz n x = y} = ∅ from ?_,measureReal_empty,mul_zero]
    · positivity
    · refine eq_empty_of_forall_notMem fun x h => c ⟨ps n x,?_,?_⟩
      · rw [← (show kz n x = y from h.2),kz,(Sn_iter h.1).2]
      · have := length_kz n x
        rw [kz,length_cons] at this; omega

/-- As 111 does not occur, a third of the mass of an invariant set is on places with letter 2. -/
lemma third (hμ : μ ∈ MX) (hA : FG.Inv A) : μ.real A ≤ 3*μ.real (A ∩ {x | x 0 = true}) := by
  have := hμ.1
  have mT : MeasurableSet (A ∩ {x : ℤ → Bool | x 0 = true}) :=
    hA.meas.inter (measurableSet_letter true)
  have e (j : ℤ) : μ.real (zsh j ⁻¹' (A ∩ {x : ℤ → Bool | x 0 = true})) =
      μ.real (A ∩ {x | x 0 = true}) := (mp_zsh hμ j).measureReal_preimage mT.nullMeasurableSet
  have s : μ.real A ≤ μ.real (zsh 0 ⁻¹' (A ∩ {x : ℤ → Bool | x 0 = true}) ∪
      zsh 1 ⁻¹' (A ∩ {x : ℤ → Bool | x 0 = true}) ∪ zsh 2 ⁻¹' (A ∩ {x : ℤ → Bool | x 0 = true})) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_Xs hμ] with x hx a
    have t := noTri_of_mem_Xs hx 0
    have i (j : ℤ) : zsh j x ∈ A := (hA.iff j x).2 a
    by_cases h0 : x 0 = true
    · exact Or.inl (Or.inl ⟨i 0,by simpa using h0⟩)
    by_cases h1 : x 1 = true
    · exact Or.inl (Or.inr ⟨i 1,by simpa using h1⟩)
    refine Or.inr ⟨i 2,?_⟩
    rw [Set.mem_ofPred_eq,zsh_apply]
    by_contra h2
    simp only [Bool.not_eq_true] at h0 h1 h2
    exact t (by simp only [zero_add] at h2 ⊢; simp [h0,h1,h2])
  have u := measureReal_union_le (μ := μ) (zsh 0 ⁻¹' (A ∩ {x : ℤ → Bool | x 0 = true}) ∪
    zsh 1 ⁻¹' (A ∩ {x : ℤ → Bool | x 0 = true})) (zsh 2 ⁻¹' (A ∩ {x : ℤ → Bool | x 0 = true}))
  have v := measureReal_union_le (μ := μ) (zsh 0 ⁻¹' (A ∩ {x : ℤ → Bool | x 0 = true}))
    (zsh 1 ⁻¹' (A ∩ {x : ℤ → Bool | x 0 = true}))
  rw [e] at u v
  rw [e] at v
  linarith

/-- The non-periodic case of Proposition 2, with the explicit bound. -/
theorem sigma_bound (hμ : μ ∈ RA) (A : Ms FC.Yh) (ne : NR A) (n : ℕ) :
    μ.real A.1*∑ i ∈ Finset.range n, (lm i : ℝ)/lp i ≤ 3 := by
  have hL := RA_law hμ
  have M := law_MX OM.Yh_sub_Xs hL
  have := hL.1
  have ia := inv_mem A
  have mT : MeasurableSet (A.1 ∩ {x : ℤ → Bool | x 0 = true}) :=
    ia.meas.inter (measurableSet_letter true)
  have b (i : ℕ) : μ.real A.1*((lm i : ℝ)/lp i) ≤ 3*μ.real (pull^[i] A.1) := by
    have x := third M ia
    have y := RA_iter hμ i mT
    have z := places M ia i
    have l0 : (0 : ℝ) < lp i := by exact_mod_cast Ray.one_le_lp i
    have w := mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α := ℝ) (lm i))
    have v := mul_le_mul_of_nonneg_right x (show (0 : ℝ) ≤ (lm i : ℝ)/lp i by positivity)
    calc _ ≤ _ := v
      _ = 3*(lm i*(μ.real (A.1 ∩ {x | x 0 = true})/lp i)) := by ring
      _ ≤ _ := by linarith
  have key (i d : ℕ) (d1 : 1 ≤ d) (x) (a : x ∈ pull^[i] A.1) (b : x ∈ pull^[i+d] A.1) : False := by
    have a' := FS.dc_base BY |> fun h => iter_mem h A d (pull_iter a)
    have b' := pull_iter b
    rw [Nat.add_comm,Function.iterate_add_apply] at b'
    exact ne d d1 (Subtype.ext (eq_of_mem (D^[d] A).2.2 A.2.2 a' b'))
  have s : ∑ i ∈ Finset.range n, μ.real (pull^[i] A.1) ≤ 1 := by
    rw [← measureReal_biUnion_finset (fun i _ j _ ij => ?_) (fun i _ => (inv_iter ia i).meas)]
    · exact measureReal_le_one
    · rw [Function.onFun,Set.disjoint_left]
      intro x a b
      rcases lt_or_gt_of_ne ij with l | l
      · exact key i (j-i) (by omega) x a (by rwa [Nat.add_sub_cancel' l.le])
      · exact key j (i-j) (by omega) x b (by rwa [Nat.add_sub_cancel' l.le])
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => b i).trans ?_
  rw [← Finset.mul_sum]; linarith

/-- **Proposition 2.** If Σ ℓ₋(n)/ℓ₊(n) = ∞, every row average of K gives mass 0 to every minimal
subsystem A ≠ X of X_K. -/
theorem proposition_2 (h : Sig) (hμ : μ ∈ RA) (A : Ms FC.Yh) (ne : A.1 ≠ Xs) :
    μ.real A.1 = 0 := by
  by_cases c : NR A
  · by_contra z
    have p : 0 < μ.real A.1 := lt_of_le_of_ne measureReal_nonneg (Ne.symm z)
    refine h (summable_of_sum_range_le (c := 3/μ.real A.1) (fun _ => by positivity) fun n => ?_)
    rw [le_div_iff₀ p,mul_comm]
    exact sigma_bound hμ A c n
  · unfold NR at c
    push Not at c
    obtain ⟨d,d1,e⟩ := c
    exact (ne (Ray.no_periodic_of_eq (Ray.rates_eq_of_sigma h) (emb A) A.2.2 d1
      ((emb_iter A d).trans (congrArg emb e)))).elim

/-- In particular if ℓ₊(n)/ℓ₋(n) is bounded. -/
theorem proposition_2_bounded {C : ℝ} (h : ∀ n, (lp n : ℝ) ≤ C*lm n) (hμ : μ ∈ RA)
    (A : Ms FC.Yh) (ne : A.1 ≠ Xs) : μ.real A.1 = 0 :=
  proposition_2 (Ray.sigma_of_bounded h) hμ A ne

end Kol.Ll
#print axioms Kol.Ll.proposition_2
#print axioms Kol.Ll.proposition_2_bounded
