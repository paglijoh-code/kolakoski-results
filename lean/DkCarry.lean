import DkLate

/-! dekking-law, Corollary 8.6: tiles next to a short tile carry little length in the mean. -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
variable {x y : ℤ → Bool} {η : Law}

/-- The mean length of the i-th tile, over the event that the tile of 0 has length at most a, is at most a. -/
theorem carry (hη : η ∈ MX) (h : ℕ) (i : ℤ) {a : ℝ} :
    ∫⁻ x, {x | ln h x ≤ a}.indicator (fun x => (((gp h i x).toNat : ℕ) : ℝ≥0∞)) x ∂η ≤ ENNReal.ofReal a := by
  classical
  have := hη.1
  set S : Set (ℤ → Bool) := {x | ln h x ≤ a} with hS
  have mS : MeasurableSet S := measurableSet_le (measurable_ln h) measurable_const
  let F (x : ℤ → Bool) (z : ℤ) : ℝ≥0∞ := if x ∈ S ∧ En h x i ≤ z ∧ z < En h x (i+1) then 1 else 0
  have mF (z : ℤ) : Measurable fun x => F x z :=
    Measurable.ite (mS.inter ((measurableSet_le (measurable_En h i) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_En h _)))) measurable_const measurable_const
  have out (x) (xs : x ∈ S) : ∑' z, F x z = ((gp h i x).toNat : ℕ) := by
    rw [tsum_eq_sum (s := Finset.Ico (En h x i) (En h x (i+1))) (fun z hz => ite_eq_right fun k =>
      hz (Finset.mem_Ico.2 k.2)),Finset.sum_congr rfl fun z hz => ite_eq_left ⟨xs,Finset.mem_Ico.1 hz⟩,
      Finset.sum_const,Int.card_Ico,nsmul_eq_mul,mul_one]
    rfl
  have inn (x) (hx : x ∈ Xs) : ∑' z, F (zsh (-z) x) z ≤ ENNReal.ofReal a := by
    have key (z : ℤ) (k : zsh (-z) x ∈ S ∧ En h (zsh (-z) x) i ≤ z ∧ z < En h (zsh (-z) x) (i+1)) :
        (En h x (-i) ≤ -z ∧ -z < En h x (-i+1)) ∧ (gp h (-i) x : ℝ) ≤ a := by
      have hy := zsh_mem_Xs hx (-z)
      have e := En_zsh h hy k.2
      rw [zsh_zsh,add_neg_cancel,zsh_zero] at e
      have e0 := e (-i); have e1 := e (-i+1)
      rw [add_neg_cancel] at e0
      rw [← add_assoc,add_neg_cancel,zero_add] at e1
      have p := tl_nonpos_th_pos h hy
      rw [← En_zero,← En_one] at p
      refine ⟨by omega,?_⟩
      have q : ln h (zsh (-z) x) ≤ a := k.1
      rw [ln_gp] at q
      refine le_trans (le_of_eq ?_) q
      unfold gp; rw [e0,e1]; push_cast; ring
    have bd (z : ℤ) : F (zsh (-z) x) z ≤ if (En h x (-i) ≤ -z ∧ -z < En h x (-i+1)) ∧
        (gp h (-i) x : ℝ) ≤ a then 1 else 0 := by
      by_cases k : zsh (-z) x ∈ S ∧ En h (zsh (-z) x) i ≤ z ∧ z < En h (zsh (-z) x) (i+1)
      · rw [ite_eq_left (key z k)]
        change (if _ then _ else _) ≤ _
        rw [ite_eq_left k]
      · change (if _ then _ else _) ≤ _
        rw [ite_eq_right k]; exact zero_le
    refine (tsum_le_tsum bd).trans ?_
    by_cases g : (gp h (-i) x : ℝ) ≤ a
    swap
    · simp [g]
    simp only [g,and_true]
    rw [tsum_eq_sum (s := Finset.Ioc (-En h x (-i+1)) (-En h x (-i))) (fun z hz => ite_eq_right fun k =>
      hz (Finset.mem_Ioc.2 (by omega)))]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun z _ => ?_).trans ?_
    · split_ifs
      · exact le_rfl
      · exact zero_le
    rw [Int.card_Ioc,nsmul_eq_mul,mul_one,← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (-En h x (-i)- -En h x (-i+1)).toNat = (gp h (-i) x).toNat := by
      congr 1; unfold gp; ring
    have : ((gp h (-i) x).toNat : ℤ) = gp h (-i) x := Int.toNat_of_nonneg (gp_pos h _ hx).le
    have : ((gp h (-i) x).toNat : ℝ) = gp h (-i) x := by exact_mod_cast this
    rw [e,this]; exact g
  calc _ ≤ ∫⁻ x, ∑' z, F x z ∂η := by
        refine lintegral_mono fun x => ?_
        by_cases k : x ∈ S
        · rw [indicator_of_mem k,out x k]
        · rw [indicator_of_notMem k]; exact zero_le
    _ = ∑' z, ∫⁻ x, F x z ∂η := lintegral_tsum fun z => (mF z).aemeasurable
    _ = ∑' z, ∫⁻ x, F (zsh (-z) x) z ∂η :=
      tsum_congr fun z => ((mp_zsh hη (-z)).lintegral_comp (mF z)).symm
    _ = ∫⁻ x, ∑' z, F (zsh (-z) x) z ∂η :=
      (lintegral_tsum fun z => ((mF z).comp (mp_zsh hη (-z)).measurable).aemeasurable).symm
    _ ≤ ∫⁻ _, ENNReal.ofReal a ∂η := lintegral_mono_ae ((ae_Xs hη).mono inn)
    _ = ENNReal.ofReal a := by rw [lintegral_const,measure_univ,mul_one]

/-- Markov for the total length of the first k tiles. -/
theorem carry_tail (hη : η ∈ MX) (h k : ℕ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    η.real {x | ln h x ≤ a ∧ t < ((En h x k-En h x 0 : ℤ):ℝ)} ≤ k*a/t := by
  have := hη.1
  let f (x : ℤ → Bool) : ℝ≥0∞ := ∑ i ∈ Finset.range k,
    {x | ln h x ≤ a}.indicator (fun x => (((gp h i x).toNat : ℕ) : ℝ≥0∞)) x
  have mg (i : ℕ) : Measurable ({x | ln h x ≤ a}.indicator fun x => (((gp h i x).toNat : ℕ) : ℝ≥0∞)) :=
    ((measurable_from_top (f := fun k : ℤ => ((k.toNat : ℕ) : ℝ≥0∞))).comp (measurable_gp h i)).indicator
      (measurableSet_le (measurable_ln h) measurable_const)
  have I : ∫⁻ x, f x ∂η ≤ k*ENNReal.ofReal a := by
    rw [lintegral_finsetSum _ fun i _ => mg i]
    refine (Finset.sum_le_card_nsmul (Finset.range k) _ (ENNReal.ofReal a) fun i _ => carry hη h (i:ℤ)).trans (le_of_eq ?_)
    rw [Finset.card_range,nsmul_eq_mul]
  have sum (x : ℤ → Bool) (n : ℕ) : ((∑ i ∈ Finset.range n, gp h i x : ℤ)) = En h x n-En h x 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; unfold gp; push_cast; ring
  have sub : ∀ᵐ x ∂η, x ∈ {x | ln h x ≤ a ∧ t < ((En h x k-En h x 0 : ℤ):ℝ)} → x ∈ {x | ENNReal.ofReal t ≤ f x} := by
    filter_upwards [ae_Xs hη] with x hx k1
    obtain ⟨k1,k2⟩ := k1
    have e : f x = ENNReal.ofReal ((En h x k-En h x 0 : ℤ):ℝ) := by
      have : f x = ((∑ i ∈ Finset.range k, (gp h i x).toNat : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => indicator_of_mem (s := {x | ln h x ≤ a}) k1 _
      rw [this,← ENNReal.ofReal_natCast]
      congr 1
      rw [← sum x k]; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ((gp h i x).toNat : ℤ) = gp h i x := Int.toNat_of_nonneg (gp_pos h i hx).le
      exact_mod_cast this
    change _ ≤ f x
    rw [e]; exact ENNReal.ofReal_le_ofReal k2.le
  have M := (mul_le_mul_right (measure_mono_ae sub) (ENNReal.ofReal t)).trans
    ((mul_meas_ge_le_lintegral (Finset.measurable_sum _ fun i _ => mg i) _).trans I)
  have M := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) ENNReal.ofReal_ne_top) M
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal ht.le,ENNReal.toReal_ofReal ha,
    ENNReal.toReal_natCast] at M
  rw [le_div_iff₀ ht,mul_comm]; exact M

/-- The address returns in the first tile of the same type and first letter. -/
lemma ret_tau (h : ℕ) (hx : x ∈ Xs) (r : Rt h x) : (Th h x:ℤ) ≤ En h x (tau h x)-En h x 0 := by
  obtain ⟨t1,t2⟩ := tau_spec h hx r
  set j := tau h x
  have hy := zsh_mem_Xs hx (En h x j)
  have m := En_mono h hx (show (j:ℤ) < j+1 by omega)
  have b := tile_start h hx (z := En h x j) ⟨le_rfl,m⟩
  have p := tl_nonpos_th_pos h hx
  have l1 := ln_int h hx
  have l2 := ln_int h hy
  rw [t2] at l2
  have z : tl h (zsh (En h x j) x) ≤ -tl h x ∧ -tl h x < th h (zsh (En h x j) x) := by omega
  have k := kz_zsh h hy z
  have o := (tile_zsh h hy z).1
  rw [zsh_zsh] at k o
  have q := (addr_iff_key h (zsh_mem_Xs hx (-tl h x+En h x j)) hx).2 ⟨k.trans t2,by omega⟩
  have g := (En_mono h hx).monotone (show (1:ℤ) ≤ j by omega)
  rw [En_one] at g
  rw [En_zero]
  have T : ((-tl h x+En h x j).toNat:ℤ) = -tl h x+En h x j := Int.toNat_of_nonneg (by omega)
  have := ret_le (A := {y | lab h y = lab h x}) (x := x) (t := (-tl h x+En h x j).toNat) (by omega)
    (by rw [T]; exact lab_iff.2 q)
  change Th h x ≤ _ at this
  omega

lemma long_tiles {e : ℝ} (he : 0 < e) :
    Tendsto (fun h : ℕ => nu.real {x | Real.exp ((gam+e)*h) < ln h x}) atTop (𝓝 0) := by
  refine ev_zero (fun h => measurableSet_lt measurable_const (measurable_ln h)) ?_
  filter_upwards [growth,ae_Xs nu_mem] with x r hx
  filter_upwards [r.eventually (gt_mem_nhds (show gam < gam+e by linarith)),eventually_gt_atTop 0] with h a h0 b
  have b : Real.exp ((gam+e)*h) < ln h x := b
  rw [div_lt_iff₀ (by exact_mod_cast h0)] at a
  exact absurd ((Real.lt_log_iff_exp_lt (ln_pos h hx)).2 b) (not_lt.2 a.le)

/-- If the type returns early, so does the address. -/
theorem early_types {α e : ℝ} (he : 0 < e) : Tendsto (fun h : ℕ =>
    nu.real {x | Real.exp ((gam+α+3*e)*h) < Th h x ∧ (tau h x:ℝ) ≤ Real.exp (α*h)}) atTop (𝓝 0) := by
  have E : Tendsto (fun h : ℕ => Real.exp (-(2*e*h))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (show 0 < 2*e by linarith))
  have S := (long_tiles he).add E
  rw [add_zero] at S
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun h => ?_) S
  let k := ⌊Real.exp (α*h)⌋₊
  have C := carry_tail nu_mem h k (Real.exp_pos ((gam+e)*h)).le (Real.exp_pos ((gam+α+3*e)*h))
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add_right (C.trans ?_) _))
  · refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_Xs nu_mem,rt_ae nu_mem] with x hx r a
    rcases lt_or_ge (Real.exp ((gam+e)*h)) (ln h x) with u | u
    · exact Or.inl u
    · refine Or.inr ⟨u,a.1.trans_le ?_⟩
      have t : tau h x ≤ k := Nat.le_floor a.2
      have := (En_mono h hx).monotone (show (tau h x:ℤ) ≤ k by omega)
      have q := ret_tau h hx (r h)
      exact_mod_cast (show (Th h x:ℤ) ≤ En h x k-En h x 0 by omega)
  · rw [div_le_iff₀ (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.2 (le_of_eq (by ring))

/-- Late sites give late tiles, with almost the same probability. -/
theorem late_tiles {α e a b : ℝ} (he : 0 < e) (ba : b < a)
    (H : ∃ᶠ h : ℕ in atTop, a ≤ nu.real {x | Real.exp ((gam+α+3*e)*h) < Th h x}) :
    ∃ᶠ h : ℕ in atTop, b ≤ nu.real {x | Real.exp (α*h) < tau h x} := by
  refine (H.and_eventually ((early_types (α := α) he).eventually (gt_mem_nhds (sub_pos.2 ba)))).mono fun h k => ?_
  have : nu.real {x | Real.exp ((gam+α+3*e)*h) < Th h x} ≤
      nu.real {x | Real.exp ((gam+α+3*e)*h) < Th h x ∧ (tau h x:ℝ) ≤ Real.exp (α*h)}+
      nu.real {x | Real.exp (α*h) < tau h x} := by
    refine (measureReal_mono (fun x a => ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    exact (le_or_gt (tau h x:ℝ) (Real.exp (α*h))).imp (fun b => ⟨a,b⟩) id
  linarith [k.1,k.2]

end Kol.Dk
#print axioms Kol.Dk.carry_tail
#print axioms Kol.Dk.late_tiles
