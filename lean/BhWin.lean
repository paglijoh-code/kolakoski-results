import BhTree

/-! balanced-hull, section 3: the means of F_n, and no window serves for all F_n. -/
namespace Kol.Bh
open List Set MeasureTheory Filter Topology Kol.TT Kol.TZ Kol.FG Kol.DZ
open Kol.OM (MinSub)

variable {H A A' : Sh BX} {c : ℕ → Sh BX} {φ : (ℤ → Bool) → ℤ} {n j : ℕ}

lemma tr_meas (hφ : Measurable φ) : Measurable (tr A' φ) := by
  classical
  refine Finset.measurable_fun_sum _ fun e _ => ?_
  refine Measurable.ite (measurableSet_Al e) (Measurable.add (hφ.comp (measurable_lf e)) ?_)
    measurable_const
  exact Measurable.ite measurableSet_TwA (hφ.comp ((measurable_zsh 1).comp (measurable_lf e)))
    measurable_const

lemma F_meas : ∀ n j, Measurable (F c n j)
  | 0, _ => measurable_const
  | n+1, j => tr_meas (F_meas n (j+1))

lemma tr_bound {B : ℤ} (hB : ∀ y, 0 ≤ φ y ∧ φ y ≤ B) (y : ℤ → Bool) :
    0 ≤ tr A' φ y ∧ tr A' φ y ≤ 4*B := by
  classical
  have B0 := (hB y).1.trans (hB y).2
  have t (e : Bool) : 0 ≤ (if y ∈ Al A' e then
      φ (lf e y)+(if y 0 = true then φ (zsh 1 (lf e y)) else 0) else 0) ∧
      (if y ∈ Al A' e then
      φ (lf e y)+(if y 0 = true then φ (zsh 1 (lf e y)) else 0) else 0) ≤ 2*B := by
    have a := hB (lf e y)
    have b := hB (zsh 1 (lf e y))
    split_ifs <;> constructor <;> linarith
  rw [tr,Fintype.sum_bool]
  constructor <;> linarith [(t true).1,(t true).2,(t false).1,(t false).2]

lemma F_bound : ∀ n j (y : ℤ → Bool), 0 ≤ F c n j y ∧ F c n j y ≤ 4^n
  | 0, _, _ => by simp [F]
  | n+1, j, y => by
    have := tr_bound (A' := c (j+1)) (F_bound n (j+1)) y
    rw [pow_succ']; exact this

lemma bdd_int (hφ : Measurable φ) {B : ℤ} (hB : ∀ y, 0 ≤ φ y ∧ φ y ≤ B)
    (μ : Measure (ℤ → Bool)) [IsFiniteMeasure μ] : Integrable (fun y => (φ y : ℝ)) μ :=
  Integrable.of_bound (C := B) (measurable_from_top.comp hφ).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by exact_mod_cast (hB y).1)]
      exact_mod_cast (hB y).2)

/-- (2.1). -/
theorem tr_int (s : T A' = A) (hm : MinSub A'.1) {μ : Measure (ℤ → Bool)} (hμ : μ ∈ DZ.Law A.1)
    (hφ : Measurable φ) {B : ℤ} (hB : ∀ y, 0 ≤ φ y ∧ φ y ≤ B) :
    ∫ y, (tr A' φ y : ℝ) ∂μ = kf A'*bb μ*∫ y, (φ y : ℝ) ∂(DZ.lift A' μ) := by
  classical
  have := hμ.1
  have cφ : Measurable fun y => (φ y : ℝ) := measurable_from_top.comp hφ
  have ml (e : Bool) : Measurable fun z => zsh 1 (lf e z) := (measurable_zsh 1).comp (measurable_lf e)
  have up_eq : ∫ y, (φ y : ℝ) ∂(DZ.up A' μ) = ∫ y, (tr A' φ y : ℝ) ∂μ := by
    have i1 (e : Bool) : Integrable (fun y => (φ (lf e y) : ℝ)) μ :=
      bdd_int (hφ.comp (measurable_lf e)) (fun y => hB _) μ
    have i2 (e : Bool) : Integrable (fun y => (φ (zsh 1 (lf e y)) : ℝ)) μ :=
      bdd_int (hφ.comp (ml e)) (fun y => hB _) μ
    have mA (e : Bool) := measurableSet_Al (Y' := A') e
    have mB (e : Bool) := (mA e).inter measurableSet_TwA
    rw [DZ.up,integral_finsetSum_measure]
    swap
    · intro e _
      exact Integrable.add_measure (bdd_int hφ hB _) (bdd_int hφ hB _)
    have pt (y : ℤ → Bool) : (tr A' φ y : ℝ) = ∑ e : Bool,
        ((Al A' e).indicator (fun y => (φ (lf e y) : ℝ)) y+
          (Al A' e ∩ TwA).indicator (fun y => (φ (zsh 1 (lf e y)) : ℝ)) y) := by
      rw [tr,Int.cast_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have t : y ∈ TwA ↔ y 0 = true := Iff.rfl
      by_cases a : y ∈ Al A' e <;> by_cases b : y 0 = true <;>
        simp [indicator,Set.mem_inter_iff,t,a,b]
    simp only [pt]
    have sw : ∫ y, ∑ e : Bool, ((Al A' e).indicator (fun y => (φ (lf e y) : ℝ)) y+
        (Al A' e ∩ TwA).indicator (fun y => (φ (zsh 1 (lf e y)) : ℝ)) y) ∂μ =
        ∑ e : Bool, ∫ y, ((Al A' e).indicator (fun y => (φ (lf e y) : ℝ)) y+
        (Al A' e ∩ TwA).indicator (fun y => (φ (zsh 1 (lf e y)) : ℝ)) y) ∂μ :=
      integral_finsetSum _ fun e _ => ((i1 e).indicator (mA e)).add ((i2 e).indicator (mB e))
    rw [sw]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_add_measure (bdd_int hφ hB _) (bdd_int hφ hB _),
      integral_map (measurable_lf e).aemeasurable cφ.aestronglyMeasurable,
      integral_map (ml e).aemeasurable cφ.aestronglyMeasurable,
      integral_add ((i1 e).indicator (mA e)) ((i2 e).indicator (mB e)),
      integral_indicator (mA e),integral_indicator (mB e)]
  have k0 : (DZ.up A' μ).real univ ≠ 0 :=
    ENNReal.toReal_ne_zero.2 (up_univ_ne s hm hμ)
  rw [← up_univ_real s hm hμ,DZ.lift,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    ← measureReal_def,← mul_assoc,mul_inv_cancel₀ k0,one_mul,up_eq]

open Classical in
/-- The number of locked steps among the n steps after member j. -/
noncomputable def lk (c : ℕ → Sh BX) (n j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if DZ.Sym (c (j+i+1)).1 then 0 else 1

/-- (2.2). -/
theorem F_int (h : Bal H) (C : Chain H c) (n : ℕ) : ∀ j, ∀ μ ∈ DZ.Law (c j).1,
    (∫ y, (F c n j y : ℝ) ∂μ)*2^lk c n j = 3^n := by
  classical
  induction n with
  | zero => intro j μ hμ; have := hμ.1; simp [F,lk]
  | succ n ih =>
    intro j μ hμ
    have b : bb μ = 3/2 := h.law (C.sub j) μ hμ
    have I := tr_int (C.step j) (C.min _) hμ (F_meas (c := c) n (j+1)) (F_bound n (j+1))
    have J := ih (j+1) _ (lift_mem (C.step j) (C.min _) hμ)
    have e : lk c (n+1) j = lk c n (j+1)+if DZ.Sym (c (j+1)).1 then 0 else 1 := by
      rw [lk,Finset.sum_range_succ',lk]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [show j+(i+1)+1 = j+1+i+1 by ring]
    change (∫ y, (tr (c (j+1)) (F c n (j+1)) y : ℝ) ∂μ)*_ = _
    rw [I,b,e,pow_add,pow_succ 3 n,← J,kf]
    split_ifs <;> push_cast <;> ring

/-- A finitely generated group of reals has bounded denominators. -/
theorem no_group (G : Submodule ℤ ℝ) (fg : G.FG) (x : ℕ → ℝ) (hx : ∀ n, x n ∈ G) (l : ℕ → ℕ)
    (e : ∀ n, x n*2^l n = 3^n) (mono : Monotone l) (unb : ∀ L, ∃ n, L < l n) : False := by
  have := isNoetherian_of_fg_of_noetherian G fg
  let N : ℕ →o Submodule ℤ G := ⟨fun k => (Submodule.span ℤ (x '' Iic k)).comap G.subtype,
    fun m n h => Submodule.comap_mono (Submodule.span_mono (image_mono (Iic_subset_Iic.2 h)))⟩
  obtain ⟨K,hK⟩ := monotone_stabilizes_iff_noetherian.2 this N
  obtain ⟨n,hn⟩ := unb (l K)
  have Kn : K ≤ n := by
    by_contra q
    exact hn.not_ge (mono (by omega))
  have m : (⟨x n,hx n⟩ : G) ∈ N n := Submodule.subset_span ⟨n,self_mem_Iic,rfl⟩
  rw [← hK n Kn] at m
  have m : x n ∈ Submodule.span ℤ (x '' Iic K) := m
  have all (s : ℝ) (hs : s ∈ Submodule.span ℤ (x '' Iic K)) : ∃ z : ℤ, s*2^l K = z := by
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨i,hi,rfl⟩ := hs
      refine ⟨3^i*2^(l K-l i),?_⟩
      push_cast
      rw [← e i,mul_assoc,← pow_add,Nat.add_sub_cancel' (mono hi)]
    | zero => exact ⟨0,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨p,hp⟩ := ha
      obtain ⟨q,hq⟩ := hb
      exact ⟨p+q,by rw [add_mul,hp,hq]; push_cast; rfl⟩
    | smul k a _ ha =>
      obtain ⟨p,hp⟩ := ha
      exact ⟨k*p,by rw [zsmul_eq_mul,mul_assoc,hp]; push_cast; rfl⟩
  obtain ⟨z,hz⟩ := all _ m
  have k : (3 : ℝ)^n = z*2^(l n-l K) := by
    rw [← e n,← hz,mul_assoc,← pow_add,Nat.add_sub_cancel' hn.le]
  have k : (3 : ℤ)^n = z*2^(l n-l K) := by exact_mod_cast k
  have o : Odd ((3 : ℤ)^n) := Odd.pow (by decide)
  rw [k] at o
  have ev : Even (z*2^(l n-l K)) := Even.mul_left (Even.pow_of_ne_zero (by decide) (by omega)) _
  exact (Int.not_even_iff_odd.2 o) ev

lemma lk_unb (h : Bal H) (C : Chain H c) (L : ℕ) : ∃ n, L < lk c n 0 := by
  classical
  obtain ⟨m,hm⟩ := lemma_zero h.ne
  have mono : Monotone fun n => lk c n 0 := monotone_nat_of_le_succ fun n => by
    simp only [lk]; rw [Finset.sum_range_succ]; omega
  induction L with
  | zero =>
    obtain ⟨i,-,-,q⟩ := hm c C 0
    exact ⟨i+1,by rw [lk,Finset.sum_range_succ,zero_add,ite_eq_right q]; omega⟩
  | succ L ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨i,ni,-,q⟩ := hm c C n
    refine ⟨i+1,?_⟩
    have := mono ni
    have t : lk c (i+1) 0 = lk c i 0+1 := by
      rw [lk,Finset.sum_range_succ,zero_add,ite_eq_right q]; rfl
    dsimp only at this
    omega

/-- **No window of the first member determines all functions F_n.** -/
theorem no_window (h : Bal H) (C : Chain H c) (R : ℕ)
    (w : ∀ n, ∀ y ∈ (c 0).1, ∀ z ∈ (c 0).1, win R y = win R z → F c n 0 y = F c n 0 z) : False := by
  classical
  obtain ⟨μ,hμ⟩ := nonempty_law (c 0)
  have := hμ.1
  let G : Submodule ℤ ℝ := Submodule.span ℤ (range (vv R μ))
  refine no_group G (Submodule.fg_span (finite_range _)) (fun n => ∫ y, (F c n 0 y : ℝ) ∂μ)
    (fun n => ?_) (fun n => lk c n 0) (fun n => F_int h C n 0 μ hμ)
    (monotone_nat_of_le_succ fun n => by simp only [lk]; rw [Finset.sum_range_succ]; omega)
    (lk_unb h C)
  let g (v : Wd R) : ℤ := if q : ∃ y ∈ (c 0).1, win R y = v then F c n 0 q.choose else 0
  have a : ∀ᵐ y ∂μ, (F c n 0 y : ℝ) = (g (win R y) : ℝ) := by
    have a : ∀ᵐ y ∂μ, y ∈ (c 0).1 := by rw [ae_iff]; exact hμ.2.2
    filter_upwards [a] with y hy
    have q : ∃ z ∈ (c 0).1, win R z = win R y := ⟨y,hy,rfl⟩
    have : g (win R y) = F c n 0 q.choose := dite_eq_left q
    rw [this,w n y hy _ q.choose_spec.1 q.choose_spec.2.symm]
  change ∫ y, (F c n 0 y : ℝ) ∂μ ∈ G
  rw [integral_congr_ae a,int_win]
  refine Submodule.sum_mem _ fun v _ => ?_
  rw [← zsmul_eq_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v,rfl⟩)

end Kol.Bh
#print axioms Kol.Bh.no_window
