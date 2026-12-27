import LlMain
import KolakoskiCore.DZCycle

/-! limit-laws (4.1) at locked steps: a law on a locked member is the lift of its derivative, and the
product of the mean letters along a locked cycle is an algebraic integer. -/
namespace Kol.Ll
open List Set MeasureTheory Kol.TT Kol.TZ Kol.FG Kol.DZ Kol.DZ.Ray
open Kol.OM (cpl Dz_cpl MinSub)

variable {Y' : Sh BX} {ν : Measure (ℤ → Bool)}

lemma one_side (hm : MinSub Y'.1) (hs : ¬ DZ.Sym Y'.1) {x : ℤ → Bool} (hx : x ∈ Y'.1) :
    cpl x ∉ Y'.1 := fun h => by
  have e : FS.flip Y'.1 = Y'.1 := FS.eq_of_mem (x := x) hm.cpl hm h hx
  exact hs (FS.sym_of_flip e)

lemma back {x : ℤ → Bool} (hx : x ∈ Xs) (hB : x ∈ Bs) : lf (x 0) (Dz x) = x :=
  lf_Dz ⟨hx,mem_Bs_iff.1 hB,rfl⟩

lemma allowed (hm : MinSub Y'.1) (hs : ¬ DZ.Sym Y'.1) {x : ℤ → Bool} (hx : x ∈ Y'.1)
    (hB : x ∈ Bs) (e : Bool) : Dz x ∈ Al Y' e ↔ x 0 = e := by
  have X := Y'.2.sub hx
  have q : x ∈ Q (x 0) := ⟨X,mem_Bs_iff.1 hB,rfl⟩
  change lf e (Dz x) ∈ Y'.1 ↔ _
  constructor
  · intro h
    by_contra n
    have e' : e = !x 0 := by
      cases e <;> cases h' : x 0 <;> first | rfl | exact absurd h' n
    have t := lf_Dz (cpl_mem_Q q)
    rw [Dz_cpl] at t
    rw [e',t] at h
    exact one_side hm hs hx h
  · rintro rfl
    rwa [back X hB]

lemma split_letter {U : Set (ℤ → Bool)} :
    ν (U ∩ {x | x 0 = true})+ν (U ∩ {x | x 0 = false}) = ν U := by
  have e : U ∩ {x : ℤ → Bool | x 0 = false} = U \ {x | x 0 = true} := by
    ext x; simp
  rw [e]
  exact measure_inter_add_sdiff U (measurableSet_letter true)

/-- The lift of the derivative, before the normalisation. -/
theorem up_A (hm : MinSub Y'.1) (hs : ¬ DZ.Sym Y'.1) (hν : ν ∈ DZ.Law Y'.1)
    {S : Set (ℤ → Bool)} (hS : MeasurableSet S) : DZ.up Y' (BD.A ν) S = ν S := by
  have ae : ∀ᵐ x ∂ν, x ∈ Y'.1 := by rw [ae_iff]; exact hν.2.2
  have a (e : Bool) : BD.A ν (Al Y' e ∩ lf e ⁻¹' S) = ν (Bs ∩ S ∩ {x | x 0 = e}) := by
    rw [A_cyl ((measurableSet_Al e).inter (measurable_lf e hS))]
    refine measure_congr ?_
    filter_upwards [ae] with x hx
    refine ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨b,c,d⟩ := h
      have c' := (allowed hm hs hx b e).1 c
      subst c'
      have d' : lf (x 0) (Dz x) ∈ S := d
      rw [back (Y'.2.sub hx) b] at d'
      exact ⟨⟨b,d'⟩,rfl⟩
    · obtain ⟨⟨b,c⟩,d⟩ := h
      have d : x 0 = e := d
      refine ⟨b,(allowed hm hs hx b e).2 d,?_⟩
      change lf e (Dz x) ∈ S
      rwa [← d,back (Y'.2.sub hx) b]
  have b (e : Bool) : BD.A ν (Al Y' e ∩ TwA ∩ lf e ⁻¹' (zsh 1 ⁻¹' S)) =
      ν (zsh 1 ⁻¹' (Bsᶜ ∩ S) ∩ {x | x 0 = e}) := by
    rw [A_cyl (((measurableSet_Al e).inter measurableSet_TwA).inter
      (measurable_lf e (measurable_zsh 1 hS)))]
    refine measure_congr ?_
    filter_upwards [ae] with x hx
    have X := Y'.2.sub hx
    have t : zsh 1 x ∈ Bsᶜ ↔ x 0 = x 1 := by
      change ¬ (x (-1+1) ≠ x (0+1)) ↔ _
      norm_num
    have w : Dz x ∈ TwA ↔ x 0 = x 1 := by
      change decide (x (rs x 0) = x (rs x 0+1)) = true ↔ _
      rw [rs_zero,decide_eq_true_eq,zero_add]
    refine ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨b,⟨c,c2⟩,d⟩ := h
      have c' := (allowed hm hs hx b e).1 c
      subst c'
      have d' : zsh 1 (lf (x 0) (Dz x)) ∈ S := d
      rw [back X b] at d'
      exact ⟨⟨t.2 (w.1 c2),d'⟩,rfl⟩
    · obtain ⟨⟨c,d⟩,l⟩ := h
      have l : x 0 = e := l
      have q := t.1 c
      have b : x ∈ Bs := fun z => noTri_of_mem_Xs X (-1) (by norm_num; exact ⟨z,q⟩)
      refine ⟨b,⟨(allowed hm hs hx b e).2 l,w.2 q⟩,?_⟩
      change zsh 1 (lf e (Dz x)) ∈ S
      rwa [← l,back X b]
  rw [DZ.up_apply hS,Fintype.sum_bool,a,a,b,b,add_add_add_comm,split_letter,split_letter,
    hν.2.1.measure_preimage (measurableSet_Bs.compl.inter hS).nullMeasurableSet,
    inter_comm Bs,inter_comm Bsᶜ]
  exact measure_inter_add_sdiff S measurableSet_Bs

/-- At a locked step a law is the lift of its derivative. -/
theorem lift_Palm (hm : MinSub Y'.1) (hs : ¬ DZ.Sym Y'.1) (hν : ν ∈ DZ.Law Y'.1) :
    DZ.lift Y' (Palm ν) = ν := by
  have M : ν ∈ MX := Law_MX hν
  have := hν.1
  have e : DZ.up Y' (Palm ν) = (ν Bs)⁻¹ • ν := by
    refine Measure.ext fun S hS => ?_
    rw [DZ.up_apply hS,BD.palm_eq]
    simp only [smul_apply,smul_eq_mul]
    rw [← up_A hm hs hν hS,DZ.up_apply hS,Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => (mul_add _ _ _).symm
  have c0 : (ν Bs)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have c1 : (ν Bs)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (MX.Bs_pos M)
  rw [DZ.lift,e,smul_apply,measure_univ,smul_eq_mul,mul_one,smul_smul,
    ENNReal.inv_mul_cancel c0 c1,one_smul]

variable {c : Hi BX} {p : ℕ} {ζ : ℕ → Measure (ℤ → Bool)}

/-- Along a locked cycle the product of the mean letters is an algebraic integer. -/
theorem cycle_integral (hm : ∀ i, MinSub (c.1 i).1) (hs : ∀ i, ¬ DZ.Sym (c.1 i).1)
    (hζ : ∀ i, ζ i ∈ DZ.Law (c.1 i).1) (st : ∀ i, Palm (ζ (i+1)) = ζ i) (per : ζ p = ζ 0) :
    IsIntegral ℤ (∏ i ∈ Finset.range p, mb (ζ i)) := by
  classical
  have e (i : ℕ) : ml c (ζ 0) i = ζ i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change DZ.lift (c.1 (i+1)) (ml c (ζ 0) i) = _
      rw [ih,← st i,lift_Palm (hm _) (hs _) (hζ _)]
  choose r hr using fun i => exists_det (c.2 i) (hm (i+1))
  have hR : ∀ i < p, Det (c.1 i) (c.1 (i+1)) ((Finset.range p).sup r) := fun i hi =>
    hr i _ (Finset.le_sup (f := r) (Finset.mem_range.2 hi))
  have v := vecMul_Pm hm hR (hζ 0) p le_rfl
  rw [e,per] at v
  have q : ∏ i ∈ Finset.range p, ((kf (c.1 (i+1)) : ℝ)*bb (ml c (ζ 0) i)) =
      ∏ i ∈ Finset.range p, mb (ζ i) := Finset.prod_congr rfl fun i _ => by
    rw [e,kf,ite_eq_right (hs _),Nat.cast_one,one_mul]; rfl
  rw [q] at v
  refine isIntegral_of_vecMul _ (fun z => ?_) v
  have := (hζ 0).1
  have s := sum_vv (R := (Finset.range p).sup r) (μ := ζ 0)
  rw [z] at s
  simp at s

end Kol.Ll
#print axioms Kol.Ll.lift_Palm
#print axioms Kol.Ll.cycle_integral
