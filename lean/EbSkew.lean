import EbMono

/-! equal-types-phases, Lemma 3: the skew product over a law by the run starts modulo 2^q, and its
ergodic components. -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
open scoped ENNReal
variable {x y : ℤ → Bool} {η : Law} {q m : ℕ}

/-- r(x) = 1 if a run ends at site 0 (a run starts at site 1), and 0 otherwise. -/
def rr (q : ℕ) (x : ℤ → Bool) : ZMod (2^q) := if x 0 ≠ x 1 then 1 else 0

lemma measurable_rr (q : ℕ) : Measurable (rr q) :=
  Measurable.ite (Kol.Od.meas_eq (measurable_pi_apply 0) (measurable_pi_apply 1)).compl
    measurable_const measurable_const

/-- A transfer modulo 2^j: a measurable h with h(Sx) = h(x)+r(x) almost everywhere. -/
def Tf (η : Law) (j : ℕ) : Prop :=
  ∃ h : (ℤ → Bool) → ZMod (2^j), Measurable h ∧ ∀ᵐ x ∂η, h (zsh 1 x) = h x+rr j x

lemma red_rr (h : m ≤ q) (x : ℤ → Bool) : red h (rr q x) = rr m x := by
  unfold rr; split_ifs
  · exact map_one _
  · exact map_zero _

lemma Tf.down (h : m ≤ q) (t : Tf η q) : Tf η m := by
  obtain ⟨g,mg,e⟩ := t
  refine ⟨fun x => red h (g x),Measurable.of_discrete.comp mg,?_⟩
  filter_upwards [e] with x a
  rw [a,map_add,red_rr]

/-- A transfer modulo 2 always exists: the letter at site 0. -/
lemma Tf_one (η : Law) : Tf η 1 := by
  refine ⟨fun x => if x 0 then 1 else 0,Measurable.ite
    ((measurable_pi_apply (0:ℤ) : Measurable fun x : ℤ → Bool => x 0) (measurableSet_singleton true)) measurable_const measurable_const,
    .of_forall fun x => ?_⟩
  have : zsh 1 x 0 = x 1 := by rw [zsh_apply,zero_add]
  change (if zsh 1 x 0 = true then (1:ZMod (2^1)) else 0) = (if x 0 = true then 1 else 0)+rr 1 x
  rw [this,rr]
  cases x 0 <;> cases x 1 <;> decide

/-- A transfer modulo 2^m, written with values in ℤ/2^q. -/
lemma Tf.lift (h : m ≤ q) (t : Tf η m) : ∃ g : (ℤ → Bool) → ZMod (2^q), Measurable g ∧
    ∀ᵐ x ∂η, red h (g x+rr q x-g (zsh 1 x)) = 0 := by
  obtain ⟨g,mg,e⟩ := t
  refine ⟨fun x => Function.surjInv (red_surj h) (g x),
    (Measurable.of_discrete (f := Function.surjInv (red_surj h))).comp mg,?_⟩
  filter_upwards [e] with x a
  rw [map_sub,map_add,Function.surjInv_eq (red_surj h),Function.surjInv_eq (red_surj h),red_rr,a,sub_self]

/-- The uniform law on the multiples of 2^m in ℤ/2^q. -/
noncomputable def Un (h : m ≤ q) : Measure (Ke h) := (Nat.card (Ke h) : ℝ≥0∞)⁻¹ • Measure.count

instance dK (h : m ≤ q) : DiscreteMeasurableSpace (Ke h) := ⟨fun s => by
  rw [show s = Subtype.val ⁻¹' (Subtype.val '' s) by rw [preimage_image_eq _ Subtype.val_injective]]
  exact measurable_subtype_coe trivial⟩

lemma cK_ne (h : m ≤ q) : (Nat.card (Ke h) : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast (Nat.card_pos (α := Ke h)).ne'

lemma Un_null (h : m ≤ q) {T : Set (Ke h)} : Un h T = 0 ↔ T = ∅ := by
  rw [Un,smul_apply,smul_eq_mul,mul_eq_zero,Measure.count_eq_zero_iff]
  exact or_iff_right (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))

instance pU (h : m ≤ q) : IsProbabilityMeasure (Un h) := ⟨by
  rw [Un,smul_apply,smul_eq_mul,Measure.count_univ,ENat.card_eq_coe_natCard]
  simp only [ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (cK_ne h) (ENNReal.natCast_ne_top _)⟩

lemma Un_add (h : m ≤ q) (c : Ke h) : (Un h).map (fun s => s+c) = Un h := by
  refine Measure.ext fun T _ => ?_
  rw [Measure.map_apply .of_discrete .of_discrete,Un,smul_apply,smul_apply]
  congr 1
  rw [Measure.count_apply .of_discrete,Measure.count_apply .of_discrete]
  congr 1
  exact Set.encard_preimage_of_bijective (Equiv.addRight c).bijective T

lemma Un_int (h : m ≤ q) (f : Ke h → ℝ) : ∫ s, f s ∂Un h = (∑ s, f s)/Nat.card (Ke h) := by
  rw [Un,integral_smul_measure,integral_count,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,
    inv_mul_eq_div]

/-- The skew product and its inverse. -/
def St (q : ℕ) : (ℤ → Bool) × ZMod (2^q) ≃ᵐ (ℤ → Bool) × ZMod (2^q) where
  toFun p := (zsh 1 p.1,p.2+rr q p.1)
  invFun p := (zsh (-1) p.1,p.2-rr q (zsh (-1) p.1))
  left_inv p := by
    have : zsh (-1) (zsh 1 p.1) = p.1 := by rw [zsh_zsh]; exact zsh_zero _
    exact Prod.ext this (by change p.2+_-rr q (zsh (-1) (zsh 1 p.1)) = p.2; rw [this,add_sub_cancel_right])
  right_inv p := by
    have : zsh 1 (zsh (-1) p.1) = p.1 := by rw [zsh_zsh]; exact zsh_zero _
    exact Prod.ext this (sub_add_cancel _ _)
  measurable_toFun := ((measurable_zsh 1).comp measurable_fst).prodMk
    (measurable_snd.add ((measurable_rr q).comp measurable_fst))
  measurable_invFun := ((measurable_zsh (-1)).comp measurable_fst).prodMk
    (measurable_snd.sub ((measurable_rr q).comp ((measurable_zsh (-1)).comp measurable_fst)))

/-- The parametrization of a component. -/
def Th (h : m ≤ q) (g : (ℤ → Bool) → ZMod (2^q)) (κ : ZMod (2^q)) (p : (ℤ → Bool) × Ke h) :
    (ℤ → Bool) × ZMod (2^q) := (p.1,g p.1+κ+p.2)

/-- The component κ: x has the law η, and given x the second coordinate is uniform on the class of
g(x)+κ modulo 2^m. -/
noncomputable def Co (η : Law) (h : m ≤ q) (g : (ℤ → Bool) → ZMod (2^q)) (κ : ZMod (2^q)) :
    Measure ((ℤ → Bool) × ZMod (2^q)) := (η.prod (Un h)).map (Th h g κ)

variable {h : m ≤ q} {g : (ℤ → Bool) → ZMod (2^q)} {κ : ZMod (2^q)}

lemma measurable_Th (mg : Measurable g) : Measurable (Th h g κ) :=
  measurable_fst.prodMk (((mg.comp measurable_fst).add measurable_const).add
    (measurable_subtype_coe.comp measurable_snd))

lemma pCo [IsProbabilityMeasure η] (mg : Measurable g) : IsProbabilityMeasure (Co η h g κ) :=
  ⟨by rw [Co,Measure.map_apply (measurable_Th mg) .univ,preimage_univ,measure_univ]⟩

lemma Co_ae [IsFiniteMeasure η] (mg : Measurable g) {p : (ℤ → Bool) × ZMod (2^q) → Prop}
    (hp : MeasurableSet {z | p z}) :
    (∀ᵐ z ∂Co η h g κ, p z) ↔ ∀ᵐ x ∂η, ∀ s : Ke h, p (x,g x+κ+s) := by
  rw [Co,ae_map_iff (measurable_Th mg).aemeasurable hp,ae_iff]
  change η.prod (Un h) (Th h g κ ⁻¹' {z | p z}ᶜ) = 0 ↔ _
  rw [Measure.measure_prod_null (measurable_Th mg hp.compl)]
  refine eventually_congr (.of_forall fun x => ?_)
  change Un h _ = 0 ↔ _
  rw [Un_null,eq_empty_iff_forall_notMem]
  exact forall_congr' fun s => not_not

lemma Co_mp [IsFiniteMeasure η] (he : MeasurePreserving (zsh 1) η η) (mg : Measurable g)
    (e : ∀ᵐ x ∂η, red h (g x+rr q x-g (zsh 1 x)) = 0) :
    MeasurePreserving (St q) (Co η h g κ) (Co η h g κ) := by
  classical
  let c' : ZMod (2^q) → Ke h := fun a => if k : a ∈ Ke h then ⟨a,k⟩ else 0
  let c : (ℤ → Bool) → Ke h := fun x => c' (g x+rr q x-g (zsh 1 x))
  have mc : Measurable c := (Measurable.of_discrete (f := c')).comp
    ((mg.add (measurable_rr q)).sub (mg.comp (measurable_zsh 1)))
  have mp : MeasurePreserving (fun p : (ℤ → Bool) × Ke h => (zsh 1 p.1,p.2+c p.1)) (η.prod (Un h)) (η.prod (Un h)) :=
    he.skew_product (g := fun y s => s+c y) (measurable_snd.add (mc.comp measurable_fst))
      (.of_forall fun y => Un_add h (c y))
  refine ⟨(St q).measurable,?_⟩
  rw [Co,Measure.map_map (St q).measurable (measurable_Th mg)]
  conv_rhs => rw [← mp.map_eq,Measure.map_map (measurable_Th mg) mp.measurable]
  refine Measure.map_congr ?_
  have e' : ∀ᵐ p ∂η.prod (Un h), red h (g p.1+rr q p.1-g (zsh 1 p.1)) = 0 :=
    Measure.quasiMeasurePreserving_fst.ae e
  filter_upwards [e'] with p a
  refine Prod.ext rfl ?_
  change g p.1+κ+p.2+rr q p.1 = g (zsh 1 p.1)+κ+((p.2+c p.1 : Ke h) : ZMod (2^q))
  have : ((c p.1 : Ke h) : ZMod (2^q)) = g p.1+rr q p.1-g (zsh 1 p.1) := by
    change (((if k : _ ∈ Ke h then (⟨_,k⟩ : Ke h) else 0) : Ke h) : ZMod (2^q)) = _
    rw [dite_eq_left (mem_Ke.2 a)]
  rw [AddSubgroup.coe_add,this]
  ring

#print axioms Co_mp
end Kol.Eb
