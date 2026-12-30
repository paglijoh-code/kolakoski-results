import EbWin
import EbCond

/-! equal-types-phases, Lemma 4: the limit of the shares for an ergodic law. -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
variable {x : ℤ → Bool} {η : Law} {q m n H : ℕ}

/-- The keys: all sets of keys are measurable. -/
instance : MeasurableSpace (List Bool × ℤ) := ⊤
instance : DiscreteMeasurableSpace (List Bool × ℤ) := ⟨fun _ => trivial⟩

lemma mFF (n : ℕ) : Measurable (Sr.FF n) := measurable_FF n

/-- The mean of a function of x and of the condition "second coordinate 0" over a component. -/
lemma Co_int [IsProbabilityMeasure η] {h : m ≤ q} {g : (ℤ → Bool) → ZMod (2^q)} {κ : ZMod (2^q)} (mg : Measurable g)
    {A : Set (ℤ → Bool)} (mA : MeasurableSet A) :
    ∫ p, {p : (ℤ → Bool) × ZMod (2^q) | p.1 ∈ A ∧ p.2 = 0}.indicator (fun _ => (1:ℝ)) p ∂Co η h g κ =
      η.real {y | y ∈ A ∧ red h (g y+κ) = 0}/Nat.card (Ke h) := by
  classical
  have mS : MeasurableSet {p : (ℤ → Bool) × ZMod (2^q) | p.1 ∈ A ∧ p.2 = 0} :=
    (measurable_fst mA).inter (measurable_snd (.of_discrete (s := {0})))
  have mB : MeasurableSet {y | y ∈ A ∧ red h (g y+κ) = 0} :=
    mA.inter (mg (.of_discrete (s := {a | red h (a+κ) = 0})))
  rw [Co,integral_map (measurable_Th mg).aemeasurable (measurable_const.indicator mS).aestronglyMeasurable,
    integral_prod (fun z => {p : (ℤ → Bool) × ZMod (2^q) | p.1 ∈ A ∧ p.2 = 0}.indicator (fun _ => (1:ℝ)) (Th h g κ z)) (.of_bound ((measurable_const.indicator mS).comp (measurable_Th mg)).aestronglyMeasurable 1
      (.of_forall fun p => (norm_indicator_le_norm_self _ _).trans (by norm_num)))]
  have e : ∀ y, ∫ s, {p : (ℤ → Bool) × ZMod (2^q) | p.1 ∈ A ∧ p.2 = 0}.indicator (fun _ => (1:ℝ)) (Th h g κ (y,s)) ∂Un h =
      {y | y ∈ A ∧ red h (g y+κ) = 0}.indicator (fun _ => (1:ℝ)) y/Nat.card (Ke h) := fun y => by
    rw [Un_int]
    congr 1
    by_cases c : y ∈ A ∧ red h (g y+κ) = 0
    · rw [indicator_of_mem (s := {y | y ∈ A ∧ red h (g y+κ) = 0}) c]
      have k : -(g y+κ) ∈ Ke h := neg_mem (mem_Ke.2 c.2)
      rw [Finset.sum_eq_single (⟨_,k⟩ : Ke h)]
      · exact indicator_of_mem (s := {p : (ℤ → Bool) × ZMod (2^q) | p.1 ∈ A ∧ p.2 = 0}) ⟨c.1,add_neg_cancel _⟩ _
      · intro s _ hs
        refine indicator_of_notMem (s := {p : (ℤ → Bool) × ZMod (2^q) | p.1 ∈ A ∧ p.2 = 0}) (fun k => hs ?_) _
        exact Subtype.ext (eq_neg_of_add_eq_zero_right k.2)
      · exact fun k => absurd (Finset.mem_univ _) k
    · rw [indicator_of_notMem (s := {y | y ∈ A ∧ red h (g y+κ) = 0}) c]
      refine Finset.sum_eq_zero fun s _ => ?_
      refine indicator_of_notMem (s := {p : (ℤ → Bool) × ZMod (2^q) | p.1 ∈ A ∧ p.2 = 0}) (fun k => c ⟨k.1,?_⟩) _
      have : g y+κ+s = 0 := k.2
      rw [eq_neg_of_add_eq_zero_left this,map_neg,mem_Ke.1 s.2,neg_zero]
  simp only [e]
  rw [integral_div,integral_indicator_const _ mB,smul_eq_mul,mul_one]

lemma Co_fst [IsProbabilityMeasure η] {h : m ≤ q} {g : (ℤ → Bool) → ZMod (2^q)} {κ : ZMod (2^q)} (mg : Measurable g)
    {A : Set (ℤ → Bool)} (mA : MeasurableSet A) :
    ∫ p, {p : (ℤ → Bool) × ZMod (2^q) | p.1 ∈ A}.indicator (fun _ => (1:ℝ)) p ∂Co η h g κ = η.real A := by
  have mS : MeasurableSet {p : (ℤ → Bool) × ZMod (2^q) | p.1 ∈ A} := measurable_fst mA
  rw [integral_indicator_const _ mS,smul_eq_mul,mul_one,Co,map_measureReal_apply (measurable_Th mg) mS]
  change (η.prod (Un h)).real (Prod.fst ⁻¹' A) = _
  rw [← map_measureReal_apply measurable_fst mA]
  congr 1
  rw [Measure.map_fst_prod,measure_univ,one_smul]

open Classical in
lemma Dn_quot (hx : x ∈ Xs) : Dn q n H x =
    ((∑ z ∈ Finset.Ico (tl H x) (th H x), {p : (ℤ → Bool) × ZMod (2^q) | p.1 ∈ {y | Sr.FF n y = Sr.FF n x} ∧ p.2 = 0}.indicator
      (fun _ => (1:ℝ)) (zsh z x,sc q x z))/ln H x)/
    ((∑ z ∈ Finset.Ico (tl H x) (th H x), {p : (ℤ → Bool) × ZMod (2^q) | p.1 ∈ {y | Sr.FF n y = Sr.FF n x}}.indicator
      (fun _ => (1:ℝ)) (zsh z x,sc q x z))/ln H x) := by
  obtain ⟨t0,t1⟩ := tl_nonpos_th_pos H hx
  rw [div_div_div_cancel_right₀ (ln_pos H hx).ne',Dn,rat,zsh_zero,Finset.card_filter,Finset.card_filter]
  push_cast
  congr 1
  swap
  · exact Finset.sum_congr rfl fun z _ => by
      rw [indicator_apply]; exact if_congr Iff.rfl rfl rfl
  refine Finset.sum_congr rfl fun z hz => ?_
  have e : pz q (tl H x) x z = pz q (tl H x) x 0 ↔ sc q x z = 0 := by
    rw [pz_sc t0 (Finset.mem_Ico.1 hz).1]; exact add_eq_left
  rw [indicator_apply]
  exact if_congr (and_congr_right fun _ => e) rfl rfl

/-- **Lemma 4** at one point: the complementary share tends to 2^{m-q} times the conditional
probability, given the cell and the place in it, of the value of the transfer at the point. -/
theorem Dn_limit {h : m ≤ q} {g : (ℤ → Bool) → ZMod (2^q)} (k : Gd η) (mx : m = q ∨ ¬ Tf η (m+1))
    (mg : Measurable g) (e : ∀ᵐ x ∂η, red h (g x+rr q x-g (zsh 1 x)) = 0) (n : ℕ) :
    ∀ᵐ x ∂η, Tendsto (fun H => Dn q n H x) atTop
      (𝓝 (cs η (Sr.FF n) (fun y => red h (g y)) (Sr.FF n x) (red h (g x))/Nat.card (Ke h))) := by
  have := MX.prob k.1
  have mA : ∀ w, MeasurableSet {y | Sr.FF n y = w} := fun w => mFF n (.of_discrete (s := {w}))
  have o : ‖(1:ℝ)‖ ≤ 1 := by norm_num
  have b : ∀ (s : Set ((ℤ → Bool) × ZMod (2^q))) p, |s.indicator (fun _ => (1:ℝ)) p| ≤ 1 := fun s p =>
    (norm_indicator_le_norm_self (fun _ => (1:ℝ)) p).trans o
  have a1 : ∀ᵐ x ∂η, ∀ w, _ := ae_all_iff.2 fun w => tile_limit k mx mg e
    (f := {p : (ℤ → Bool) × ZMod (2^q) | p.1 ∈ {y | Sr.FF n y = w} ∧ p.2 = 0}.indicator fun _ => (1:ℝ))
    (measurable_const.indicator ((measurable_fst (mA w)).inter (measurable_snd (.of_discrete (s := {0}))))) (b _)
  have a2 : ∀ᵐ x ∂η, ∀ w, _ := ae_all_iff.2 fun w => tile_limit k mx mg e
    (f := {p : (ℤ → Bool) × ZMod (2^q) | p.1 ∈ {y | Sr.FF n y = w}}.indicator fun _ => (1:ℝ))
    (measurable_const.indicator (measurable_fst (mA w))) (b _)
  filter_upwards [a1,a2,key_pos (μ := η) (F := Sr.FF n),ae_Xs k.1] with x a1 a2 p hx
  have c1 := a1 (Sr.FF n x)
  have c2 := a2 (Sr.FF n x)
  have h1 := Co_int (η := η) (h := h) (κ := -g x) mg (mA (Sr.FF n x))
  have h2 := Co_fst (η := η) (h := h) (κ := -g x) mg (mA (Sr.FF n x))
  have c := c1.div c2 (fun z => p.ne' (h2.symm.trans z))
  have E : cs η (Sr.FF n) (fun y => red h (g y)) (Sr.FF n x) (red h (g x))/Nat.card (Ke h) =
      (η.real {y | y ∈ {y | Sr.FF n y = Sr.FF n x} ∧ red h (g y+-g x) = 0}/Nat.card (Ke h))/
        η.real {y | Sr.FF n y = Sr.FF n x} := by
    rw [cs,div_right_comm]
    congr 2
    refine measureReal_congr (.of_forall fun y => ?_)
    refine and_congr_right fun _ => ?_
    rw [← sub_eq_add_neg,map_sub,sub_eq_zero]
  rw [E.trans (congrArg₂ (fun a b : ℝ => a/b) h1 h2).symm]
  exact Tendsto.congr (fun H => (Dn_quot hx).symm) c

/-- The limit φ_n of the shares for growing H, as given by Lemma 4. -/
noncomputable def phl (h : m ≤ q) (g : (ℤ → Bool) → ZMod (2^q)) (n : ℕ) (η : Law) : ℝ :=
  1-((2:ℝ)^m/2^q)*∫ x, ∑ c, cs η (Sr.FF n) (fun y => red h (g y)) (Sr.FF n x) c^2 ∂η

lemma card_inv (h : m ≤ q) : (Nat.card (Ke h) : ℝ)⁻¹ = (2:ℝ)^m/2^q := by
  have := card_Ke h
  have t : (Nat.card (Ke h) : ℝ)*2^m = 2^q := by exact_mod_cast this
  have p : (0:ℝ) < Nat.card (Ke h) := by exact_mod_cast Nat.card_pos
  rw [← t]; field_simp

/-- **Lemma 4**, the formula. -/
theorem lemma_four {h : m ≤ q} {g : (ℤ → Bool) → ZMod (2^q)} (k : Gd η) (mx : m = q ∨ ¬ Tf η (m+1))
    (mg : Measurable g) (e : ∀ᵐ x ∂η, red h (g x+rr q x-g (zsh 1 x)) = 0) (n : ℕ) :
    Tendsto (fun H => phi q n H η) atTop (𝓝 (phl h g n η)) := by
  have := MX.prob k.1
  have mu : Measurable fun y => red h (g y) := (Measurable.of_discrete (f := red h)).comp mg
  have t := tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun H => (measurable_Dn q n H).aestronglyMeasurable (μ := η)) (integrable_const _)
    (fun H => .of_forall fun x => Dn_abs q n H x) (Dn_limit k mx mg e n)
  rw [integral_div,own_eq (mFF n) mu,div_eq_mul_inv,card_inv,mul_comm] at t
  refine (t.const_sub 1).congr' ?_
  filter_upwards [eventually_ge_atTop n] with H hH using (phi_eq k.1 q hH).symm

lemma phl_ge [IsProbabilityMeasure η] (h : m ≤ q) {g : (ℤ → Bool) → ZMod (2^q)} (mg : Measurable g) (n : ℕ) :
    1-(2:ℝ)^m/2^q ≤ phl h g n η := by
  have mu : Measurable fun y => red h (g y) := (Measurable.of_discrete (f := red h)).comp mg
  refine sub_le_sub_left (mul_le_of_le_one_right (by positivity) ?_) _
  rw [← own_eq (mFF n) mu]
  refine (integral_mono (own_int (mFF n) mu) (integrable_const 1) fun x => cs_le _ _).trans_eq ?_
  rw [integral_const,probReal_univ,one_smul]

/-- **Lemma 4**, the limit for growing cells. -/
theorem phl_limit (k : η ∈ MX) (h : m ≤ q) {g : (ℤ → Bool) → ZMod (2^q)} (mg : Measurable g) :
    Tendsto (fun n => phl h g n η) atTop (𝓝 (1-(2:ℝ)^m/2^q)) := by
  classical
  have := MX.prob k
  have mu : Measurable fun y => red h (g y) := (Measurable.of_discrete (f := red h)).comp mg
  have t : Tendsto (fun n => ∫ x, ∑ c, cs η (Sr.FF n) (fun y => red h (g y)) (Sr.FF n x) c^2 ∂η) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε he
    have pc : (0:ℝ) < 2^m := by positivity
    have mb : ∀ c, Measurable fun x => decide (red h (g x) = c) := fun c =>
      (Measurable.of_discrete (f := fun a => decide (red h a = c))).comp mg
    choose N hN using fun c => Sr.close k (mb c) (show 0 < ε/(4*2^m) by positivity)
    refine ⟨Finset.univ.sup N,fun n hn => ?_⟩
    choose w hw using fun c => hN c n ((Finset.le_sup (Finset.mem_univ c)).trans hn)
    let W : List Bool × ℤ → ZMod (2^m) := fun i => if j : ∃ c, w c i.1 i.2 = true then j.choose else 0
    have hW : {x | red h (g x) ≠ W (Sr.FF n x)} ⊆ ⋃ c ∈ (Finset.univ : Finset (ZMod (2^m))),
        Sr.Er (fun x => decide (red h (g x) = c)) n (w c) := fun x hx => by
      by_contra a
      rw [mem_iUnion₂] at a
      push Not at a
      have b : ∀ c, w c (kz n x) (tl n x) = decide (red h (g x) = c) := fun c =>
        not_not.1 (a c (Finset.mem_univ c))
      have j : ∃ c, w c (kz n x) (tl n x) = true := ⟨_,(b _).trans (decide_eq_true rfl)⟩
      refine hx ?_
      change _ = if j : ∃ c, w c (kz n x) (tl n x) = true then j.choose else 0
      rw [dite_eq_left j]
      exact of_decide_eq_true ((b _).symm.trans j.choose_spec)
    have s : η.real {x | red h (g x) ≠ W (Sr.FF n x)} ≤ ε/4 := by
      refine (measureReal_mono hW (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
      refine (Finset.sum_le_card_nsmul _ _ _ fun c _ => hw c).trans_eq ?_
      rw [Finset.card_univ,ZMod.card,nsmul_eq_mul]; push_cast; field_simp
    have lo := own_ge (μ := η) (mFF n) mu W
    rw [own_eq (mFF n) mu] at lo
    have hi : ∫ x, ∑ c, cs η (Sr.FF n) (fun y => red h (g y)) (Sr.FF n x) c^2 ∂η ≤ 1 := by
      rw [← own_eq (mFF n) mu]
      refine (integral_mono (own_int (mFF n) mu) (integrable_const 1) fun x => cs_le _ _).trans_eq ?_
      rw [integral_const,probReal_univ,one_smul]
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  have := (t.const_mul ((2:ℝ)^m/2^q)).const_sub 1
  rwa [mul_one] at this

#print axioms lemma_four
#print axioms phl_limit
end Kol.Eb
