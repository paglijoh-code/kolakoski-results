import LlProd
import LlAtom
import LlComp

/-! limit-laws, Theorem 7(a), (b): products of mean letters around the cycles of components. -/
namespace Kol.Ll
open Set MeasureTheory Filter Topology ProbabilityTheory Kol.TT Kol.TZ Kol.FG
open Kol.FL (Law Gd law_eq measurable_mb measurable_Palm)
open Kol.FS (law_MX Freq)
open scoped Classical ENNReal

variable {μ ξ : Law} {b φ : ℝ}

/-- **Theorem 7(b), first part**, also for the cycles that a component reaches later. -/
theorem seven_ge [IsFiniteMeasure μ] (h : Flat b μ) : ∀ᵐ x ∂μ, ∀ q p : ℕ,
    Palm^[p] (Palm^[q] (cK μ x)) = Palm^[q] (cK μ x) → Wt' b p (Palm^[q] (cK μ x)) ≤ 1 := by
  refine ae_all_iff.2 fun q => ae_all_iff.2 fun p => ?_
  have b0 := h.pos
  -- a positive lower bound for the first q weights
  let c : ℝ := (b/2)^q
  have c0 : 0 < c := by positivity
  have low : ∀ᵐ x ∂μ, c ≤ Wt' b q (cK μ x) := by
    filter_upwards [cK_mem h.1,cK_ergodic h.1] with x m e
    have : c = ∏ _i ∈ Finset.range q, b/2 := by rw [Finset.prod_const,Finset.card_range]
    rw [this]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    have := mb_bounds (Gd.it ⟨m,e⟩ (i+1)).1
    exact div_le_div_of_nonneg_left b0.le (mb_pos _) (by linarith)
  have main (k : ℕ) : ∀ᵐ x ∂μ, Palm^[p] (Palm^[q] (cK μ x)) = Palm^[q] (cK μ x) →
      Wt' b p (Palm^[q] (cK μ x)) < 1+1/((k:ℝ)+1) := by
    let r : ℝ := 1+1/((k:ℝ)+1)
    have r1 : 1 < r := by change 1 < 1+1/((k:ℝ)+1); have : 0 < 1/((k:ℝ)+1) := by positivity
                          linarith
    let G : Set (ℤ → Bool) := {x | Palm^[p] (Palm^[q] (cK μ x)) = Palm^[q] (cK μ x) ∧
      r ≤ Wt' b p (Palm^[q] (cK μ x))}
    have bound (n : ℕ) : ENNReal.ofReal (c*r^n)*μ G ≤ 1 := by
      have m := mul_meas_ge_le_lintegral (μ := μ)
        ((measurable_W b (q+n*p)).comp (cK μ).measurable).ennreal_ofReal (ENNReal.ofReal (c*r^n))
      refine le_trans (mul_le_mul_right ?_ _) (m.trans_eq (W_total h (q+n*p)))
      refine measure_mono_ae ?_
      filter_upwards [low] with x hx g
      obtain ⟨g1,g2⟩ := g
      refine ENNReal.ofReal_le_ofReal ?_
      change c*r^n ≤ Wt' b (q+n*p) (cK μ x)
      rw [W_add,W_per g1]
      exact mul_le_mul hx (pow_le_pow_left₀ (by linarith) g2 n) (by positivity)
        (W_pos b0 _ _).le
    have zero : μ G = 0 := by
      by_contra n
      have pos : 0 < μ.real G := ENNReal.toReal_pos n (measure_ne_top _ _)
      have t := ((tendsto_pow_atTop_atTop_of_one_lt r1).const_mul_atTop c0).atTop_mul_const pos
      obtain ⟨m,hm⟩ := (t.eventually_gt_atTop 1).exists
      have s := ENNReal.toReal_mono ENNReal.one_ne_top (bound m)
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_one] at s
      exact absurd s (not_le.2 hm)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 zero] with x hx per
    by_contra g
    exact hx ⟨per,not_lt.1 g⟩
  filter_upwards [ae_all_iff.2 main] with x hx per
  have t : Tendsto (fun k : ℕ => 1+1/((k:ℝ)+1)) atTop (𝓝 (1+0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at t
  exact ge_of_tendsto' t fun k => (hx k per).le

/-- Equality, if almost every component reaches after q steps a law of period at most N. -/
theorem seven_eq [IsFiniteMeasure μ] (h : Flat b μ) {q N : ℕ}
    (per : ∀ᵐ x ∂μ, ∃ p ≥ 1, p ≤ N ∧ Palm^[p] (Palm^[q] (cK μ x)) = Palm^[q] (cK μ x)) :
    ∀ᵐ x ∂μ, ∀ p : ℕ, Palm^[p] (Palm^[q] (cK μ x)) = Palm^[q] (cK μ x) →
      Wt' b p (Palm^[q] (cK μ x)) = 1 := by
  have b0 := h.pos
  let l := N.factorial
  have pl : ∀ᵐ x ∂μ, Palm^[l] (Palm^[q] (cK μ x)) = Palm^[q] (cK μ x) := by
    filter_upwards [per] with x ⟨p,p1,pN,e⟩
    exact Function.IsPeriodicPt.trans_dvd (show Function.IsPeriodicPt Palm p _ from e)
      (Nat.dvd_factorial p1 pN)
  have le : ∀ᵐ x ∂μ, ENNReal.ofReal (Wt' b (q+l) (cK μ x)) ≤
      ENNReal.ofReal (Wt' b q (cK μ x)) := by
    filter_upwards [seven_ge h,pl] with x a e
    refine ENNReal.ofReal_le_ofReal ?_
    rw [W_add]
    exact mul_le_of_le_one_right (W_pos b0 _ _).le (a q l e)
  have eq := ae_eq_of_ae_le_of_lintegral_le le (by rw [W_total h]; exact ENNReal.one_ne_top)
    ((measurable_W b q).comp (cK μ).measurable).ennreal_ofReal.aemeasurable
    (by rw [W_total h,W_total h])
  filter_upwards [eq,pl] with x a e p hp
  have a' := (ENNReal.ofReal_eq_ofReal_iff (W_pos b0 _ _).le (W_pos b0 _ _).le).1 a
  rw [W_add] at a'
  have w1 : Wt' b l (Palm^[q] (cK μ x)) = 1 :=
    mul_left_cancel₀ (W_pos b0 q _).ne' (a'.trans (mul_one _).symm)
  have s := W_per (b := b) hp l
  rw [mul_comm,W_per e,w1,one_pow] at s
  exact (pow_eq_one_iff_of_nonneg (W_pos b0 _ _).le N.factorial_ne_zero).1 s.symm

lemma prod_ge {p : ℕ} (hp : Palm^[p] ξ = ξ) (h : Wt' b p ξ ≤ 1) :
    b^p ≤ ∏ i ∈ Finset.range p, mb (Palm^[i] ξ) := by
  rw [W_cycle hp] at h
  exact (div_le_one (Finset.prod_pos fun _ _ => mb_pos _)).1 h

lemma prod_eq {p : ℕ} (hp : Palm^[p] ξ = ξ) (h : Wt' b p ξ = 1) :
    ∏ i ∈ Finset.range p, mb (Palm^[i] ξ) = b^p := by
  rw [W_cycle hp] at h
  exact ((div_eq_one_iff_eq (Finset.prod_pos fun _ _ => mb_pos _).ne').1 h).symm

/-- **Theorem 7(b)**: the products are at least bᵖ for almost every periodic component. -/
theorem seven_b [IsFiniteMeasure μ] (hf : Freq [true] φ) (h : μ ∈ PL) :
    ∀ᵐ x ∂μ, ∀ p : ℕ, Palm^[p] (cK μ x) = cK μ x →
      (1+φ)^p ≤ ∏ i ∈ Finset.range p, mb (Palm^[i] (cK μ x)) := by
  filter_upwards [seven_ge (flat_P hf h)] with x a p hp
  exact prod_ge hp (a 0 p hp)

/-- **Theorem 7(b)**, equality for bounded periods. -/
theorem seven_b_eq [IsFiniteMeasure μ] (hf : Freq [true] φ) (h : μ ∈ PL) {N : ℕ}
    (per : ∀ᵐ x ∂μ, ∃ p ≥ 1, p ≤ N ∧ Palm^[p] (cK μ x) = cK μ x) :
    ∀ᵐ x ∂μ, ∀ p : ℕ, Palm^[p] (cK μ x) = cK μ x →
      ∏ i ∈ Finset.range p, mb (Palm^[i] (cK μ x)) = (1+φ)^p := by
  filter_upwards [seven_eq (q := 0) (flat_P hf h) per] with x a p hp
  exact prod_eq hp (a p hp)

/-- The components of a law with finitely many of them, seen from its sites. -/
lemma Comps.ae_mem [IsFiniteMeasure μ] {F : Finset Law} (hμ : μ ∈ MX) (h : Comps μ F) :
    ∀ᵐ x ∂μ, cK μ x ∈ F := by
  refine ae_iff.2 (h.apply_zero.2 fun ξ hξ => ae_iff.1 ?_)
  filter_upwards [atom_full hμ (h.1 ξ hξ) (h.ac hξ)] with x hx
  rw [hx]; exact hξ

lemma Comps.holds [IsFiniteMeasure μ] {F : Finset Law} (hμ : μ ∈ MX) (h : Comps μ F) (hξ : ξ ∈ F)
    {P : Law → Prop} (hP : ∀ᵐ x ∂μ, P (cK μ x)) : P ξ := by
  have := MX.prob (h.1 ξ hξ).1
  have hP' : ∀ᵐ x ∂ξ, P (cK μ x) := (h.ac hξ).ae_le hP
  obtain ⟨x,a,b⟩ := (hP'.and (atom_full hμ (h.1 ξ hξ) (h.ac hξ))).exists
  exact b ▸ a

/-- **Theorem 7(a)** for a law all of whose derivatives have the mean letter b. -/
theorem seven_a_flat {F : Finset Law} (h : Flat b μ) (a : Palm μ ≪ μ) (c : Comps μ F)
    (hξ : ξ ∈ F) {p : ℕ} (hp : Palm^[p] ξ = ξ) :
    ∏ i ∈ Finset.range p, mb (Palm^[i] ξ) = b^p := by
  have := MX.prob h.1
  have m : ∀ ζ ∈ F, Palm ζ ∈ F := fun ζ hζ => three_a h.1 a c hζ
  -- all components have reached their cycles after |F| steps
  have F0 : F.Nonempty := ⟨ξ,hξ⟩
  have card0 := F0.card_pos
  have r (ζ : Law) (hζ : ζ ∈ F) : ∃ p ≥ 1, p ≤ F.card ∧
      Palm^[p] (Palm^[F.card] ζ) = Palm^[F.card] ζ := by
    have mt : MapsTo (fun i => Palm^[i] ζ) (Finset.range (F.card+1)) (F : Set Law) :=
      fun i _ => iter_F m hζ i
    obtain ⟨i,hi,j,hj,ne,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) mt
    have key (i j : ℕ) (hj : j < F.card+1) (l : i < j) (e : Palm^[i] ζ = Palm^[j] ζ) :
        ∃ p ≥ 1, p ≤ F.card ∧ Palm^[p] (Palm^[F.card] ζ) = Palm^[F.card] ζ := by
      refine ⟨j-i,by omega,by omega,?_⟩
      rw [← Function.iterate_add_apply,show j-i+F.card = F.card-i+j by omega,
        Function.iterate_add_apply,← e,← Function.iterate_add_apply,
        show F.card-i+i = F.card by omega]
    rcases lt_or_gt_of_ne ne with l | l
    · exact key i j (Finset.mem_range.1 hj) l e
    · exact key j i (Finset.mem_range.1 hi) l e.symm
  have per := (c.ae_mem h.1).mono fun x hx => r _ hx
  have all := seven_eq h per
  rcases Nat.eq_zero_or_pos p with rfl | p1
  · simp
  -- ξ is the image after |F| steps of an element of its own cycle
  have back : Palm^[F.card] (Palm^[F.card*(p-1)] ξ) = ξ := by
    rw [← Function.iterate_add_apply]
    have : F.card+F.card*(p-1) = F.card*p := by
      obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p1.ne'
      simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]; ring
    rw [this]
    exact Function.IsPeriodicPt.const_mul (show Function.IsPeriodicPt Palm p ξ from hp) _
  have s := c.holds h.1 (iter_F m hξ (F.card*(p-1)))
    (P := fun η => ∀ p : ℕ, Palm^[p] (Palm^[F.card] η) = Palm^[F.card] η →
      Wt' b p (Palm^[F.card] η) = 1) all p
  rw [back] at s
  exact prod_eq hp (s hp)

/-- **Theorem 7(a)**, for prefix limits and for row averages. -/
theorem seven_a {F : Finset Law} (hf : Freq [true] φ) (h : μ ∈ PL ∨ μ ∈ RA) (c : Comps μ F)
    (hξ : ξ ∈ F) {p : ℕ} (hp : Palm^[p] ξ = ξ) :
    ∏ i ∈ Finset.range p, mb (Palm^[i] ξ) = (1+φ)^p := by
  rcases h with h | h
  · exact seven_a_flat (flat_P hf h) (ac_P h) c hξ hp
  · exact seven_a_flat (flat_R hf h) (ac_R h).1 c hξ hp

end Kol.Ll
#print axioms Kol.Ll.seven_a
#print axioms Kol.Ll.seven_b
#print axioms Kol.Ll.seven_b_eq
