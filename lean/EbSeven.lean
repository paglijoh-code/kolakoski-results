import EbEight
import FLNum

/-! equal-types-phases, Remark 2 and Corollary 7(a),(b): the number 1 − 2^{1−q} and ergodicity.

`sig Φ` is the mean of Φ over the components of the derived law, the law σ of the note. -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Od Set MeasureTheory Filter Topology
open Kol.OM (cpl cpl_cpl Dz_cpl)
variable {ξ η : Law} {q j : ℕ}

/-- The mean of Φ under σ, the law of the component of the derived sequence. -/
noncomputable def sig (Φ : Law → ℝ) : ℝ := Ex fun η => Φ (Palm η)

/-- The second derived component has the law σ too. -/
lemma sig_two {Φ : Law → ℝ} (h : Nice Φ) : Ex (fun η => Φ (Palm (Palm η))) = sig Φ :=
  ex_symN h.palm fun η g => by rw [DZ.Ray.palm_cpl g.1]

lemma BE_le (η : Law) [IsProbabilityMeasure η] (j : ℕ) : BE j η ≤ 1 := measureReal_le_one

lemma beta_two (η : Law) [IsFiniteMeasure η] : beta 2 η = BE 2 η/2 := by
  simp only [beta,Finset.Icc_self,Finset.sum_singleton]; norm_num; ring

/-- The number B₂ has the weight 2^{1−q}, and every other mass is at most one. -/
lemma beta_le (η : Law) [IsProbabilityMeasure η] (hq : 2 ≤ q) :
    beta q η ≤ 1-2/2^q-2/2^q*(1-BE 2 η) := by
  have w := weights (q := q) (by omega)
  have s : 1-2/2^q-beta q η = ∑ j ∈ Finset.Icc 2 q, (1/2:ℝ)^(q+1-j)*(1-BE j η) := by
    rw [← w,beta,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have t := Finset.single_le_sum (f := fun j => (1/2:ℝ)^(q+1-j)*(1-BE j η)) (s := Finset.Icc 2 q)
    (fun j _ => mul_nonneg (by positivity) (sub_nonneg.2 (BE_le η j))) (Finset.mem_Icc.2 ⟨le_rfl,hq⟩)
  have e : (1/2:ℝ)^(q+1-2) = 2/2^q := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hq
    rw [show m+2+1-2 = m+1 by omega,one_div_pow,pow_succ,pow_succ,pow_succ]; field_simp
  simp only [e] at t
  linarith

open Classical in
/-- The mass of the laws with the eigenvalue i under σ. -/
lemma BE_two : Integrable (fun ω => if Ck (Palm (Kp ω)) 2 then (1:ℝ) else 0) nu ∧
    1-BE 2 nu = ∫ ω, (if Ck (Palm (Kp ω)) 2 then (1:ℝ) else 0) ∂nu := by
  obtain ⟨i,e⟩ := BE_int nu_mem le_rfl
  have c : (fun ω => 1-if Tf (cK nu ω) 2 then (0:ℝ) else 1) =ᵐ[nu]
      fun ω => if Ck (Palm (Kp ω)) 2 then (1:ℝ) else 0 := by
    filter_upwards [kp_good] with ω g
    change (1-if Tf (Kp ω) 2 then (0:ℝ) else 1) = _
    by_cases t : Tf (Kp ω) 2
    · rw [ite_eq_left t,ite_eq_left ((tf_iff g le_rfl).1 t),sub_zero]
    · rw [ite_eq_right t,ite_eq_right fun x => t ((tf_iff g le_rfl).2 x),sub_self]
  refine ⟨((integrable_const _).sub i).congr c,?_⟩
  rw [← integral_congr_ae c,integral_sub (integrable_const _) i,e,integral_const,probReal_univ,one_smul]

/-- Above a component of type A1 there is the eigenvalue i. -/
lemma above_A (hn : ¬ Ergodic (zsh 1) nu) : ∀ᵐ ω ∂nu, TypeA false (Palm (Palm (Kp ω))) →
    Ck (Palm (Kp ω)) 2 := by
  filter_upwards [kp_good,kp_iter (p := fun η => TypeA false η → ∀ ξ, Gd ξ → Palm ξ = η → Ev ξ (om 2))
    (lemma_eight_ae hn) 2] with ω g h t
  have := MX.prob g.palm.1
  exact (ev_iff g.palm.2 2).1 (h t _ g.palm rfl)

/-- 1 − B₂ ≥ σ(A1). -/
theorem A_le (hn : ¬ Ergodic (zsh 1) nu) : sig (fA false) ≤ 1-BE 2 nu := by
  classical
  rw [BE_two.2,← sig_two (nice_A false)]
  refine integral_mono_ae (nice_A false).palm.palm.int BE_two.1 ?_
  filter_upwards [kp_good,above_A hn] with ω g h
  change fA false (Palm (Palm (Kp ω))) ≤ _
  rw [val_A g.palm.palm]
  by_cases t : TypeA false (Palm (Palm (Kp ω)))
  · rw [ite_eq_left t,ite_eq_left (h t)]
  · rw [ite_eq_right t]; split_ifs <;> norm_num

/-- σ(A1) lies between 0.4922·𝔟 and (1.5234/3)·𝔟. -/
theorem A_mass (hn : ¬ Ergodic (zsh 1) nu) :
    1.4766/3*bal ≤ sig (fA false) ∧ sig (fA false) ≤ 1.5234/3*bal := by
  have a := (masses hn).2.2.1
  have w : sig (fA false) = 2/3*Ex (fun η => fA false η*mb η) := ex_weight (nice_A false).1
  have p : ∀ η, Gd η → 0 ≤ fA false η := fun η g => by rw [val_A g]; split_ifs <;> norm_num
  have i := ((nice_A false).mul nice_mb).int
  have l : Ex (fun η => 1.4766*fA false η) ≤ Ex fun η => fA false η*mb η :=
    integral_mono_ae ((nice_A false).int.const_mul _) i (kp_good.mono fun ω g => by
      have b := (band_freq g).1
      have c := p _ g
      change 1.4766*fA false (Kp ω) ≤ fA false (Kp ω)*(1+freq (Kp ω))
      nlinarith)
  have u : Ex (fun η => fA false η*mb η) ≤ Ex fun η => 1.5234*fA false η :=
    integral_mono_ae i ((nice_A false).int.const_mul _) (kp_good.mono fun ω g => by
      have b := (band_freq g).2
      have c := p _ g
      change fA false (Kp ω)*(1+freq (Kp ω)) ≤ 1.5234*fA false (Kp ω)
      nlinarith)
  rw [Ex,integral_const_mul] at l
  rw [Ex,Ex,integral_const_mul] at u
  change 1.4766*Ex (fA false) ≤ _ at l
  change Ex (fun η => fA false η*mb η) ≤ 1.5234*Ex (fA false) at u
  rw [a] at l u
  constructor <;> linarith

/-- **Corollary 7(b), first part.** With ε₀ = σ(A1) − 𝔟/2. -/
theorem corollary_seven_b (hn : ¬ Ergodic (zsh 1) nu) :
    bal ≤ 2-4*beta 2 nu-2*(sig (fA false)-bal/2) := by
  rw [beta_two]; linarith [A_le hn]

/-- **Corollary 7(b), second part.** -/
theorem corollary_seven_b' (hn : ¬ Ergodic (zsh 1) nu) (hq : 2 ≤ q) :
    beta q nu ≤ 1-2/2^q-2/2^q*(0.4922*bal) := by
  have h := beta_le nu hq
  have k := (A_mass hn).1.trans (A_le hn)
  have p : (0:ℝ) ≤ 2/2^q := by positivity
  have := Dk.bal_nonneg
  have m : 2/2^q*(0.4922*bal) ≤ 2/2^q*(1-BE 2 nu) := mul_le_mul_of_nonneg_left (by linarith) p
  linarith

/-- A value at the bound forces ergodicity. -/
theorem ergodic_of_beta (hq : 2 ≤ q) (h : beta q nu = 1-2/2^q) : Ergodic (zsh 1) nu := by
  by_contra hn
  have p : (0:ℝ) < 2/2^q := by positivity
  have l : (2:ℝ)/2^q ≤ 1/2 := by
    have : (4:ℝ) ≤ 2^q := by
      calc (4:ℝ) = 2^2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hq
    rw [div_le_iff₀ (by positivity)]; linarith
  rcases Dk.bal_nonneg.eq_or_lt with b | b
  · rw [theorem_one_b_zero b.symm] at h; linarith
  · have := corollary_seven_b' hn hq
    have : 0 < 2/2^q*(0.4922*bal) := by positivity
    linarith

/-- If Dekking's law is ergodic, every φ_n and every β_q has the largest possible value. -/
theorem ergodic_values (h : Ergodic (zsh 1) nu) (hq : 1 ≤ q) :
    beta q nu = 1-2/2^q ∧ ∀ n, ps q n nu = 1-2/2^q := by
  have k := fun n => balanced_ps ⟨nu_mem,h⟩ nu_cpl hq n
  exact ⟨tendsto_nhds_unique (theorem_one_a nu_mem hq) (tendsto_const_nhds.congr fun n => (k n).symm),k⟩

/-- **Corollary 7(a).** -/
theorem corollary_seven_a : List.TFAE [Ergodic (zsh 1) nu,
    ∃ q, 2 ≤ q ∧ beta q nu = 1-2/2^q,
    ∀ q, 2 ≤ q → beta q nu = 1-2/2^q,
    ∃ q, 2 ≤ q ∧ ∀ n, 1 ≤ n → ps q n nu = 1-2/2^q] := by
  tfae_have 1 → 3 := fun h q hq => (ergodic_values h (by omega)).1
  tfae_have 3 → 2 := fun h => ⟨2,le_rfl,h 2 le_rfl⟩
  tfae_have 2 → 1 := fun ⟨q,hq,h⟩ => ergodic_of_beta hq h
  tfae_have 1 → 4 := fun h => ⟨2,le_rfl,fun n _ => (ergodic_values h (by omega)).2 n⟩
  tfae_have 4 → 2 := fun ⟨q,hq,h⟩ => ⟨q,hq,tendsto_nhds_unique (theorem_one_a nu_mem (by omega))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn => (h n hn).symm))⟩
  tfae_finish

/-- One value φ_n below the bound already excludes ergodicity. -/
theorem not_ergodic_of (hq : 1 ≤ q) {n : ℕ} (h : ps q n nu < 1-2/2^q) : ¬ Ergodic (zsh 1) nu :=
  fun e => h.ne ((ergodic_values e hq).2 n)

/-- **Remark 2.** A balanced ergodic law exists if and only if β_q is positive for some law. -/
theorem remark_two : StI ↔ ∃ (θ : Law) (_ : IsFiniteMeasure θ) (q : ℕ), θ ∈ MX ∧ 2 ≤ q ∧ 0 < beta q θ := by
  constructor
  · rintro ⟨μ,g,b⟩
    have := MX.prob g.1
    refine ⟨μ,inferInstance,2,g.1,le_rfl,?_⟩
    rw [tendsto_nhds_unique (theorem_one_a g.1 (by omega)) (balanced_beta g b (by omega))]; norm_num
  · rintro ⟨θ,_,q,m,-,p⟩
    obtain ⟨j,hj,p⟩ := Finset.exists_lt_of_sum_lt (s := Finset.Icc 2 q) (f := fun _ => (0:ℝ))
      (g := fun j => (1/2:ℝ)^(q+1-j)*BE j θ) (by rw [Finset.sum_const_zero]; exact p)
    have b : BE j θ ≠ 0 := fun z => by rw [z,mul_zero] at p; exact lt_irrefl _ p
    have f : ∃ᶠ ω in ae θ, ¬ Ev (Palm (cK θ ω)) (om j) := fun h => b (by
      rw [BE,measureReal_eq_zero_iff (measure_ne_top _ _),measure_eq_zero_iff_ae_notMem]; exact h)
    obtain ⟨ω,n,g⟩ := (f.and_eventually (Sr.good_cK m)).exists
    have := MX.prob g.palm.1
    exact corollary_two_a g.palm j fun c => n ((ev_iff g.palm.2 j).2 c)

#print axioms corollary_seven_a
#print axioms corollary_seven_b
#print axioms corollary_seven_b'
#print axioms remark_two
end Kol.Eb
