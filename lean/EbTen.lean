import EbMass

/-! equal-types-phases, Section 6: the second bound of Theorem 10(a), (6.4), and Theorem 10(c),(d). -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Od Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl cpl_cpl Dz_cpl)
variable {ξ η θ : Law} {Q R : Law → Prop}

/-- The set Z of the note: the laws in M without the eigenvalue i. -/
def Ze (θ : Law) : Prop := Me θ ∧ ¬ Ck θ 2
lemma mg_Z : Mg Ze := mg_M.and mg_I.not

/-- The complement of a law in Z is an exit with w = 0. -/
lemma z_cpl (g : Gd θ) (c : Clean θ) (z : Ze θ) : Ge (θ.map cpl) := by
  obtain ⟨⟨⟨t,ξ,k,r,tx⟩,w⟩,n⟩ := z
  subst r
  obtain ⟨ζ,m,e,r⟩ := exists_ergodic_lift g.cpl.1 g.cpl.2
  obtain ⟨p,q⟩ := class_z k t tx w n ⟨m,e⟩ r c
  rw [← r]
  have tz : TypeT (Palm ζ) := by rw [r]; exact t.cpl
  refine ⟨⟨tz,?_⟩,q⟩
  rcases lift_T ⟨m,e⟩ tz with a | a
  · exact a.2
  · exact absurd a.1.2.1 p.2.1

/-- **[law]**: z ≤ R·g with R = 1.5234/1.4766. -/
lemma z_le (hn : ¬ Ergodic (zsh 1) nu) : 1.4766*ms Ze ≤ 1.5234*ms Ge := by
  classical
  obtain ⟨F,nF,eF⟩ := mg_Z.nice
  obtain ⟨G,nG,eG⟩ := mg_G.nice
  have a : ms Ze = 2/3*Ex fun η => F η*mb η := by rw [ms_sig mg_Z eF]; exact ex_weight nF.1
  have b : ms Ge = 2/3*Ex fun η => (fun η => G η*mb η) (η.map cpl) := by
    have c : Ex (fun η => (fun η => G η*mb η) (η.map cpl)) = Ex fun η => G η*mb η :=
      ex_cpl (nG.1.mul measurable_mb)
    rw [ms_sig mg_G eG,c]; exact ex_weight nG.1
  have iG : Integrable (fun ω => (fun η => G η*mb η) ((Kp ω).map cpl)) nu := by
    obtain ⟨m,C,h⟩ := nG.mul nice_mb
    exact ex_int (m.comp measurable_mapcpl) fun η g => h _ g.cpl
  have u : Ex (fun η => F η*mb η) ≤ Ex fun η => 1.5234*F η :=
    integral_mono_ae (nF.mul nice_mb).int (nF.int.const_mul _) (kp_good.mono fun ω g => by
      have b := (band_freq g).2
      change F (Kp ω)*(1+freq (Kp ω)) ≤ 1.5234*F (Kp ω)
      rw [eF _ g]; split_ifs <;> linarith)
  have l : Ex (fun η => 1.4766*F η) ≤ Ex fun η => (fun η => G η*mb η) (η.map cpl) := by
    refine integral_mono_ae (nF.int.const_mul _) iG ?_
    filter_upwards [kp_good,FL.lemma_three hn] with ω g c
    change 1.4766*F (Kp ω) ≤ G ((Kp ω).map cpl)*mb ((Kp ω).map cpl)
    have b := (band_freq g).2
    rw [mb_cpl g.1,eF _ g,eG _ g.cpl]
    unfold mb
    by_cases z : Ze (Kp ω)
    · rw [ite_eq_left z,ite_eq_left (z_cpl g c z)]; linarith
    · rw [ite_eq_right z]; split_ifs <;> linarith
  rw [ex_mulc] at u l
  change _ ≤ 1.5234*Ex F at u
  change 1.4766*Ex F ≤ _ at l
  rw [a,b]
  linarith

/-- **Theorem 10(a)**, the second bound. -/
theorem ten_a_two (hn : ¬ Ergodic (zsh 1) nu) :
    2*beta 2 nu ≤ 1/2+bal-(1-1.5234/1.4766/2)*ms Ge := by
  obtain ⟨a,b,-,-⟩ := six_three hn
  have s := ms_split Me mg_I
  have t : ms (fun θ => Me θ ∧ Ck θ 2) ≤ ms fun θ => TypeT θ ∧ Ck θ 2 :=
    ms_mono (.of_forall fun ω h => ⟨h.1.1.1,h.2⟩)
  have z := z_le hn
  change ms Me = _+ms Ze at s
  rw [beta_two]
  have e : (1.5234/1.4766/2:ℝ)*ms Ge*2*1.4766 = 1.5234*ms Ge := by ring
  nlinarith

lemma ten_a_weak (hn : ¬ Ergodic (zsh 1) nu) : 2*beta 2 nu ≤ 1/2+bal := by
  have := ten_a_two hn
  have g := ms_nonneg Ge
  have : 0 ≤ (1-1.5234/1.4766/2)*ms Ge := mul_nonneg (by norm_num) g
  linarith

lemma Wc_small : Wc ≤ 0.0048*Ex fU := by
  have a : Wc = Ex fun η => fU η*(2/3*j2 η-4/9*j η) := by
    unfold Wc
    rw [← ex_mulc,← ex_mulc,← ex_sub ((Nice.con _).mul (nice_U.mul nice_j2)) ((Nice.con _).mul (nice_U.mul nice_j))]
    exact ex_congr fun η _ => by ring
  rw [a,← ex_mulc]
  refine ex_mono (nice_U.mul (((Nice.con _).mul nice_j2).sub ((Nice.con _).mul nice_j)))
    ((Nice.con _).mul nice_U) (kp_good.mono fun ω g => ?_)
  have u := nonneg_U g
  have b : ∀ {η : Law}, Gd η → 0 ≤ FL.j η ∧ FL.j η ≤ 1/1.4766 := fun {η} g => by
    have b := (band_freq g.palm).1
    have p : (1.4766:ℝ) ≤ mb (Palm η) := by unfold mb; linarith
    refine ⟨(j_bounds g).1.le,?_⟩
    unfold FL.j
    rw [one_div]; exact inv_anti₀ (by norm_num) p
  have b1 := b g
  have b2 := b g.palm
  have c : 2/3*j2 (Kp ω)-4/9*FL.j (Kp ω) ≤ 0.0048 := by
    have e : 2/3*j2 (Kp ω)-4/9*FL.j (Kp ω) = 2/3*(FL.j (Kp ω)*(FL.j (Palm (Kp ω))-2/3)) := by unfold j2; ring
    rw [e]
    have l1 : FL.j (Kp ω)*(FL.j (Palm (Kp ω))-2/3) ≤ FL.j (Kp ω)*(1/1.4766-2/3) :=
      mul_le_mul_of_nonneg_left (by linarith [b2.2]) b1.1
    have l2 : FL.j (Kp ω)*(1/1.4766-2/3) ≤ 1/1.4766*(1/1.4766-2/3) :=
      mul_le_mul_of_nonneg_right b1.2 (by norm_num)
    have : (2/3*(1/1.4766*(1/1.4766-2/3)):ℝ) ≤ 0.0048 := by norm_num
    linarith
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right c u

/-- **(6.4)** -/
theorem six_four (hn : ¬ Ergodic (zsh 1) nu) : 202/81*bal+0.9992*tau ≤ 1 := by
  have a := six_b hn
  have d : 0 ≤ Ex (fun η => fA false η*(Bd η+(2*mb η-3))) := integral_nonneg_of_ae
    (kp_good.mono fun _ g => mul_nonneg (nonneg_A g _) (by
      have := (abs_le.1 (band_Bd g)).1; linarith))
  rw [tau_eq]
  linarith [Wc_small]

/-- **Theorem 10(d).** -/
theorem ten_d (hn : ¬ Ergodic (zsh 1) nu) : 10*(beta 2 nu-81/202) ≤ tau := by
  have a := six_four hn
  have b := (ten_b hn).2.1
  have c : 0 ≤ tau := measureReal_nonneg
  linarith

/-- **Theorem 10(c)** and Corollary 7(c). -/
theorem ten_c (hn : ¬ Ergodic (zsh 1) nu) : beta 2 nu < 0.4174 := by
  have a := six_four hn
  have b := (ten_b hn).2.1
  have c := ten_a_weak hn
  linarith

theorem ten_c_q (hn : ¬ Ergodic (zsh 1) nu) {q : ℕ} (hq : 2 ≤ q) : beta q nu < 1-1.1652*(2/2^q) := by
  have a := beta_le nu hq
  have b := ten_c hn
  rw [beta_two] at b
  have p : (0:ℝ) < 2/2^q := by positivity
  have := mul_lt_mul_of_pos_left (show 0.1652 < 1-BE 2 nu by linarith) p
  linarith

theorem ten_c_three (hn : ¬ Ergodic (zsh 1) nu) : beta 3 nu < 0.7087 :=
  (ten_c_q hn (by omega)).trans_le (by norm_num)

/-- **After Corollary 7**: β₂ ≥ 0.4174, or φ_n ≥ 0.4174 for infinitely many n, forces ergodicity. -/
theorem ergodic_of_share (h : ∃ᶠ n in atTop, ∃ H, n ≤ H ∧ 0.4174 ≤ phi 2 n H nu) : Ergodic (zsh 1) nu := by
  by_contra hn
  refine (ten_c hn).not_ge (ge_of_tendsto_of_frequently (theorem_one_a nu_mem (by omega)) (h.mono ?_))
  rintro n ⟨H,k,p⟩
  exact p.trans (ps_ge nu_mem 2 k)

#print axioms ten_a_two
#print axioms ten_c
#print axioms ten_c_q
#print axioms ten_d
#print axioms ergodic_of_share
end Kol.Eb
