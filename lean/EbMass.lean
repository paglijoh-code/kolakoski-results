import EbMeas

/-! equal-types-phases, Section 6: the masses under σ, (6.3) and Theorem 10(a),(b) without the
strictness statement. `ms Q` is the σ-mass of the laws with the property Q. -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Od Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl cpl_cpl Dz_cpl)
variable {ξ η θ : Law} {Q R : Law → Prop}

/-- The σ-mass of a property: the component of the derived sequence has it. -/
noncomputable def ms (Q : Law → Prop) : ℝ := nu.real {ω | Q (Palm (Kp ω))}

lemma ms_nonneg (Q : Law → Prop) : 0 ≤ ms Q := measureReal_nonneg
lemma ms_mono (h : ∀ᵐ ω ∂nu, Q (Palm (Kp ω)) → R (Palm (Kp ω))) : ms Q ≤ ms R :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)
lemma ms_congr (h : ∀ᵐ ω ∂nu, (Q (Palm (Kp ω)) ↔ R (Palm (Kp ω)))) : ms Q = ms R :=
  (ms_mono (h.mono fun _ a => a.1)).antisymm (ms_mono (h.mono fun _ a => a.2))

lemma Mg.null (h : Mg Q) {F : Law → Law} (mF : Measurable F) (hF : ∀ η, Gd η → Gd (F η)) :
    NullMeasurableSet {ω | Q (F (Kp ω))} nu := by
  obtain ⟨S,m,e⟩ := h
  refine ⟨{ω | F (Kp ω) ∈ S},mF.comp measurable_Kp m,?_⟩
  exact eventuallyEqSet_iff.2 (kp_good.mono fun ω g => e _ (hF _ g))

lemma ms_split (Q : Law → Prop) (h : Mg R) : ms Q = ms (fun θ => Q θ ∧ R θ)+ms fun θ => Q θ ∧ ¬ R θ :=
  (measureReal_inter_add_sdiff₀ (s := {ω | Q (Palm (Kp ω))}) (h.null measurable_Palm fun _ g => g.palm)).symm

open Classical in
lemma Mg.nice (h : Mg Q) : ∃ Φ, Nice Φ ∧ ∀ η, Gd η → Φ η = if Q η then 1 else 0 := by
  obtain ⟨S,m,e⟩ := h
  refine ⟨S.indicator fun _ => 1,⟨measurable_const.indicator m,1,fun η _ => ?_⟩,fun η g => ?_⟩
  · by_cases a : η ∈ S <;> simp [a]
  · rw [indicator_apply]; exact if_congr (e η g).symm rfl rfl

open Classical in
lemma ms_sig (h : Mg Q) {Φ : Law → ℝ} (e : ∀ η, Gd η → Φ η = if Q η then 1 else 0) : ms Q = sig Φ := by
  have n := h.null measurable_Palm fun _ g => g.palm
  rw [sig,Ex,integral_congr_ae (g := {ω | Q (Palm (Kp ω))}.indicator fun _ => (1:ℝ))
    (kp_good.mono fun ω g => by
      rw [e _ g.palm,indicator_apply]; exact if_congr Iff.rfl rfl rfl)]
  rw [integral_indicator₀ n,setIntegral_const,smul_eq_mul,mul_one]; rfl

/-- σ is also the law of the second derived component. -/
lemma ms_palm (h : Mg Q) : ms (fun ξ => Q (Palm ξ)) = ms Q := by
  classical
  obtain ⟨Φ,n,e⟩ := h.nice
  have m : Mg fun ξ => Q (Palm ξ) := by
    obtain ⟨S,m,a⟩ := h
    exact ⟨Palm ⁻¹' S,measurable_Palm m,fun θ g => a _ g.palm⟩
  rw [ms_sig h e,← sig_two n,ms_sig m (Φ := fun ξ => Φ (Palm ξ)) fun η g => e _ g.palm]
  rfl

lemma ms_A : ms (TypeA false) = sig (fA false) := by
  classical exact ms_sig (mg_A _) fun η g => val_A g _

/-- The properties of the note: exits and nonexits with w = 0, and the nonexits with w ≠ 0. -/
def Ge (θ : Law) : Prop := (TypeT θ ∧ ¬ Nx θ) ∧ Wq θ
def Me (θ : Law) : Prop := (TypeT θ ∧ Nx θ) ∧ ¬ Wq θ

lemma mg_exit : Mg fun θ => TypeT θ ∧ ¬ Nx θ := by
  obtain ⟨S,m,h⟩ := mg_T.and mg_N.not
  exact ⟨S,m,fun θ g => by rw [← h θ g]; tauto⟩
lemma mg_G : Mg Ge := by
  obtain ⟨S,m,h⟩ := mg_exit.and mg_W
  refine ⟨S,m,fun θ g => ?_⟩
  rw [← h θ g]; unfold Ge
  exact ⟨fun x => ⟨x.1,locked_iff.2 x.1.1.1,x.2⟩,fun x => ⟨x.1,x.2.2⟩⟩
lemma mg_M : Mg Me := by
  obtain ⟨S,m,h⟩ := mg_N.and mg_W.not
  refine ⟨S,m,fun θ g => ?_⟩
  rw [← h θ g]; unfold Me
  exact ⟨fun x => ⟨x.1,fun y => x.2 y.2⟩,fun x => ⟨x.1,fun y => x.2 ⟨locked_iff.2 x.1.1.1,y⟩⟩⟩

/-- `Ge` in the words of the note: type T, all lifts of type P, and y₀ ≡ h(Sy) − h(y) mod 4. -/
lemma ge_iff (θ : Law) (g : Gd θ) : Ge θ ↔ TypeT θ ∧ (∀ ξ, Gd ξ → Palm ξ = θ → TypeP ξ) ∧
    ∃ h : (ℤ → Bool) → ZMod (2^2), Measurable h ∧ ∀ᵐ y ∂θ, (val (y 0) : ZMod (2^2)) = h (zsh 1 y)-h y := by
  have w : Wq θ ↔ ∃ h : (ℤ → Bool) → ZMod (2^2), Measurable h ∧
      ∀ᵐ y ∂θ, (val (y 0) : ZMod (2^2)) = h (zsh 1 y)-h y := by
    refine exists_congr fun h => and_congr Iff.rfl (eventually_congr (.of_forall fun y => ?_))
    rw [vq_eq,eq_sub_iff_add_eq,add_comm,eq_comm]
  unfold Ge
  rw [w,and_assoc]
  refine and_congr_right fun t => and_congr ⟨fun n ξ k r => ?_,?_⟩ Iff.rfl
  · subst r; exact (lift_T k t).elim (fun a => a.1) fun a => absurd a.2 n
  · rintro a ⟨ξ,k,r,z⟩
    exact (a ξ k r).2.1 z.2.1

/-- The transitions between the laws of D_*Ξ and D_*²Ξ. -/
lemma steps (hn : ¬ Ergodic (zsh 1) nu) : ∀ᵐ ω ∂nu,
    ((TypeP (Palm (Kp ω)) ∧ Ck (Palm (Kp ω)) 2) ↔ Ge (Palm (Palm (Kp ω)))) ∧
    ((TypeT (Palm (Kp ω)) ∧ ¬ Ck (Palm (Kp ω)) 2) ↔ Me (Palm (Palm (Kp ω)))) ∧
    (TypeA false (Palm (Palm (Kp ω))) → TypeT (Palm (Kp ω)) ∧ Ck (Palm (Kp ω)) 2) ∧
    (TypeT (Palm (Kp ω)) ↔ TypeA false (Palm (Palm (Kp ω))) ∨ (TypeT (Palm (Palm (Kp ω))) ∧ Nx (Palm (Palm (Kp ω))))) := by
  filter_upwards [kp_good,theorem_a hn,above_A hn] with ω g0 ar up
  have g := g0.palm
  have a : Arrow (Palm (Palm (Kp ω))) (Palm (Kp ω)) := ar 1
  generalize Palm (Kp ω) = ξ at *
  have PT : TypeP ξ → TypeT ξ → False := fun p t => p.2.1 t.2.1
  have cl : Locked (Palm ξ) → (Ck ξ 2 ↔ Wq (Palm ξ)) := class_i g
  unfold Ge Me
  rcases a with ⟨p,b⟩ | ⟨p,b⟩ | ⟨p,b⟩ | ⟨p,b⟩
  · have x1 : ¬ TypeT (Palm ξ) := fun h => p.2.1 h.2.1
    have x2 : ¬ TypeA false (Palm ξ) := fun h => h.1 p.1
    have x3 : ¬ Cob ξ neg := b.elim (fun h => h.1) fun h => h.1
    have x4 : ¬ TypeT ξ := fun h => x3 h.1
    have x5 : ¬ TypeP ξ := fun h => x3 h.1
    tauto
  · have x1 : ¬ TypeT (Palm ξ) := fun h => p.1 h.1
    have x2 : ¬ TypeA false (Palm ξ) := fun h => p.2.2 h.2.1
    have x3 := class_A2 g p
    have x4 := PT b
    tauto
  · have x1 : ¬ TypeT (Palm ξ) := fun h => p.1 h.1
    have x3 := up p
    have x4 : ¬ TypeP ξ := fun h => PT h b
    tauto
  · have x2 : ¬ TypeA false (Palm ξ) := fun h => h.1 p.1
    have c := cl (locked_iff.2 p.1)
    rcases lift_T g p with ⟨u,v⟩ | ⟨u,v⟩
    · have := PT u; tauto
    · have x4 : ¬ TypeP ξ := fun h => PT h u
      tauto

/-- The masses of the types under σ. -/
lemma ms_types (hn : ¬ Ergodic (zsh 1) nu) : ms TypeP = bal ∧ ms TypeT = 1-2*bal := by
  classical
  obtain ⟨a,b,-,-⟩ := masses hn
  constructor
  · rw [ms_sig mg_P fun η g => val_P g,sig,ex_symN nice_P fun η g => P_cpl g,a]
  · rw [ms_sig mg_T fun η g => val_T g,sig,ex_symN nice_T fun η g => T_cpl g,b]

/-- τ, the mass of two consecutive types T, is Ex fU of `FLBal`, and σ(T) = a + τ. -/
noncomputable def tau : ℝ := nu.real {ω | TypeT (Palm (Kp ω)) ∧ TypeT (Palm (Palm (Kp ω)))}

lemma tau_eq : tau = Ex fU := by
  classical
  have m : Mg fun ξ => TypeT ξ ∧ TypeT (Palm ξ) := mg_T.and (by
    obtain ⟨S,m,a⟩ := mg_T
    exact ⟨Palm ⁻¹' S,measurable_Palm m,fun θ g => a _ g.palm⟩)
  have e : ∀ η, Gd η → fU η = if TypeT η ∧ TypeT (Palm η) then 1 else 0 := fun η g => by
    unfold fU
    rw [val_T g,val_T g.palm]
    by_cases a : TypeT η <;> by_cases b : TypeT (Palm η) <;> simp [a,b]
  have s : sig fU = Ex fU := ex_symN nice_U fun η g => by
    unfold fU; rw [T_cpl g,DZ.Ray.palm_cpl g.1]
  have c : ms (fun ξ => TypeT ξ ∧ TypeT (Palm ξ)) = sig fU :=
    ms_sig m fun η g => by convert e η g
  rw [← s,← c]; rfl

/-- σ(T) = a + τ, and the nonexits have the mass τ. -/
lemma mass_T (hn : ¬ Ergodic (zsh 1) nu) : 1-2*bal = ms (TypeA false)+tau ∧
    ms (fun θ => TypeT θ ∧ Nx θ) = tau := by
  have t := (ms_types hn).2
  have e : tau = ms fun θ => TypeT θ ∧ Nx θ := by
    rw [← ms_palm mg_N]
    refine ms_congr (Q := fun ξ => TypeT ξ ∧ TypeT (Palm ξ)) ?_
    filter_upwards [steps hn] with ω h
    have x : TypeA false (Palm (Palm (Kp ω))) → ¬ TypeT (Palm (Palm (Kp ω))) := fun a b => a.1 b.1
    have := h.2.2.2
    tauto
  have s := ms_split (fun ξ => TypeT ξ) (R := fun ξ => TypeT (Palm ξ)) (by
    obtain ⟨S,m,a⟩ := mg_T
    exact ⟨Palm ⁻¹' S,measurable_Palm m,fun θ g => a _ g.palm⟩)
  have u : ms (fun ξ => TypeT ξ ∧ ¬ TypeT (Palm ξ)) = ms (TypeA false) := by
    rw [← ms_palm (mg_A false)]
    refine ms_congr ?_
    filter_upwards [steps hn] with ω h
    have x : TypeA false (Palm (Palm (Kp ω))) → ¬ TypeT (Palm (Palm (Kp ω))) := fun a b => a.1 b.1
    have := h.2.2.2
    tauto
  have v : ms (fun ξ => TypeT ξ ∧ TypeT (Palm ξ)) = tau := rfl
  rw [u,v] at s
  exact ⟨by rw [← t]; change ms (fun ξ => TypeT ξ) = _; rw [s]; ring,e.symm⟩

/-- **(6.3)**, with h = σ(T, with i), s = σ(T, without i) and s = σ(M), h ≥ a. -/
theorem six_three (hn : ¬ Ergodic (zsh 1) nu) :
    1-BE 2 nu = ms Ge+ms (fun θ => TypeT θ ∧ Ck θ 2) ∧
    ms (fun θ => TypeT θ ∧ Ck θ 2)+ms Me = 1-2*bal ∧
    ms (TypeA false) ≤ ms (fun θ => TypeT θ ∧ Ck θ 2) ∧ ms Me ≤ tau := by
  classical
  have st := steps hn
  have b : 1-BE 2 nu = ms fun θ => Ck θ 2 := by
    rw [BE_two.2,ms_sig mg_I (Φ := fun η => if Ck η 2 then (1:ℝ) else 0) fun _ _ => rfl]; rfl
  have fr : ∀ᵐ ω ∂nu, Ck (Palm (Kp ω)) 2 → ¬ TypeP (Palm (Kp ω)) → TypeT (Palm (Kp ω)) := by
    filter_upwards [kp_good,theorem_a hn] with ω g a c p
    have := MX.prob g.palm.1
    have L : Locked (Palm (Kp ω)) := by
      by_contra L
      exact free_no_ev g.palm L (by omega) ((ev_iff g.palm.2 2).2 c)
    have L := locked_iff.1 L
    have a : Arrow (Palm (Palm (Kp ω))) (Palm (Kp ω)) := a 1
    rcases a with a | a | a | a
    · exact absurd L (a.2.elim (fun h => h.1) fun h => h.1)
    · exact absurd a.2 p
    · exact a.2
    · exact a.2.resolve_left p
  refine ⟨?_,?_,?_,?_⟩
  · rw [b,ms_split _ mg_P]
    congr 1
    · rw [← ms_palm mg_G]
      exact ms_congr (st.mono fun ω h => by have := h.1; tauto)
    · refine ms_congr ?_
      filter_upwards [fr] with ω h
      have : TypeT (Palm (Kp ω)) → ¬ TypeP (Palm (Kp ω)) := fun t p => p.2.1 t.2.1
      tauto
  · rw [← (ms_types hn).2]
    change _ = ms fun θ => TypeT θ
    rw [ms_split (fun θ => TypeT θ) mg_I,← ms_palm mg_M]
    exact congrArg _ (ms_congr (st.mono fun ω h => h.2.1.symm))
  · rw [← ms_palm (mg_A false)]
    exact ms_mono (st.mono fun ω h => h.2.2.1)
  · rw [← (mass_T hn).2]
    exact ms_mono (.of_forall fun ω h => h.1)

lemma ge_le (hn : ¬ Ergodic (zsh 1) nu) : ms Ge ≤ ms (TypeA false) := by
  have a : ms (fun θ => TypeT θ ∧ ¬ Nx θ) = ms (TypeA false) := by
    have s := ms_split (fun θ => TypeT θ) mg_N
    have m := mass_T hn
    have t : ms (fun θ => TypeT θ) = 1-2*bal := (ms_types hn).2
    have x : ms (fun θ => TypeT θ ∧ (TypeT θ ∧ Nx θ)) = tau := by
      rw [← m.2]; exact ms_congr (.of_forall fun ω => by tauto)
    have y : ms (fun θ => TypeT θ ∧ ¬ (TypeT θ ∧ Nx θ)) = ms fun θ => TypeT θ ∧ ¬ Nx θ :=
      ms_congr (.of_forall fun ω => by tauto)
    rw [t,x,y] at s
    linarith [m.1]
  rw [← a]; exact ms_mono (.of_forall fun ω h => h.1)

/-- **Theorem 10(a)**, the first bound. -/
theorem ten_a_one (hn : ¬ Ergodic (zsh 1) nu) : 2*beta 2 nu ≤ 1-ms (TypeA false)-ms Ge := by
  rw [beta_two]; linarith [(six_three hn).1,(six_three hn).2.2.1]

/-- **Theorem 10(b).** -/
theorem ten_b (hn : ¬ Ergodic (zsh 1) nu) : bal-ms Ge/2 ≤ beta 2 nu ∧ beta 2 nu ≤ bal+tau/2 ∧
    0.746*bal ≤ beta 2 nu := by
  obtain ⟨a,b,c,d⟩ := six_three hn
  have e := ge_le hn
  have f := (A_mass hn).2
  rw [← ms_A] at f
  have := ms_nonneg Me
  have := ms_nonneg Ge
  have := Dk.bal_nonneg
  rw [beta_two]
  refine ⟨?_,?_,?_⟩ <;> linarith

#print axioms ten_a_one
#print axioms ten_b
end Kol.Eb
