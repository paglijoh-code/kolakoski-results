import RuleOri
import EbMass

/-! rule-modulo-eight, Proposition 5: the masses of the laws with the eigenvalues i and e^(2πi/8). -/
namespace Kol.Ru
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Eb Set MeasureTheory Filter Topology
open Kol.OM (cpl cpl_cpl Dz_cpl)
variable {ξ η θ : Law}

lemma ck_down (h : Ck η 3) : Ck η 2 := by
  obtain ⟨a,ma,e⟩ := h
  exact ⟨fun y => red (m := 2) (q := 3) (by omega) (a y),(measurable_of_countable _).comp ma,
    e.mono fun y b => by dsimp only; rw [b,map_add,map_one]⟩

/-! ### The eigenvalue e^(2πi/8) is a measurable property -/

noncomputable def dT (n H : ℕ) (η : Law) : ℝ := 1-(∫⁻ x, ENNReal.ofReal (Dn 3 n H x) ∂η).toReal
lemma measurable_dT (n H : ℕ) : Measurable (dT n H) :=
  measurable_const.sub (Measure.measurable_lintegral (measurable_Dn 3 n H).ennreal_ofReal).ennreal_toReal
noncomputable def ut (η : Law) : ℝ := limsup (fun n => limsup (fun H => dT n H η) atTop) atTop
lemma measurable_ut : Measurable ut := .limsup fun n => .limsup fun H => measurable_dT n H

lemma ut_eq (h : η ∈ MX) [IsFiniteMeasure η] : ut η = beta 3 η := by
  have a : ∀ n, limsup (fun H => dT n H η) atTop = ps 3 n η := fun n => by
    refine ((ps_lim h 3 n).congr' ?_).limsup_eq
    filter_upwards [eventually_ge_atTop n] with H k
    rw [phi_eq h 3 k,dT,integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => Dn_nonneg 3 n H x)
      (measurable_Dn 3 n H).aestronglyMeasurable]
  unfold ut
  simp only [a]
  exact (Eb.theorem_one_a h (by omega)).limsup_eq

lemma beta_three (η : Law) [IsFiniteMeasure η] : beta 3 η = BE 2 η/4+BE 3 η/2 := by
  simp only [beta,show Finset.Icc 2 3 = {2,3} by decide]
  rw [Finset.sum_pair (by decide)]; norm_num; ring

lemma BE_zero [IsFiniteMeasure η] {j : ℕ} (a : ∀ᵐ ω ∂η, Ev (Palm (cK η ω)) (om j)) : BE j η = 0 :=
  (measureReal_eq_zero_iff (measure_ne_top _ _)).2
    (measure_eq_zero_iff_ae_notMem.2 (a.mono fun _ e => not_not.2 e))

lemma BE_one [IsProbabilityMeasure η] {j : ℕ} (a : ∀ᵐ ω ∂η, ¬ Ev (Palm (cK η ω)) (om j)) :
    BE j η = 1 := by
  have : η {ω | ¬ Ev (Palm (cK η ω)) (om j)} = 1 := by
    rw [measure_congr (t := univ) (eventuallyEqSet_univ.2 a),measure_univ]
  rw [BE,measureReal_def,this]; rfl

lemma mg_eight : Mg fun θ => Ck θ 3 := by
  refine ⟨{θ | ut (FG.ext θ) = 0},(measurable_ut.comp measurable_ext) (measurableSet_singleton 0),
    fun θ g => ?_⟩
  have m := ext_mem g.1
  have := MX.prob m
  have := MX.prob g.1
  change _ ↔ ut (FG.ext θ) = 0
  rw [ut_eq m,beta_three]
  have c := comp_ext g
  constructor
  · intro h
    rw [BE_zero (c.mono fun ω e => by rw [e]; exact (ev_iff g.2 2).2 (ck_down h)),
      BE_zero (c.mono fun ω e => by rw [e]; exact (ev_iff g.2 3).2 h)]
    norm_num
  · intro h
    by_contra n
    rw [BE_one (j := 3) (c.mono fun ω e => by rw [e]; exact fun x => n ((ev_iff g.2 3).1 x))] at h
    have : 0 ≤ BE 2 (FG.ext θ) := measureReal_nonneg
    linarith

/-! ### Step (ii) -/

def hf (x : ZMod (2^3)) : ZMod (2^2) := ((x.val/2 : ℕ) : ZMod (2^2))
lemma hf_step : ∀ (x : ZMod (2^3)) (b : Bool), hf (x+(sg b+3)) = hf x+vq b := by decide
lemma dbl_vq : ∀ (x : ZMod (2^2)) (b : Bool), dbl (x+vq b) = dbl x+(sg b+3) := by decide

/-- **Step (ii)** of the proof of Proposition 5. -/
theorem two_eight {W : (ℤ → Bool) → ZMod (2^3)} (mW : Measurable W)
    (h : ∀ᵐ x ∂η, W (zsh 1 x) = W x+sg (x 0)) : Wq η ↔ Ck η 3 := by
  constructor
  · rintro ⟨a,ma,e⟩
    refine ⟨fun y => 3*(dbl (a y)-W y),meas2 (fun p q => 3*(dbl p-q)) ma mW,?_⟩
    filter_upwards [h,e] with y u v
    rw [u,v,dbl_vq]
    have n : (9 : ZMod (2^3)) = 1 := by decide
    linear_combination n
  · rintro ⟨a,ma,e⟩
    refine ⟨fun y => hf (W y+3*a y),meas2 (fun p q => hf (p+3*q)) mW ma,?_⟩
    filter_upwards [h,e] with y u v
    rw [u,v,← hf_step]
    congr 1; ring

/-- Theorem 1(c) in the additive form, for the balanced components. -/
theorem bal_eight (hn : ¬ Ergodic (zsh 1) nu) : ∀ᵐ ω ∂nu, ¬ Locked (Palm (Kp ω)) →
    (Wq (Kp ω) ↔ Ck (Kp ω) 3) := by
  filter_upwards [kp_iter (p := fun η => ¬ Locked η → Rule η) (rule_ae hn) 1,kp_good] with ω h g f
  obtain ⟨W,mW,e⟩ := Rule.lift g (h f)
  exact two_eight mW e

/-! ### The masses -/

lemma ms_or {Q R R' : Law → Prop} (h : ∀ᵐ ω ∂nu, Q (Palm (Kp ω)) → R (Palm (Kp ω)) ∨ R' (Palm (Kp ω))) :
    ms Q ≤ ms R+ms R' :=
  (ms_mono (R := fun θ => R θ ∨ R' θ) h).trans (measureReal_union_le _ _)

lemma mg_palm {Q : Law → Prop} (h : Mg Q) : Mg fun ξ => Q (Palm ξ) := by
  obtain ⟨S,m,a⟩ := h
  exact ⟨Palm ⁻¹' S,measurable_Palm m,fun θ g => a _ g.palm⟩

/-- p, a, g and u of Section 6. -/
noncomputable def pm : ℝ := ms fun θ => TypeP θ ∧ Ev θ (om 2)
noncomputable def am : ℝ := ms fun θ => TypeP θ ∧ Ev θ (om 3)
noncomputable def gm : ℝ := ms fun θ => TypeT θ ∧ Ev θ (om 3)
noncomputable def um : ℝ := ms fun θ => TypeT θ ∧ ¬ Ev θ (om 2)

lemma ev_palm : ∀ᵐ ω ∂nu, ∀ j, Ev (Palm (Kp ω)) (om j) ↔ Ck (Palm (Kp ω)) j := by
  filter_upwards [kp_good] with ω g j
  have := MX.prob g.palm.1
  exact ev_iff g.palm.2 j

lemma pm_eq : pm = ms fun θ => TypeP θ ∧ Ck θ 2 := ms_congr (ev_palm.mono fun _ h => by rw [h])
lemma am_eq : am = ms fun θ => TypeP θ ∧ Ck θ 3 := ms_congr (ev_palm.mono fun _ h => by rw [h])
lemma gm_eq : gm = ms fun θ => TypeT θ ∧ Ck θ 3 := ms_congr (ev_palm.mono fun _ h => by rw [h])
lemma um_eq : um = ms fun θ => TypeT θ ∧ ¬ Ck θ 2 := ms_congr (ev_palm.mono fun _ h => by rw [h])

/-- The masses of a chain of two or three rows. -/
theorem chain (hn : ¬ Ergodic (zsh 1) nu) : ∀ᵐ ω ∂nu,
    (TypeP (Palm (Kp ω)) ∧ Ck (Palm (Kp ω)) 2 → (TypeT (Palm (Palm (Kp ω))) ∧ Ck (Palm (Palm (Kp ω))) 3) ∨
      (TypeT (Palm (Palm (Kp ω))) ∧ TypeT (Palm (Palm (Palm (Kp ω)))))) ∧
    (TypeT (Palm (Palm (Kp ω))) ∧ Ck (Palm (Palm (Kp ω))) 3 → (TypeP (Palm (Kp ω)) ∧ Ck (Palm (Kp ω)) 2) ∨
      ((TypeT (Palm (Palm (Kp ω))) ∧ TypeT (Palm (Palm (Palm (Kp ω))))) ∧ Ck (Palm (Palm (Kp ω))) 2) ∨
      (TypeT (Palm (Kp ω)) ∧ TypeT (Palm (Palm (Kp ω))))) ∧
    (TypeT (Palm (Kp ω)) ∧ ¬ Ck (Palm (Kp ω)) 2 → TypeT (Palm (Palm (Kp ω)))) ∧
    (Ck (Palm (Kp ω)) 3 → TypeP (Palm (Kp ω)) ∨ TypeT (Palm (Kp ω))) := by
  filter_upwards [kp_good,FL.theorem_a hn,steps hn,kp_iter (p := fun η => ¬ Locked (Palm η) →
    (Wq η ↔ Ck η 3)) (bal_eight hn) 2] with ω g0 ar st be
  have g := g0.palm
  have g2 := g.palm
  have a1 : Arrow (Palm (Palm (Kp ω))) (Palm (Kp ω)) := ar 1
  have a2 : Arrow (Palm (Palm (Palm (Kp ω)))) (Palm (Palm (Kp ω))) := ar 2
  have be : ¬ Locked (Palm (Palm (Palm (Kp ω)))) → (Wq (Palm (Palm (Kp ω))) ↔ Ck (Palm (Palm (Kp ω))) 3) := be
  have cl : Locked (Palm (Palm (Kp ω))) → (Ck (Palm (Kp ω)) 2 ↔ Wq (Palm (Palm (Kp ω)))) := class_i g
  have fr : Ck (Palm (Kp ω)) 3 → Locked (Palm (Kp ω)) := lock_of_ck (by omega)
  have dn : Ck (Palm (Palm (Kp ω))) 3 → Ck (Palm (Palm (Kp ω))) 2 := ck_down
  generalize Palm (Kp ω) = ξ at *
  generalize Palm ξ = l at *
  generalize Palm l = m at *
  rw [locked_iff] at be cl fr
  unfold Ge Me at st
  have k1 : TypeT l → Cob l neg := fun h => h.1
  have k2 : TypeT l → TypeT m ∨ ¬ Cob m neg := fun t => by
    rcases a2 with ⟨-,b⟩ | ⟨-,b⟩ | ⟨b,-⟩ | ⟨b,-⟩
    · exact absurd t.1 (b.elim (fun h => h.1) fun h => h.1)
    · exact absurd t.2.1 b.2.1
    · exact .inr b.1
    · exact .inl b
  have k3 : TypeT l → TypeP ξ ∨ TypeT ξ := fun t => by
    rcases a1 with ⟨b,-⟩ | ⟨-,b⟩ | ⟨-,b⟩ | ⟨-,b⟩
    · exact absurd t.2.1 b.2.1
    · exact .inl b
    · exact .inr b
    · exact b
  have k4 : Cob ξ neg → TypeP ξ ∨ TypeT ξ := fun t => by
    rcases a1 with ⟨-,b⟩ | ⟨-,b⟩ | ⟨-,b⟩ | ⟨-,b⟩
    · exact absurd t (b.elim (fun h => h.1) fun h => h.1)
    · exact .inl b
    · exact .inr b
    · exact b
  refine ⟨fun ⟨p,c⟩ => ?_,fun ⟨t,c⟩ => ?_,fun h => (st.2.1.1 h).1.1,fun c => k4 (fr c)⟩
  · have w := st.1.1 ⟨p,c⟩
    exact (k2 w.1.1).elim (fun a => .inr ⟨w.1.1,a⟩) fun n => .inl ⟨w.1.1,(be n).1 w.2⟩
  · rcases k2 t with a | n
    · exact .inr (.inl ⟨⟨t,a⟩,dn c⟩)
    · have c2 := (cl (k1 t)).2 ((be n).2 c)
      exact (k3 t).elim (fun p => .inl ⟨p,c2⟩) fun a => .inr (.inr ⟨a,t⟩)

/-- **Proposition 5.** -/
theorem prop_five (hn : ¬ Ergodic (zsh 1) nu) :
    (2*beta 2 nu = 2*bal-pm+um ∧ 0 ≤ um ∧ um ≤ tau) ∧
    (1+beta 2 nu-2*beta 3 nu = gm+am ∧ 0 ≤ am ∧ am ≤ pm ∧ -tau ≤ gm-pm ∧ gm-pm ≤ 2*tau-um) ∧
    (tau = 0 → pm = 2*(bal-beta 2 nu) ∧ 1+beta 2 nu-2*beta 3 nu = pm+am ∧
      1/2+5/2*beta 2 nu-2*bal ≤ beta 3 nu ∧ beta 3 nu ≤ 1/2+3/2*beta 2 nu-bal) := by
  have := MX.prob nu_mem
  have ch := chain hn
  have be : ∀ j, Mg (fun θ => Ck θ j) → 1-BE j nu = ms fun θ => Ck θ j := fun j m => by
    have e : BE j nu = ms fun θ => ¬ Ck θ j :=
      ms_congr (Q := fun θ => ¬ Ev θ (om j)) (ev_palm.mono fun _ h => by rw [h])
    have s := ms_split (fun _ => True) m
    have o : ms (fun _ => True) = 1 := by
      change nu.real {_ω | True} = 1
      rw [show {_ω : ℤ → Bool | True} = univ from rfl,probReal_univ]
    simp only [true_and] at s
    linarith
  have mT2 : Mg fun ξ => TypeT ξ ∧ TypeT (Palm ξ) := mg_T.and (mg_palm mg_T)
  have t0 : ms (fun ξ => TypeT ξ ∧ TypeT (Palm ξ)) = tau := rfl
  have t1 : ms (fun ξ => TypeT (Palm ξ) ∧ TypeT (Palm (Palm ξ))) = tau := ms_palm mT2
  have pos : ∀ Q, 0 ≤ ms Q := ms_nonneg
  have two : 1-BE 2 nu = pm+(1-2*bal-um) := by
    have s := ms_split (fun θ => Ck θ 2) mg_P
    have x : ms (fun θ => Ck θ 2 ∧ TypeP θ) = pm := by
      rw [pm_eq]; exact ms_congr (.of_forall fun ω => and_comm)
    have y : ms (fun θ => Ck θ 2 ∧ ¬ TypeP θ) = ms fun θ => TypeT θ ∧ Ck θ 2 := ms_congr (by
      filter_upwards [ch,FL.theorem_a hn] with ω h ar
      have a1 : Arrow (Palm (Palm (Kp ω))) (Palm (Kp ω)) := ar 1
      have fr : Ck (Palm (Kp ω)) 2 → Cob (Palm (Kp ω)) neg := fun h => locked_iff.1 (lock_of_ck (by omega) h)
      constructor
      · rintro ⟨c,p⟩
        rcases a1 with ⟨-,b⟩ | ⟨-,b⟩ | ⟨-,b⟩ | ⟨-,b⟩
        · exact absurd (fr c) (b.elim (fun h => h.1) fun h => h.1)
        · exact absurd b p
        · exact ⟨b,c⟩
        · exact ⟨b.resolve_left p,c⟩
      · exact fun h => ⟨h.2,fun p => p.2.1 h.1.2.1⟩)
    have z := ms_split (fun θ => TypeT θ) mg_I
    rw [(ms_types hn).2,← um_eq] at z
    rw [be 2 mg_I,s,x,y]; linarith
  have three : 1-BE 3 nu = gm+am := by
    have s := ms_split (fun θ => Ck θ 3) mg_P
    have x : ms (fun θ => Ck θ 3 ∧ TypeP θ) = am := by
      rw [am_eq]; exact ms_congr (.of_forall fun ω => and_comm)
    have y : ms (fun θ => Ck θ 3 ∧ ¬ TypeP θ) = gm := by
      rw [gm_eq]
      exact ms_congr (ch.mono fun ω h =>
        ⟨fun a => ⟨(h.2.2.2 a.1).resolve_left a.2,a.1⟩,fun h => ⟨h.2,fun p => p.2.1 h.1.2.1⟩⟩)
    rw [be 3 mg_eight,s,x,y]; ring
  have u1 : um ≤ tau := by
    rw [um_eq,← t0]; exact ms_mono (ch.mono fun ω h a => ⟨a.1,h.2.2.1 a⟩)
  have a1 : am ≤ pm := by
    rw [am_eq,pm_eq]; exact ms_mono (.of_forall fun ω h => ⟨h.1,ck_down h.2⟩)
  have gs : ms (fun ξ => TypeT (Palm ξ) ∧ Ck (Palm ξ) 3) = gm := by
    rw [gm_eq]; exact ms_palm (mg_T.and mg_eight)
  have g1 : pm ≤ gm+tau := by
    rw [← gs,← t1,pm_eq]; exact ms_or (ch.mono fun ω h => h.1)
  have g2 : gm ≤ pm+((tau-um)+tau) := by
    have s := ms_split (fun ξ => TypeT ξ ∧ TypeT (Palm ξ)) mg_I
    have x : ms (fun ξ => (TypeT ξ ∧ TypeT (Palm ξ)) ∧ ¬ Ck ξ 2) = um := by
      rw [um_eq]; exact ms_congr (ch.mono fun ω h => ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,h.2.2.1 a⟩,a.2⟩⟩)
    have y := ms_palm (mT2.and mg_I)
    have e : tau-um = ms fun ξ => (TypeT (Palm ξ) ∧ TypeT (Palm (Palm ξ))) ∧ Ck (Palm ξ) 2 := by
      rw [y]; linarith
    rw [e,← gs,pm_eq,← t0]
    exact (ms_or (R' := fun ξ => ((TypeT (Palm ξ) ∧ TypeT (Palm (Palm ξ))) ∧ Ck (Palm ξ) 2) ∨
      (TypeT ξ ∧ TypeT (Palm ξ))) (ch.mono fun ω h => h.2.1)).trans
      (add_le_add_right (ms_or (.of_forall fun ω h => h)) _)
  have b2 := beta_two nu
  have b3 := beta_three nu
  have u0 : 0 ≤ um := pos _
  have a0 : 0 ≤ am := pos _
  refine ⟨⟨by linarith,u0,u1⟩,⟨by linarith,a0,a1,by linarith,by linarith⟩,fun t => ?_⟩
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

#print axioms two_eight
#print axioms prop_five
end Kol.Ru
