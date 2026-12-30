import RuleGrp

/-! rule-modulo-eight, Remark 1 and Proposition 2. -/
namespace Kol.Ru
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Eb Set MeasureTheory Filter Topology
open Kol.OM (cpl cpl_cpl Dz_cpl)
open Kol.DZ.Ray (palm_cpl)
variable {ξ η θ : Law}

lemma arrow_P (g : Gd ξ) (c : Clean (Palm ξ)) (t : TypeP (Palm ξ)) :
    TypeA false ξ ∨ TypeA true ξ := by
  rcases arrow_of_clean g c with a | a | a | a
  · exact a.2
  · exact absurd t.1 a.1.1
  · exact absurd t.1 a.1.1
  · exact absurd a.1.2.1 t.2.1

/-- The lifts of a law η of type P: a(y) is the first letter in the lift of type A1. -/
structure Letter (η : Law) (a : (ℤ → Bool) → Bool) : Prop where
  meas : Measurable a
  step : ∀ᵐ y ∂η, a (zsh 1 y) = !a y
  one : ∃ ξ, Gd ξ ∧ Palm ξ = η ∧ TypeA false ξ
  two : ∃ ξ, Gd ξ ∧ Palm ξ = η ∧ TypeA true ξ
  all : ∀ ξ, Gd ξ → Palm ξ = η → (TypeA false ξ ∧ ∀ᵐ x ∂mB ξ, x 0 = a (Dz x)) ∨
    (TypeA true ξ ∧ ∀ᵐ x ∂mB ξ, x 0 = !a (Dz x))
  cob : Cob η (psi a false)

theorem letter (g : Gd η) (c : Clean η) (t : TypeP η) : ∃ a, Letter η a := by
  have key : ∀ ξ, Gd ξ → Palm ξ = η → TypeA false ξ ∨ TypeA true ξ := fun ξ h e =>
    arrow_P h (e ▸ c) (e ▸ t)
  have fl : ∀ ξ i, Gd ξ → Palm ξ = η → TypeA i ξ → ∃ ζ, Gd ζ ∧ Palm ζ = η ∧ TypeA (!i) ζ :=
    fun ξ i h e a => ⟨_,h.cpl,by rw [palm_cpl h.1,e],by rw [cpl_neg]; exact a.1,
      by rw [cpl_chi,Bool.not_not]; exact a.2.1,by rw [cpl_chi,Bool.not_not]; exact a.2.2⟩
  obtain ⟨ξ0,m0,e0,p0⟩ := exists_ergodic_lift g.1 g.2
  have both : (∃ ξ, Gd ξ ∧ Palm ξ = η ∧ TypeA false ξ) ∧ ∃ ξ, Gd ξ ∧ Palm ξ = η ∧ TypeA true ξ := by
    rcases key ξ0 ⟨m0,e0⟩ p0 with a | a
    · exact ⟨⟨ξ0,⟨m0,e0⟩,p0,a⟩,fl ξ0 false ⟨m0,e0⟩ p0 a⟩
    · exact ⟨fl ξ0 true ⟨m0,e0⟩ p0 a,⟨ξ0,⟨m0,e0⟩,p0,a⟩⟩
  obtain ⟨⟨ξ1,g1,p1,t1⟩,two⟩ := both
  have L := locked_iff.2 t.1
  obtain ⟨a,ma,ha,sa⟩ := lock_letter g1.1 g1.2 (p1 ▸ L)
  rw [p1] at sa
  have b1 := (one_b g1.1 ma ha).2
  rw [p1] at b1
  refine ⟨a,ma,sa,⟨ξ1,g1,p1,t1⟩,two,fun ξ h e => ?_,(b1 false).1 t1.2.1⟩
  obtain ⟨q,mq,hq,sq⟩ := lock_letter h.1 h.2 (e ▸ L)
  rw [e] at sq
  have b := (one_b h.1 mq hq).2
  rw [e] at b
  obtain ⟨d,hd⟩ := inv_const g.2 (g := fun y => q y ^^ a y) (meas_xor mq ma) (by
    filter_upwards [sq,sa] with y u v
    rw [u,v]; cases q y <;> cases a y <;> rfl)
  have tr : ∀ {p : (ℤ → Bool) → Prop}, MeasurableSet {y | p y} → (∀ᵐ y ∂η, p y) →
      ∀ᵐ x ∂mB ξ, p (Dz x) := fun hp u => (palm_ae hp).1 (e.symm ▸ u)
  cases d
  · have qa : ∀ᵐ y ∂η, q y = a y := hd.mono fun y u => by
      revert u; cases q y <;> cases a y <;> simp
    left
    have cf : Cob ξ (chi false) := (b false).2 (((b1 false).1 t1.2.1).ae
      (qa.mono fun y u => by unfold psi; rw [u]))
    refine ⟨(key ξ h e).resolve_right fun x => x.2.2 cf,?_⟩
    filter_upwards [hq,tr (measurableSet_eq_fun mq ma) qa] with x u v
    rw [u,v]
  · have qa : ∀ᵐ y ∂η, q y = !a y := hd.mono fun y u => by
      revert u; cases q y <;> cases a y <;> simp
    right
    have cf : ¬ Cob ξ (chi false) := fun x => t1.2.2 ((b1 true).2 (((b false).1 x).ae
      (qa.mono fun y u => by unfold psi; rw [u]; cases a y <;> rfl)))
    refine ⟨(key ξ h e).resolve_left fun x => cf x.2.1,?_⟩
    filter_upwards [hq,tr (measurableSet_eq_fun mq (meas_not ma)) qa] with x u v
    rw [u,v]

lemma quarter : ∀ g a : Bool, (if (!a) = true then 0 else 1)+(if (!a ^^ g) = true then 2 else 0) =
    (if a = true then 0 else 1)+(if g = true then 2 else 0)+(1 : ZMod (2^2)) := by decide

lemma high : ∀ x : ZMod (2^2), decide (2 ≤ (x+1).val) = (decide (x.val%2 = 1) ^^ decide (2 ≤ x.val)) ∧
    decide ((x+1).val%2 = 1) = !decide (x.val%2 = 1) := by decide

/-- **Proposition 2**, for one law of type P. -/
theorem orientation (g : Gd η) (t : TypeP η) {a a' : (ℤ → Bool) → Bool} (h : Letter η a)
    (h' : Letter (η.map cpl) a') :
    ((∀ᵐ y ∂η, a' (cpl y) = a y) ∧ Ck η 2) ∨ ((∀ᵐ y ∂η, a' (cpl y) = !a y) ∧ ¬ Ck η 2) := by
  have m : Measurable cpl := measurable_cpl'
  have mp : Measurable (psi a' false) :=
    meas_and (measurable_chi _) ((measurable_of_countable (· == false)).comp h'.meas)
  have c2 : Cob η fun y => psi a' false (cpl y) := (cob_cpl mp).1 h'.cob
  have s2 : ∀ᵐ y ∂η, a' (cpl (zsh 1 y)) = !a' (cpl y) := ae_of_ae_map m.aemeasurable h'.step
  have xs := h.cob.add c2
  obtain ⟨d,hd⟩ := inv_const g.2 (g := fun y => a' (cpl y) ^^ a y) (meas_xor (h'.meas.comp m) h.meas)
    (by filter_upwards [s2,h.step] with y u v
        rw [u,v]; cases a' (cpl y) <;> cases a y <;> rfl)
  cases d
  · have e : ∀ᵐ y ∂η, a' (cpl y) = a y := hd.mono fun y u => by
      revert u; cases a' (cpl y) <;> cases a y <;> simp
    refine .inl ⟨e,?_⟩
    obtain ⟨f,mf,hf⟩ := xs.ae (ψ := fun y => !a y) (e.mono fun y u => by
      unfold psi; rw [u]; unfold chi OM.cpl; cases y 0 <;> cases a y <;> rfl)
    refine ⟨fun y => (if a y = true then 0 else 1)+(if f y = true then 2 else 0),
      (measurable_of_countable fun z : Bool × Bool => (if z.1 = true then (0 : ZMod (2^2)) else 1)+
        (if z.2 = true then 2 else 0)).comp (h.meas.prodMk mf),?_⟩
    filter_upwards [hf,h.step] with y u v
    rw [u,v]; exact quarter _ _
  · have e : ∀ᵐ y ∂η, a' (cpl y) = !a y := hd.mono fun y u => by
      revert u; cases a' (cpl y) <;> cases a y <;> simp
    refine .inr ⟨e,fun ⟨A,mA,hA⟩ => ?_⟩
    have ca := xs.ae (ψ := fun y => chi (a y) y) (e.mono fun y u => by
      unfold psi; rw [u]; unfold chi OM.cpl; cases y 0 <;> cases a y <;> rfl)
    let o : (ℤ → Bool) → Bool := fun y => decide ((A y).val%2 = 1)
    have mo : Measurable o :=
      (measurable_of_countable fun x : ZMod (2^2) => decide (x.val%2 = 1)).comp mA
    have co : Cob η o := ⟨fun y => decide (2 ≤ (A y).val),
      (measurable_of_countable fun x : ZMod (2^2) => decide (2 ≤ x.val)).comp mA,by
        filter_upwards [hA] with y u
        rw [u]; exact (high _).1⟩
    obtain ⟨d,hd⟩ := inv_const g.2 (g := fun y => o y ^^ a y) (meas_xor mo h.meas) (by
      filter_upwards [hA,h.step] with y u v
      have : o (zsh 1 y) = !o y := by
        change decide ((A (zsh 1 y)).val%2 = 1) = _
        rw [u]; exact (high _).2
      rw [this,v]; cases o y <;> cases a y <;> rfl)
    have x := ca.add co
    cases d
    · exact t.2.1 (x.ae (hd.mono fun y u => by
        revert u; unfold chi; cases o y <;> cases a y <;> cases y 0 <;> simp))
    · exact t.2.2 (x.ae (hd.mono fun y u => by
        revert u; unfold chi; cases o y <;> cases a y <;> cases y 0 <;> simp))

/-- **Proposition 2.** If ν is not ergodic, then for almost every component η of type P exactly one
of the two lifts has type A1, with first letter a(Δx), say; and with a′ for Cη, either a′(Cy) = a(y)
almost everywhere and η has the eigenvalue i, or a′(Cy) = 3 - a(y) almost everywhere and it has
not. -/
theorem prop_two (hn : ¬ Ergodic (zsh 1) nu) : ∀ᵐ ω ∂nu, TypeP (Kp ω) →
    ∃ a a', Letter (Kp ω) a ∧ Letter ((Kp ω).map cpl) a' ∧
      (((∀ᵐ y ∂Kp ω, a' (cpl y) = a y) ∧ Ev (Kp ω) (om 2)) ∨
        ((∀ᵐ y ∂Kp ω, a' (cpl y) = !a y) ∧ ¬ Ev (Kp ω) (om 2))) := by
  filter_upwards [FL.lemma_three hn,kp_good] with ω c g t
  have := MX.prob g.1
  have t' : TypeP ((Kp ω).map cpl) :=
    ⟨cpl_neg.2 t.1,fun x => t.2.2 (cpl_chi _ |>.1 x),fun x => t.2.1 (cpl_chi _ |>.1 x)⟩
  obtain ⟨a,ha⟩ := letter g c t
  obtain ⟨a',ha'⟩ := letter g.cpl (clean_cpl c) t'
  refine ⟨a,a',ha,ha',?_⟩
  rw [ev_iff g.2]
  exact orientation g t ha ha'

/-! ### Remark 1 -/

lemma om_two : om 2 = Complex.I := by
  unfold om
  rw [show 2*(Real.pi:ℂ)*Complex.I/2^2 = (Real.pi:ℂ)/2*Complex.I by ring]
  exact Complex.exp_pi_div_two_mul_I

lemma nu_free (he : Ergodic (zsh 1) nu) : ¬ Locked nu := by
  have := (lemma1_3 nu_mem he).1 nu_cpl
  rwa [Palm_nu] at this

/-- If ν is ergodic, it has type 0. -/
lemma nu_zero (he : Ergodic (zsh 1) nu) : Type0 nu := by
  have f : ¬ Cob nu neg := fun h => nu_free he (locked_iff.2 h)
  have a := one_a_neg nu_mem he (by rwa [Palm_nu])
  rw [Palm_nu] at a
  exact ⟨f,fun h => f (a.2 (.inl h)),fun h => f (a.2 (.inr h))⟩

lemma om_eight : om 3^8 = 1 := by
  rw [om,← Complex.exp_nat_mul,show ((8:ℕ):ℂ)*(2*Real.pi*Complex.I/2^3) = 2*Real.pi*Complex.I by
    push_cast; ring,Complex.exp_two_pi_mul_I]

lemma om_four : om 3^4 = -1 := by
  rw [om,← Complex.exp_nat_mul,show ((4:ℕ):ℂ)*(2*Real.pi*Complex.I/2^3) = Real.pi*Complex.I by
    push_cast; ring,Complex.exp_pi_mul_I]

/-- The sign (-1)^y₀. -/
noncomputable def sgc (b : Bool) : ℂ := if b then 1 else -1

lemma sgc_sq (b : Bool) : sgc b*sgc b = 1 := by cases b <;> simp [sgc]

open Classical in
lemma meas_eq {f : (ℤ → Bool) → ℂ} (hf : Measurable f) (z : ℂ) :
    Measurable fun y => decide (f y = z) := by
  refine measurable_to_bool ?_
  convert hf (measurableSet_singleton z) using 1
  ext y; simp

open Classical in
/-- If G(Sy) = ±G(y) with the sign given by φ, and G ≠ 0, then φ is a coboundary. -/
lemma cob_sign (g : Gd η) {G : (ℤ → Bool) → ℂ} (mG : Measurable G) (nG : ∀ᵐ y ∂η, G y ≠ 0)
    {φ : (ℤ → Bool) → Bool} (e : ∀ᵐ y ∂η, G (zsh 1 y) = -sgc (φ y)*G y) : Cob η φ := by
  have := MX.prob g.1
  obtain ⟨k,hk⟩ := g.2.ae_eq_const_of_ae_eq_comp₀ (g := fun y => G y*G y)
    (mG.mul mG).nullMeasurable (e.mono fun y a => by
      change G (zsh 1 y)*G (zsh 1 y) = _
      rw [a]; linear_combination (G y*G y)*sgc_sq (φ y))
  obtain ⟨y0,h0,n0⟩ := (hk.and nG).exists
  have h0 : G y0*G y0 = k := h0
  generalize G y0 = z at h0 n0
  have nz : -z ≠ z := fun h => n0 (by linear_combination (-1/2:ℂ)*h)
  refine ⟨fun y => decide (G y = z),meas_eq mG z,?_⟩
  filter_upwards [e,hk] with y a b
  have b : G y*G y = k := b
  have b : (G y-z)*(G y+z) = 0 := by linear_combination b-h0
  rw [a]
  rcases mul_eq_zero.1 b with b | b
  · have b : G y = z := by linear_combination b
    rw [b]; cases φ y <;> simp [sgc,nz]
  · have b : G y = -z := by linear_combination b
    rw [b]; cases φ y <;> simp [sgc,nz]

open Classical in
/-- A free law with G(S²y) = (-1)^(y₀-y₁)G(y), |G| = 1, has type A1 or A2. -/
theorem no_sign (g : Gd η) (f : ¬ Cob η neg) {G : (ℤ → Bool) → ℂ} (mG : Measurable G)
    (nG : ∀ᵐ y ∂η, G y ≠ 0) (e : ∀ᵐ y ∂η, G (zsh 2 y) = sgc (y 0)*sgc (y 1)*G y) :
    Cob η (chi false) ∨ Cob η (chi true) := by
  have ms : Measurable fun y : ℤ → Bool => sgc (y 0) := (measurable_of_countable sgc).comp (meas_at 0)
  have n1 : ∀ᵐ y ∂η, G (zsh 1 y) ≠ 0 := (mp_zsh g.1 1).quasiMeasurePreserving.ae nG
  let r : (ℤ → Bool) → ℂ := fun y => sgc (y 0)*G (zsh 1 y)/G y
  have mr : Measurable r := (ms.mul (mG.comp (measurable_zsh 1))).div mG
  have hr : ∀ᵐ y ∂η, r y ≠ 0 ∧ r (zsh 1 y) = (r y)⁻¹ := by
    filter_upwards [e,nG,n1] with y a b c
    have s0 := sgc_sq (y 0)
    have s1 := sgc_sq (y 1)
    have z0 : sgc (y 0) ≠ 0 := fun h => by rw [h] at s0; simp at s0
    refine ⟨div_ne_zero (mul_ne_zero z0 c) b,?_⟩
    change sgc (y 1)*G (zsh 1 (zsh 1 y))/G (zsh 1 y) = (sgc (y 0)*G (zsh 1 y)/G y)⁻¹
    rw [one_one,a]
    field_simp
    linear_combination (sgc (y 0)^2)*s1+s0
  have := MX.prob g.1
  obtain ⟨k,hk⟩ := g.2.ae_eq_const_of_ae_eq_comp₀ (g := fun y => r y+(r y)⁻¹)
    (mr.add mr.inv).nullMeasurable (hr.mono fun y a => by
      change r (zsh 1 y)+(r (zsh 1 y))⁻¹ = _
      rw [a.2,inv_inv,add_comm])
  obtain ⟨y0,h0,n0,-⟩ := (hk.and hr).exists
  have h0 : r y0+(r y0)⁻¹ = k := h0
  generalize r y0 = z at h0 n0
  have two : ∀ᵐ y ∂η, (r y-z)*(r y-z⁻¹) = 0 := by
    filter_upwards [hk,hr] with y a b
    have a : r y+(r y)⁻¹ = k := a
    have i := mul_inv_cancel₀ b.1
    have j := mul_inv_cancel₀ n0
    linear_combination (r y)*(a-h0)-i+j
  by_cases q : z = z⁻¹
  · have zz : z*z = 1 := by nth_rewrite 2 [q]; exact mul_inv_cancel₀ n0
    have rz : ∀ᵐ y ∂η, G (zsh 1 y) = z*sgc (y 0)*G y := by
      filter_upwards [two,nG] with y a b
      rw [← q] at a
      have a : r y = z := sub_eq_zero.1 (mul_self_eq_zero.1 a)
      have a : sgc (y 0)*G (zsh 1 y)/G y = z := a
      rw [div_eq_iff b] at a
      linear_combination sgc (y 0)*a-G (zsh 1 y)*sgc_sq (y 0)
    have zz : (z-1)*(z+1) = 0 := by linear_combination zz
    rcases mul_eq_zero.1 zz with h | h
    · have h : z = 1 := by linear_combination h
      subst h
      exact .inl (cob_sign g mG nG (rz.mono fun y a => by
        rw [a]; unfold chi; cases y 0 <;> simp [sgc]))
    · have h : z = -1 := by linear_combination h
      subst h
      exact .inr (cob_sign g mG nG (rz.mono fun y a => by
        rw [a]; unfold chi; cases y 0 <;> simp [sgc]))
  · refine absurd ⟨fun y => decide (r y = z),meas_eq mr z,?_⟩ f
    filter_upwards [two,hr] with y a b
    rw [b.2]
    rcases mul_eq_zero.1 a with a | a
    · have a : r y = z := sub_eq_zero.1 a
      simp [a,neg,Ne.symm q]
    · have a : r y = z⁻¹ := sub_eq_zero.1 a
      simp [a,neg,Ne.symm q]

/-- **Remark 1.** If ν is ergodic, then for 1 ≤ k ≤ 7 no measurable G with |G| = 1 satisfies
G(S²y) = ζ^(k(y₀-y₁))G(y), ζ = e^(2πi/8). So a set of positive measure of points y with such a
function on their component would show that ν is not ergodic. -/
theorem remark_one (he : Ergodic (zsh 1) nu) {k : ℕ} (k1 : 1 ≤ k) (k7 : k ≤ 7) :
    ¬ ∃ G : (ℤ → Bool) → ℂ, Measurable G ∧ (∀ᵐ y ∂nu, ‖G y‖ = 1) ∧
      ∀ᵐ y ∂nu, G (zsh 2 y) = (om 3^k)^((val (y 0) : ℤ)-(val (y 1) : ℤ))*G y := by
  rintro ⟨G,mG,nG,e⟩
  have z := nu_zero he
  obtain ⟨m,hm⟩ : ∃ m : ℕ, (om 3^k)^m = -1 := by
    have o1 := om_eight
    have o4 := om_four
    have q : ∀ a : ℕ, a%8 = 4 → om 3^a = -1 := fun a h => by
      rw [show a = 8*(a/8)+4 by omega,pow_add,pow_mul,o1,o4]; simp
    simp only [← pow_mul]
    interval_cases k
    · exact ⟨4,q _ rfl⟩
    · exact ⟨2,q _ rfl⟩
    · exact ⟨4,q _ rfl⟩
    · exact ⟨1,q _ rfl⟩
    · exact ⟨4,q _ rfl⟩
    · exact ⟨2,q _ rfl⟩
    · exact ⟨4,q _ rfl⟩
  have n : ∀ᵐ y ∂nu, G y^m ≠ 0 := nG.mono fun y a => pow_ne_zero _ fun b => by
    rw [b] at a; simp at a
  refine (no_sign ⟨nu_mem,he⟩ z.1 (mG.pow_const m) n ?_).elim z.2.1 z.2.2
  filter_upwards [e] with y a
  rw [a,mul_pow,← zpow_natCast,← zpow_mul,mul_comm _ (m:ℤ),zpow_mul,zpow_natCast,hm]
  cases y 0 <;> cases y 1 <;> simp [sgc,val]

#print axioms prop_two
#print axioms remark_one

end Kol.Ru
