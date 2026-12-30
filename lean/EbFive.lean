import EbFour

/-! equal-types-phases, Lemma 5: transfers modulo 2^j and the eigenvalue e^{2πi/2^j} of the derived law. -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
variable {x : ℤ → Bool} {η ξ : Law} {q j : ℕ}

/-- ω is an eigenvalue of the shift on (X,θ): there is a measurable f, not almost everywhere 0, with
f(Sy) = ω f(y) almost everywhere. (For an ergodic law |f| is then constant, so f is square integrable.) -/
def Ev (θ : Law) (ω : ℂ) : Prop :=
  ∃ f : (ℤ → Bool) → ℂ, Measurable f ∧ ¬ (∀ᵐ y ∂θ, f y = 0) ∧ ∀ᵐ y ∂θ, f (zsh 1 y) = ω*f y

/-- The number e^{2πi/2^j}. -/
noncomputable def om (j : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I/2^j)

/-- A clock modulo 2^j: a measurable function that grows by 1 under the shift. -/
def Ck (θ : Law) (j : ℕ) : Prop :=
  ∃ a : (ℤ → Bool) → ZMod (2^j), Measurable a ∧ ∀ᵐ y ∂θ, a (zsh 1 y) = a y+1

lemma om_eq (j : ℕ) : om j = ZMod.stdAddChar (1 : ZMod (2^j)) := by
  have := ZMod.stdAddChar_coe (N := 2^j) 1
  rw [Int.cast_one] at this
  rw [this,om]; push_cast; rw [mul_one]

/-- The eigenvalue e^{2πi/2^j} is the same as a clock modulo 2^j. -/
theorem ev_iff (he : Ergodic (zsh 1) η) [IsProbabilityMeasure η] (j : ℕ) : Ev η (om j) ↔ Ck η j := by
  classical
  let χ : AddChar (ZMod (2^j)) ℂ := ZMod.stdAddChar
  have hχ : ∀ a, χ a ≠ 0 := fun a => (χ.val_isUnit a).ne_zero
  constructor
  · rintro ⟨f,mf,nz,e⟩
    have r : om j^(2^j) = 1 := by
      rw [om_eq,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]
    obtain ⟨c,hc⟩ := he.ae_eq_const_of_ae_eq_comp₀ (g := fun y => f y^(2^j)) (mf.pow_const _).nullMeasurable (by
      filter_upwards [e] with y a
      change f (zsh 1 y)^_ = f y^_
      rw [a,mul_pow,r,one_mul])
    have c0 : c ≠ 0 := fun z => nz (by
      filter_upwards [hc] with y a
      have a : f y^(2^j) = c := a
      rw [z] at a; exact pow_eq_zero_iff (by positivity) |>.1 a)
    obtain ⟨y0,hy⟩ := hc.exists
    have hy : f y0^(2^j) = c := hy
    have d0 : f y0 ≠ 0 := fun z => c0 (by rw [← hy,z,zero_pow (by positivity)])
    have rt : ∀ᵐ y ∂η, ∃ a, f y = f y0*χ a := by
      filter_upwards [hc] with y a
      have a : f y^(2^j) = c := a
      have u : (f y/f y0)^(2^j) = 1 := by rw [div_pow,a,hy,div_self c0]
      have p : IsPrimitiveRoot (om j) (2^j) := by
        have := Complex.isPrimitiveRoot_exp (2^j) (by positivity)
        rw [om]; push_cast at this; exact this
      obtain ⟨i,_,hi⟩ := p.eq_pow_of_pow_eq_one u
      refine ⟨(i : ZMod (2^j)),?_⟩
      rw [show (i : ZMod (2^j)) = i • (1 : ZMod (2^j)) by rw [nsmul_eq_mul,mul_one],AddChar.map_nsmul_eq_pow]
      change f y = f y0*(ZMod.stdAddChar (1 : ZMod (2^j)))^i
      rw [← om_eq,hi,mul_div_cancel₀ _ d0]
    let G : ℂ → ZMod (2^j) := fun z => ∑ a, if z = f y0*χ a then a else 0
    have hG : ∀ a, G (f y0*χ a) = a := fun a => by
      change ∑ b, (if f y0*χ a = f y0*χ b then b else 0) = a
      rw [Finset.sum_eq_single a (fun b _ h => ite_eq_right fun k =>
        h (ZMod.injective_stdAddChar (mul_left_cancel₀ d0 k)).symm) fun h => absurd (Finset.mem_univ _) h]
      exact ite_eq_left rfl
    have mG : Measurable G := Finset.measurable_fun_sum _ fun a _ =>
      Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
    refine ⟨fun y => G (f y),mG.comp mf,?_⟩
    filter_upwards [e,rt] with y a ⟨b,hb⟩
    have : f (zsh 1 y) = f y0*χ (b+1) := by
      rw [a,hb,AddChar.map_add_eq_mul,om_eq]; ring
    change G (f (zsh 1 y)) = G (f y)+1
    rw [this,hb,hG,hG]
  · rintro ⟨a,ma,e⟩
    refine ⟨fun y => χ (a y),(Measurable.of_discrete (f := χ)).comp ma,fun z => ?_,?_⟩
    · obtain ⟨y,hy⟩ := z.exists
      exact hχ _ hy
    · filter_upwards [e] with y h
      rw [h,AddChar.map_add_eq_mul,om_eq]; exact mul_comm _ _

lemma m_eq {A B : (ℤ → Bool) → ZMod (2^j)} (hA : Measurable A) (hB : Measurable B) :
    MeasurableSet {x | A x = B x} := Kol.Od.meas_eq hA hB

lemma add1 {A : (ℤ → Bool) → ZMod (2^j)} (hA : Measurable A) : Measurable fun x => A x+1 :=
  (Measurable.of_discrete (f := fun a : ZMod (2^j) => a+1)).comp hA

/-- From the start of a run to the start of the next run a transfer grows by 1. -/
lemma step_run (hξ : ξ ∈ MX) {h : (ℤ → Bool) → ZMod (2^j)}
    (e : ∀ᵐ x ∂ξ, h (zsh 1 x) = h x+rr j x) : ∀ᵐ x ∂mB ξ, h (fr x) = h x+1 := by
  refine (base_ae hξ).2 ?_
  filter_upwards [ae_all_zsh hξ e,ae_Xs hξ] with x a hx hB
  have b0 := a 0
  have b1 := a 1
  rw [zsh_zero] at b0
  rw [zsh_zsh] at b1
  have n := noTri_of_mem_Xs hx 0
  rw [zero_add] at n
  rw [fr_eq]
  by_cases c : x 0 = x 1
  · have d : x 1 ≠ x 2 := fun e => n ⟨c,e⟩
    rw [ite_eq_left c]
    have r0 : rr j x = 0 := ite_eq_right (not_not.2 c)
    have r1 : rr j (zsh 1 x) = 1 := ite_eq_left d
    rw [r1,b0,r0,add_zero] at b1
    exact b1
  · have r0 : rr j x = 1 := ite_eq_left c
    rw [ite_eq_right c,b0,r0]

/-- A clock of the derived law gives a transfer. -/
theorem tf_of_ck (hξ : ξ ∈ MX) (h : Ck (Palm ξ) j) : Tf ξ j := by
  obtain ⟨a,ma,e⟩ := h
  let G : (ℤ → Bool) → ZMod (2^j) := fun x => a (Dz x)
  have mG : Measurable G := ma.comp measurable_Dz
  have h0 : ∀ᵐ x ∂mB ξ, G (fr x) = G x+1 := by
    filter_upwards [(palm_ae (m_eq (ma.comp (measurable_zsh 1)) (add1 ma))).1 e,ae_Q hξ] with x a' b
    change a (Dz (fr x)) = _
    rw [(fr_spec b).2]; exact a'
  have h := (base_ae hξ).1 h0
  refine ⟨fun x => if x (-1) = x 0 then G (zsh (-1) x) else G x,
    Measurable.ite (Kol.Od.meas_eq (measurable_pi_apply (-1)) (measurable_pi_apply 0))
      (mG.comp (measurable_zsh _)) mG,?_⟩
  filter_upwards [h,(mp_zsh hξ (-1)).quasiMeasurePreserving.ae h,ae_Xs hξ] with x a b hx
  have hN := noTri_of_mem_Xs hx
  have n1 := hN (-1)
  have n2 := hN (-2)
  norm_num at n1 n2
  change (if x 0 = x 1 then G (zsh (-1) (zsh 1 x)) else G (zsh 1 x)) = (if x (-1) = x 0 then G (zsh (-1) x) else G x)+rr j x
  have z : zsh (-1) (zsh 1 x) = x := by rw [zsh_zsh]; exact zsh_zero _
  by_cases h1 : x 0 = x 1
  · have h2 : ¬ x (-1) = x 0 := fun h => n1 h h1
    rw [ite_eq_left h1,ite_eq_right h2,z,rr,ite_eq_right (not_not.2 h1),add_zero]
  · rw [ite_eq_right h1,rr,ite_eq_left h1]
    by_cases h2 : x (-1) = x 0
    · rw [ite_eq_left h2]
      have o : zsh (-1) x 0 = zsh (-1) x 1 := h2
      have c := b (mem_Bs_iff.2 fun h => n2 h h2)
      rw [fr_eq,ite_eq_left o,zsh_zsh] at c
      exact c
    · rw [ite_eq_right h2]
      have c := a (mem_Bs_iff.2 h2)
      rwa [fr_eq,ite_eq_right h1] at c

lemma lock_of (h : ∃ g : (ℤ → Bool) → Bool, Measurable g ∧ ∀ᵐ y ∂η, g (zsh 1 y) = !g y) : Locked η := by
  obtain ⟨g,mg,e⟩ := h
  refine locked_iff.2 ⟨g,mg,?_⟩
  filter_upwards [e] with y a
  rw [a]; cases g y <;> rfl

/-- A clock modulo 2^j, j ≥ 1, is a lock. -/
lemma lock_of_ck (hj : 1 ≤ j) (h : Ck η j) : Locked η := by
  obtain ⟨a,ma,e⟩ := h
  refine lock_of ⟨fun y => decide (red (m := 1) hj (a y) = 0),
    (Measurable.of_discrete (f := fun a => decide (red (m := 1) hj a = 0))).comp ma,?_⟩
  filter_upwards [e] with y b
  rw [b,map_add,map_one]
  have : ∀ c : ZMod (2^1), decide (c+1 = 0) = !decide (c = 0) := by decide
  exact this _

/-- A transfer modulo 2^j, j ≥ 2, forces the derived law to be locked. -/
theorem locked_of_tf (k : Gd ξ) (hj : 2 ≤ j) (t : Tf ξ j) : Locked (Palm ξ) := by
  by_contra L
  obtain ⟨h,mh,e⟩ := t
  have s := (half k.1 k.2 L (m_eq (mh.comp measurable_fr) (add1 mh))).1 (step_run k.1 e)
  let G : Bool → (ℤ → Bool) → ZMod (2^j) := fun c y => h (lf c y)
  have mG : ∀ c, Measurable (G c) := fun c => mh.comp (measurable_lf c)
  have s' : ∀ᵐ y ∂Palm ξ, ∀ c, G (!c) (zsh 1 y) = G c y+1 := by
    filter_upwards [s,ae_Xs k.palm.1] with y a hy c
    have : h (fr (lf c y)) = h (lf c y)+1 := a c
    rwa [fr_lf hy] at this
  let D : (ℤ → Bool) → ZMod (2^j) := fun y => G false y-G true y
  have mD : Measurable D := (mG false).sub (mG true)
  have hD : ∀ᵐ y ∂Palm ξ, D (zsh 1 y) = -D y := by
    filter_upwards [s'] with y a
    change G false (zsh 1 y)-G true (zsh 1 y) = -(G false y-G true y)
    rw [show G false (zsh 1 y) = G true y+1 from a true,show G true (zsh 1 y) = G false y+1 from a false]
    ring
  have := MX.prob k.palm.1
  obtain ⟨y0,-⟩ := hD.exists
  -- some value d of D is taken with positive probability
  obtain ⟨d,hd⟩ : ∃ d, ∀ᵐ y ∂Palm ξ, D y = d ∨ D y = -d := by
    have inv : ∀ d : ZMod (2^j), ∃ c, ∀ᵐ y ∂Palm ξ, decide (D y = d ∨ D y = -d) = c := fun d =>
      inv_const k.palm.2 ((Measurable.of_discrete (f := fun a => decide (a = d ∨ a = -d))).comp mD) (by
        filter_upwards [hD] with y a
        rw [a]
        refine decide_eq_decide.2 ?_
        rw [neg_inj,neg_eq_iff_eq_neg,or_comm])
    by_contra N
    rw [not_exists] at N
    have : ∀ᵐ y ∂Palm ξ, ∀ d, ¬ (D y = d ∨ D y = -d) := ae_all_iff.2 fun d => by
      obtain ⟨c,hc⟩ := inv d
      cases c
      · filter_upwards [hc] with y a using of_decide_eq_false a
      · exact absurd (hc.mono fun y a => of_decide_eq_true a) (N d)
    obtain ⟨y,hy⟩ := this.exists
    exact hy _ (Or.inl rfl)
  by_cases dd : d = -d
  · -- the difference is constant, and G true alone is a lock
    have dp : red (m := 1) (by omega) d = 0 := by
      have h2 : d+d = 0 := by nth_rw 1 [dd]; exact neg_add_cancel d
      rw [red_eq,ZMod.natCast_eq_zero_iff]
      have : ((d.val+d.val:ℕ) : ZMod (2^j)) = 0 := by rw [Nat.cast_add,ZMod.natCast_zmod_val,h2]
      rw [ZMod.natCast_eq_zero_iff] at this
      have : 2^2 ∣ d.val+d.val := (pow_dvd_pow 2 hj).trans this
      omega
    refine L (lock_of ⟨fun y => decide (red (m := 1) (by omega : 1 ≤ j) (G true y) = 0),
      (Measurable.of_discrete (f := fun a => decide (red (m := 1) (by omega : 1 ≤ j) a = 0))).comp (mG true),?_⟩)
    filter_upwards [s',hd] with y a b
    have b' : D y = d := b.elim id fun h => h.trans dd.symm
    have c : G true (zsh 1 y) = G true y+d+1 := by
      rw [show G true (zsh 1 y) = G false y+1 from a false,← b']
      change _ = G true y+(G false y-G true y)+1; ring
    rw [c,map_add,map_add,dp,add_zero,map_one]
    have : ∀ c : ZMod (2^1), decide (c+1 = 0) = !decide (c = 0) := by decide
    exact this _
  · refine L (lock_of ⟨fun y => decide (D y = d),(Measurable.of_discrete (f := fun a => decide (a = d))).comp mD,?_⟩)
    filter_upwards [hD,hd] with y a b
    rw [a]
    rcases b with b | b
    · rw [b,decide_eq_true rfl,decide_eq_false fun h => dd h.symm]; rfl
    · rw [b,neg_neg,decide_eq_true rfl,decide_eq_false fun h => dd h.symm]; rfl

/-- **Lemma 5.** For j ≥ 2 an ergodic law has a transfer modulo 2^j if and only if the derived law has a
clock modulo 2^j, that is, the eigenvalue e^{2πi/2^j}. -/
theorem tf_iff (k : Gd ξ) (hj : 2 ≤ j) : Tf ξ j ↔ Ck (Palm ξ) j := by
  refine ⟨fun t => ?_,tf_of_ck k.1⟩
  obtain ⟨q,mq,q1,q2⟩ := lock_letter k.1 k.2 (locked_of_tf k hj t)
  obtain ⟨h,mh,e⟩ := t
  have mS : ∀ {F : (ℤ → Bool) → ZMod (2^j)}, Measurable F → Measurable fun y => F (lf (q y) y) := fun hF =>
    hF.comp (measurable_sec mq)
  refine ⟨fun y => h (lf (q y) y),mS mh,?_⟩
  have p : ∀ᵐ y ∂Palm ξ, h (fr (lf (q y) y)) = h (lf (q y) y)+1 := by
    refine (palm_ae (m_eq (mS (mh.comp measurable_fr)) (add1 (mS mh)))).2 ?_
    filter_upwards [step_run k.1 e,q1,ae_Q k.1] with x a b c
    rwa [← b,lf_Dz c]
  filter_upwards [p,q2,ae_Xs k.palm.1] with y a b hy
  rw [b,← fr_lf hy]; exact a

theorem lemma_five (k : Gd ξ) (hj : 2 ≤ j) : Tf ξ j ↔ Ev (Palm ξ) (om j) := by
  have := MX.prob k.palm.1
  rw [tf_iff k hj,ev_iff k.palm.2]

/-- A free law has none of the eigenvalues e^{2πi/2^j}, j ≥ 1. -/
theorem free_no_ev (k : Gd η) (L : ¬ Locked η) (hj : 1 ≤ j) : ¬ Ev η (om j) := fun h => by
  have := MX.prob k.1
  exact L (lock_of_ck hj ((ev_iff k.2 j).1 h))

#print axioms lemma_five
#print axioms free_no_ev
end Kol.Eb
