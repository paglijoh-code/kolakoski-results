import SrCell

/-! short-returns, Proposition 6: A_{n+1} − A_n = ε_n is the conditional entropy of the letter x₀,
given the ergodic component and the type and position of site 0 in the n-cell of Δx; ε_n decreases
to 𝔟 (times log 2, since the logarithms are natural), and A_n/n → 𝔟 log 2. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool} {η : Law}

/-- The type and the position of site 0 in its n-cell. -/
def FF (n : ℕ) (x : ℤ → Bool) : List Bool × ℤ := (kz n x,tl n x)
/-- The letter at site 0. -/
def l1 (x : ℤ → Bool) : Bool := x 0

/-- ε_n = H(x₀ | Ξ, F_n(Δx)), the mean over the components of the conditional entropy. -/
noncomputable def eps (n : ℕ) : ℝ := ∫ ω, Hc (Kp ω) l1 (fun x => FF n (DD x)) ∂nu

lemma fm_l1 : Fm l1 := ⟨Set.toFinite _,fun b => meas_at0 b⟩
lemma fm_addr (n : ℕ) : Fm (addr n) := ⟨Set.toFinite _,fun z => measurableSet_addr n z⟩
lemma fm_gd (n : ℕ) : Fm fun x : ℤ → Bool => (DD x 0,addr n (DD x)) := by
  refine Fm.pair ⟨Set.toFinite _,fun b => measurable_DD (meas_at0 b)⟩
    ⟨Set.toFinite _,fun z => measurable_DD (measurableSet_addr n z)⟩

lemma shift_two (hη : η ∈ MX) (n : ℕ) (T : Set Bool) (u : Fin n → Fin 3) :
    η.real {x | x 0 ∈ T ∧ dig x = 1 ∧ addr n (DD x) = u} =
      η.real {x | x 0 ∈ T ∧ dig x = 2 ∧ addr n (DD x) = u} := by
  have m : MeasurableSet {x : ℤ → Bool | x 0 ∈ T ∧ dig x = 2 ∧ addr n (DD x) = u} :=
    ((measurable_pi_apply (0:ℤ)) (T.toFinite.measurableSet)).inter
      ((measurable_dig (measurableSet_singleton 2)).inter (measurable_DD (measurableSet_addr n u)))
  rw [← (mp_zsh hη 1).measureReal_preimage m.nullMeasurableSet]
  refine measureReal_congr ?_
  filter_upwards [ae_Xs hη] with x hx
  have nt : ¬ (x (-1) = x 0 ∧ x 0 = x 1) := noTri_of_mem_Xs hx (-1)
  have z0 : zsh 1 x 0 = x 1 := rfl
  have z1 : zsh 1 x (-1) = x 0 := rfl
  have d2 : dig (zsh 1 x) = 2 ↔ x 0 = x 1 := by
    unfold dig; rw [z0,z1]; split_ifs <;> simp_all
  have d1 : dig x = 1 ↔ x 0 = x 1 := by
    unfold dig; split_ifs with a b
    · exact ⟨fun h => absurd h (by decide),fun h => absurd ⟨a,h⟩ nt⟩
    · simp [b]
    · simp [b]
  change (x 0 ∈ T ∧ dig x = 1 ∧ addr n (DD x) = u) ↔
    (zsh 1 x 0 ∈ T ∧ dig (zsh 1 x) = 2 ∧ addr n (DD (zsh 1 x)) = u)
  rw [d1,d2,z0]
  by_cases e : x 0 = x 1
  · have a : x (-1) ≠ x 0 := fun h => nt ⟨h,e⟩
    have h : DD (zsh 1 x) = DD x := by
      rw [DD,DD,hd,hd,st,st,z0,z1,ite_eq_left e,ite_eq_right a,zsh_zsh]; rfl
    rw [h,e]
  · simp [e]

lemma pair_iff {α β γ : Type*} {a a' : α} {b b' : β} {c c' : γ} (h : b = b' ↔ c = c') :
    (a,b) = (a',b') ↔ (a,c) = (a',c') := by
  rw [Prod.mk_inj,Prod.mk_inj,h]

lemma lt_cases (d : Fin 3) : d = 0 ∨ d = 1 ∨ d = 2 := by fin_cases d <;> simp

lemma mass_two (hη : η ∈ MX) (n : ℕ) (T : Set Bool) (hx : x ∈ Xs) :
    η.real {y | y 0 ∈ T ∧ (DD y 0,addr n (DD y)) = (DD x 0,addr n (DD x))} =
      (if dig x = 0 then 1 else 2)*η.real {y | y 0 ∈ T ∧ addr (n+1) y = addr (n+1) x} := by
  have := MX.prob hη
  let D (d : Fin 3) : Set (ℤ → Bool) := {y | y 0 ∈ T ∧ dig y = d ∧ addr n (DD y) = addr n (DD x)}
  have m (d : Fin 3) : MeasurableSet (D d) :=
    ((measurable_pi_apply (0:ℤ)) (T.toFinite.measurableSet)).inter
      ((measurable_dig (measurableSet_singleton d)).inter (measurable_DD (measurableSet_addr n _)))
  have r : {y | y 0 ∈ T ∧ addr (n+1) y = addr (n+1) x} = D (dig x) := by
    ext y; simp only [D,Set.mem_ofPred_eq,TZ.addr_succ,Fin.cons_inj]
  have s : D 1 ∩ D 2 = ∅ := by
    ext y; simp only [D,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
    rintro ⟨⟨-,a,-⟩,-,b,-⟩; rw [a] at b; exact absurd b (by decide)
  have e := shift_two hη n T (addr n (DD x))
  change η.real (D 1) = η.real (D 2) at e
  rw [r]
  have g : ∀ y ∈ Xs, DD y 0 = Dk.lt (dig y) := fun y hy => (dig_spec hy).2
  rcases lt_cases (dig x) with h | h | h
  · rw [ite_eq_left h,one_mul,h]
    refine measureReal_congr ?_
    filter_upwards [ae_Xs hη] with y hy
    change (y 0 ∈ T ∧ (DD y 0,addr n (DD y)) = (DD x 0,addr n (DD x))) ↔
      (y 0 ∈ T ∧ dig y = 0 ∧ addr n (DD y) = addr n (DD x))
    rw [Prod.mk_inj,g y hy,g x hx,h]
    rcases lt_cases (dig y) with k | k | k <;> rw [k] <;> simp [Dk.lt]
  all_goals
    have q : η.real {y | y 0 ∈ T ∧ (DD y 0,addr n (DD y)) = (DD x 0,addr n (DD x))} =
        η.real (D 1 ∪ D 2) := by
      refine measureReal_congr ?_
      filter_upwards [ae_Xs hη] with y hy
      change (y 0 ∈ T ∧ (DD y 0,addr n (DD y)) = (DD x 0,addr n (DD x))) ↔
        ((y 0 ∈ T ∧ dig y = 1 ∧ addr n (DD y) = addr n (DD x)) ∨
          (y 0 ∈ T ∧ dig y = 2 ∧ addr n (DD y) = addr n (DD x)))
      rw [Prod.mk_inj,g y hy,g x hx,h]
      rcases lt_cases (dig y) with k | k | k <;> rw [k] <;> simp [Dk.lt]
    rw [q,measureReal_union (Set.disjoint_iff_inter_eq_empty.2 s) (m 2),h,e]
    norm_num
    ring

/-- The address to depth n+1 and the type and position in the cell of Δx tell the same about x₀. -/
theorem Hc_addr (hη : η ∈ MX) (n : ℕ) :
    Hc η l1 (fun x => FF n (DD x)) = Hc η l1 (addr (n+1)) := by
  have h : Hc η l1 (fun x => FF n (DD x)) = Hc η l1 (fun x => (DD x 0,addr n (DD x))) := by
    have k : ∀ x ∈ Xs, ∀ y ∈ Xs, FF n (DD y) = FF n (DD x) ↔
        (DD y 0,addr n (DD y)) = (DD x 0,addr n (DD x)) := fun x hx y hy => by
      unfold FF; rw [Prod.mk_inj,Prod.mk_inj]
      exact (addr_iff_key n (DD_mem_Xs hy) (DD_mem_Xs hx)).symm
    refine Hc_congr (ae_Xs hη) (fun x hx y hy => ?_) k
    exact pair_iff (k x hx y hy)
  rw [h]
  refine integral_congr_ae ?_
  filter_upwards [ae_Xs hη] with x hx
  have a := mass_two hη n {x 0} hx
  have b := mass_two hη n univ hx
  have a1 : ms η (fun y => (l1 y,(DD y 0,addr n (DD y)))) x =
      η.real {y | y 0 ∈ ({x 0} : Set Bool) ∧ (DD y 0,addr n (DD y)) = (DD x 0,addr n (DD x))} := by
    unfold ms; congr 1; ext y; exact Prod.mk_inj
  have a2 : ms η (fun y => (l1 y,addr (n+1) y)) x =
      η.real {y | y 0 ∈ ({x 0} : Set Bool) ∧ addr (n+1) y = addr (n+1) x} := by
    unfold ms; congr 1; ext y; exact Prod.mk_inj
  have b1 : ms η (fun y => (DD y 0,addr n (DD y))) x =
      η.real {y | y 0 ∈ (univ : Set Bool) ∧ (DD y 0,addr n (DD y)) = (DD x 0,addr n (DD x))} := by
    unfold ms; congr 1; ext y; exact (and_iff_right (mem_univ _)).symm
  have b2 : ms η (addr (n+1)) x = η.real {y | y 0 ∈ (univ : Set Bool) ∧ addr (n+1) y = addr (n+1) x} := by
    unfold ms; congr 1; ext y; exact (and_iff_right (mem_univ _)).symm
  rw [a1,b1,a2,b2,a,b,mul_div_mul_left _ _ (by split_ifs <;> norm_num)]

lemma ls_mean {ω : ℤ → Bool} (s : ∀ᵐ x ∂Kp ω, Kp x = Kp ω) (n : ℕ) :
    ∫ x, ls n x ∂Kp ω = Hc (Kp ω) l1 (addr (n+1)) := by
  refine integral_congr_ae ?_
  filter_upwards [s] with x h
  rw [ls,h]
  have : (at0 (x 0) ∩ Ac (n+1) x) = {y | (l1 y,addr (n+1) y) = (l1 x,addr (n+1) x)} := by
    ext y; exact Prod.mk_inj.symm
  rw [sh,this]; rfl

theorem eps_eq (n : ℕ) : eps n = ∫ x, ls n x ∂nu := by
  rw [int_comp (ls_int n)]
  refine integral_congr_ae ?_
  filter_upwards [kp_good,kp_self] with ω g s
  rw [Hc_addr g.1,ls_mean s]

theorem eps_anti : Antitone eps := by
  refine antitone_nat_of_succ_le fun n => ?_
  have i (n : ℕ) : Integrable (fun ω => ∫ x, ls n x ∂Kp ω) nu := by
    have hm : MeasurableSpace.invariants (zsh 1) ≤ MeasurableSpace.pi := MeasurableSpace.invariants_le _
    exact integrable_condExp.congr (condExp_ae_eq_integral_condExpKernel hm (ls_int n))
  rw [eps_eq,eps_eq,int_comp (ls_int _),int_comp (ls_int _)]
  refine integral_mono_ae (i _) (i _) ?_
  filter_upwards [kp_good,kp_self] with ω g s
  have := MX.prob g.1
  rw [ls_mean s,ls_mean s]
  have h := Hc_mono (μ := Kp ω) fm_l1 (fm_addr (n+1)) (fm_addr (n+1+1))
  have k : ∀ x y : ℤ → Bool, (addr (n+1) y,addr (n+1+1) y) = (addr (n+1) x,addr (n+1+1) x) ↔
      addr (n+1+1) y = addr (n+1+1) x := fun x y =>
    ⟨fun h => (Prod.mk_inj.1 h).2,fun h => Prod.mk_inj.2 ⟨addr_mono (by omega) h,h⟩⟩
  rwa [Hc_congr (c' := l1) (d' := addr (n+1+1)) (ae_Xs g.1)
    (fun x _ y _ => pair_iff (k x y))
    (fun x _ y _ => k x y)] at h

theorem eps_tendsto : Tendsto eps atTop (𝓝 (bal*Real.log 2)) := by
  obtain ⟨G,hG,b⟩ := ls_dom
  have h := tendsto_integral_of_dominated_convergence (μ := nu) (F := ls) (f := l0) G
    (fun n => (measurable_ls n).aestronglyMeasurable) hG
    (fun n => b.mono fun x h => h n) ls_tendsto
  have e : ∫ x, l0 x ∂nu = bal*Real.log 2 := by
    change ∫ x, (1-ub (Kp x))*Real.log 2 ∂nu = _
    rw [integral_mul_const]
    have := ex_sub (Nice.con 1) nice_ub
    change ∫ x, (1-ub (Kp x)) ∂nu = _ at this
    rw [this,ex_con,ex_ub]; ring
  rw [e] at h
  exact h.congr fun n => (eps_eq n).symm

lemma An_nonneg (n : ℕ) : 0 ≤ An n := integral_nonneg_of_ae (ph_nonneg n)

lemma An_zero : An 0 ≤ Real.log 2 := by
  have hm : MeasurableSpace.invariants (zsh 1) ≤ MeasurableSpace.pi := MeasurableSpace.invariants_le _
  have i : Integrable (fun ω => ∫ x, ph 0 x ∂Kp ω) nu :=
    integrable_condExp.congr (condExp_ae_eq_integral_condExpKernel hm (ph_int 0))
  rw [An,int_comp (ph_int 0)]
  have : ∫ _ω : ℤ → Bool, Real.log 2 ∂nu = Real.log 2 := by simp
  rw [← this]
  refine integral_mono_ae i (integrable_const _) ?_
  filter_upwards [kp_good,kp_self] with ω g s
  have := MX.prob g.1
  have h := gibbs (μ := Kp ω) fm_l1 (q := fun _ => 1/2) (fun _ => by norm_num) (S := Finset.univ)
    (fun _ => Finset.mem_univ _) (by simp) (.of_forall fun _ => by norm_num)
  have e : ∫ x, ph 0 x ∂Kp ω = ∫ x, -Real.log (ms (Kp ω) l1 x) ∂Kp ω := by
    refine integral_congr_ae ?_
    filter_upwards [s] with x a
    rw [ph,a,fq_zero g.1]; rfl
  change ∫ x, ph 0 x ∂Kp ω ≤ _
  rw [e]; simpa using h

/-- **Proposition 6.** -/
theorem proposition_six : (∀ n, An (n+1)-An n = eps n) ∧ 0 ≤ An 0 ∧ An 0 ≤ Real.log 2 ∧
    Antitone eps ∧ Tendsto eps atTop (𝓝 (bal*Real.log 2)) ∧
    Tendsto (fun n : ℕ => An n/n) atTop (𝓝 (bal*Real.log 2)) := by
  have s (n : ℕ) : An (n+1)-An n = eps n := by rw [An_step,eps_eq]; ring
  refine ⟨s,An_nonneg 0,An_zero,eps_anti,eps_tendsto,?_⟩
  have t (n : ℕ) : An n = An 0+∑ i ∈ Finset.range n, eps i := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,← s n]; linarith
  have c := eps_tendsto.cesaro
  have d := tendsto_const_div_atTop_nhds_zero_nat (An 0)
  have := d.add c
  rw [zero_add] at this
  refine this.congr fun n => ?_
  rw [t n,add_div,div_eq_inv_mul (∑ i ∈ Finset.range n, eps i)]

end Kol.Sr
#print axioms Kol.Sr.proposition_six
