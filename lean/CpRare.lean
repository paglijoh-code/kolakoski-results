import CpVar

/-! two-copies, Section 4, Step 1 and Lemma C: pairs of copies at an odd distance. -/
namespace Kol.Cp
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
variable {c c' : (ℤ → Bool) → List Bool} {x y : ℤ → Bool}

lemma rc_iff : Rc c x ↔ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ c (zsh n x) = c x :=
  Nat.frequently_atTop_iff_infinite.symm.trans frequently_atTop

/-- The mean of the signs of the later copies converges at x. -/
def Gs (c : (ℤ → Bool) → List Bool) : Set (ℤ → Bool) :=
  {x | Rc c x ∧ ∃ L, Tendsto (fun K => ms pI c K x) atTop (𝓝 L)}

/-- The share of the copies at an even distance minus the share of those at an odd distance. -/
noncomputable def dl (c : (ℤ → Bool) → List Bool) : (ℤ → Bool) → ℝ :=
  (Gs c).indicator fun x => limsup (fun K => ms pI c K x) atTop

lemma dl_eq (r : Rc c x) {L : ℝ} (h : Tendsto (fun K => ms pI c K x) atTop (𝓝 L)) : dl c x = L := by
  rw [dl,Set.indicator_of_mem (show x ∈ Gs c from ⟨r,L,h⟩)]
  exact h.limsup_eq
lemma dl_out (h : x ∉ Gs c) : dl c x = 0 := Set.indicator_of_notMem h _

lemma mul_le_1 {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a| * |b| ≤ 1 := by
  nlinarith [abs_nonneg a,abs_nonneg b]

lemma dl_abs (c : (ℤ → Bool) → List Bool) (x : ℤ → Bool) : |dl c x| ≤ 1 := by
  by_cases h : x ∈ Gs c
  · obtain ⟨L,a⟩ := h.2
    rw [dl_eq h.1 a]
    exact le_of_tendsto' a.abs fun K => ms_abs K x
  · rw [dl_out h]; norm_num

lemma measurable_dl (hc : Cl c) : Measurable (dl c) := by
  have r : MeasurableSet {x | Rc c x} := by
    have : {x | Rc c x} = ⋂ N : ℕ, ⋃ n : ℕ, {x | N ≤ n ∧ c (zsh n x) = c x} := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_iUnion]
      exact rc_iff
    rw [this]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
      (MeasurableSet.const _).inter (meas_same hc n)
  refine (Measurable.limsup fun K => measurable_ms hc K).indicator ?_
  exact r.inter <| measurableSet_exists_tendsto (fun K => measurable_ms (p := pI) hc K)

/-- Leaving out the first j terms does not change the limit of the means. -/
lemma mean_tail {s : ℕ → ℝ} (h : ∀ k, |s k| ≤ 1) (j : ℕ) : Tendsto (fun K : ℕ =>
    (∑ k ∈ Finset.range K, s (j+k))/(K:ℝ)-(∑ k ∈ Finset.range K, s k)/(K:ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun K : ℕ => 2*(j:ℝ)/(K:ℝ)) (fun K => ?_)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have b (t : ℕ → ℝ) (ht : ∀ k, |t k| ≤ 1) : |∑ k ∈ Finset.range j, t k| ≤ j :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun k _ => ht k).trans
      (by simp))
  have e1 := Finset.sum_range_add s j K
  have e2 := Finset.sum_range_add s K j
  rw [add_comm K j] at e2
  have e : (∑ k ∈ Finset.range K, s (j+k))-∑ k ∈ Finset.range K, s k =
      (∑ k ∈ Finset.range j, s (K+k))-∑ k ∈ Finset.range j, s k := by linarith
  rw [← sub_div,e,Real.norm_eq_abs,abs_div,Nat.abs_cast]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (Nat.cast_nonneg _)
  linarith [b s h,b (fun k => s (K+k)) fun k => h _]

lemma ms_copy (r : Rc c x) (j : ℕ) (K : ℕ) : ms pI c K (zsh (tm c j x) x) =
    FL.sg (tm c j x).bodd*((∑ k ∈ Finset.range K, FL.sg (tm c (j+k) x).bodd)/(K:ℝ)) := by
  rw [ms,← mul_div_assoc,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lb_index,tm_add r,Nat.bodd_add]
  cases (tm c j x).bodd <;> cases (tm c k (zsh (tm c j x) x)).bodd <;> simp [FL.sg]

lemma lim_copy (r : Rc c x) (j : ℕ) {L : ℝ} (h : Tendsto (fun K => ms pI c K x) atTop (𝓝 L)) :
    Tendsto (fun K => ms pI c K (zsh (tm c j x) x)) atTop (𝓝 (FL.sg (tm c j x).bodd*L)) := by
  simp only [ms_copy r j]
  refine Tendsto.const_mul _ ?_
  have a := (mean_tail (s := fun k => FL.sg (tm c k x).bodd) (fun k => (sg_abs _).le) j).add h
  rw [zero_add] at a
  refine a.congr fun K => ?_
  simp only [ms,lb_index]
  ring

lemma rc_back {d : ℕ} (e : c (zsh d x) = c x) (r : Rc c (zsh d x)) : Rc c x := by
  refine rc_iff.2 fun N => ?_
  obtain ⟨n,h,a⟩ := rc_iff.1 r N
  refine ⟨n+d,by omega,?_⟩
  rw [e,zsh_zsh] at a
  rw [← a]; push_cast; rfl

/-- A copy at distance d is the k-th copy for some k. -/
lemma copy_tm (r : Rc c x) {d : ℕ} (e : c (zsh d x) = c x) : ∃ j, tm c j x = d := by
  have : d ∈ Set.range (Nat.nth fun j : ℕ => c (zsh j x) = c x) := by
    rw [Nat.range_nth_of_infinite (show (Set.ofPred fun j : ℕ => c (zsh j x) = c x).Infinite from r)]; exact e
  exact this

theorem dl_copy {d : ℕ} (e : c (zsh d x) = c x) : dl c (zsh d x) = FL.sg d.bodd*dl c x := by
  by_cases r : Rc c x
  · obtain ⟨j,rfl⟩ := copy_tm r e
    by_cases g : ∃ L, Tendsto (fun K => ms pI c K x) atTop (𝓝 L)
    · obtain ⟨L,h⟩ := g
      rw [dl_eq r h,dl_eq (rc_shift r e) (lim_copy r j h)]
    · rw [dl_out fun h => g h.2,mul_zero]
      refine dl_out fun h => g ?_
      obtain ⟨L,a⟩ := h.2
      simp only [ms_copy r j] at a
      have b := (a.const_mul (FL.sg (tm c j x).bodd)).sub
        (mean_tail (s := fun k => FL.sg (tm c k x).bodd) (fun k => (sg_abs _).le) j)
      refine ⟨_,b.congr fun K => ?_⟩
      rw [← mul_assoc,sg_sq]
      simp only [ms,lb_index]
      ring
  · rw [dl_out fun h => r h.1,mul_zero]
    exact dl_out fun h => r (rc_back e h.1)

/-- Twice the share of the copies at an odd distance (1 if there is no limit). -/
noncomputable def ra (c : (ℤ → Bool) → List Bool) (x : ℤ → Bool) : ℝ := 1-dl c x
lemma ra_nonneg (c : (ℤ → Bool) → List Bool) (x : ℤ → Bool) : 0 ≤ ra c x := by
  have := (abs_le.1 (dl_abs c x)).2; rw [ra]; linarith
lemma ra_le (c : (ℤ → Bool) → List Bool) (x : ℤ → Bool) : ra c x ≤ 2 := by
  have := (abs_le.1 (dl_abs c x)).1; rw [ra]; linarith
lemma measurable_ra (hc : Cl c) : Measurable (ra c) := (measurable_dl hc).const_sub 1

/-- At two copies at an odd distance the shares add up to 1. -/
theorem ra_odd {d : ℕ} (e : c (zsh d x) = c x) (o : Odd d) : ra c x+ra c (zsh d x) = 2 := by
  have : d.bodd = true := by
    obtain ⟨k,rfl⟩ := o; simp [show Nat.bodd 2 = false from rfl]
  rw [ra,ra,dl_copy e,this]; simp only [FL.sg]; norm_num

lemma dl_ae (hc : Cl c) : ∀ᵐ x ∂nu, Rc c x ∧ Tendsto (fun K => ms pI c K x) atTop (𝓝 (dl c x)) := by
  have m : MeasurableSet {x | ∃ L, Tendsto (fun K => ms pI c K x) atTop (𝓝 L)} :=
    measurableSet_exists_tendsto (fun K => measurable_ms (p := pI) hc K)
  have a : nu.real {x | ∃ L, Tendsto (fun K => ms pI c K x) atTop (𝓝 L)}ᶜ = 0 := by
    rw [nu_ex m.compl]
    refine (integral_congr_ae (kp_good.mono fun ω g => ?_)).trans (integral_zero _ _)
    obtain ⟨D,h,-⟩ := ms_lim pI hc g
    change (Kp ω).real _ = 0
    have := MX.prob g.1
    rw [measureReal_eq_zero_iff,← mem_ae_iff]
    exact h.mono fun x a => ⟨_,a⟩
  rw [measureReal_eq_zero_iff,← mem_ae_iff] at a
  filter_upwards [ae_rc hc nu_mem,a] with x r h
  obtain ⟨L,h⟩ := h
  exact ⟨r,by rwa [dl_eq r h]⟩

lemma int_dl (hc : Cl c) : ∫ x, dl c x ∂nu = 1-2*oo pI c := by
  have a := tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun K => (measurable_ms (p := pI) hc K).aestronglyMeasurable (μ := nu)) (integrable_const _)
    (fun K => .of_forall fun x => ms_abs K x) ((dl_ae hc).mono fun x h => h.2)
  refine tendsto_nhds_unique a (((am_oo hc).const_mul 2).const_sub 1 |>.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with K hK
  exact (ms_int_mx hc nu_mem hK).symm

lemma int_ra (hc : Cl c) : ∫ x, ra c x ∂nu = 2*oo pI c := by
  have i : Integrable (dl c) nu := .of_bound (measurable_dl hc).aestronglyMeasurable 1
    (.of_forall fun x => dl_abs c x)
  simp only [ra]
  rw [integral_sub (integrable_const _) i,int_dl hc]
  simp

/-- If the word of c' determines that of c, then E[D D'] = E[D]. -/
lemma dl_pair (hc : Cl c) (hc' : Cl c') (s : ∀ x y, c' x = c' y → c x = c y) :
    ∫ x, dl c x*dl c' x ∂nu = ∫ x, dl c x ∂nu := by
  have m := measurable_dl hc
  have a := tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun K => (m.mul (measurable_ms (p := pI) hc' K)).aestronglyMeasurable (μ := nu))
    (integrable_const _) (fun K => .of_forall fun x => by
      rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
      exact mul_le_1 (dl_abs c x) (ms_abs K x))
    ((dl_ae hc').mono fun x h => h.2.const_mul (dl c x))
  refine tendsto_nhds_unique a (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with K hK
  have k0 : (K:ℝ) ≠ 0 := by positivity
  have e k : ∫ x, dl c x*FL.sg (tm c' k x).bodd ∂nu = ∫ x, dl c x ∂nu := by
    have q := rk_mp hc' nu_mem fun _ => k
    rw [← q.map_eq,integral_map q.measurable.aemeasurable m.aestronglyMeasurable,q.map_eq]
    refine integral_congr_ae ((ae_rc hc' nu_mem).mono fun x r => ?_)
    change _ = dl c (zsh (tm c' k x) x)
    rw [dl_copy (s _ _ (tm_mem r k)),mul_comm]
  have i k : Integrable (fun x => dl c x*FL.sg (tm c' k x).bodd) nu := by
    refine .of_bound (m.mul (measurable_sg.comp
      ((measurable_of_countable Nat.bodd).comp (measurable_tm hc' k)))).aestronglyMeasurable 1
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,sg_abs,mul_one]; exact dl_abs c x
  have : (fun x => (dl c * ms pI c' K) x) =
      fun x => (∑ k ∈ Finset.range K, dl c x*FL.sg (tm c' k x).bodd)/(K:ℝ) := by
    funext x
    simp only [Pi.mul_apply,ms,lb_index]
    rw [← mul_div_assoc,Finset.mul_sum]
  rw [this,integral_div,integral_finsetSum _ fun k _ => i k]
  simp only [e,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp

/-- **Step 1.** A word map that sees more has a smaller o. -/
theorem oo_anti (hc : Cl c) (hc' : Cl c') (s : ∀ x y, c' x = c' y → c x = c y) :
    oo pI c' ≤ oo pI c := by
  have i {f g : (ℤ → Bool) → List Bool} (hf : Cl f) (hg : Cl g) :
      Integrable (fun x => dl f x*dl g x) nu :=
    .of_bound ((measurable_dl hf).mul (measurable_dl hg)).aestronglyMeasurable 1
      (.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_mul]; exact mul_le_1 (dl_abs f x) (dl_abs g x))
  have a := dl_pair hc hc' s
  have b := dl_pair hc hc fun _ _ h => h
  have d := dl_pair hc' hc' fun _ _ h => h
  have n : 0 ≤ ∫ x, (dl c x*dl c x-2*(dl c x*dl c' x)+dl c' x*dl c' x) ∂nu :=
    integral_nonneg fun x => by
      change 0 ≤ dl c x*dl c x-2*(dl c x*dl c' x)+dl c' x*dl c' x
      nlinarith [sq_nonneg (dl c x-dl c' x)]
  have e : ∫ x, (dl c x*dl c x-2*(dl c x*dl c' x)+dl c' x*dl c' x) ∂nu = _ :=
    integral_add ((i hc hc).sub ((i hc hc').const_mul 2)) (i hc' hc')
  have e' : ∫ x, (dl c x*dl c x-2*(dl c x*dl c' x)) ∂nu = _ :=
    integral_sub (i hc hc) ((i hc hc').const_mul 2)
  rw [e,e',integral_const_mul,a,b,d] at n
  rw [int_dl hc,int_dl hc'] at n
  linarith

theorem om_anti {m n : ℕ} (h : m ≤ n) : om n ≤ om m := by
  refine oo_anti (cl_pw m) (cl_pw n) fun x y e => ?_
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pw,pw,wd_add,wd_add] at e
  exact List.append_inj_left e (by rw [pw,pw,length_wd,length_wd])
end Kol.Cp
