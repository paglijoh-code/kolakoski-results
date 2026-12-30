import MtLim
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import KolakoskiCore.DZFairMeas

/-!
# structure/matched-counts, §3: Lemma 5(b)–(d), the measures Q_g

`kp ω` is Q_g/R(g) as a probability on rays, and `Qg ω` is Q_g.
-/

namespace Kol.Mt
open List hiding cons
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
open Kol.Dk (Sw Sw_ofFn Sw_congr Sw_mono Sw_add Sw_mul Sw_nonneg Sw_end Sw_one Sw_snoc Sw_bool)
open DZ.Ray (R Agr Cy fm)
open scoped Kol.Ca

/-! ### Rays -/

lemma pre_eq {n : ℕ} {x y : R} : ρ n x = ρ n y ↔ Agr n x y := Ca.pre_agr

/-- Every string is the beginning of a ray. -/
def ry' (v : List Bool) : R := fun n => v.getD n false
lemma pre_ry (v : List Bool) : ρ v.length (ry' v) = v := by
  refine List.ext_getElem (by simp [DZ.Ray.pre]) fun k h1 h2 => ?_
  simp only [DZ.Ray.pre,List.getElem_ofFn,ry']
  exact List.getD_eq_getElem _ _ h2

lemma cy_eq (n : ℕ) (x : R) : Cy n x = {y | ρ n y = ρ n x} := by
  ext y; exact pre_eq.symm

/-- The cylinder of a string. -/
def Cl (v : List Bool) : Set R := {x | ρ v.length x = v}
lemma Cl_eq (v : List Bool) : Cl v = Cy v.length (ry' v) := by rw [cy_eq,pre_ry]; rfl
lemma Cy_Cl (n : ℕ) (x : R) : Cy n x = Cl (ρ n x) := by
  rw [cy_eq,Cl,DZ.Ray.length_pre]
lemma meas_Cl (v : List Bool) : MeasurableSet (Cl v) := by
  rw [Cl_eq]; exact DZ.Ray.measurableSet_Cy _ _

lemma gen_Cy : (inferInstance : MeasurableSpace R) =
    .generateFrom {t | ∃ v : List Bool, t = Cl v} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine iSup_le fun k => ?_
    rintro _ ⟨t,-,rfl⟩
    have : (fun x : R => x k) ⁻¹' t =
        ⋃ w ∈ {w : List Bool | w.length = k+1 ∧ w.getD k false ∈ t}, Cl w := by
      ext x
      simp only [mem_preimage,mem_iUnion,exists_prop]
      have g : (ρ (k+1) x).getD k false = x k := by
        rw [List.getD_eq_getElem _ _ (by rw [DZ.Ray.length_pre]; omega)]
        simp only [DZ.Ray.pre,List.getElem_ofFn]
      constructor
      · exact fun h => ⟨ρ (k+1) x,⟨DZ.Ray.length_pre _ _,by rw [g]; exact h⟩,by
          show ρ (ρ (k+1) x).length x = _; rw [DZ.Ray.length_pre]⟩
      · rintro ⟨w,⟨h1,h2⟩,h3⟩
        have h3 : ρ w.length x = w := h3
        rw [h1] at h3
        rwa [← h3,g] at h2
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun w _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨w,rfl⟩
  · rintro _ ⟨v,rfl⟩; exact meas_Cl v

lemma pi_Cy : IsPiSystem {t | ∃ v : List Bool, t = Cl v} := by
  rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩ ⟨x,h1,h2⟩
  have h1 : ρ v.length x = v := h1
  have h2 : ρ w.length x = w := h2
  have key : ∀ {a b : List Bool}, ρ a.length x = a → ρ b.length x = b → a.length ≤ b.length →
      Cl b ⊆ Cl a := fun {a b} ha hb hab y hy => by
    have hy : ρ b.length y = b := hy
    show ρ a.length y = a
    rw [← ha,DZ.Ray.length_pre]
    exact pre_eq.2 fun k hk => pre_eq.1 (hy.trans hb.symm) k (hk.trans_le hab)
  rcases le_total v.length w.length with h | h
  · exact ⟨w,inter_eq_right.2 (key h1 h2 h)⟩
  · exact ⟨v,inter_eq_left.2 (key h2 h1 h)⟩

/-- The action on rays. -/
def ay (g : List Bool → Bool) (x : R) : R := fun n => x n ^^ g (ρ n x)
lemma pre_ay (g : List Bool → Bool) (x : R) : ∀ n, ρ n (ay g x) = ap g (ρ n x)
  | 0 => rfl
  | n+1 => by rw [DZ.Ray.pre_succ,DZ.Ray.pre_succ,ap_snoc,pre_ay g x n]; rfl

/-! ### Laws from masses -/

/-- The law m on rays has the masses la. -/
def IsLaw (m : Measure R) (la : List Bool → ℝ) : Prop :=
  IsProbabilityMeasure m ∧ ∀ v, m (Cl v) = ENNReal.ofReal (la v)

lemma exists_law' {la : List Bool → ℝ} (h0 : ∀ v, 0 ≤ la v) (h1 : la [] = 1)
    (ha : ∀ v, la (v++[false])+la (v++[true]) = la v) : ∃ m, IsLaw m la := by
  obtain ⟨m,p,h⟩ := DZ.Ray.exists_law (fun n x => (la (ρ n x)).toNNReal)
    (fun n v w a => by rw [pre_eq.2 a]) (fun v => by simp [DZ.Ray.pre,h1])
    fun n v v₀ v₁ a₀ a₁ e₀ e₁ => by
      rw [← Real.toNNReal_add (h0 _) (h0 _),DZ.Ray.pre_succ,DZ.Ray.pre_succ,e₀,e₁,pre_eq.2 a₀,
        pre_eq.2 a₁,ha]
  exact ⟨m,p,fun v => by rw [Cl_eq,h,pre_ry]; rfl⟩

variable {β : ℝ} {la et : List Bool → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s : Ω → List Bool → Bool} {b : ℕ}

lemma Qm_child (la et : List Bool → ℝ) (g : List Bool → Bool) (v : List Bool) (m : ℕ) :
    Qm la et g v (m+1) = 2*(Qm la et g (v++[false]) m+Qm la et g (v++[true]) m) := by
  rw [Qm,Qm,Qm,Sw_bool,pow_succ]
  simp only [List.append_assoc,List.singleton_append]
  ring

/-- The good points: the limits are positive and additive. -/
def Gd (la et : List Bool → ℝ) (g : List Bool → Bool) : Prop :=
  (∀ v, 0 < Ql la et g v) ∧ ∀ v, Ql la et g v = 2*(Ql la et g (v++[false])+Ql la et g (v++[true]))

omit [IsProbabilityMeasure μ] in
lemma meas_Gd (S : Sgn b μ s) : MeasurableSet {ω | Gd la et (s ω)} := by
  have h := fun v => meas_Ql (la := la) (et := et) S v
  have e : {ω | Gd la et (s ω)} = (⋂ v, {ω | 0 < Ql la et (s ω) v}) ∩
      ⋂ v, {ω | Ql la et (s ω) v = 2*(Ql la et (s ω) (v++[false])+Ql la et (s ω) (v++[true]))} := by
    ext ω; simp [Gd]
  rw [e]
  exact (MeasurableSet.iInter fun v => measurableSet_lt measurable_const (h v)).inter
    (MeasurableSet.iInter fun v => measurableSet_eq_fun (h v) (((h _).add (h _)).const_mul 2))

/-- **Lemma 5(b)**, the limits are additive: almost every g is good. -/
theorem ae_Gd (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et) :
    ∀ᵐ ω ∂μ, Gd la et (s ω) := by
  filter_upwards [Ql_pos S h' h hl he,ae_Ql S h' h hl he] with ω p k
  refine ⟨p,fun v => ?_⟩
  have a := (k v).comp (tendsto_add_atTop_nat 1)
  have c := ((k (v++[false])).add (k (v++[true]))).const_mul 2
  exact tendsto_nhds_unique a (c.congr fun m => (Qm_child la et (s ω) v m).symm)

/-- The masses of Q_g/R(g). -/
noncomputable def pm (la et : List Bool → ℝ) (g : List Bool → Bool) (v : List Bool) : ℝ :=
  2^v.length*Ql la et g v/Ql la et g []

lemma Gd.law {g : List Bool → Bool} (h : Gd la et g) : ∃ m, IsLaw m (pm la et g) := by
  refine exists_law' (fun v => ?_) ?_ fun v => ?_
  · exact div_nonneg (mul_nonneg (by positivity) (h.1 v).le) (h.1 []).le
  · simp [pm,(h.1 []).ne']
  · rw [pm,pm,pm,h.2 v]; simp only [List.length_append,List.length_singleton,pow_succ]; ring

open Classical in
/-- Q_g/R(g); the fair law for g that are not good. -/
noncomputable def km (la et : List Bool → ℝ) (g : List Bool → Bool) : Measure R :=
  if h : Gd la et g then h.law.choose else fm

lemma km_law {g : List Bool → Bool} (h : Gd la et g) : IsLaw (km la et g) (pm la et g) := by
  rw [km,dite_eq_left h]; exact h.law.choose_spec

instance (g : List Bool → Bool) : IsProbabilityMeasure (km la et g) := by
  by_cases h : Gd la et g
  · exact (km_law h).1
  · rw [km,dite_eq_right h]; infer_instance

omit [IsProbabilityMeasure μ] in
lemma meas_km (S : Sgn b μ s) : Measurable fun ω => km la et (s ω) := by
  classical
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure gen_Cy pi_Cy ?_
  rintro _ ⟨v,rfl⟩
  have e : (fun ω => km la et (s ω) (Cl v)) = fun ω =>
      if ω ∈ {ω | Gd la et (s ω)} then ENNReal.ofReal (pm la et (s ω) v) else fm (Cl v) := by
    funext ω
    by_cases h : Gd la et (s ω)
    · rw [(km_law h).2]; exact (ite_eq_left h).symm
    · rw [km,dite_eq_right h]; exact (ite_eq_right h).symm
  rw [e]
  exact Measurable.ite (meas_Gd S) (((meas_Ql S v).const_mul _).div (meas_Ql S [])).ennreal_ofReal
    measurable_const

/-- The measure Q_g, of mass R(g). -/
noncomputable def Qg (la et : List Bool → ℝ) (g : List Bool → Bool) : Measure R :=
  ENNReal.ofReal (Ql la et g [])•km la et g

/-- **Lemma 5(b)**: the masses of Q_g are the limits of 2^m Σ λ[x]η[gx] over the x that begin
with v; the total mass is R(g). -/
theorem Qg_mass {g : List Bool → Bool} (h : Gd la et g) (v : List Bool) :
    Qg la et g (Cl v) = ENNReal.ofReal (2^v.length*Ql la et g v) := by
  rw [Qg,smul_apply,(km_law h).2,smul_eq_mul,← ENNReal.ofReal_mul (h.1 []).le,pm]
  congr 1
  have := (h.1 []).ne'
  field_simp

/-- The kernel g ↦ Q_g/R(g). -/
noncomputable def kk (S : Sgn b μ s) (la et : List Bool → ℝ) : Kernel Ω R :=
  ⟨fun ω => km la et (s ω),meas_km S⟩
instance (S : Sgn b μ s) : IsMarkovKernel (kk S la et) :=
  ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (km la et (s ω)))⟩

/-- The change of law: Haar(dg) Q_g(dx). -/
noncomputable def QQ (S : Sgn b μ s) (la et : List Bool → ℝ) : Measure (Ω × R) :=
  (μ.withDensity fun ω => ENNReal.ofReal (Ql la et (s ω) []))⊗ₘ kk S la et

lemma meas_pre (n : ℕ) (v : List Bool) : MeasurableSet {x : R | ρ n x = v} := by
  by_cases h : n = v.length
  · rw [h]; exact meas_Cl v
  · have : {x : R | ρ n x = v} = ∅ := by
      ext x; simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      exact fun q => h (by rw [← q,DZ.Ray.length_pre])
    rw [this]; exact MeasurableSet.empty

/-- Functions of g and of the first n letters, integrated against the change of law. -/
lemma int_QQ (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    (n : ℕ) {Φ : Ω → List Bool → ℝ≥0∞} (hΦ : ∀ v, Measurable fun ω => Φ ω v) :
    ∫⁻ p, Φ p.1 (ρ n p.2) ∂QQ S la et =
      ∑ i : Fin n → Bool, ∫⁻ ω, Φ ω (List.ofFn i)*
        ENNReal.ofReal (2^n*Ql la et (s ω) (List.ofFn i)) ∂μ := by
  classical
  have e : ∀ p : Ω × R, Φ p.1 (ρ n p.2) = ∑ i : Fin n → Bool,
      (Prod.snd ⁻¹' {x : R | ρ n x = List.ofFn i}).indicator (fun p => Φ p.1 (List.ofFn i)) p :=
    fun p => by
      rw [Finset.sum_eq_single_of_mem (fun k : Fin n => p.2 k) (Finset.mem_univ _)]
      · rw [indicator_of_mem]; · rfl
        rfl
      · intro i _ hi
        refine indicator_of_notMem (fun q => hi ?_) _
        exact (List.ofFn_injective (show ρ n p.2 = List.ofFn i from q)).symm
  have m1 : ∀ i : Fin n → Bool, Measurable ((Prod.snd ⁻¹' {x : R | ρ n x = List.ofFn i}).indicator
      fun p : Ω × R => Φ p.1 (List.ofFn i)) := fun i =>
    ((hΦ _).comp measurable_fst).indicator (measurable_snd (meas_pre n _))
  simp_rw [e]
  rw [lintegral_finsetSum _ fun i _ => m1 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  have mR : Measurable fun ω => ENNReal.ofReal (Ql la et (s ω) []) := (meas_Ql S []).ennreal_ofReal
  have m2 : Measurable fun ω => ∫⁻ x, (Prod.snd ⁻¹' {x : R | ρ n x = List.ofFn i}).indicator
      (fun p : Ω × R => Φ p.1 (List.ofFn i)) (ω,x) ∂kk S la et ω := (m1 i).lintegral_kernel_prod_right'
  rw [QQ,Measure.lintegral_compProd (m1 i),lintegral_withDensity_eq_lintegral_mul _ mR m2]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_Gd S h' h hl he] with ω g
  have e2 : ∀ x : R, (Prod.snd ⁻¹' {x : R | ρ n x = List.ofFn i}).indicator
      (fun p : Ω × R => Φ p.1 (List.ofFn i)) (ω,x) =
      (Cl (List.ofFn i)).indicator (fun _ => Φ ω (List.ofFn i)) x := fun x => by
    have : x ∈ Cl (List.ofFn i) ↔ (ω,x) ∈ Prod.snd ⁻¹' {x : R | ρ n x = List.ofFn i} := by
      show ρ (List.ofFn i).length x = _ ↔ ρ n x = _
      rw [List.length_ofFn]
    by_cases q : x ∈ Cl (List.ofFn i)
    · rw [indicator_of_mem q,indicator_of_mem (this.1 q)]
    · rw [indicator_of_notMem q,indicator_of_notMem fun z => q (this.2 z)]
  show ENNReal.ofReal (Ql la et (s ω) [])*_ = _
  simp_rw [e2]
  rw [lintegral_indicator_const (meas_Cl _)]
  have := Qg_mass g (List.ofFn i)
  rw [Qg,smul_apply,smul_eq_mul,List.length_ofFn] at this
  show ENNReal.ofReal (Ql la et (s ω) [])*(_*km la et (s ω) _) = _
  rw [← this]; ring

/-- The same with a weight that depends on the levels below n. -/
lemma int_QQ' (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    (n : ℕ) {φ : Ω → List Bool → ℝ} (hφ : ∀ v, v.length = n → Dp s n fun ω => φ ω v)
    (φ0 : ∀ ω v, 0 ≤ φ ω v) (mφ : ∀ v, Measurable fun ω => φ ω v) :
    ∫⁻ p, ENNReal.ofReal (φ p.1 (ρ n p.2)) ∂QQ S la et =
      ENNReal.ofReal (2^n*Sw n fun v => ∫ ω, φ ω v*(la v*et (ap (s ω) v)) ∂μ) := by
  rw [int_QQ S h' h hl he n (Φ := fun ω v => ENNReal.ofReal (φ ω v)) fun v =>
    (mφ v).ennreal_ofReal,Sw_ofFn,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (by positivity) (integral_nonneg fun ω => mul_nonneg (φ0 _ _)
        (mul_nonneg (hl.pos _).le (he.pos _).le))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have L : (List.ofFn i).length = n := by simp
  have d : Dp s (List.ofFn i).length fun ω => 2^n*φ ω (List.ofFn i) := by
    rw [L]; exact (hφ _ L).comp (2^n*·)
  have a := mean_Ql S h' h hl he (List.ofFn i) d
  obtain ⟨m,B,hB⟩ := d.fin S
  have I : Integrable (fun ω => 2^n*φ ω (List.ofFn i)*Ql la et (s ω) (List.ofFn i)) μ :=
    (int_Ql S h' h hl he _).bdd_mul m.aestronglyMeasurable (ae_of_all _ hB)
  have e : ∀ ω, 2^n*φ ω (List.ofFn i)*(la (List.ofFn i)*et (ap (s ω) (List.ofFn i))) =
      2^n*(φ ω (List.ofFn i)*(la (List.ofFn i)*et (ap (s ω) (List.ofFn i)))) := fun ω => by ring
  simp_rw [e] at a
  rw [integral_const_mul] at a
  rw [← a,ofReal_integral_eq_lintegral_ofReal I]
  · refine lintegral_congr_ae ?_
    filter_upwards with ω
    rw [← ENNReal.ofReal_mul (φ0 _ _)]; congr 1; ring
  · filter_upwards [Ql_pos S h' h hl he] with ω p
    exact mul_nonneg (mul_nonneg (by positivity) (φ0 _ _)) (p _).le

#print axioms ae_Gd
#print axioms Qg_mass
#print axioms int_QQ'
end Kol.Mt
