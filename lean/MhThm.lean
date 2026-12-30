import MhLim

/-! `results/measures/matched-share`, the two limits, the dichotomy and its consequences. -/
namespace Kol.Mh
open Kol.TT Kol.TZ Kol.FG Set MeasureTheory Filter Topology
open Kol.FL (Gd)
open Kol.Kc (UE rf_MX nu_rf corollary9 Nc empirical_clopen)
open Kol.DZ.Ray (rf)
open Kol.OM (cpl)
variable {x y z : ℤ → Bool} {μ ν ξ η : Measure (ℤ → Bool)} {n t : ℕ} {u ts : List Bool} {rev : Bool}

/-- μ in the first version and μ* in the version with reversal. -/
noncomputable def sg (rev : Bool) (μ : Measure (ℤ → Bool)) : Measure (ℤ → Bool) := if rev then star μ else μ

lemma sg_MX (rev : Bool) (h : μ ∈ MX) : sg rev μ ∈ MX := by
  cases rev
  · exact h
  · exact star_MX h

/-- inf_μ O(μ), or inf_μ O(μ*). -/
noncomputable def lowO (rev : Bool) : ℝ := ⨅ μ : MX, O (sg rev μ)

/-- **The least share at a fixed height**: c_t(∞) = inf F_t(μ) and d_t(∞) = inf F_t(μ*). -/
theorem low_eq (rev : Bool) (t : ℕ) : low rev t = ⨅ μ : MX, F t (sg rev μ) := by
  unfold low; congr 1; funext μ; exact G_eq rev t μ.2

lemma lowO_le (h : μ ∈ MX) : lowO rev ≤ O (sg rev μ) :=
  ciInf_le (f := fun μ : MX => O (sg rev μ)) ⟨0,by rintro _ ⟨ν,rfl⟩; exact O_nonneg (sg_MX rev ν.2)⟩ ⟨μ,h⟩

lemma lowO_nonneg : 0 ≤ lowO rev := Real.iInf_nonneg fun ν => O_nonneg (sg_MX rev ν.2)

lemma low_ge : lowO rev ≤ low rev t := by
  have : Nonempty MX := ⟨⟨nu,nu_mem⟩⟩
  rw [low_eq]
  exact le_ciInf fun μ => (lowO_le μ.2).trans (O_le_F (sg_MX rev μ.2) t)

lemma low_nonneg : 0 ≤ low rev t := lowO_nonneg.trans low_ge

/-- **The two limits**: lim c_t(∞) = inf O(μ) and lim d_t(∞) = inf O(μ*). -/
theorem two_limits (rev : Bool) : Tendsto (low rev) atTop (𝓝 (lowO rev)) := by
  have : Nonempty MX := ⟨⟨nu,nu_mem⟩⟩
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t => ha.trans_le low_ge,fun a ha => ?_⟩
  obtain ⟨μ,h⟩ := exists_lt_of_ciInf_lt ha
  filter_upwards [(F_tendsto (sg_MX rev μ.2)).eventually (gt_mem_nhds h)] with t ht
  exact ((low_le rev t μ.2).trans_eq (G_eq rev t μ.2)).trans_lt ht

/-- The least share decreases with the height. -/
theorem low_anti (rev : Bool) : Antitone (low rev) := fun a b h => by
  have : Nonempty MX := ⟨⟨nu,nu_mem⟩⟩
  rw [low_eq rev a]
  exact le_ciInf fun μ => ((low_le rev b μ.2).trans_eq (G_eq rev b μ.2)).trans (F_anti (sg_MX rev μ.2) h)

/-- The positive alternative of each version. -/
def Alt : Bool → Prop
  | false => AltC
  | true => AltD

theorem alt_iff (rev : Bool) : Alt rev ↔ UE := by
  cases rev
  · exact alternatives.out 2 1
  · exact alternatives.out 3 1

/-- **The positive alternative**: every fixed height has the limiting share 1. -/
theorem low_one (h : Alt rev) (t : ℕ) : low rev t = 1 := by
  have : Nonempty MX := ⟨⟨nu,nu_mem⟩⟩
  have u := (alt_iff rev).1 h
  rw [low_eq]
  have (μ : MX) : F t (sg rev μ) = 1 := by
    rw [u μ μ.2]
    cases rev
    · exact F_nu t
    · change F t (star nu) = 1; rw [star_nu,F_nu]
  simp only [this,ciInf_const]

/-- **The other alternative**: the limit is zero. -/
theorem low_zero (h : ¬ Alt rev) : lowO rev = 0 ∧ Tendsto (low rev) atTop (𝓝 0) := by
  have u : ¬ UE := fun u => h ((alt_iff rev).2 u)
  have : lowO rev = 0 := by
    refine le_antisymm ?_ lowO_nonneg
    cases rev
    · obtain ⟨ξ,g,c⟩ : ∃ ξ, Gd ξ ∧ ξ.map cpl ≠ ξ := by
        by_contra q; push Not at q; exact h q
      have o := (O_cases g).resolve_left fun a => c a.1
      exact (lowO_le (rev := false) g.1).trans_eq o.2
    · obtain ⟨ξ,g,c⟩ := single_law u
      exact (lowO_le (rev := true) g.1).trans_eq (tendsto_nhds_unique (F_tendsto (star_MX g.1)) c)
  exact ⟨this,this ▸ two_limits rev⟩

/-- **The dichotomy**, in both versions. -/
theorem dichotomy (rev : Bool) : (Alt rev ∧ (∀ t, low rev t = 1) ∧ lowO rev = 1) ∨
    (¬ Alt rev ∧ Tendsto (low rev) atTop (𝓝 0) ∧ lowO rev = 0) := by
  by_cases h : Alt rev
  · refine Or.inl ⟨h,low_one h,tendsto_nhds_unique (two_limits rev) ?_⟩
    simp only [show low rev = fun _ => 1 from funext (low_one h)]; exact tendsto_const_nhds
  · exact Or.inr ⟨h,(low_zero h).2,(low_zero h).1⟩

/-- **The limit is positive exactly when the smooth shift is uniquely ergodic.** -/
theorem positive_iff (rev : Bool) : 0 < lowO rev ↔ UE := by
  rw [← alt_iff rev]
  rcases dichotomy rev with ⟨a,_,b⟩ | ⟨a,_,b⟩ <;> simp [a,b]

/-- **One strict deficit at a fixed height forces decay to zero.** -/
theorem deficit (h : low rev t < 1) : ¬ UE ∧ Tendsto (low rev) atTop (𝓝 0) := by
  rcases dichotomy rev with ⟨_,b,_⟩ | ⟨a,b,_⟩
  · exact absurd (b t) h.ne
  · exact ⟨fun u => a ((alt_iff rev).2 u),b⟩

/-- **A uniform positive lower bound at unbounded heights** gives unique ergodicity. -/
theorem unbounded_heights {a : ℝ} (ha : 0 < a) (h : ∃ᶠ t in atTop, a ≤ low rev t) : UE :=
  (positive_iff rev).1 (ha.trans_le (ge_of_tendsto_of_frequently (two_limits rev) h))

lemma letter_half : nu.real {x : ℤ → Bool | x 0 = true} = 1/2 := by
  have e : {x : ℤ → Bool | x 0 = true} = {x | kz 0 x = [true]} := by
    ext x; simp [kz,ps]
  rw [e,nu_kz (mem_KS.2 rfl),HH,show Lty [true] = 1 from rfl]; norm_num

/-- **Ergodic laws suffice** for each infimum: some ergodic law has a share at most that of μ. -/
theorem ergodic_le (rev : Bool) (t : ℕ) (hμ : μ ∈ MX) : ∃ ξ, Gd ξ ∧ G rev t ξ ≤ G rev t μ := by
  have := MX.prob hμ
  have mk (u : List Bool) : MeasurableSet {y | kz t y = u} := measurableSet_kz_eq t u
  let g (u : List Bool) (ω : ℤ → Bool) : ℝ := (cK μ ω).real {y | kz t y = u}
  have I (u) : Integrable (g u) μ := by
    refine (integrable_const (1:ℝ)).mono' ((cK μ).measurable_coe (mk u)).ennreal_toReal.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have V (u) : ∫ ω, g u ω ∂μ = μ.real {y | kz t y = u} := by
    change ∫ ω, (cK μ ω {y | kz t y = u}).toReal ∂μ = _
    rw [integral_toReal ((cK μ).measurable_coe (mk u)).aemeasurable
      (Eventually.of_forall fun ω => measure_lt_top _ _),← Measure.bind_apply (mk u) (cK μ).aemeasurable,
      bind_cK]; rfl
  have J (y : List Bool) : Integrable (fun ω => min (g y ω+g (rho rev y) ω) (g (fz y) ω+g (fz (rho rev y)) ω)) μ :=
    ((I _).add (I _)).inf ((I _).add (I _))
  have n : μ {ω | ¬ Gd (cK μ ω)} = 0 := by
    have : ∀ᵐ ω ∂μ, Gd (cK μ ω) := by
      filter_upwards [cK_mem hμ,cK_ergodic hμ] with ω a b using ⟨a,b⟩
    exact ae_iff.1 this
  obtain ⟨ω,hω,h⟩ := exists_notMem_null_le_integral (f := fun ω => G rev t (cK μ ω)) (μ := μ)
    ((integrable_finsetSum _ fun y _ => J y).div_const 2) n
  refine ⟨_,not_not.1 hω,h.trans ?_⟩
  unfold G gm
  rw [integral_div,integral_finsetSum _ fun y _ => J y]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => le_min ?_ ?_) (by norm_num)
  · refine (integral_mono (J y) ((I _).add (I _)) fun x => min_le_left _ _).trans_eq ?_
    rw [integral_add' (I _) (I _),V,V]
  · refine (integral_mono (J y) ((I _).add (I _)) fun x => min_le_right _ _).trans_eq ?_
    rw [integral_add' (I _) (I _),V,V]

/-- Unique ergodicity gives complement symmetry of all laws, and uniform balance of long smooth
words. -/
theorem balance (h : UE) : (∀ μ ∈ MX, μ.map cpl = μ) ∧ ∀ ε > (0:ℝ), ∃ N₀ : ℕ, ∀ u, DB.Smooth u →
    N₀ ≤ u.length → |(u.count true:ℝ)-u.length/2| ≤ ε*u.length := by
  refine ⟨fun μ hμ => by rw [h μ hμ]; exact nu_cpl,fun ε e0 => ?_⟩
  by_contra c
  push Not at c
  choose u hu hl hb using fun j : ℕ => c (j+1)
  have p (j : ℕ) : ∃ x ∈ Xs, wd x 0 (u j).length = u j := by
    obtain ⟨x,hx,a,e⟩ := DZ.mem_Lg_Xs.2 (hu j)
    exact ⟨zsh a x,zsh_mem_Xs hx a,by rw [wd_zsh,zero_add]; exact e⟩
  choose x hx hw using p
  have cl : IsClopen {x : ℤ → Bool | x 0 = true} := (isClopen_discrete {true}).preimage (continuous_apply (0 : ℤ))
  obtain ⟨μ,hμ,φ,_,T⟩ := empirical_clopen x hx (fun j => (u j).length) (fun j => by have := hl j; omega)
    (tendsto_atTop_mono (fun j => (Nat.le_succ j).trans (hl j)) tendsto_id)
  have T := T _ cl
  rw [h μ hμ,letter_half] at T
  obtain ⟨j,hj⟩ := (T.eventually (Metric.ball_mem_nhds _ e0)).exists
  rw [Real.dist_eq] at hj
  have e (n : ℕ) (x : ℤ → Bool) : ∑ i ∈ Finset.range n, {x : ℤ → Bool | x 0 = true}.indicator (fun _ => (1:ℝ))
      (zsh (i:ℤ) x) = ((wd x 0 n).count true : ℕ) := by
    induction n with
    | zero => simp [wd]
    | succ n ih =>
      have w := wd_add x 0 n 1
      rw [Finset.sum_range_succ,ih,w,List.count_append,zero_add,wd_one]
      simp only [indicator,mem_ofPred_eq,zsh_apply,zero_add]
      cases x n <;> simp
  rw [e,hw] at hj
  have q : (0:ℝ) < (u (φ j)).length := by exact_mod_cast (Nat.succ_pos _).trans_le (hl (φ j))
  have := hb (φ j)
  have r : (u (φ j)).count true-((u (φ j)).length:ℝ)/2 = ((u (φ j)).count true/(u (φ j)).length-1/2)*(u (φ j)).length := by
    field_simp
  rw [r,abs_mul,Nat.abs_cast] at this
  exact absurd (lt_of_mul_lt_mul_right this q.le) (not_lt.2 hj.le)

/-- **A strict limiting deficit at one height forces a word whose occurrences and whose mirror
images' occurrences differ by a fixed proportion** in arbitrarily long smooth words. -/
theorem deficit_word (h : low rev t < 1) : ∃ w : List Bool, ∃ ε > (0:ℝ), ∀ N : ℕ, ∃ u, DB.Smooth u ∧
    N ≤ u.length ∧ ε*u.length < |(Nc w u:ℝ)-Nc w.reverse u| := by
  have := (deficit h).1
  rw [corollary9] at this
  push Not at this
  exact this

/-- An all-C-invariant law is unique, and D respects complementation and reflection. -/
theorem derivative_rules (h : μ ∈ MX) : Palm (μ.map cpl) = Palm μ ∧ Palm (μ.map rf) = (Palm μ).map rf :=
  ⟨Kol.DZ.Ray.palm_cpl h,Kc.Palm_rf h⟩

/-- There is one law only all of whose derivatives are C-invariant. -/
theorem all_invariant (hμ : μ ∈ MX) (h : ∀ j, (Palm^[j] μ).map cpl = Palm^[j] μ) : μ = nu := eq_nu hμ h

/-- The mass of the start of a tile of a given type under that law. -/
theorem start_mass {v : List Bool} (hv : v ∈ KS t) : nu.real (Of t v 0) = (2/3)^t*(1/2)^t*(1/2) := by
  rw [nu_Of t v hv,← mul_pow,show (2/3:ℝ)*(1/2) = 1/3 by norm_num,div_pow,one_pow]
  field_simp

end Kol.Mh
