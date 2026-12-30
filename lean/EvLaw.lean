import EvSect
import EvTop
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# structure/even-spreading, Section 3: laws on the maps from the group to its closure

The laws Λ_h, the relations (L1) to (L3), and their limits.
-/

namespace Kol.Ev
open Fx MeasureTheory Filter Topology
open scoped ENNReal
open Kol.Mt (Gc)

/-! ### Means over fair strings -/

/-- The mean of two measures. -/
noncomputable def half {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y) : Measure Y := (2:ℝ≥0∞)⁻¹•(μ+ν)

section Mean
variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Ω}

lemma half_self (μ : Measure Y) : half μ μ = μ := by
  rw [half,← two_smul ℝ≥0∞ μ,smul_smul,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_smul]
lemma half_comm (μ μ' : Measure Y) : half μ μ' = half μ' μ := by rw [half,half,add_comm]
lemma half_map (μ μ' : Measure Y) {f : Y → Z} (hf : Measurable f) :
    (half μ μ').map f = half (μ.map f) (μ'.map f) := by
  rw [half,Measure.map_smul (hf := hf.aemeasurable),Measure.map_add _ _ hf]; rfl
lemma half_four (a b c d : Measure Y) : half (half a b) (half c d) = half (half a c) (half b d) := by
  simp only [half,← smul_add]
  congr 2; abel
instance half_prob (μ μ' : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] :
    IsProbabilityMeasure (half μ μ') := ⟨by
  rw [half,smul_apply,add_apply,measure_univ,measure_univ,smul_eq_mul,one_add_one_eq_two,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

/-- The law of F_p(ω) when p is a fair string of length n and ω has the law ν, independent of p. -/
noncomputable def Lw (ν : Measure Ω) : ℕ → (List Bool → Ω → Y) → Measure Y
  | 0, F => ν.map (F [])
  | n+1, F => half (Lw ν n fun q => F (false::q)) (Lw ν n fun q => F (true::q))

/-- The meaning of `Lw`: the mean over the 2ⁿ strings of length n. -/
theorem Lw_sum (n : ℕ) : ∀ F : List Bool → Ω → Y,
    Lw ν n F = ((2:ℝ≥0∞)^n)⁻¹•∑ z : St n, ν.map (F (List.ofFn z)) := by
  induction n with
  | zero => intro F; simp [Lw]
  | succ n ih =>
    intro F
    rw [Lw,ih,ih,half,← smul_add,smul_smul,pow_succ,mul_comm ((2:ℝ≥0∞)^n),
      ENNReal.mul_inv (by simp) (by simp)]
    congr 1
    rw [← (Fin.consEquiv fun _ : Fin (n+1) => Bool).sum_comp,Fintype.sum_prod_type,Fintype.sum_bool,
      add_comm]
    simp [Fin.consEquiv,List.ofFn_succ]

lemma Lw_congr {n : ℕ} : ∀ {F F' : List Bool → Ω → Y}, (∀ q, q.length = n → ν.map (F q) = ν.map (F' q)) →
    Lw ν n F = Lw ν n F' := by
  induction n with
  | zero => exact fun h => h [] rfl
  | succ n ih =>
    intro F F' h
    rw [Lw,Lw,ih fun q hq => h (false::q) (by simp [hq]),ih fun q hq => h (true::q) (by simp [hq])]

lemma Lw_map {n : ℕ} {f : Y → Z} (hf : Measurable f) : ∀ {F : List Bool → Ω → Y}, (∀ q, Measurable (F q)) →
    (Lw ν n F).map f = Lw ν n fun q => f∘F q := by
  induction n with
  | zero => exact fun h => Measure.map_map hf (h [])
  | succ n ih => intro F h; rw [Lw,Lw,half_map _ _ hf,ih fun q => h _,ih fun q => h _]

lemma gl_cons (e : Au) (c : Bool) (v : List Bool) : gl e (c::v) = (c ^^ p e)::gl (sc c e) v := rfl

/-- The image of a fair string under an automorphism is fair. -/
lemma Lw_shift {n : ℕ} : ∀ (e : Au) (F : List Bool → Ω → Y), Lw ν n (fun q => F (gl e q)) = Lw ν n F := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro e F
    rw [Lw,Lw]
    simp only [gl_cons]
    rw [ih (sc false e) fun q => F ((false ^^ p e)::q),ih (sc true e) fun q => F ((true ^^ p e)::q)]
    cases p e
    · rfl
    · exact half_comm _ _

lemma Lw_half {n : ℕ} : ∀ {F F0 F1 : List Bool → Ω → Y},
    (∀ q, ν.map (F q) = half (ν.map (F0 q)) (ν.map (F1 q))) → Lw ν n F = half (Lw ν n F0) (Lw ν n F1) := by
  induction n with
  | zero => exact fun h => h []
  | succ n ih =>
    intro F F0 F1 h
    rw [Lw,Lw,Lw,ih fun q => h (false::q),ih fun q => h (true::q),half_four]

lemma Lw_const {n : ℕ} {L : Measure Y} : ∀ {F : List Bool → Ω → Y}, (∀ q, ν.map (F q) = L) →
    Lw ν n F = L := by
  induction n with
  | zero => exact fun h => h []
  | succ n ih => intro F h; rw [Lw,ih fun q => h _,ih fun q => h _,half_self]

lemma Lw_snoc {n : ℕ} : ∀ (F : List Bool → Ω → Y),
    Lw ν (n+1) F = half (Lw ν n fun q => F (q++[false])) (Lw ν n fun q => F (q++[true])) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro F
    rw [Lw,ih,ih,half_four]; rfl

lemma Lw_prob [IsProbabilityMeasure ν] {n : ℕ} : ∀ {F : List Bool → Ω → Y}, (∀ q, Measurable (F q)) →
    IsProbabilityMeasure (Lw ν n F) := by
  induction n with
  | zero => exact fun h => (Measure.isProbabilityMeasure_map_iff (h []).aemeasurable).2 inferInstance
  | succ n ih =>
    intro F h
    have := ih fun q => h (false::q)
    have := ih fun q => h (true::q)
    exact half_prob _ _

end Mean

/-! ### The space of all maps and the three relations -/

instance (n : ℕ) : SecondCountableTopology (Equiv.Perm (St n)) := inferInstance
instance : SecondCountableTopology Gc := by
  have : SecondCountableTopology Mt.Pm := inferInstance
  exact TopologicalSpace.Subtype.secondCountableTopology _
instance : Countable GS.G := by
  have : Countable (FreeGroup Bool) := Quot.mk_surjective.countable
  exact Quotient.mk_surjective.countable

/-- The space of all maps from the group G to its closure. -/
abbrev XX := GS.G → Gc

instance : BorelSpace XX := inferInstance
instance : T2Space XX := inferInstance
instance : CompactSpace XX := inferInstance
instance : CompactSpace (ProbabilityMeasure XX) := inferInstance
instance : TopologicalSpace.PseudoMetrizableSpace XX := inferInstance
instance : TopologicalSpace.PseudoMetrizableSpace (ProbabilityMeasure XX) := inferInstance

/-- (L1), moving the base point: F ↦ F(·g)F(g)⁻¹. -/
def b1 (g : GS.G) (F : XX) : XX := fun g' => F (g'*g)*(F g)⁻¹
/-- (L2), the rules: F ↦ F(·|_c). -/
noncomputable def b2 (c : Bool) (F : XX) : XX := fun g => F (se c g)
/-- (L3), descent: F ↦ F(·)|_y. -/
noncomputable def b3 (y : Bool) (F : XX) : XX := fun g => sC y (F g)

lemma cont_b1 (g : GS.G) : Continuous (b1 g) :=
  continuous_pi fun g' => (continuous_apply (g'*g)).mul (continuous_apply g).inv
lemma cont_b2 (c : Bool) : Continuous (b2 c) := continuous_pi fun g => continuous_apply (se c g)
lemma cont_b3 (y : Bool) : Continuous (b3 y) :=
  continuous_pi fun g => (cont_sC y).comp (continuous_apply g)

/-- An admissible law: invariant under the maps in (L1), under the mean in (L2) and under the map
in (L3). -/
def Adm (Λ : Measure XX) : Prop :=
  (∀ g, Λ.map (b1 g) = Λ) ∧ half (Λ.map (b2 false)) (Λ.map (b2 true)) = Λ ∧
    half (Λ.map (b3 false)) (Λ.map (b3 true)) = Λ

/-- The section of an element of G at a string. -/
noncomputable def seL : List Bool → GS.G → GS.G
  | [], g => g
  | c::v, g => seL v (se c g)

lemma ga_seL (v : List Bool) : ∀ g, ga (seL v g) = sv v (ga g) := by
  induction v with
  | nil => exact fun _ => rfl
  | cons c v ih => intro g; rw [seL,ih,← ga_se]; rfl

lemma ch_eq {g h : GS.G} (e : X (ga g) = X (ga h)) : ch g = ch h := by
  rw [X_ga,X_ga] at e; exact_mod_cast e

lemma ch_seL (q : List Bool) (g g' : GS.G) :
    ch (seL q (g'*g)) = ch (seL (gl (ga g) q) g')+ch (seL q g) := by
  rw [← ch_mul]
  exact ch_eq (by rw [map_mul,ga_seL,ga_seL,ga_seL,map_mul,sv_mul])

/-! ### The real laws -/

/-- The real map F_p(g) = g|_p. -/
noncomputable def Fr (q : List Bool) : XX := fun g => ofA (sv q (ga g)) (sv_mem (ga_mem g) q)
/-- The real law Λ_h: the law of F_p for a fair string p of length h. -/
noncomputable def Lr (n : ℕ) : Measure XX := Lw (Measure.dirac ()) n fun q _ => Fr q

lemma au_Fr (q : List Bool) (g : GS.G) : au' (Fr q g) = sv q (ga g) := au_of _

/-- **The real laws satisfy (L1).** -/
theorem real_one (n : ℕ) (g : GS.G) : (Lr n).map (b1 g) = Lr n := by
  rw [Lr,Lw_map (cont_b1 g).measurable fun q => measurable_const]
  have : (fun q => b1 g∘fun _ : Unit => Fr q) = fun q => (fun q (_ : Unit) => Fr q) (gl (ga g) q) := by
    funext q _ g'
    refine au_inj ?_
    show au' (Fr q (g'*g)*(Fr q g)⁻¹) = _
    rw [au_mul,au_inv,au_Fr,au_Fr,au_Fr,map_mul,sv_mul,mul_inv_cancel_right]
  rw [this,Lw_shift (ga g) fun q _ => Fr q]

/-- **The real laws satisfy (L2).** -/
theorem real_two (n : ℕ) : Lr (n+1) = half ((Lr n).map (b2 false)) ((Lr n).map (b2 true)) := by
  have e : ∀ c, (Lr n).map (b2 c) = Lw (Measure.dirac ()) n fun q _ => Fr (c::q) := fun c => by
    rw [Lr,Lw_map (cont_b2 c).measurable fun q => measurable_const]
    congr 1
    funext q _ g
    refine au_inj ?_
    show au' (Fr q (se c g)) = _
    rw [au_Fr,au_Fr,← ga_se]; rfl
  rw [e,e]; rfl

/-- **The real laws satisfy (L3).** -/
theorem real_three (n : ℕ) : Lr (n+1) = half ((Lr n).map (b3 false)) ((Lr n).map (b3 true)) := by
  have e : ∀ c, (Lr n).map (b3 c) = Lw (Measure.dirac ()) n fun q _ => Fr (q++[c]) := fun c => by
    rw [Lr,Lw_map (cont_b3 c).measurable fun q => measurable_const]
    congr 1
    funext q _ g
    refine au_inj ?_
    show au' (sC c (Fr q g)) = _
    rw [au_sC,au_Fr,au_Fr,sv_append]; rfl
  rw [e,e]; exact Lw_snoc _

instance (n : ℕ) : IsProbabilityMeasure (Lr n) := Lw_prob fun _ => measurable_const

/-! ### Limits of the averages -/

/-- The average of Λ₁, …, Λ_{N+1}. -/
noncomputable def avM (Λ : ℕ → Measure XX) (N : ℕ) : Measure XX :=
  ((N:ℝ≥0∞)+1)⁻¹•∑ i ∈ Finset.range (N+1), Λ (i+1)

instance avM_prob (Λ : ℕ → Measure XX) [∀ n, IsProbabilityMeasure (Λ n)] (N : ℕ) :
    IsProbabilityMeasure (avM Λ N) := ⟨by
  rw [avM,smul_apply,sum_apply]
  simp only [measure_univ,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,smul_eq_mul]
  rw [Nat.cast_add,Nat.cast_one]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

/-- The average as an element of the space of laws. -/
noncomputable def avP (Λs : ℕ → Measure XX) [∀ n, IsProbabilityMeasure (Λs n)] (N : ℕ) :
    ProbabilityMeasure XX := ⟨avM Λs N,avM_prob _ _⟩

/-- Λ is a limit of the averages (Λ₁ + … + Λ_N)/N. -/
def IsLm (Λs : ℕ → Measure XX) [∀ n, IsProbabilityMeasure (Λs n)] (Λ : ProbabilityMeasure XX) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun j => avP Λs (φ j)) atTop (𝓝 Λ)

/-- Limits exist, by compactness. -/
theorem lim_ex (Λs : ℕ → Measure XX) [∀ n, IsProbabilityMeasure (Λs n)] : ∃ Λ, IsLm Λs Λ := by
  obtain ⟨Λ,φ,h1,h2⟩ := CompactSpace.tendsto_subseq (avP Λs)
  exact ⟨Λ,φ,h1,h2⟩

open scoped BoundedContinuousFunction

lemma avM_int (Λs : ℕ → Measure XX) [∀ n, IsProbabilityMeasure (Λs n)] (N : ℕ) (f : XX →ᵇ ℝ) :
    ∫ x, f x ∂avM Λs N = ((N:ℝ)+1)⁻¹*∑ i ∈ Finset.range (N+1), ∫ x, f x ∂Λs (i+1) := by
  rw [avM,integral_smul_measure,integral_finsetSum_measure fun i _ => f.integrable _,smul_eq_mul]
  congr 1
  rw [ENNReal.toReal_inv,ENNReal.toReal_add (by simp) (by simp)]; simp

/-- If the integrals of f and f′ differ by numbers whose averages tend to 0, the limit has the same
integrals. -/
lemma lim_eq {Λs : ℕ → Measure XX} [∀ n, IsProbabilityMeasure (Λs n)] {Λ : ProbabilityMeasure XX}
    (h : IsLm Λs Λ) (f f' : XX →ᵇ ℝ) {C : ℝ}
    (hC : ∀ N, |∑ i ∈ Finset.range (N+1), (∫ x, f x ∂Λs (i+1)-∫ x, f' x ∂Λs (i+1))| ≤ C) :
    ∫ x, f x ∂(Λ:Measure XX) = ∫ x, f' x ∂(Λ:Measure XX) := by
  obtain ⟨φ,h1,h2⟩ := h
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h2
  have a := (h2 f).sub (h2 f')
  have z : Tendsto (fun j => ∫ x, f x ∂avM Λs (φ j)-∫ x, f' x ∂avM Λs (φ j)) atTop (𝓝 0) := by
    have t : Tendsto (fun j => C/((φ j:ℝ)+1)) atTop (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat C).comp
        ((tendsto_add_atTop_nat 1).comp h1.tendsto_atTop)).congr fun j => by simp
    refine squeeze_zero_norm (fun j => ?_) t
    rw [avM_int,avM_int,← mul_sub,← Finset.sum_sub_distrib,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (by positivity),inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hC _) (by positivity)
  exact sub_eq_zero.1 (tendsto_nhds_unique a z)

/-- The mean of f∘S and f∘T. -/
noncomputable def mf {S T : XX → XX} (hS : Continuous S) (hT : Continuous T) (f : XX →ᵇ ℝ) : XX →ᵇ ℝ :=
  (1/2:ℝ)•(f.compContinuous ⟨S,hS⟩+f.compContinuous ⟨T,hT⟩)

lemma mf_int {S T : XX → XX} (hS : Continuous S) (hT : Continuous T) (f : XX →ᵇ ℝ) (Λ : Measure XX)
    [IsProbabilityMeasure Λ] : ∫ x, mf hS hT f x ∂Λ = ∫ x, f x ∂half (Λ.map S) (Λ.map T) := by
  have pS : IsProbabilityMeasure (Λ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.measurable.aemeasurable).2 inferInstance
  have pT : IsProbabilityMeasure (Λ.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable).2 inferInstance
  rw [half,integral_smul_measure,integral_add_measure (f.integrable _) (f.integrable _),
    integral_map hS.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hT.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have e : ∀ x, mf hS hT f x = (1/2:ℝ)*(f (S x)+f (T x)) := fun _ => rfl
  simp only [e]
  have a : ∫ x, (f (S x)+f (T x)) ∂Λ = ∫ x, f (S x) ∂Λ+∫ x, f (T x) ∂Λ :=
    integral_add ((f.compContinuous ⟨S,hS⟩).integrable Λ) ((f.compContinuous ⟨T,hT⟩).integrable Λ)
  rw [integral_const_mul,a]
  simp

lemma half_lim {Λs : ℕ → Measure XX} [∀ n, IsProbabilityMeasure (Λs n)] {Λ : ProbabilityMeasure XX}
    (h : IsLm Λs Λ) {S T : XX → XX} (hS : Continuous S) (hT : Continuous T)
    (hs : (∀ n, half ((Λs n).map S) ((Λs n).map T) = Λs n) ∨
      ∀ n, half ((Λs n).map S) ((Λs n).map T) = Λs (n+1)) :
    half ((Λ:Measure XX).map S) ((Λ:Measure XX).map T) = Λ := by
  have pS : IsProbabilityMeasure ((Λ:Measure XX).map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.measurable.aemeasurable).2 inferInstance
  have pT : IsProbabilityMeasure ((Λ:Measure XX).map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [← mf_int hS hT]
  symm
  refine lim_eq (C := 2*‖f‖) h f (mf hS hT f) fun N => ?_
  simp only [mf_int hS hT]
  have b : ∀ n, |∫ x, f x ∂Λs n| ≤ ‖f‖ := fun n => by
    have := f.norm_integral_le_norm (Λs n); rwa [Real.norm_eq_abs] at this
  rcases hs with g | g
  · simp only [g,sub_self,Finset.sum_const_zero,abs_zero]; positivity
  · simp only [g]
    rw [Finset.sum_range_sub' fun i => ∫ x, f x ∂Λs (i+1)]
    refine (abs_sub _ _).trans ?_
    have := b (0+1); have := b (N+1+1); linarith

/-- A law of F(g) that is the same at every height is the law of F(g) under every limit. -/
lemma eval_lim {Λs : ℕ → Measure XX} [∀ n, IsProbabilityMeasure (Λs n)] {Λ : ProbabilityMeasure XX}
    (h : IsLm Λs Λ) (g : GS.G) {L : Measure Gc} (hL : ∀ n, (Λs n).map (fun F => F g) = L) :
    (Λ:Measure XX).map (fun F => F g) = L := by
  have m : Continuous fun F : XX => F g := continuous_apply g
  have pL : IsProbabilityMeasure L := by
    rw [← hL 0]; exact (Measure.isProbabilityMeasure_map_iff m.measurable.aemeasurable).2 inferInstance
  have pM : IsProbabilityMeasure ((Λ:Measure XX).map fun F => F g) :=
    (Measure.isProbabilityMeasure_map_iff m.measurable.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map m.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have := lim_eq (C := 0) h (f.compContinuous ⟨_,m⟩) (BoundedContinuousFunction.const _ (∫ x, f x ∂L))
    fun N => by
      have : ∀ n, ∫ x, (f.compContinuous ⟨_,m⟩) x ∂Λs n = ∫ x, f x ∂L := fun n => by
        rw [← hL n,integral_map m.measurable.aemeasurable f.continuous.aestronglyMeasurable]; rfl
      simp only [this]
      simp
  simpa using this

/-- Limits of laws with the three relations are admissible. -/
theorem adm_lim {Λs : ℕ → Measure XX} [∀ n, IsProbabilityMeasure (Λs n)] {Λ : ProbabilityMeasure XX}
    (h : IsLm Λs Λ) (h1 : ∀ n g, (Λs n).map (b1 g) = Λs n)
    (h2 : ∀ n, half ((Λs n).map (b2 false)) ((Λs n).map (b2 true)) = Λs (n+1))
    (h3 : (∀ n, half ((Λs n).map (b3 false)) ((Λs n).map (b3 true)) = Λs n) ∨
      ∀ n, half ((Λs n).map (b3 false)) ((Λs n).map (b3 true)) = Λs (n+1)) : Adm Λ := by
  refine ⟨fun g => ?_,half_lim h (cont_b2 _) (cont_b2 _) (Or.inr h2),half_lim h (cont_b3 _) (cont_b3 _) h3⟩
  rw [← half_self ((Λ:Measure XX).map (b1 g))]
  exact half_lim h (cont_b1 g) (cont_b1 g) (Or.inl fun n => by rw [half_self,h1])

/-- **Every limit of the averages of the real laws is admissible.** -/
theorem real_adm {Λ : ProbabilityMeasure XX} (h : IsLm Lr Λ) : Adm Λ :=
  adm_lim h real_one (fun n => (real_two n).symm) (Or.inr fun n => (real_three n).symm)

end Kol.Ev
#print axioms Kol.Ev.real_adm
#print axioms Kol.Ev.lim_ex
#print axioms Kol.Ev.Lw_sum
