import BcSpan
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.InductiveDimension.Classes
import Foundations.Dynamics.Ergodic.MutuallySingular

/-!
# structure/balanced-columns, Sections 1.4 and 5: Theorem 2

* `HH hS`: the space H(Y), the locally constant functions Y → ℚ modulo the functions f − f∘S;
* `rank_span`: if for arbitrarily large k the k-starts of Y have at most c phases, the values of an
  invariant function at the closed and open sets span a space of dimension at most c;
* `Zs_closed`, `Zs_inv`: the set Z is closed and invariant;
* `theorem_two`: **Theorem 2**, dim H(Z) ≤ c₀;
* `theorem_two_laws`: at most c₀ ergodic laws on Z;
* `theorem_two_values`: the probabilities of the closed and open sets under a law on Z span a space of
  dimension at most c₀ over ℚ.
-/

namespace Kol.Bc
open Finset Filter Topology Oa Module MeasureTheory
open Kol.Strips Kol.DZ Kol.TT Kol.TZ Kol.OM

variable {k c : ℕ} {Y : Set (ℤ → Bool)}
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- For arbitrarily large k the k-starts of Y have at most c phases, and not all phases. -/
def Few (Y : Set (ℤ → Bool)) (c : ℕ) : Prop :=
  ∃ᶠ k : ℕ in atTop, ∃ V : Finset (List.Vector Bool k),
    (∀ y ∈ Y, St k y → (⟨DZ.kp k y,DZ.length_kp k y⟩ : List.Vector Bool k) ∈ V) ∧ V ≠ univ ∧ V.card ≤ c

/-- The span of all values. -/
theorem rank_span (F : Inv Y M) (hY : Y ⊆ Xs) (few : Few Y c)
    (top : Submodule.span K (F.m '' {A | IsClopen A}) = ⊤) : Module.rank K M ≤ c := by
  classical
  have ev : ∀ h : M, ∃ n, ∀ k ≥ n, h ∈ F.Sp K k := by
    intro h
    have hh : h ∈ Submodule.span K (F.m '' {A | IsClopen A}) := by rw [top]; trivial
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A,cA,rfl⟩ := hx
      obtain ⟨n,hn⟩ := exists_win cA
      exact ⟨n,fun k hk => F.mem_span hY cA (hn.mono hk)⟩
    | zero => exact ⟨0,fun k _ => zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx; obtain ⟨b,hb⟩ := hy
      exact ⟨max a b,fun k hk => add_mem (ha k (by omega)) (hb k (by omega))⟩
    | smul r x _ hx =>
      obtain ⟨a,ha⟩ := hx
      exact ⟨a,fun k hk => Submodule.smul_mem _ _ (ha k hk)⟩
  choose n hn using ev
  refine rank_le fun s li => ?_
  obtain ⟨k,hk,V,hV,V0,Vc⟩ := frequently_atTop.1 few (s.sup n)
  have fd : FiniteDimensional K (F.Sp K k) := FiniteDimensional.span_of_finite K (Set.finite_range _)
  let f : s → F.Sp K k := fun i => ⟨i,hn i k ((le_sup i.2).trans hk)⟩
  have lf : LinearIndependent K f := LinearIndependent.of_comp (F.Sp K k).subtype li
  have := lf.fintype_card_le_finrank
  rw [Fintype.card_coe] at this
  exact this.trans ((F.span_le hY hV V0).trans Vc)

/-- The invariant function with values in the span. -/
theorem rank_values (F : Inv Y M) (hY : Y ⊆ Xs) (few : Few Y c) :
    Module.rank K (Submodule.span K (F.m '' {A | IsClopen A})) ≤ c := by
  classical
  let W := Submodule.span K (F.m '' {A | IsClopen A})
  have hW : ∀ A, IsClopen A → F.m A ∈ W := fun A h => Submodule.subset_span ⟨A,h,rfl⟩
  let G : Inv Y W :=
    { m := fun A => if h : IsClopen A then ⟨F.m A,hW A h⟩ else 0
      congr := fun A B a b h => by
        rw [dite_eq_left a,dite_eq_left b]; exact Subtype.ext (F.congr A B a b h)
      add := fun A B a b h => by
        rw [dite_eq_left a,dite_eq_left b,dite_eq_left (a.union b)]; exact Subtype.ext (F.add A B a b h)
      shift := fun A n a => by
        rw [dite_eq_left a,dite_eq_left (clopen_zsh a n)]; exact Subtype.ext (F.shift A n a) }
  have gm : ∀ A (h : IsClopen A), G.m A = ⟨F.m A,hW A h⟩ := fun A h => dite_eq_left h
  refine rank_span G hY few ?_
  apply Submodule.map_injective_of_injective W.injective_subtype
  rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype,← Set.image_comp]
  refine congrArg (Submodule.span K) (Set.image_congr fun A h => ?_)
  exact congrArg Subtype.val (gm A h)

/-! ### The space H(Y) -/

/-- The shift on Y. -/
def shY (hS : ∀ y ∈ Y, zsh 1 y ∈ Y) : C(Y,Y) :=
  ⟨fun y => ⟨zsh 1 y,hS _ y.2⟩,by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply (i+1)).comp continuous_subtype_val⟩

/-- The functions f − f∘S. -/
def CobY (hS : ∀ y ∈ Y, zsh 1 y ∈ Y) : Submodule ℚ (LocallyConstant Y ℚ) :=
  LinearMap.range (LinearMap.id-LocallyConstant.comapₗ ℚ (shY hS))

/-- **The space H(Y).** -/
abbrev HH (hS : ∀ y ∈ Y, zsh 1 y ∈ Y) : Type := LocallyConstant Y ℚ ⧸ CobY hS

/-- The trace on Y. -/
def tr (Y A : Set (ℤ → Bool)) : Set Y := Subtype.val ⁻¹' A

lemma clopen_tr {A : Set (ℤ → Bool)} (h : IsClopen A) : IsClopen (tr Y A) :=
  h.preimage continuous_subtype_val

open Classical in
/-- The class of the function that is 1 on A and 0 elsewhere. -/
noncomputable def cls (hS : ∀ y ∈ Y, zsh 1 y ∈ Y) (A : Set (ℤ → Bool)) : HH hS :=
  if h : IsClopen A then (CobY hS).mkQ (LocallyConstant.charFn ℚ (clopen_tr h)) else 0

lemma cls_eq (hS : ∀ y ∈ Y, zsh 1 y ∈ Y) {A : Set (ℤ → Bool)} (h : IsClopen A) :
    cls hS A = (CobY hS).mkQ (LocallyConstant.charFn ℚ (clopen_tr h)) := dite_eq_left h

open Classical in
lemma cf {U : Set Y} (h : IsClopen U) (y : Y) :
    (LocallyConstant.charFn ℚ h : Y → ℚ) y = if y ∈ U then 1 else 0 := rfl

lemma cls_shift_one (hS : ∀ y ∈ Y, zsh 1 y ∈ Y) {A : Set (ℤ → Bool)} (h : IsClopen A) :
    cls hS (zsh 1 ⁻¹' A) = cls hS A := by
  rw [cls_eq hS h,cls_eq hS (clopen_zsh h 1),eq_comm,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  refine ⟨LocallyConstant.charFn ℚ (clopen_tr h),?_⟩
  ext y
  rfl

lemma cls_shift (hS : ∀ y ∈ Y, zsh 1 y ∈ Y) (n : ℕ) : ∀ {A : Set (ℤ → Bool)}, IsClopen A →
    cls hS (zsh (n:ℤ) ⁻¹' A) = cls hS A := by
  induction n with
  | zero => intro A _; congr 1; ext y; simp [zsh_zero]
  | succ n ih =>
    intro A h
    rw [← ih h,← cls_shift_one hS (clopen_zsh h n)]
    congr 1; ext y
    simp only [Set.mem_preimage,zsh_zsh]
    rw [Nat.cast_succ]

open Classical in
/-- The class as an invariant function. -/
noncomputable def clsInv (hS : ∀ y ∈ Y, zsh 1 y ∈ Y) : Inv Y (HH hS) where
  m := cls hS
  congr A B a b h := by
    rw [cls_eq hS a,cls_eq hS b]
    congr 1; ext y
    have : y ∈ tr Y A ↔ y ∈ tr Y B := h y y.2
    rw [cf,cf]; exact ite_congr (propext this) (fun _ => rfl) fun _ => rfl
  add A B a b h := by
    rw [cls_eq hS a,cls_eq hS b,cls_eq hS (a.union b),← map_add]
    congr 1; ext y
    have u : y ∈ tr Y (A ∪ B) ↔ y ∈ tr Y A ∨ y ∈ tr Y B := Iff.rfl
    have d : y ∈ tr Y A → y ∉ tr Y B := h y y.2
    rw [LocallyConstant.coe_add,Pi.add_apply,cf,cf,cf]
    by_cases p : y ∈ tr Y A
    · rw [ite_eq_left (u.2 (Or.inl p)),ite_eq_left p,ite_eq_right (d p),add_zero]
    by_cases q : y ∈ tr Y B
    · rw [ite_eq_left (u.2 (Or.inr q)),ite_eq_left q,ite_eq_right p,zero_add]
    · rw [ite_eq_right fun t => (u.1 t).elim p q,ite_eq_right q,ite_eq_right p,add_zero]
  shift A n a := by
    obtain ⟨m,rfl | rfl⟩ := n.eq_nat_or_neg
    · exact cls_shift hS m a
    · rw [← cls_shift hS m (clopen_zsh a _)]
      congr 1; ext y
      simp [zsh_zsh,zsh_zero]

/-- A closed and open subset of Y is the trace of a closed and open set. -/
lemma exists_tr (hY : IsClosed Y) {U : Set Y} (hU : IsClopen U) : ∃ A, IsClopen A ∧ tr Y A = U := by
  have c1 : IsClosed (Subtype.val '' U) := hY.isClosedEmbedding_subtypeVal.isClosedMap _ hU.1
  have c2 : IsClosed (Subtype.val '' Uᶜ) := hY.isClosedEmbedding_subtypeVal.isClosedMap _ hU.compl.1
  obtain ⟨A,cA,h1,h2⟩ := exists_clopen_of_closed_subset_open c1 c2.isOpen_compl (by
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
    exact hv (Subtype.ext e ▸ hu))
  refine ⟨A,cA,?_⟩
  ext y
  constructor
  · intro h
    by_contra n
    exact h2 h ⟨y,n,rfl⟩
  · exact fun h => h1 ⟨y,h,rfl⟩

lemma cls_top (hY : IsClosed Y) (hS : ∀ y ∈ Y, zsh 1 y ∈ Y) :
    Submodule.span ℚ ((clsInv hS).m '' {A | IsClopen A}) = ⊤ := by
  classical
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  rw [eq_top_iff]
  rintro h -
  obtain ⟨f,rfl⟩ := Submodule.mkQ_surjective _ h
  have fin := f.range_finite
  have e : f = ∑ v ∈ fin.toFinset, v • LocallyConstant.charFn ℚ (f.isLocallyConstant.isClopen_fiber v) := by
    ext y
    rw [← LocallyConstant.coeFnAddMonoidHom_apply (∑ v ∈ fin.toFinset, _),map_sum,Finset.sum_apply]
    rw [sum_eq_single (f y)]
    · simp [LocallyConstant.coe_charFn,Set.indicator]
    · intro v _ hv
      simp [LocallyConstant.coe_charFn,Set.indicator,hv.symm]
    · intro n; exact absurd (fin.mem_toFinset.2 ⟨y,rfl⟩) n
  rw [e,map_sum]
  refine Submodule.sum_mem _ fun v _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  obtain ⟨A,cA,hA⟩ := exists_tr hY (f.isLocallyConstant.isClopen_fiber v)
  refine ⟨A,cA,(cls_eq hS cA).trans ?_⟩
  congr 1; ext y
  simp only [LocallyConstant.coe_charFn,hA]

/-- dim H(Y) ≤ c. -/
theorem dim_le (hY : IsClosed Y) (hX : Y ⊆ Xs) (hS : ∀ y ∈ Y, zsh 1 y ∈ Y) (few : Few Y c) :
    Module.rank ℚ (HH hS) ≤ c := rank_span (clsInv hS) hX few (cls_top hY hS)

/-! ### Ergodic laws -/

/-- The closed and open sets determine a finite measure. -/
lemma ext_clopen {μ ν : Measure (ℤ → Bool)} [IsFiniteMeasure μ]
    (h : ∀ A, IsClopen A → μ A = ν A) : μ = ν := by
  refine ext_of_generate_finite {A : Set (ℤ → Bool) | IsClopen A} ?_ ?_ (fun A hA => h A hA)
    (h _ isClopen_univ)
  · rw [BorelSpace.measurable_eq (α := ℤ → Bool)]
    exact isTopologicalBasis_isClopen.borel_eq_generateFrom
  · exact fun A a B b _ => a.inter b

/-- Different ergodic laws are linearly independent on the closed and open sets. -/
lemma laws_indep {S : Finset (Measure (ℤ → Bool))} (h : ∀ μ ∈ S, IsProbabilityMeasure μ ∧ Ergodic (zsh 1) μ)
    {c : S → ℝ} (z : ∀ A, IsClopen A → ∑ i : S, c i*i.1.real A = 0) : c = 0 := by
  classical
  have pr : ∀ i : S, IsProbabilityMeasure i.1 := fun i => (h i i.2).1
  let P : Measure (ℤ → Bool) := ∑ i : S, ENNReal.ofReal (c i) • i.1
  let N : Measure (ℤ → Bool) := ∑ i : S, ENNReal.ofReal (-c i) • i.1
  have val : ∀ (d : S → ℝ) A, (∑ i : S, ENNReal.ofReal (d i) • i.1) A =
      ENNReal.ofReal (∑ i : S, max (d i) 0*i.1.real A) := by
    intro d A
    rw [sum_apply,ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_apply,smul_eq_mul,ENNReal.ofReal_mul (le_max_right _ _),ofReal_measureReal]
    congr 1
    rcases le_total (d i) 0 with q | q
    · rw [max_eq_right q,ENNReal.ofReal_of_nonpos q,ENNReal.ofReal_zero]
    · rw [max_eq_left q]
  have fP : IsFiniteMeasure P := ⟨by rw [val]; exact ENNReal.ofReal_lt_top⟩
  have PN : P = N := ext_clopen fun A cA => by
    rw [val,val]
    congr 1
    rw [← sub_eq_zero,← sum_sub_distrib]
    refine Eq.trans ?_ (z A cA)
    refine sum_congr rfl fun i _ => ?_
    rcases le_total (c i) 0 with q | q
    · rw [max_eq_right q,max_eq_left (by linarith)]; ring
    · rw [max_eq_left q,max_eq_right (by linarith)]; ring
  funext i
  have sing : ∀ j : S, j ≠ i → i.1 ⟂ₘ j.1 := fun j n =>
    (h i i.2).2.mutuallySingular_of_ne (h j j.2).2 fun e => n (Subtype.ext e.symm)
  choose! U mU U1 U2 using sing
  let B : Set (ℤ → Bool) := (⋃ j ∈ (univ.erase i : Finset S), U j)ᶜ
  have B1 : i.1 (Bᶜ) = 0 := by
    rw [compl_compl]
    exact (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun j hj => U1 j (ne_of_mem_erase hj)
  have B2 : ∀ j ≠ i, j.1 B = 0 := fun j n =>
    measure_mono_null (Set.compl_subset_compl.2 (Set.subset_biUnion_of_mem (u := U)
      (show j ∈ (univ.erase i : Finset S) from mem_erase.2 ⟨n,mem_univ _⟩))) (U2 j n)
  have B3 : i.1 B = 1 := by
    have mB : MeasurableSet B := (Finset.measurableSet_biUnion _ fun j hj => mU j (ne_of_mem_erase hj)).compl
    exact (prob_compl_eq_zero_iff mB).1 B1
  have at' : ∀ d : S → ℝ, (∑ i : S, ENNReal.ofReal (d i) • i.1) B = ENNReal.ofReal (d i) := by
    intro d
    rw [sum_apply,sum_eq_single i]
    · rw [smul_apply,B3,smul_eq_mul,mul_one]
    · intro j _ n; rw [smul_apply,B2 j n,smul_zero]
    · intro n; exact absurd (mem_univ _) n
  have e := congrArg (fun μ : Measure (ℤ → Bool) => μ B) PN
  change P B = N B at e
  rw [at',at'] at e
  rcases le_total (c i) 0 with q | q
  · rw [ENNReal.ofReal_of_nonpos q,eq_comm,ENNReal.ofReal_eq_zero] at e
    change c i = 0; linarith
  · rw [ENNReal.ofReal_of_nonpos (p := -c i) (by linarith),ENNReal.ofReal_eq_zero] at e
    change c i = 0; linarith

/-- Several laws on Y as one invariant function. -/
noncomputable def lawsInv (hX : Y ⊆ Xs) {S : Finset (Measure (ℤ → Bool))}
    (h : ∀ μ ∈ S, IsProbabilityMeasure μ ∧ Ergodic (zsh 1) μ ∧ μ Yᶜ = 0) : Inv Y (S → ℝ) where
  m A i := i.1.real A
  congr A B a b e := funext fun i => by
    have := (h i i.2).1
    exact (lawInv hX (h i i.2).2.1.toMeasurePreserving (h i i.2).2.2).congr A B a b e
  add A B a b e := funext fun i => by
    have := (h i i.2).1
    exact (lawInv hX (h i i.2).2.1.toMeasurePreserving (h i i.2).2.2).add A B a b e
  shift A n a := funext fun i => by
    have := (h i i.2).1
    exact (lawInv hX (h i i.2).2.1.toMeasurePreserving (h i i.2).2.2).shift A n a

/-- At most c ergodic laws. -/
theorem laws_le (hX : Y ⊆ Xs) (few : Few Y c) {S : Finset (Measure (ℤ → Bool))}
    (h : ∀ μ ∈ S, IsProbabilityMeasure μ ∧ Ergodic (zsh 1) μ ∧ μ Yᶜ = 0) : S.card ≤ c := by
  classical
  have top : Submodule.span ℝ ((lawsInv hX h).m '' {A | IsClopen A}) = ⊤ := by
    by_contra n
    obtain ⟨φ,f0,hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have ex : ∀ v : S → ℝ, φ v = ∑ i, φ (Pi.single i 1)*v i := fun v => by
      conv_lhs => rw [pi_eq_sum_univ' v]
      rw [map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul,smul_eq_mul,mul_comm]
    have := laws_indep (S := S) (fun μ hμ => ⟨(h μ hμ).1,(h μ hμ).2.1⟩) (c := fun i => φ (Pi.single i 1))
      fun A cA => by
        have := hf (Submodule.subset_span ⟨A,cA,rfl⟩)
        rw [LinearMap.mem_ker,ex] at this
        exact this
    refine f0 (LinearMap.ext fun v => ?_)
    rw [ex]
    exact sum_eq_zero fun i _ => by rw [congrFun this i]; simp
  have := rank_span (lawsInv hX h) hX few top
  rw [rank_fun',Fintype.card_coe] at this
  exact_mod_cast this

/-! ### The set Z -/

lemma Zs_inv : ∀ y ∈ Zs, zsh 1 y ∈ Zs := by
  rintro _ ⟨x,hx,h0,h1,rfl⟩
  have hN := noTri_of_mem_Xs (Yh_Xs hx)
  refine ⟨zsh (rs x 1) x,OM.zsh_mem_Yh hx _,isRS_zsh.2 (by rw [zero_add]; exact isRS_rs hN h0 _),?_,
    Dz_shift hN h0 1⟩
  rw [cpl_zsh]
  exact OM.zsh_mem_Yh h1 _

lemma Zs_closed : IsClosed Zs := by
  have e : Zs = Dz '' (FC.Yh ∩ (OM.cpl ⁻¹' FC.Yh ∩ Bs)) := by
    ext y
    constructor
    · rintro ⟨x,hx,h0,h1,rfl⟩; exact ⟨x,⟨hx,h1,h0⟩,rfl⟩
    · rintro ⟨x,⟨hx,h1,h0⟩,rfl⟩; exact ⟨x,hx,h0,h1,rfl⟩
  rw [e]
  have cY : IsClosed FC.Yh := BY.closed
  exact ((cY.inter ((cY.preimage continuous_cpl).inter isClopen_Bs.1)).isCompact.image
    continuous_Dz).isClosed

/-- lim inf (v(k+1) − v(k)) ≤ c gives few phases over Z. -/
lemma few_Zs (h : ∃ᶠ k : ℕ in atTop, count (k+1) ≤ count k+c) : Few Zs c := by
  classical
  refine (h.and_eventually (eventually_ge_atTop (c+1))).mono fun k hk => ?_
  have ve := Vt_card (V := branches k) fun _ => branches_length
  have cr := count_real k
  have b : (branches k).card ≤ c := by
    have : (count (k+1):ℝ) ≤ count k+c := by exact_mod_cast hk.1
    have : ((branches k).card : ℝ) ≤ c := by rw [← cr]; linarith
    exact_mod_cast this
  refine ⟨Vt k (branches k),fun y hy hS => mem_filter.2 ⟨mem_univ _,phase_fork hy hS⟩,?_,by rwa [ve]⟩
  intro g
  rw [g,card_univ,card_vector,Fintype.card_bool] at ve
  have := k.lt_two_pow_self
  omega

/-- **Theorem 2.** -/
theorem theorem_two (h : ∃ᶠ k : ℕ in atTop, count (k+1) ≤ count k+c) :
    Module.rank ℚ (HH Zs_inv) ≤ c :=
  dim_le Zs_closed (fun _ h => Yh_Xs (Zs_Yh h)) Zs_inv (few_Zs h)

/-- **Theorem 2**, the ergodic laws. -/
theorem theorem_two_laws (h : ∃ᶠ k : ℕ in atTop, count (k+1) ≤ count k+c) :
    {μ : Measure (ℤ → Bool) | IsProbabilityMeasure μ ∧ Ergodic (zsh 1) μ ∧ μ Zsᶜ = 0}.encard ≤ c := by
  have fin : ∀ S : Finset (Measure (ℤ → Bool)), (S : Set (Measure (ℤ → Bool))) ⊆
      {μ | IsProbabilityMeasure μ ∧ Ergodic (zsh 1) μ ∧ μ Zsᶜ = 0} → S.card ≤ c := fun S hS =>
    laws_le (fun _ h => Yh_Xs (Zs_Yh h)) (few_Zs h) fun μ hμ => hS hμ
  by_contra! l
  obtain ⟨t,ht,e⟩ := Set.exists_subset_encard_eq (k := (c+1 : ℕ)) (by
    rw [Nat.cast_succ]; exact Order.add_one_le_of_lt l)
  have tf := Set.finite_of_encard_eq_coe e
  have := fin tf.toFinset (by simpa using ht)
  rw [tf.encard_eq_coe_toFinset_card] at e
  have : tf.toFinset.card = c+1 := by exact_mod_cast e
  omega

/-- **Theorem 2**, the probabilities of the closed and open sets. -/
theorem theorem_two_values (h : ∃ᶠ k : ℕ in atTop, count (k+1) ≤ count k+c)
    {μ : Measure (ℤ → Bool)} [IsProbabilityMeasure μ] (inv : MeasurePreserving (zsh 1) μ μ)
    (supp : μ Zsᶜ = 0) :
    Module.rank ℚ (Submodule.span ℚ (μ.real '' {A : Set (ℤ → Bool) | IsClopen A})) ≤ c :=
  rank_values (lawInv (fun _ h => Yh_Xs (Zs_Yh h)) inv supp) (fun _ h => Yh_Xs (Zs_Yh h)) (few_Zs h)

/-- The hypothesis from the lower limit. -/
lemma of_liminf (h : liminf (fun k => ((count (k+1)-count k : ℕ) : ℕ∞)) atTop ≤ c) :
    ∃ᶠ k : ℕ in atTop, count (k+1) ≤ count k+c := by
  have := frequently_lt_of_liminf_lt (b := ((c+1 : ℕ) : ℕ∞)) (by isBoundedDefault)
    (h.trans_lt (by exact_mod_cast Nat.lt_succ_self c))
  refine this.mono fun k hk => ?_
  have : count (k+1)-count k < c+1 := by exact_mod_cast hk
  omega

end Kol.Bc
#print axioms Kol.Bc.theorem_two
#print axioms Kol.Bc.theorem_two_laws
#print axioms Kol.Bc.theorem_two_values
#print axioms Kol.Bc.of_liminf
