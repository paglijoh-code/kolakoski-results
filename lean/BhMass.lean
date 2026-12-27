import LlErg
import LlSlow

/-! balanced-hull, Lemma 0 and Theorem 1(a): on a balanced D-invariant subshift H ≠ X every
minimal subsystem carries continuous integer functions with every mean in ℤ[1/6]. -/
namespace Kol.Bh
open List Set MeasureTheory Filter Topology Kol.TT Kol.TZ Kol.FG Kol.DZ
open Kol.OM (MinSub Lg wd_mem_Lg Lg_mono)
open Kol.FS (Ms der dc_base)
open Kol.DZ.Ray (Law_MX)

/-- (1.1) and (1.2). -/
structure Bal (H : Sh BX) : Prop where
  der : T H = H
  ne : H.1 ≠ Xs
  mean : ∀ μ ∈ DZ.Law H.1, mb μ = 3/2

/-- A chain: each member is the derivative of the next. -/
structure Chain (H : Sh BX) (c : ℕ → Sh BX) : Prop where
  min (i : ℕ) : MinSub (c i).1
  sub (i : ℕ) : (c i).1 ⊆ H.1
  step (i : ℕ) : T (c (i+1)) = c i

variable {H A A' : Sh BX} {c : ℕ → Sh BX} {f : (ℤ → Bool) → ℤ} {t s : ℝ}

lemma Chain.shift (h : Chain H c) (j : ℕ) : Chain H fun i => c (j+i) :=
  ⟨fun _ => h.min _,fun _ => h.sub _,fun _ => h.step _⟩

lemma both (h : MinSub A.1) (e : Bool) : [e] ∈ Lg A.1 := by
  obtain ⟨x,hx⟩ := h.ne
  have n := A.2.noTri x hx 0
  have k (i : ℤ) (q : x i = e) : [e] ∈ Lg A.1 := ⟨x,hx,i,by simp [wd,q]⟩
  by_contra no
  have z (i : ℤ) : x i = !e := by
    have : x i ≠ e := fun q => no (k i q)
    revert this; cases x i <;> cases e <;> simp
  exact n ⟨by rw [z,z],by rw [z,z]⟩

/-- **Lemma 0.** -/
theorem lemma_zero (hH : H.1 ≠ Xs) : ∃ h : ℕ, ∀ c, Chain H c → ∀ j, ∃ i, j ≤ i ∧ i < j+h ∧
    ¬ DZ.Sym (c (i+1)).1 := by
  by_contra! no
  refine hH (eq_Xs_of_tiles (Y := H) fun n => ⟨n,le_rfl,fun e t ht => ?_⟩)
  obtain ⟨c,C,j,fr⟩ := no n
  have key (t : List Bool) (l : t.length ≤ n) : W e t ∈ Lg (c (j+t.length)).1 := by
    induction t using List.reverseRecOn with
    | nil => exact both (C.min _) e
    | append_singleton t b ih =>
      rw [length_append,length_singleton] at l ⊢
      have k := ih (by omega)
      rw [← C.step] at k
      obtain ⟨u,hu⟩ := E_mem_of_T k
      rw [show W e (t ++ [b]) = E b (W e t) from Wf_snoc _ _ _]
      by_cases q : u = b
      · exact q ▸ hu
      · have := sym_iff.1 (fr (j+t.length) (by omega) (by omega)) _ hu
        rw [cw,← E_not_map] at this
        rwa [show (!u) = b by revert q; cases u <;> cases b <;> simp] at this
  exact Lg_mono (C.sub _) (key t ht.le)

/-- H as a base. -/
def base (h : T H = H) : Base := ⟨H.1,H.2.ne,H.2.closed,H.2.inv,H.2.sub,congrArg Subtype.val h⟩

/-- Every minimal subsystem of H is the first member of a chain. -/
theorem chain (h : T H = H) (hA : MinSub A.1) (sub : A.1 ⊆ H.1) :
    ∃ c, Chain H c ∧ c 0 = A := by
  choose g hg using FS.der_onto (base h)
  let a (i : ℕ) : Ms H.1 := g^[i] ⟨A.1,sub,hA⟩
  let sh (Z : Ms H.1) : Sh BX := ⟨Z.1,Z.2.2.ne,Z.2.2.closed,Z.2.2.inv,Z.2.1.trans H.2.sub⟩
  refine ⟨fun i => sh (a i),⟨fun i => (a i).2.2,fun i => (a i).2.1,fun i => Subtype.ext ?_⟩,
    Subtype.ext rfl⟩
  have := congrArg Subtype.val (hg (a i))
  have e : a (i+1) = g (a i) := Function.iterate_succ_apply' _ _ _
  change DD '' (a (i+1)).1 = (a i).1
  rw [e]; exact this

lemma law_mono {Y Z : Set (ℤ → Bool)} (h : Y ⊆ Z) {μ : Measure (ℤ → Bool)} (hμ : μ ∈ DZ.Law Y) :
    μ ∈ DZ.Law Z := ⟨hμ.1,hμ.2.1,measure_mono_null (compl_subset_compl.2 h) hμ.2.2⟩

/-- A continuous integer function reads a finite window. -/
theorem window (hf : Continuous f) : ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ x y, win R x = win R y → f x = f y := by
  let U (R : ℕ) : Set (ℤ → Bool) := {x | ∀ y, win R x = win R y → f x = f y}
  have mono {m n : ℕ} (h : m ≤ n) {x y : ℤ → Bool} (e : win n x = win n y) : win m x = win m y :=
    win_eq.2 (Bl_iff.2 fun k a b => Bl_iff.1 (win_eq.1 e) k (by omega) (by omega))
  have op (R : ℕ) : IsOpen (U R) := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    filter_upwards [(isClopen_win (win R x)).isOpen.mem_nhds rfl] with z hz y hy
    have hz : win R z = win R x := hz
    exact (hx z hz.symm).symm.trans (hx y (hz.symm.trans hy))
  have cov : (univ : Set (ℤ → Bool)) ⊆ ⋃ R, U R := fun x _ => by
    obtain ⟨I,u,hu,hs⟩ := isOpen_pi_iff.1 ((isOpen_discrete {f x}).preimage hf) x rfl
    refine mem_iUnion.2 ⟨I.sup Int.natAbs,fun y hy => Eq.symm (hs fun i hi => ?_)⟩
    have b : i.natAbs ≤ I.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hi
    rw [← Bl_iff.1 (win_eq.1 hy) i (by omega) (by omega)]
    exact (hu i hi).2
  obtain ⟨R,hR⟩ := isCompact_univ.elim_directed_cover U op cov
    (directed_of_isDirected_le fun m n h x hx y hy => hx y (mono h hy))
  exact ⟨R,fun n hn x y e => hR (mem_univ x) y (mono hn e)⟩

/-- The value of a window function. -/
noncomputable def rd (R : ℕ) (f : (ℤ → Bool) → ℤ) (w : Wd R) : ℤ :=
  open Classical in if h : ∃ x, win R x = w then f h.choose else 0

lemma rd_win {R : ℕ} (h : ∀ x y, win R x = win R y → f x = f y) (x : ℤ → Bool) :
    rd R f (win R x) = f x := by
  have e : ∃ y, win R y = win R x := ⟨x,rfl⟩
  rw [rd,dite_eq_left e]
  exact h _ _ e.choose_spec

lemma int_win {R : ℕ} (F : Wd R → ℤ) (μ : Measure (ℤ → Bool)) [IsFiniteMeasure μ] :
    ∫ x, (F (win R x) : ℝ) ∂μ = ∑ w, (F w : ℝ)*vv R μ w := by
  have e (x : ℤ → Bool) : (F (win R x) : ℝ) =
      ∑ w, (F w : ℝ)*(win R ⁻¹' {w}).indicator (1 : (ℤ → Bool) → ℝ) x := by
    rw [Finset.sum_eq_single (win R x)]
    · simp
    · intro w _ ne
      rw [indicator_of_notMem (show x ∉ win R ⁻¹' {w} from fun h => ne (Eq.symm h)),mul_zero]
    · simp
  simp only [e]
  rw [integral_finsetSum _ fun w _ =>
    (int_ind (isClopen_win w).isOpen.measurableSet).const_mul _]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_const_mul,integral_indicator_one (isClopen_win w).isOpen.measurableSet]
  rfl

lemma cont_win {R : ℕ} (F : Wd R → ℤ) : Continuous fun x => F (win R x) := by
  refine continuous_def.2 fun s _ => ?_
  have : (fun x => F (win R x)) ⁻¹' s = ⋃ w ∈ F ⁻¹' s, win R ⁻¹' {w} := by
    ext x; simp
  rw [this]
  exact isOpen_biUnion fun w _ => (isClopen_win w).isOpen

/-- t is the common mean of a continuous integer function under all laws on A. -/
def Mean (A : Sh BX) (t : ℝ) : Prop := ∃ f : (ℤ → Bool) → ℤ, Continuous f ∧
  ∀ μ ∈ DZ.Law A.1, ∫ x, (f x : ℝ) ∂μ = t

lemma integrable (hf : Continuous f) (μ : Measure (ℤ → Bool)) [IsFiniteMeasure μ] :
    Integrable (fun x => (f x : ℝ)) μ :=
  (continuous_of_discreteTopology.comp hf : Continuous fun x => ((f x : ℤ) : ℝ)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma Mean.one : Mean A 1 := ⟨fun _ => 1,continuous_const,fun μ hμ => by
  have := hμ.1; simp⟩

lemma Mean.comb (h : Mean A t) (k : Mean A s) (m n : ℤ) : Mean A (m*t+n*s) := by
  obtain ⟨f,cf,hf⟩ := h
  obtain ⟨g,cg,hg⟩ := k
  refine ⟨fun x => m*f x+n*g x,(continuous_const.mul cf).add (continuous_const.mul cg),
    fun μ hμ => ?_⟩
  have := hμ.1
  push_cast
  rw [integral_add ((integrable cf μ).const_mul _) ((integrable cg μ).const_mul _),
    integral_const_mul,integral_const_mul,hf μ hμ,hg μ hμ]

/-- (2.1): the lift. -/
theorem Mean.down (h : T A' = A) (hm : MinSub A'.1) (hA : ∀ μ ∈ DZ.Law A.1, mb μ = 3/2)
    (k : Mean A' t) : Mean A (kf A'*(3/2)*t) := by
  obtain ⟨f,cf,hf⟩ := k
  obtain ⟨R₁,h₁⟩ := window cf
  obtain ⟨R₂,h₂⟩ := exists_det h hm
  let R := max R₁ R₂
  have w := h₁ R (le_max_left _ _)
  refine ⟨fun x => ∑ w', (Mt A A' R (win R x) w' : ℤ)*rd R f w',
    cont_win fun v => ∑ w', (Mt A A' R v w' : ℤ)*rd R f w',fun μ hμ => ?_⟩
  have := hμ.1
  have M := lift_mem h hm hμ
  have := M.1
  have v := vecMul_vv h hm (h₂ R (le_max_right _ _)) hμ
  have a := int_win (rd R f) (DZ.lift A' μ)
  simp only [rd_win w] at a
  rw [hf _ M] at a
  rw [int_win (fun v => ∑ w', (Mt A A' R v w' : ℤ)*rd R f w') μ,a,Finset.mul_sum]
  have b : bb μ = 3/2 := hA μ hμ
  have e (w' : Wd R) : (kf A' : ℝ)*(3/2)*((rd R f w' : ℝ)*vv R (DZ.lift A' μ) w') =
      ∑ v, vv R μ v*(Mt A A' R v w' : ℝ)*rd R f w' := by
    have q := congrFun v w'
    rw [Pi.smul_apply,smul_eq_mul,b] at q
    rw [← Finset.sum_mul]
    have q' : ∑ v, vv R μ v*(Mt A A' R v w' : ℝ) = kf A'*(3/2)*vv R (DZ.lift A' μ) w' := q
    rw [q']; ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun w' _ => by ring

/-- The run starts. -/
theorem Mean.up (hA : ∀ μ ∈ DZ.Law (T A).1, mb μ = 3/2) (k : Mean (T A) t) : Mean A (2/3*t) := by
  obtain ⟨f,cf,hf⟩ := k
  refine ⟨Bs.indicator fun x => f (Dz x),OM.isClopen_Bs.continuous_indicator (cf.comp OM.continuous_Dz),
    fun μ hμ => ?_⟩
  have := hμ.1
  have P := Ll.palm_down rfl hμ
  have e := hf _ P
  have c : Continuous fun x : ℤ → Bool => (f x : ℝ) := continuous_of_discreteTopology.comp cf
  rw [Palm,integral_smul_measure,integral_map measurable_Dz.aemeasurable
    c.aestronglyMeasurable,ENNReal.toReal_inv,smul_eq_mul] at e
  have b : μ.real Bs = 2/3 := by rw [Bs_real (Law_MX hμ),hA _ P]; norm_num
  change (μ.real Bs)⁻¹*_ = t at e
  rw [b] at e
  have i : (fun x => ((Bs.indicator (fun x => f (Dz x)) x : ℤ) : ℝ)) =
      Bs.indicator fun x => (f (Dz x) : ℝ) := by
    funext x; by_cases q : x ∈ Bs <;> simp [q]
  rw [i,integral_indicator OM.isClopen_Bs.isOpen.measurableSet,← e]
  ring

lemma Bal.law (h : Bal H) (s : A.1 ⊆ H.1) : ∀ μ ∈ DZ.Law A.1, mb μ = 3/2 :=
  fun μ hμ => h.mean μ (law_mono s hμ)

lemma sub_T (h : T H = H) (s : A.1 ⊆ H.1) : (T A).1 ⊆ H.1 :=
  (image_mono s).trans (congrArg Subtype.val h).subset

lemma thirds (h : Bal H) (b : ℕ) : ∀ A : Sh BX, A.1 ⊆ H.1 → Mean A (1/3^b) := by
  induction b with
  | zero => intro A _; simpa using Mean.one
  | succ b ih =>
    intro A s
    have a := Mean.up (h.law (sub_T h.der s)) (ih _ (sub_T h.der s))
    have := (ih A s).comb a 1 (-1)
    convert this using 1
    push_cast; rw [pow_succ]; field_simp; norm_num

/-- **Theorem 1(a)**, for t = 1/(2^a·3^b). -/
theorem unit_mean (h : Bal H) (a : ℕ) : ∀ b : ℕ, ∀ A : Sh BX, MinSub A.1 → A.1 ⊆ H.1 →
    Mean A (1/(2^a*3^b)) := by
  induction a with
  | zero => intro b A _ s; simpa using thirds h b A s
  | succ a ih =>
    obtain ⟨m,hm⟩ := lemma_zero h.ne
    have go (n : ℕ) : ∀ b c, Chain H c → (∃ i < n, ¬ DZ.Sym (c (i+1)).1) →
        Mean (c 0) (1/(2^(a+1)*3^b)) := by
      induction n with
      | zero => rintro b c - ⟨i,q,-⟩; omega
      | succ n go =>
        rintro b c C ⟨i,hi,l⟩
        by_cases s : DZ.Sym (c (0+1)).1
        · obtain ⟨i,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by
            rcases i with - | i
            · exact absurd s l
            · rfl⟩
          have k := go (b+1) (fun i => c (1+i)) (C.shift 1) ⟨i,by omega,by
            rwa [show 1+(i+1) = i+1+1 by ring]⟩
          have := Mean.down (C.step 0) (C.min _) (h.law (C.sub 0)) k
          rw [kf,ite_eq_left s] at this
          convert this using 1
          push_cast; rw [pow_succ 3 b]; field_simp
        · have := Mean.down (C.step 0) (C.min _) (h.law (C.sub 0)) (ih (b+1) _ (C.min _) (C.sub _))
          rw [kf,ite_eq_right s] at this
          convert this using 1
          push_cast; rw [pow_succ,pow_succ]; field_simp
    intro b A hA s
    obtain ⟨c,C,e⟩ := chain h.der hA s
    obtain ⟨i,-,l,q⟩ := hm c C 0
    exact e ▸ go m b c C ⟨i,by omega,q⟩

/-- **Theorem 1(a).** -/
theorem one_a (h : Bal H) (hA : MinSub A.1) (s : A.1 ⊆ H.1) (m : ℤ) (a b : ℕ) :
    ∃ f : (ℤ → Bool) → ℤ, Continuous f ∧
      ∀ μ ∈ DZ.Law A.1, ∫ x, (f x : ℝ) ∂μ = m/(2^a*3^b) := by
  have := (unit_mean h a b A hA s).comb (unit_mean h a b A hA s) m 0
  have e : ((m : ℤ) : ℝ)*(1/(2^a*3^b))+((0 : ℤ) : ℝ)*(1/(2^a*3^b)) = m/(2^a*3^b) := by
    push_cast; ring
  rwa [e] at this

end Kol.Bh
#print axioms Kol.Bh.one_a
#print axioms Kol.Bh.lemma_zero
