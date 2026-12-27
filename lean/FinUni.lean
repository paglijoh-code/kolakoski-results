import FinCycle
import FinFreq
import KolakoskiCore.DZCycle
import KolakoskiCore.DZWitness

/-! finitely-many-subsystems, Theorem 8: a uniform frequency of the letter 2. "Morphic" is replaced
by the parity lock (II), which gives a morphic word. -/
namespace Kol.FS
open List Set TT TZ OM FG DZ Function Filter Topology MeasureTheory
variable {W : Set (ℤ → Bool)} {μ : Measure (ℤ → Bool)} {φ : ℝ} {p : ℕ}

/-- The letter 2 has the uniform frequency φ in K. -/
def UFreq (φ : ℝ) : Prop := ∀ r > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℕ,
  |((seg a (a+n)).count true : ℝ)/n-φ| ≤ r

/-- The mean number of 2s in the first n places. -/
lemma mean_count (hμ : μ ∈ MX) (n : ℕ) :
    Integrable (fun x => ((wd x 0 n).count true : ℝ)) μ ∧
      ∫ x, ((wd x 0 n).count true : ℝ) ∂μ = n*μ.real TwA := by
  have := hμ.1
  induction n with
  | zero =>
    have e : (fun x : ℤ → Bool => ((wd x 0 0).count true : ℝ)) = fun _ => 0 := by
      funext x; simp [wd]
    rw [e]; exact ⟨integrable_const _,by simp⟩
  | succ n ih =>
    have m := measurable_zsh (n : ℤ) measurableSet_TwA
    have e : (fun x : ℤ → Bool => ((wd x 0 (n+1)).count true : ℝ)) =
        fun x => ((wd x 0 n).count true : ℝ)+(zsh (n : ℤ) ⁻¹' TwA).indicator 1 x := by
      funext x
      rw [wd_succ,count_append,Nat.cast_add]
      congr 1
      by_cases h : x (0+(n : ℤ)) = true
      · have : x ∈ zsh (n : ℤ) ⁻¹' TwA := h
        rw [indicator_of_mem this,h]; simp
      · have : x ∉ zsh (n : ℤ) ⁻¹' TwA := h
        rw [indicator_of_notMem this,Bool.not_eq_true _ |>.mp h]; simp
    rw [e]
    refine ⟨ih.1.add (int_ind m),?_⟩
    rw [integral_add ih.1 (int_ind m),ih.2,integral_indicator_one m,
      (mp_zsh hμ n).measureReal_preimage measurableSet_TwA.nullMeasurableSet]
    push_cast; ring

lemma law_MX (h : W ⊆ Xs) (hμ : μ ∈ DZ.Law W) : μ ∈ MX :=
  ⟨hμ.1,hμ.2.1,measure_mono_null (compl_subset_compl.2 h) hμ.2.2⟩

/-- Every shift-invariant probability on the hull has the mean letter 1+φ. -/
theorem mean_law (h : UFreq φ) (hμ : μ ∈ DZ.Law FC.Yh) : bb μ = 1+φ := by
  have M := law_MX Yh_sub_Xs hμ
  have := hμ.1
  suffices s : ∀ r > 0, |μ.real TwA-φ| ≤ r by
    have : μ.real TwA-φ = 0 := abs_nonpos_iff.1 (le_of_forall_pos_le_add fun r r0 => by
      rw [zero_add]; exact s r r0)
    change 1+μ.real TwA = 1+φ
    linarith
  intro r r0
  obtain ⟨N,hN⟩ := h r r0
  have n0 : (0 : ℝ) < (N+1 : ℕ) := by positivity
  obtain ⟨i,e⟩ := mean_count M (N+1)
  have ae : ∀ᵐ x ∂μ, |((wd x 0 (N+1)).count true : ℝ)-φ*(N+1 : ℕ)| ≤ r*(N+1 : ℕ) := by
    have : ∀ᵐ x ∂μ, x ∈ FC.Yh := by rw [ae_iff]; exact hμ.2.2
    filter_upwards [this] with x hx
    obtain ⟨a,ha⟩ := hx 0 (N+1)
    have := hN (N+1) (Nat.le_succ N) a
    rw [← ha] at this
    have t := mul_le_mul_of_nonneg_right this n0.le
    rw [← abs_of_pos n0,← abs_mul,abs_of_pos n0,sub_mul,div_mul_cancel₀ _ n0.ne'] at t
    exact t
  have up : ∫ x, ((wd x 0 (N+1)).count true : ℝ) ∂μ ≤ ∫ _, φ*(N+1 : ℕ)+r*(N+1 : ℕ) ∂μ :=
    integral_mono_ae i (integrable_const _) (by
      filter_upwards [ae] with x hx; linarith [(abs_le.1 hx).2])
  have lo : ∫ _, φ*(N+1 : ℕ)-r*(N+1 : ℕ) ∂μ ≤ ∫ x, ((wd x 0 (N+1)).count true : ℝ) ∂μ :=
    integral_mono_ae (integrable_const _) i (by
      filter_upwards [ae] with x hx; linarith [(abs_le.1 hx).1])
  rw [integral_const,probReal_univ,one_smul,e] at up lo
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_right ?_ n0; linarith
  · refine le_of_mul_le_mul_right ?_ n0; linarith

/-- A member of the hull as a subshift of the space of all smooth sequences. -/
def emb (A : Ms FC.Yh) : Sh BX :=
  ⟨A.1,A.2.2.ne,A.2.2.closed,A.2.2.inv,A.2.1.trans Yh_sub_Xs⟩

lemma emb_iter (A : Ms FC.Yh) (j : ℕ) : T^[j] (emb A) = emb ((der (dc_base BY))^[j] A) := by
  have : Semiconj emb (der (dc_base BY)) T := fun _ => Subtype.ext rfl
  exact (this.iterate_right j A).symm

/-- (3.1): for a periodic member A ≠ X with f free steps in p steps, 2^f·b^p is an algebraic
integer and f < p. -/
theorem eq_three_one (h : UFreq φ) (A : Ms FC.Yh) (ne : A.1 ≠ Xs) (hp : 1 ≤ p)
    (per : IsPeriodicPt (der (dc_base BY)) p A) :
    ∃ f < p, IsIntegral ℤ ((2 : ℝ)^f*(1+φ)^p) ∧
      (0 < f → ∃ i, flip ((der (dc_base BY))^[i] A).1 = ((der (dc_base BY))^[i] A).1) := by
  classical
  have hZ : T^[p] (emb A) = emb A := by rw [emb_iter]; exact congrArg emb per
  let c := cyc (emb A) p hp hZ
  have val (i : ℕ) : c.1 i = emb ((der (dc_base BY))^[(p-1)*i] A) := emb_iter A _
  obtain ⟨f,μ,hμ,⟨R,M,v,v0,ev⟩,-,-⟩ := prop92 (h := c) hp (cyc_add hp hZ)
    (minSub_cyc hp hZ A.2.2) ⟨0,ne⟩
  refine ⟨fc c p,f,?_,fun f0 => ?_⟩
  · have b (i : ℕ) : bb (μ i) = 1+φ := by
      obtain ⟨a,b,z⟩ := hμ i
      refine mean_law h ⟨a,b,measure_mono_null (compl_subset_compl.2 ?_) z⟩
      rw [val]; exact ((der (dc_base BY))^[(p-1)*i] A).2.1
    have := isIntegral_of_vecMul _ v0 ev
    rwa [Finset.prod_congr rfl fun i _ => b i,Finset.prod_const,Finset.card_range] at this
  · obtain ⟨i,hi⟩ := Finset.card_pos.1 f0
    have s := (Finset.mem_filter.1 hi).2
    rw [val] at s
    refine ⟨(p-1)*(i+1),Subset.antisymm (fun x hx => ?_) fun x hx => s x hx⟩
    have := s _ (show OM.cpl x ∈ _ from hx)
    rwa [cpl_cpl] at this

/-- For φ = 1/2 only the whole space can be periodic. -/
theorem half_periodic (h : UFreq (1/2)) (A : Ms FC.Yh) (per : Per (dc_base BY) A) : A.1 = Xs := by
  by_contra ne
  obtain ⟨p,hp,per⟩ := per
  obtain ⟨f,l,i,-⟩ := eq_three_one h A ne hp per
  rw [show (1 : ℝ)+1/2 = 3/2 by norm_num] at i
  exact Ray.not_isIntegral l i

/-- Without a parity lock φ = 1/2. -/
theorem half_of_condI (h : UFreq φ) (c : ¬ CondII) : φ = 1/2 := by
  obtain ⟨A,sub,hA,s⟩ := lemma32 (condI_iff.2 c)
  obtain ⟨μ,hμ⟩ := nonempty_law (emb ⟨A,sub,hA⟩)
  have := hμ.1
  have M := law_MX (sub.trans Yh_sub_Xs) hμ
  have up (W : Set (ℤ → Bool)) (w : W ⊆ FC.Yh) (ν : Measure (ℤ → Bool)) (hν : ν ∈ DZ.Law W) :
      ν ∈ DZ.Law FC.Yh := ⟨hν.1,hν.2.1,measure_mono_null (compl_subset_compl.2 w) hν.2.2⟩
  have a := mean_law h (up _ sub _ hμ)
  have m : μ.map OM.cpl ∈ DZ.Law (flip A) := by
    have N := Ray.cpl_MX M
    refine ⟨N.1,N.2.1,?_⟩
    change (μ.map OM.cpl) (OM.cpl ⁻¹' A)ᶜ = 0
    rw [Measure.map_apply measurable_cpl' (hA.closed.preimage continuous_cpl).measurableSet.compl]
    refine measure_mono_null (fun x (hx : OM.cpl x ∉ flip A) => fun k => hx ?_) hμ.2.2
    change OM.cpl (OM.cpl x) ∈ A
    rwa [cpl_cpl]
  have b := mean_law h (up _ s _ m)
  have t : OM.cpl ⁻¹' TwA = TwAᶜ := by
    ext x; simp [TwA,OM.cpl]
  have r : (μ.map OM.cpl).real TwA = 1-μ.real TwA := by
    rw [map_measureReal_apply measurable_cpl' measurableSet_TwA,t,
      probReal_compl_eq_one_sub measurableSet_TwA]
  change 1+μ.real TwA = 1+φ at a
  change 1+(μ.map OM.cpl).real TwA = 1+φ at b
  linarith

/-- With a parity lock there are finitely many minimal subsystems. -/
theorem lock_finite (c : CondII) : Finite (Ms FC.Yh) :=
  ((proposition_six BY).out 1 3).2 fun A s => absurd s (lock_no_free c A)

lemma lock_ne (c : CondII) (A : Ms FC.Yh) : A.1 ≠ Xs := fun e =>
  lock_no_free c A fun x hx => A.2.1 (by
    rw [e]
    have : OM.cpl x ∈ A.1 := hx
    rw [e] at this
    exact cpl_mem_Xs_iff.1 this)

/-- 1/3 ≤ φ ≤ 2/3, in the weaker form that is needed. -/
lemma not_int (h : UFreq φ) (z : ℤ) : φ ≠ z := by
  intro e
  obtain ⟨N,hN⟩ := h (1/6) (by norm_num)
  have n0 : (0 : ℝ) < (N+5 : ℕ) := by positivity
  have n5 : (5 : ℝ) ≤ (N+5 : ℕ) := by push_cast; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  have a := hN (N+5) (Nat.le_add_right _ _) 0
  have b := band_hand 0 (N+5) (Nat.zero_le _)
  rw [Nat.zero_add] at a
  have c : (P (N+5) : ℝ) = (N+5 : ℕ)+((seg 0 (N+5)).count true : ℝ) := by
    exact_mod_cast P_count (N+5)
  rw [c,P_zero,Nat.cast_zero,sub_zero,sub_zero] at b
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ n0,div_le_iff₀ n0] at a
  rcases le_or_gt z 0 with q | q
  · have : (z : ℝ) ≤ 0 := by exact_mod_cast q
    nlinarith [a.1,a.2,b.1,b.2]
  · have : (1 : ℝ) ≤ z := by exact_mod_cast q
    nlinarith [a.1,a.2,b.1,b.2]

/-- With a parity lock φ ≠ 1/2, and 1+φ is an irrational algebraic integer. -/
theorem lock_frequency (h : UFreq φ) (c : CondII) :
    φ ≠ 1/2 ∧ IsIntegral ℤ (1+φ) ∧ Irrational (1+φ) := by
  have := lock_finite c
  have fin : Finite (Ms BY.Z) := this
  obtain ⟨A,sub,hA⟩ := exists_minSub BY.ne BY.closed BY.inv
  let A : Ms FC.Yh := ⟨A,sub,hA⟩
  have per : Per (dc_base BY) A := per_of_finite BY A
  have half : φ ≠ 1/2 := by
    rintro rfl
    exact lock_ne c A (half_periodic h A per)
  obtain ⟨p,hp,per⟩ := per
  obtain ⟨f,-,i,free⟩ := eq_three_one h A (lock_ne c A) hp per
  have f0 : f = 0 := by
    by_contra q
    obtain ⟨j,hj⟩ := free (Nat.pos_of_ne_zero q)
    exact lock_no_free c _ (hj.subset.trans ((der (dc_base BY))^[j] A).2.1)
  rw [f0,pow_zero,one_mul] at i
  have int := i.of_pow hp
  refine ⟨half,int,?_⟩
  rintro ⟨q,hq⟩
  rw [← hq] at int
  obtain ⟨z,hz⟩ := Rat.exists_int_eq_of_isIntegral int
  refine not_int h (z-1) ?_
  have : (q : ℝ) = z := by exact_mod_cast hz.symm
  push_cast; linarith

/-- Theorem 8(a). -/
theorem theorem_eight_a (h : UFreq φ) (n : φ ≠ 1/2) : PL.Morphic PL.kap ∧ CondII ∧
    Finite (Ms FC.Yh) ∧ IsIntegral ℤ (1+φ) ∧ Irrational (1+φ) := by
  have c : CondII := by by_contra q; exact n (half_of_condI h q)
  obtain ⟨m,hm⟩ := c
  exact ⟨PL.lock_morphic hm,⟨m,hm⟩,lock_finite ⟨m,hm⟩,(lock_frequency h ⟨m,hm⟩).2⟩

/-- Theorem 8(b), with "no parity lock" for "not morphic". -/
theorem theorem_eight_b (h : UFreq (1/2)) : ¬ CondII ∧
    (∀ A : Ms FC.Yh, Per (dc_base BY) A → A.1 = Xs) ∧
    ((FC.Yh = Xs ∧ MinSub Xs ∧ ∀ A : Ms FC.Yh, A.1 = Xs) ∨
      (Infinite (Ms FC.Yh) ∧ ∃ H, ∃ hH : DMin H, H ⊆ FC.Yh ∧ Infinite (Ms H) ∧
        (∀ A : Ms H, ¬ Per hH.1 A) ∧ ∃ A : Ms H, flip A.1 ⊆ H)) := by
  refine ⟨fun c => (lock_frequency h c).1 rfl,half_periodic h,?_⟩
  by_cases fin : Finite (Ms FC.Yh)
  · left
    have : Finite (Ms BY.Z) := fin
    have all (A : Ms FC.Yh) : A.1 = Xs := half_periodic h A (per_of_finite BY A)
    obtain ⟨A,sub,hA⟩ := exists_minSub BY.ne BY.closed BY.inv
    have e : A = Xs := all ⟨A,sub,hA⟩
    subst e
    exact ⟨Yh_sub_Xs.antisymm sub,hA,all⟩
  · right
    refine ⟨not_finite_iff_infinite.1 fin,?_⟩
    have no : ¬ Sd (dc_base BY) := fun s => fin (sd_finite _ s)
    have one (A : Ms BY.Z) (_ : flip A.1 ⊆ BY.Z) (n : flip A.1 ≠ A.1) : ¬ Per (dc_base BY) A := by
      intro q
      have e := half_periodic h A q
      refine n ?_
      rw [e]
      exact Set.ext fun x => cpl_mem_Xs_iff
    have two : ¬ ∀ H ⊆ BY.Z, DMin H → Finite (Ms H) := fun t => no ⟨one,t⟩
    push Not at two
    obtain ⟨H,sub,hH,inf⟩ := two
    have inf : ¬ Finite (Ms H) := by simpa using inf
    obtain ⟨A,hA,-⟩ := infinite_case hH.1 inf
    exact ⟨H,hH,sub,not_finite_iff_infinite.1 inf,fun A q => inf (dmin_finite hH A q),A,hA⟩

/-- Theorem 8, last sentence. -/
theorem theorem_eight_c (h : UFreq φ) {w : List Bool} (hw : DB.Smooth w)
    (o : ¬ ∃ a, seg a (a+w.length) = w) : Finite (Ms FC.Yh) ↔ φ ≠ 1/2 := by
  refine ⟨?_,fun n => (theorem_eight_a h n).2.2.1⟩
  rintro fin rfl
  rcases (theorem_eight_b h).2.2 with ⟨e,-,-⟩ | ⟨inf,-⟩
  · refine o (Lg_Yh ?_)
    rw [e]; exact mem_Lg_Xs.2 hw
  · exact inf.not_finite fin

end Kol.FS
#print axioms Kol.FS.eq_three_one
#print axioms Kol.FS.theorem_eight_a
#print axioms Kol.FS.theorem_eight_b
#print axioms Kol.FS.theorem_eight_c
