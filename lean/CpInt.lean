import CpPairs

/-! two-copies, Lemma J: the mean over the row. -/
namespace Kol.Cp
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
open Kol.OM (cpl)
variable {x y : ℤ → Bool}

lemma ext_nu : ext nu = nu := by
  refine eq_nu (ext_mem nu_mem) fun j => ?_
  cases j with
  | zero => exact ext_cpl nu_mem
  | succ j => rw [Function.iterate_succ_apply,Palm_ext nu_mem]; exact nu_allSym j

lemma half_two : nu.real (Lt true) = 1/2 := by
  have := MX.prob nu_mem
  have a : nu.real (Lt false) = nu.real (Lt true) := by
    conv_lhs => rw [← nu_cpl]
    rw [map_measureReal_apply measurable_cpl (measurableSet_Lt _)]
    congr 1; ext x
    change (!x 0) = false ↔ x 0 = true
    cases x 0 <;> simp
  have b : Lt false = (Lt true)ᶜ := by
    ext x; change x 0 = false ↔ ¬ x 0 = true; cases x 0 <;> simp
  rw [b,probReal_compl_eq_one_sub (measurableSet_Lt _)] at a
  linarith

lemma ext0_nu : ext0 nu = (3:ENNReal) • nu := by
  have := MX.prob nu_mem
  have h : ext0 nu univ = 3 := by
    rw [ext0_apply MeasurableSet.univ]
    have a : nu (Lt true) = ENNReal.ofReal (1/2) := by rw [← half_two,ofReal_measureReal]
    simp only [preimage_univ,measure_univ,Set.univ_inter,a]
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have e := ext_nu
  rw [FG.ext,h] at e
  conv_rhs => rw [← e]
  rw [smul_smul,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_smul]

/-- **(I1), one step.** Summed over the image of a site, and over both first letters, f has 3/2 of its mean. -/
theorem int_up {f : (ℤ → Bool) → ℝ} (hf : Measurable f) {C : ℝ} (b : ∀ x, |f x| ≤ C) :
    ∫ y, up f y ∂nu = 3/2*∫ y, f y ∂nu := by
  have := MX.prob nu_mem
  have i (g : (ℤ → Bool) → ℤ → Bool) (hg : Measurable g) (m : Law) [IsFiniteMeasure m] :
      Integrable (fun y => f (g y)) m :=
    .of_bound (hf.comp hg).aestronglyMeasurable C (.of_forall fun x => b _)
  have iM (g : (ℤ → Bool) → ℤ → Bool) (hg : Measurable g) (m : Law) [IsFiniteMeasure m] :
      Integrable f (m.map g) := (integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable).2 (i g hg m)
  have eM (g : (ℤ → Bool) → ℤ → Bool) (hg : Measurable g) (m : Law) :
      ∫ y, f y ∂(m.map g) = ∫ y, f (g y) ∂m := integral_map hg.aemeasurable hf.aestronglyMeasurable
  have a : ∫ y, f y ∂(ext0 nu) = 3*∫ y, f y ∂nu := by rw [ext0_nu,integral_smul_measure]; simp
  have l := measurable_lf
  have g := measurable_lg
  rw [ext0,integral_add_measure ((iM _ (l _) _).add_measure (iM _ (l _) _))
      ((iM _ (g _) _).add_measure (iM _ (g _) _)),
    integral_add_measure (iM _ (l _) _) (iM _ (l _) _),integral_add_measure (iM _ (g _) _) (iM _ (g _) _),
    eM _ (l _),eM _ (l _),eM _ (g _),eM _ (g _),← integral_indicator (measurableSet_Lt _),
    ← integral_indicator (measurableSet_Lt _)] at a
  have j c : Integrable ((Lt true).indicator fun y => f (lg c y)) nu :=
    (i _ (g c) nu).indicator (measurableSet_Lt _)
  have e y : up f y = ((f (lf false y)+f (lf true y))+((Lt true).indicator (fun y => f (lg false y)) y+
      (Lt true).indicator (fun y => f (lg true y)) y))/2 := by
    have z (x : ℤ → Bool) : zsh 0 x = x := by funext n; simp [zsh_apply]
    rw [up]
    by_cases h : y 0 = true
    · rw [Set.indicator_of_mem (show y ∈ Lt true from h),Set.indicator_of_mem (show y ∈ Lt true from h),h]
      simp only [show val true = 2 from rfl,Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_zero,
        Nat.cast_one,z,lg]
      ring
    · rw [Set.indicator_of_notMem (show y ∉ Lt true from h),
        Set.indicator_of_notMem (show y ∉ Lt true from h),Bool.eq_false_iff.2 h]
      simp only [show val false = 1 from rfl,Finset.sum_range_one,Nat.cast_zero,z]
      ring
  have e1 : ∫ y, ((f (lf false y)+f (lf true y))+((Lt true).indicator (fun y => f (lg false y)) y+
      (Lt true).indicator (fun y => f (lg true y)) y)) ∂nu = _ :=
    integral_add ((i _ (l _) nu).add (i _ (l _) nu)) ((j _).add (j _))
  have e2 : ∫ y, (f (lf false y)+f (lf true y)) ∂nu = _ := integral_add (i _ (l _) nu) (i _ (l _) nu)
  have e3 : ∫ y, ((Lt true).indicator (fun y => f (lg false y)) y+
      (Lt true).indicator (fun y => f (lg true y)) y) ∂nu = _ := integral_add (j _) (j _)
  simp only [e]
  rw [integral_div,e1,e2,e3]
  linarith

lemma measurable_up {f : (ℤ → Bool) → ℝ} (hf : Measurable f) : Measurable (up f) := by
  have q c : Measurable fun y : ℤ → Bool => ∑ e ∈ Finset.range (val (y 0)), f (zsh e (lf c y)) := by
    have a b : Measurable fun y : ℤ → Bool => ∑ e ∈ Finset.range (val b), f (zsh e (lf c y)) :=
      Finset.measurable_fun_sum _ fun e _ => hf.comp ((measurable_zsh _).comp (measurable_lf c))
    have : (fun y : ℤ → Bool => ∑ e ∈ Finset.range (val (y 0)), f (zsh e (lf c y))) =
        fun y => if y 0 = true then ∑ e ∈ Finset.range (val true), f (zsh e (lf c y)) else
          ∑ e ∈ Finset.range (val false), f (zsh e (lf c y)) := by
      funext y; cases y 0 <;> simp
    rw [this]
    exact Measurable.ite (measurableSet_Lt true) (a true) (a false)
  exact ((q false).add (q true)).div_const 2

lemma up_abs {f : (ℤ → Bool) → ℝ} {C : ℝ} (b : ∀ x, |f x| ≤ C) (y : ℤ → Bool) : |up f y| ≤ 2*C := by
  have C0 := (abs_nonneg _).trans (b y)
  have q c : |∑ e ∈ Finset.range (val (y 0)), f (zsh e (lf c y))| ≤ 2*C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun e _ => b _).trans ?_)
    rw [Finset.card_range,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ C0
    cases y 0 <;> norm_num [val]
  have a := abs_le.1 (q false)
  have d := abs_le.1 (q true)
  rw [up]; exact abs_le.2 ⟨by linarith,by linarith⟩

lemma hj_succ (m j : ℕ) : Hj m (j+1) = up (Hj m j) := Function.iterate_succ_apply' _ _ _
lemma hj_props (m j : ℕ) : Measurable (Hj m j) ∧ (∃ C, ∀ x, |Hj m j x| ≤ C) ∧
    ∫ x, Hj m j x ∂nu = (3/2)^j*(2*om m) := by
  induction j with
  | zero =>
    refine ⟨measurable_ra (cl_pw m),⟨2,fun x => ?_⟩,by rw [pow_zero,one_mul]; exact int_ra (cl_pw m)⟩
    change |ra (pw m) x| ≤ 2
    rw [abs_of_nonneg (ra_nonneg _ _)]; exact ra_le _ _
  | succ j ih =>
    obtain ⟨a,⟨C,b⟩,e⟩ := ih
    rw [hj_succ]
    exact ⟨measurable_up a,⟨_,up_abs b⟩,by rw [int_up a b,e]; ring⟩

/-- The next copy of the first n letters. -/
noncomputable def nx (n : ℕ) (x : ℤ → Bool) : ℕ := tm (pw n) 1 x

lemma nx_pos : ∀ᵐ x ∂nu, 0 < nx n x ∧ wd (zsh (nx n x) x) 0 n = wd x 0 n := by
  filter_upwards [ae_rc (cl_pw n) nu_mem] with x r
  refine ⟨?_,tm_mem r 1⟩
  have := tm_mono r zero_lt_one
  simp only [tm_zero] at this
  exact this

/-- The word from site 0 to the next copy. -/
noncomputable def gapw (n : ℕ) (x : ℤ → Bool) : List Bool := wd x 0 (nx n x)

local instance : MeasurableSpace (List Bool) := ⊤
local instance : MeasurableSingletonClass (List Bool) := ⟨fun _ => trivial⟩

lemma measurable_wj (m j n : ℕ) : Measurable fun x => Wj m j (wd x 0 n) (gapw n x) := by
  have a : Measurable (gapw n) := by
    refine measurable_to_countable' fun w => ?_
    have : gapw n ⁻¹' {w} = {x | nx n x = w.length} ∩ {x | wd x 0 w.length = w} := by
      ext x
      constructor
      · intro h
        have h : wd x 0 (nx n x) = w := h
        have l : nx n x = w.length := by rw [← h,length_wd]
        exact ⟨l,by rw [← l] at *; exact h⟩
      · rintro ⟨h,e⟩
        change wd x 0 (nx n x) = w
        rw [show nx n x = w.length from h]; exact e
    rw [this]
    exact ((measurable_tm (cl_pw n) 1) (measurableSet_singleton _)).inter
      (isClopen_wd 0 _ (· = w)).isOpen.measurableSet
  have b : Measurable fun x : ℤ → Bool => wd x 0 n :=
    measurable_to_countable' fun w => (isClopen_wd 0 n (· = w)).isOpen.measurableSet
  exact (measurable_of_countable fun q : List Bool × List Bool => Wj m j q.1 q.2).comp (b.prodMk a)

lemma wj_bound (m j : ℕ) : ∀ A V, Wj m j A V ≤ 2^j*A.length := by
  induction j with
  | zero =>
    intro A V; rw [Wj,pow_zero,one_mul]; split_ifs
    · exact_mod_cast Nat.sub_le _ _
    · positivity
  | succ j ih =>
    intro A V; rw [Wj]; split_ifs
    · positivity
    · have l b : ((E b A).length:ℝ) ≤ 2*A.length := by exact_mod_cast TT.length_E_le b A
      have p : (0:ℝ) < 2^j := by positivity
      have a := (ih (E false A) (E false V)).trans (mul_le_mul_of_nonneg_left (l false) p.le)
      have b := (ih (E true A) (E true V)).trans (mul_le_mul_of_nonneg_left (l true) p.le)
      rw [pow_succ]; linarith

lemma wj_int (m j n : ℕ) : Integrable (fun x => Wj m j (wd x 0 n) (gapw n x)) nu :=
  .of_bound (measurable_wj m j n).aestronglyMeasurable (2^j*n) (.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (wj_nonneg _ _ _ _)]
    have := wj_bound m j (wd x 0 n) (gapw n x)
    rwa [length_wd] at this)

/-- **Lemma J.** E[(y_j − m)₊; J = j] ≤ 2n·(3/2)^j·o(m). -/
theorem lemma_j (m j n : ℕ) :
    ∫ x, Wj m j (wd x 0 n) (gapw n x) ∂nu ≤ 2*n*(3/2)^j*om m := by
  obtain ⟨a,⟨C,b⟩,e⟩ := hj_props m j
  have M (i : ℕ) : MeasurePreserving (zsh (i:ℤ)) nu nu := mp_zsh nu_mem i
  have R : MeasurePreserving (fun x => zsh (nx n x) x) nu nu := rk_mp (cl_pw n) nu_mem fun _ => 1
  have I (g : (ℤ → Bool) → ℤ → Bool) (hg : Measurable g) : Integrable (fun x => Hj m j (g x)) nu :=
    .of_bound (a.comp hg).aestronglyMeasurable C (.of_forall fun x => b _)
  have T {g : (ℤ → Bool) → ℤ → Bool} (hg : MeasurePreserving g nu nu) :
      ∫ x, Hj m j (g x) ∂nu = ∫ x, Hj m j x ∂nu := by
    conv_rhs => rw [← hg.map_eq]
    exact (integral_map hg.measurable.aemeasurable a.aestronglyMeasurable).symm
  have s1 : ∫ x, sf (Hj m j) n x ∂nu = n*((3/2)^j*(2*om m)) := by
    simp only [sf]
    rw [integral_finsetSum _ fun i _ => I _ (measurable_zsh _)]
    simp only [T (M _),e,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have s2 : ∫ x, sf (Hj m j) n (zsh (nx n x) x) ∂nu = n*((3/2)^j*(2*om m)) := by
    have q (i : ℕ) : ∫ x, Hj m j (zsh i (zsh (nx n x) x)) ∂nu = _ := T ((M i).comp R)
    simp only [sf]
    rw [integral_finsetSum _ fun (i:ℕ) _ => I (fun x => zsh i (zsh (nx n x) x))
      ((measurable_zsh _).comp R.measurable)]
    simp only [q,e,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have i1 : Integrable (fun x => sf (Hj m j) n x) nu :=
    integrable_finsetSum _ fun i _ => I _ (measurable_zsh _)
  have i2 : Integrable (fun x => sf (Hj m j) n (zsh (nx n x) x)) nu :=
    integrable_finsetSum _ fun i _ => I _ ((measurable_zsh _).comp R.measurable)
  have q := integral_mono_ae ((wj_int m j n).const_mul 2) (i1.add i2) (by
    filter_upwards [ae_Xs nu_mem,nx_pos] with x h p
    exact wj_le m j h n (nx n x) p.2)
  have e' : ∫ x, (sf (Hj m j) n x+sf (Hj m j) n (zsh (nx n x) x)) ∂nu = _ := integral_add i1 i2
  rw [integral_const_mul] at q
  have q := q.trans_eq (e'.trans (by rw [s1,s2]))
  linarith
end Kol.Cp
