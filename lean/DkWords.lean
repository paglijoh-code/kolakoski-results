import DkCarry

/-! dekking-law, Corollary 8.6: different words in a block. -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology ProbabilityTheory
variable {x y : ℤ → Bool} {η : Law}

/-- The word x_0 … x_{n-1}. -/
def lw (n : ℕ) (x : ℤ → Bool) : Fin n → Bool := fun i => x ((i:ℕ):ℤ)
lemma measurable_lw (n : ℕ) : Measurable (lw n) := measurable_pi_iff.2 fun _ => measurable_pi_apply _
/-- r_n. -/
noncomputable def rn (n : ℕ) (x : ℤ → Bool) : ℕ := ret {y | lw n y = lw n x} x
lemma measurable_rn (n : ℕ) : Measurable (rn n) := measurable_ret_label (measurable_lw n)
/-- The number of different words of length n at the places 0 ≤ i < M. -/
def dw (n M : ℕ) (x : ℤ → Bool) : ℕ := ((Finset.range M).image fun i : ℕ => lw n (zsh (i:ℤ) x)).card
/-- V_n(ε). -/
noncomputable def VV8 (ε : ℝ) (n : ℕ) : ℝ := (∫ x, (dw n ⌈(n:ℝ)^(1+ε)⌉₊ x:ℝ) ∂nu)/⌈(n:ℝ)^(1+ε)⌉₊

/-- Every point of the orbit returns to its word. -/
def Rw (n : ℕ) (x : ℤ → Bool) : Prop := ∀ i : ℕ, ∃ t : ℕ, 1 ≤ t ∧ zsh t (zsh (i:ℤ) x) ∈ {y | lw n y = lw n (zsh (i:ℤ) x)}
lemma rw_ae (n : ℕ) : ∀ᵐ x ∂nu, Rw n x := ae_all_iff.2 fun i =>
  (mp_zsh nu_mem (i:ℤ)).quasiMeasurePreserving.ae (returns nu_mem (measurable_lw n))

/-- Count each word at its last starting place. -/
lemma dw_eq {n : ℕ} (M : ℕ) (r : Rw n x) :
    dw n M x = ((Finset.range M).filter fun i : ℕ => M-1-i < rn n (zsh (i:ℤ) x)).card := by
  classical
  set f : ℕ → Fin n → Bool := fun i => lw n (zsh (i:ℤ) x) with hf
  have last (i : ℕ) (hi : i < M) : M-1-i < rn n (zsh (i:ℤ) x) ↔ ∀ j, i < j → j < M → f j ≠ f i := by
    constructor
    · intro a j ij jM e
      have := ret_le (A := {y | lw n y = lw n (zsh (i:ℤ) x)}) (x := zsh (i:ℤ) x) (t := j-i) (by omega) (by
        rw [zsh_zsh,show ((j-i:ℕ):ℤ)+i = j by omega]; exact e)
      change rn n (zsh (i:ℤ) x) ≤ _ at this
      omega
    · intro a
      by_contra! b
      have s := ret_spec (r i)
      change 1 ≤ rn n (zsh (i:ℤ) x) ∧ zsh (rn n (zsh (i:ℤ) x)) (zsh (i:ℤ) x) ∈ _ at s
      have s2 := s.2
      rw [zsh_zsh,show ((rn n (zsh (i:ℤ) x):ℕ):ℤ)+i = ((rn n (zsh (i:ℤ) x)+i:ℕ):ℤ) by push_cast; ring] at s2
      exact a (rn n (zsh (i:ℤ) x)+i) (by omega) (by omega) s2
  have inj : Set.InjOn f ((Finset.range M).filter fun i : ℕ => M-1-i < rn n (zsh (i:ℤ) x)) := by
    intro i hi j hj e
    have hi := Finset.mem_filter.1 (Finset.mem_coe.1 hi); have hj := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
    have i1 := Finset.mem_range.1 hi.1; have j1 := Finset.mem_range.1 hj.1
    rcases lt_trichotomy i j with c | c | c
    · exact absurd e.symm ((last i i1).1 hi.2 j c j1)
    · exact c
    · exact absurd e ((last j j1).1 hj.2 i c i1)
  rw [← Finset.card_image_of_injOn inj]
  change ((Finset.range M).image f).card = _
  congr 1
  refine Finset.Subset.antisymm (fun w hw => ?_) (Finset.image_subset_image (Finset.filter_subset _ _))
  obtain ⟨i0,h0,e0⟩ := Finset.mem_image.1 hw
  have ne : ((Finset.range M).filter fun i => f i = w).Nonempty := ⟨i0,Finset.mem_filter.2 ⟨h0,e0⟩⟩
  have m := Finset.mem_filter.1 (Finset.max'_mem _ ne)
  refine Finset.mem_image.2 ⟨_,Finset.mem_filter.2 ⟨m.1,(last _ (Finset.mem_range.1 m.1)).2 fun j ij jM e => ?_⟩,m.2⟩
  have := Finset.le_max' ((Finset.range M).filter fun i => f i = w) j
    (Finset.mem_filter.2 ⟨Finset.mem_range.2 jM,e.trans m.2⟩)
  omega

/-- The tail of r_n. -/
noncomputable def ptl (n k : ℕ) : ℝ := nu.real {x | k < rn n x}
lemma meas_ptl (n k : ℕ) : MeasurableSet {x | k < rn n x} := measurable_rn n (measurableSet_Ioi (a := k))

/-- **(8.1)**. -/
theorem formula_81 (n M : ℕ) : ∫ x, (dw n M x:ℝ) ∂nu = ∑ k ∈ Finset.range M, ptl n k := by
  classical
  have e : ∀ᵐ x ∂nu, (dw n M x:ℝ) = ∑ i ∈ Finset.range M,
      (zsh (i:ℤ) ⁻¹' {y | M-1-i < rn n y}).indicator (1 : (ℤ → Bool) → ℝ) x := by
    filter_upwards [rw_ae n] with x r
    rw [dw_eq M r,Finset.card_filter,Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases q : M-1-i < rn n (zsh (i:ℤ) x)
    · rw [indicator_of_mem (show x ∈ zsh (i:ℤ) ⁻¹' {y | M-1-i < rn n y} from q),ite_eq_left q]; simp
    · rw [indicator_of_notMem (show x ∉ zsh (i:ℤ) ⁻¹' {y | M-1-i < rn n y} from q),ite_eq_right q]; simp
  have I (i : ℕ) : Integrable (fun x => (zsh (i:ℤ) ⁻¹' {y | M-1-i < rn n y}).indicator (1 : (ℤ → Bool) → ℝ) x) nu :=
    (integrable_const (1:ℝ)).indicator (measurable_zsh _ (meas_ptl n (M-1-i)))
  rw [integral_congr_ae e,integral_finsetSum _ fun i _ => I i,
    ← Finset.sum_range_reflect (fun k => ptl n k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_one (measurable_zsh _ (meas_ptl n (M-1-i))),
    (mp_zsh nu_mem _).measureReal_preimage (meas_ptl n (M-1-i)).nullMeasurableSet]
  rfl

lemma V_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ VV8 ε n :=
  div_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
lemma V_le (ε : ℝ) (n : ℕ) : VV8 ε n ≤ 1 := by
  unfold VV8
  rw [formula_81]
  refine div_le_one_of_le₀ ((Finset.sum_le_card_nsmul _ _ 1 fun _ _ => measureReal_le_one).trans ?_) (Nat.cast_nonneg _)
  rw [Finset.card_range,nsmul_eq_mul,mul_one]

/-- The upper bound (8.2). -/
lemma V_up {ε c : ℝ} {n : ℕ} (hc : 0 < c) (hn : 1 ≤ n) (h : 0 < ε) :
    VV8 ε n ≤ c/2+1/n+nu.real {x | c/2*(n:ℝ)^(1+ε) < rn n x} := by
  classical
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have M1 : (n:ℝ) ≤ (n:ℝ)^(1+ε) := by
    have := Real.rpow_le_rpow_of_exponent_le n1 (show 1 ≤ 1+ε by linarith)
    rwa [Real.rpow_one] at this
  unfold VV8
  rw [formula_81]
  set M := ⌈(n:ℝ)^(1+ε)⌉₊
  have M2 : (n:ℝ)^(1+ε) ≤ M := Nat.le_ceil _
  have M0 : (0:ℝ) < M := by linarith
  set g := nu.real {x | c/2*(n:ℝ)^(1+ε) < rn n x}
  have b (k : ℕ) : ptl n k ≤ g+if k < ⌊c/2*M⌋₊+1 then 1 else 0 := by
    split_ifs with q
    · linarith [show ptl n k ≤ 1 from measureReal_le_one,show 0 ≤ g from measureReal_nonneg]
    · rw [add_zero]
      refine measureReal_mono (fun x a => ?_) (measure_ne_top _ _)
      have a : k < rn n x := a
      have k1 : c/2*M < k := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast not_lt.1 q)
      have : (k:ℝ) < rn n x := by exact_mod_cast a
      exact (mul_le_mul_of_nonneg_left M2 (half_pos hc).le).trans_lt (k1.trans this)
  have s : ∑ k ∈ Finset.range M, ptl n k ≤ M*g+(c/2*M+1) := by
    refine (Finset.sum_le_sum fun k _ => b k).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_boole]
    refine add_le_add_right ?_ _
    have : ((Finset.range M).filter fun k => k < ⌊c/2*M⌋₊+1).card ≤ ⌊c/2*M⌋₊+1 := by
      refine (Finset.card_le_card fun k hk => Finset.mem_range.2 (Finset.mem_filter.1 hk).2).trans ?_
      rw [Finset.card_range]
    have t : (((Finset.range M).filter fun k => k < ⌊c/2*M⌋₊+1).card:ℝ) ≤ ⌊c/2*M⌋₊+1 := by exact_mod_cast this
    linarith [Nat.floor_le (show 0 ≤ c/2*M by positivity)]
  have t : 1/(M:ℝ) ≤ 1/n := one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [div_le_iff₀ M0]
  have u : 1 ≤ 1/(n:ℝ)*M := by rw [one_div_mul_eq_div,le_div_iff₀ (by linarith)]; linarith
  nlinarith

lemma V_low {ε : ℝ} {n : ℕ} (hn : 1 ≤ n) : nu.real {x | (n:ℝ)^(1+ε) < rn n x} ≤ VV8 ε n := by
  have n1 : (0:ℝ) < n := by exact_mod_cast hn
  have p : (0:ℝ) < (n:ℝ)^(1+ε) := Real.rpow_pos_of_pos n1 _
  unfold VV8
  rw [formula_81]
  set M := ⌈(n:ℝ)^(1+ε)⌉₊
  have M0 : (0:ℝ) < M := p.trans_le (Nat.le_ceil _)
  rw [le_div_iff₀ M0,mul_comm]
  have := Finset.card_nsmul_le_sum (Finset.range M) (fun k => ptl n k) (nu.real {x | (n:ℝ)^(1+ε) < rn n x}) fun k hk => by
    refine measureReal_mono (fun x (a : (n:ℝ)^(1+ε) < rn n x) => ?_) (measure_ne_top _ _)
    have := (Nat.lt_ceil.1 (Finset.mem_range.1 hk)).trans a
    exact_mod_cast this
  rwa [Finset.card_range,nsmul_eq_mul] at this

lemma zsh_ap (k : ℤ) (x : ℤ → Bool) (z : ℤ) : zsh k x z = x (z+k) := rfl
/-- Centred windows contain one-sided ones. -/
lemma rn_le_tn : ∀ᵐ x ∂nu, ∀ n, rn n x ≤ tn n x := by
  filter_upwards [win_returns] with x r n
  refine ret_anti (fun y a => funext fun i => ?_) (r n)
  exact (a i (by omega) (by omega)).symm
/-- t_n is r_{2n+1} seen from the left end of the window. -/
lemma tn_eq (n : ℕ) (r : ∃ t : ℕ, 1 ≤ t ∧ zsh t x ∈ Win x (-(n:ℤ)) n) : tn n x = rn (2*n+1) (zsh (-(n:ℤ)) x) := by
  have i (t : ℕ) : zsh t x ∈ Win x (-(n:ℤ)) n ↔
      zsh t (zsh (-(n:ℤ)) x) ∈ {y | lw (2*n+1) y = lw (2*n+1) (zsh (-(n:ℤ)) x)} := by
    constructor
    · intro a
      refine funext fun j => ?_
      have := a (j-n) (by omega) (by omega)
      change x _ = x _ at this
      change x _ = x _
      rw [show ((j:ℕ):ℤ)+t+-(n:ℤ) = j-n+t by ring,show ((j:ℕ):ℤ)+-(n:ℤ) = j-n by ring,this]
    · intro a z z1 z2
      have := congrFun a ⟨(z+n).toNat,by omega⟩
      change x (((z+n).toNat:ℤ)+t+-(n:ℤ)) = x (((z+n).toNat:ℤ)+-(n:ℤ)) at this
      rw [Int.toNat_of_nonneg (by omega),show z+n+t+-(n:ℤ) = z+t by ring,show z+n+-(n:ℤ) = z by ring] at this
      exact this.symm
  have r' : ∃ t : ℕ, 1 ≤ t ∧ zsh t (zsh (-(n:ℤ)) x) ∈ {y | lw (2*n+1) y = lw (2*n+1) (zsh (-(n:ℤ)) x)} :=
    r.imp fun t a => ⟨a.1,(i t).1 a.2⟩
  exact le_antisymm (ret_le (ret_spec r').1 ((i _).2 (ret_spec r').2)) (ret_le (ret_spec r).1 ((i _).1 (ret_spec r).2))
lemma tn_law (n : ℕ) (s : ℝ) : nu.real {x | s < tn n x} = nu.real {x | s < rn (2*n+1) x} := by
  have m : MeasurableSet {x | s < rn (2*n+1) x} := measurableSet_lt measurable_const
    ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (measurable_rn _))
  rw [← (mp_zsh nu_mem (-(n:ℤ))).measureReal_preimage m.nullMeasurableSet]
  refine measureReal_congr ?_
  filter_upwards [win_returns] with x r
  change s < (tn n x:ℝ) ↔ s < (rn (2*n+1) (zsh (-(n:ℤ)) x):ℝ)
  rw [tn_eq n (r n)]
lemma measurable_tn (n : ℕ) : Measurable (tn n) := by
  have e1 : -(n:ℤ)+((2*n:ℕ):ℤ) = n := by push_cast; ring
  have := measurable_ret_label (measurable_cf (-(n:ℤ)) (2*n))
  convert this using 2 with x
  have w := Win_cf x (-(n:ℤ)) (2*n)
  rw [e1] at w
  unfold tn; rw [w]

end Kol.Dk
#print axioms Kol.Dk.formula_81
#print axioms Kol.Dk.V_up
#print axioms Kol.Dk.V_low
#print axioms Kol.Dk.tn_law
#print axioms Kol.Dk.measurable_tn
