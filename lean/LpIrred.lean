import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Positive eigenvectors of irreducible nonnegative matrices and their spectral radius. -/
namespace Kol.Lp
open Filter Topology Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M B : Matrix ι ι ℝ} {x y v : ι → ℝ} {t : ℝ} {i j : ι}

/-- Nonnegative entries, a positive entry in each row, and a positive entry of some power at each
place. -/
structure Irr (M : Matrix ι ι ℝ) : Prop where
  nn : ∀ i j, 0 ≤ M i j
  row : ∀ i, ∃ j, 0 < M i j
  conn : ∀ i j, ∃ n, 0 < (M^n) i j

lemma pow_nn (h : Irr M) (n) : ∀ i j, 0 ≤ (M^n) i j := by
  induction n with
  | zero => intro i j; rw [pow_zero,Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    intro i j
    rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (h.nn k j)

/-- A sum of powers with all entries positive. -/
lemma sum_pos (h : Irr M) : ∃ N, ∀ i j, 0 < (∑ n ∈ Finset.range N, M^n) i j := by
  choose f hf using h.conn
  refine ⟨(Finset.univ.sup fun p : ι × ι => f p.1 p.2)+1,fun i j => ?_⟩
  rw [Matrix.sum_apply]
  refine (hf i j).trans_le (Finset.single_le_sum (f := fun n => (M^n) i j)
    (fun n _ => pow_nn h n i j) (Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)))
  exact Finset.le_sup (f := fun p : ι × ι => f p.1 p.2) (Finset.mem_univ (i,j))

omit [DecidableEq ι] in
lemma mul_pos_vec (hB : ∀ i j, 0 < B i j) (hx : ∀ i, 0 ≤ x i) (j) (hj : 0 < x j) (i) :
    0 < (B *ᵥ x) i :=
  Finset.sum_pos' (fun k _ => mul_nonneg (hB i k).le (hx k)) ⟨j,Finset.mem_univ j,mul_pos (hB i j) hj⟩

/-- The probability vectors. -/
def Sx (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

omit [DecidableEq ι] in
lemma sx_compact : IsCompact (Sx ι) := by
  refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset ?_ fun x h =>
    ⟨h.1,fun i => (Finset.single_le_sum (fun k _ => h.1 k) (Finset.mem_univ i)).trans h.2.le⟩
  refine IsClosed.inter (s₁ := {x : ι → ℝ | ∀ i, 0 ≤ x i}) (s₂ := {x | ∑ i, x i = 1}) ?_
    (isClosed_eq (by fun_prop) continuous_const)
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

lemma sx_single (i : ι) : Pi.single i 1 ∈ Sx ι := by
  refine ⟨fun j => ?_,by rw [Finset.sum_pi_single']; simp⟩
  rw [Pi.single_apply]
  split_ifs <;> norm_num

/-- **A positive eigenvector.** -/
theorem eigen [Nonempty ι] (h : Irr M) : ∃ (v : ι → ℝ) (t : ℝ), (∀ i, 0 < v i) ∧ 0 < t ∧
    M *ᵥ v = t • v := by
  obtain ⟨N,hB⟩ := sum_pos h
  let B := ∑ n ∈ Finset.range N, M^n
  have comm : B*M = M*B := by
    rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => (pow_succ M n).symm.trans (pow_succ' M n)
  let C := ∑ i, ∑ j, M i j
  have C0 : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h.nn i j
  let K : Set ((ι → ℝ) × ℝ) := (Sx ι ×ˢ Set.Icc 0 C) ∩
    {p | ∀ i, p.2*p.1 i ≤ (M *ᵥ p.1) i}
  have cK : IsCompact K := by
    refine ((sx_compact).prod isCompact_Icc).inter_right ?_
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_le (by fun_prop) ?_
    unfold Matrix.mulVec dotProduct
    fun_prop
  have bound {x : ι → ℝ} {t : ℝ} (hx : x ∈ Sx ι) (e : ∀ i, t*x i ≤ (M *ᵥ x) i) :
      t ≤ C := by
    calc t = ∑ i, t*x i := by rw [← Finset.mul_sum,hx.2,mul_one]
      _ ≤ ∑ i, (M *ᵥ x) i := Finset.sum_le_sum fun i _ => e i
      _ ≤ C := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        have : x j ≤ 1 := by
          rw [← hx.2]; exact Finset.single_le_sum (fun k _ => hx.1 k) (Finset.mem_univ j)
        exact mul_le_of_le_one_right (h.nn i j) this
  have nK : K.Nonempty := by
    let i := Classical.arbitrary ι
    have s := sx_single i
    refine ⟨(Pi.single i 1,0),⟨s,le_rfl,C0⟩,fun j => ?_⟩
    change 0*_ ≤ _
    rw [zero_mul]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (h.nn j k) (s.1 k)
  obtain ⟨⟨x,t⟩,⟨⟨hx,ht⟩,e⟩,mx⟩ := cK.exists_isMaxOn nK continuous_snd.continuousOn
  change x ∈ Sx ι at hx
  change t ∈ Set.Icc 0 C at ht
  change ∀ i, t*x i ≤ (M *ᵥ x) i at e
  obtain ⟨p,hp⟩ : ∃ p, 0 < x p := by
    by_contra! g
    have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => g i
    rw [hx.2] at this
    linarith
  have eq : M *ᵥ x = t • x := by
    by_contra ne
    obtain ⟨q,hq⟩ : ∃ q, t*x q < (M *ᵥ x) q := by
      by_contra! g
      exact ne (funext fun i => le_antisymm (g i) (e i))
    let y := B *ᵥ x
    have y0 (i) : 0 < y i := mul_pos_vec hB hx.1 p hp i
    have z (i) : t*y i < (M *ᵥ y) i := by
      have := mul_pos_vec hB (x := M *ᵥ x-t • x) (fun i => sub_nonneg.mpr (e i)) q
        (sub_pos.mpr hq) i
      rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec] at this
      change 0 < ((B*M) *ᵥ x) i-t*y i at this
      rw [comm,← Matrix.mulVec_mulVec] at this
      exact sub_pos.mp this
    obtain ⟨r,-,hr⟩ := Finset.exists_min_image Finset.univ (fun i => (M *ᵥ y) i/y i)
      Finset.univ_nonempty
    let s := (M *ᵥ y) r/y r
    have ts : t < s := (lt_div_iff₀ (y0 r)).mpr (z r)
    have sy (i) : s*y i ≤ (M *ᵥ y) i := (le_div_iff₀ (y0 i)).mp (hr i (Finset.mem_univ i))
    let c := ∑ i, y i
    have c0 : 0 < c := Finset.sum_pos (fun i _ => y0 i) Finset.univ_nonempty
    have hw : c⁻¹ • y ∈ Sx ι := by
      refine ⟨fun i => (mul_pos (inv_pos.mpr c0) (y0 i)).le,?_⟩
      change ∑ i, c⁻¹*y i = 1
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ c0.ne'
    have ew (i) : s*(c⁻¹ • y) i ≤ (M *ᵥ (c⁻¹ • y)) i := by
      rw [Matrix.mulVec_smul]
      change s*(c⁻¹*y i) ≤ c⁻¹*(M *ᵥ y) i
      have := mul_le_mul_of_nonneg_left (sy i) (inv_pos.mpr c0).le
      linarith
    have : s ≤ t := mx (a := (c⁻¹ • y,s)) ⟨⟨hw,ht.1.trans ts.le,bound hw ew⟩,ew⟩
    linarith
  have pw (n : ℕ) : M^n *ᵥ x = t^n • x := by
    induction n with
    | zero => rw [pow_zero,pow_zero,Matrix.one_mulVec,one_smul]
    | succ n ih => rw [pow_succ,← Matrix.mulVec_mulVec,eq,Matrix.mulVec_smul,ih,smul_smul,pow_succ']
  have x0 (i) : 0 < x i := by
    have a := mul_pos_vec hB hx.1 p hp i
    have b : B *ᵥ x = (∑ n ∈ Finset.range N, t^n) • x := by
      rw [Matrix.sum_mulVec,Finset.sum_smul]
      exact Finset.sum_congr rfl fun n _ => pw n
    change 0 < (B *ᵥ x) i at a
    rw [b] at a
    exact pos_of_mul_pos_right a (Finset.sum_nonneg fun n _ => pow_nonneg ht.1 n)
  refine ⟨x,t,x0,?_,eq⟩
  obtain ⟨j,hj⟩ := h.row p
  have a : 0 < (M *ᵥ x) p := Finset.sum_pos' (fun k _ => mul_nonneg (h.nn p k) (x0 k).le)
    ⟨j,Finset.mem_univ j,mul_pos hj (x0 j)⟩
  rw [eq] at a
  exact pos_of_mul_pos_left a (x0 p).le

/-- The eigenvalue of a positive eigenvector is the spectral radius over `ℂ`. -/
theorem radius [Nonempty ι] (h : ∀ i j, 0 ≤ M i j) (hv : ∀ i, 0 < v i) (ht : 0 ≤ t)
    (e : M *ᵥ v = t • v) : (spectralRadius ℂ (M.map Complex.ofReal)).toReal = t := by
  have mem (z : ℂ) : z ∈ spectrum ℂ (M.map Complex.ofReal) ↔
      ∃ w ≠ 0, M.map Complex.ofReal *ᵥ w = z • w := by
    rw [spectrum.mem_iff,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,not_not,
      ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    rw [Matrix.sub_mulVec,Matrix.algebraMap_eq_diagonal,sub_eq_zero]
    have : Matrix.diagonal (algebraMap ℂ (ι → ℂ) z) *ᵥ w = z • w := by
      ext i; rw [Matrix.mulVec_diagonal]; rfl
    rw [this]
    exact eq_comm
  have up (z : ℂ) (hz : z ∈ spectrum ℂ (M.map Complex.ofReal)) : ‖z‖ ≤ t := by
    obtain ⟨w,w0,ew⟩ := (mem z).mp hz
    obtain ⟨r,-,hr⟩ := Finset.exists_max_image Finset.univ (fun i => ‖w i‖/v i)
      Finset.univ_nonempty
    let s := ‖w r‖/v r
    have ws (i) : ‖w i‖ ≤ s*v i := (div_le_iff₀ (hv i)).mp (hr i (Finset.mem_univ i))
    have wr : ‖w r‖ = s*v r := (div_mul_cancel₀ _ (hv r).ne').symm
    have s0 : 0 < s := by
      by_contra! g
      refine w0 (funext fun i => norm_le_zero_iff.mp ((ws i).trans ?_))
      exact mul_nonpos_of_nonpos_of_nonneg g (hv i).le
    have a : ‖z‖*‖w r‖ ≤ s*(t*v r) := by
      calc ‖z‖*‖w r‖ = ‖(M.map Complex.ofReal *ᵥ w) r‖ := by rw [ew]; exact (norm_mul _ _).symm
        _ ≤ ∑ j, ‖(M r j:ℂ)*w j‖ := norm_sum_le _ _
        _ ≤ ∑ j, s*(M r j*v j) := Finset.sum_le_sum fun j _ => by
          rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (h r j)]
          have := mul_le_mul_of_nonneg_left (ws j) (h r j)
          linarith
        _ = s*(M *ᵥ v) r := (Finset.mul_sum _ _ _).symm
        _ = _ := by rw [e]; rfl
    rw [wr] at a
    exact le_of_mul_le_mul_right (by linarith : ‖z‖*(s*v r) ≤ t*(s*v r)) (mul_pos s0 (hv r))
  have low : (t:ℂ) ∈ spectrum ℂ (M.map Complex.ofReal) := by
    let i := Classical.arbitrary ι
    refine (mem _).mpr ⟨fun j => (v j:ℂ),fun g => (hv i).ne' (Complex.ofReal_eq_zero.mp (congrFun g i)),?_⟩
    ext j
    have := congrFun e j
    change ∑ k, (M j k:ℂ)*(v k:ℂ) = (t:ℂ)*(v j:ℂ)
    rw [← Complex.ofReal_mul,← show (M *ᵥ v) j = t*v j from this]
    push_cast [Matrix.mulVec,dotProduct]
    rfl
  have : spectralRadius ℂ (M.map Complex.ofReal) = ENNReal.ofReal t := by
    refine le_antisymm (iSup₂_le fun z hz => ?_) ?_
    · rw [quasispectrum_eq_spectrum_union_zero] at hz
      rw [← ENNReal.ofReal_coe_nnreal,coe_nnNorm]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases hz with hz | hz
      · exact up z hz
      · rw [Set.mem_singleton_iff.mp hz,norm_zero]; exact ht
    · refine le_trans ?_ (le_iSup₂_of_le (t:ℂ) (by
        rw [quasispectrum_eq_spectrum_union_zero]; exact Or.inl low) le_rfl)
      rw [← ENNReal.ofReal_coe_nnreal,coe_nnNorm,Complex.norm_real,Real.norm_of_nonneg ht]
  rw [this,ENNReal.toReal_ofReal ht]

/-! ### Roots of exponential bounds -/

lemma root_const {c ρ : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) :
    Tendsto (fun h : ℕ => (c*ρ^h)^(1/(h:ℝ))) atTop (𝓝 ρ) := by
  have a : Tendsto (fun h : ℕ => c^(1/(h:ℝ))*ρ) atTop (𝓝 (c^(0:ℝ)*ρ)) :=
    (tendsto_const_nhds.rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl hc.ne')).mul_const ρ
  rw [Real.rpow_zero,one_mul] at a
  refine a.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with h hh
  rw [Real.mul_rpow hc.le (pow_nonneg hρ h),one_div,Real.pow_rpow_inv_natCast hρ (by omega)]

lemma root_lim {f : ℕ → ℝ} {c C ρ : ℝ} (hc : 0 < c) (hC : 0 < C) (hρ : 0 ≤ ρ)
    (l : ∀ h, c*ρ^h ≤ f h) (u : ∀ h, f h ≤ C*ρ^h) :
    Tendsto (fun h : ℕ => f h^(1/(h:ℝ))) atTop (𝓝 ρ) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (root_const hc hρ) (root_const hC hρ)
    (fun h => Real.rpow_le_rpow (by positivity) (l h) (by positivity))
    fun h => Real.rpow_le_rpow ((by positivity : 0 ≤ c*ρ^h).trans (l h)) (u h) (by positivity)

lemma root_limsup {f : ℕ → ℝ} {C ρ : ℝ} (hC : 0 < C) (hρ : 0 ≤ ρ) (f0 : ∀ h, 0 ≤ f h)
    (u : ∀ᶠ h in atTop, f h ≤ C*ρ^h) : limsup (fun h : ℕ => f h^(1/(h:ℝ))) atTop ≤ ρ := by
  have t := root_const hC hρ
  rw [← t.limsup_eq]
  have b : IsBoundedUnder (· ≥ ·) atTop fun h : ℕ => f h^(1/(h:ℝ)) :=
    isBoundedUnder_of ⟨0,fun h => Real.rpow_nonneg (f0 h) _⟩
  refine limsup_le_limsup ?_ b.isCoboundedUnder_le t.isBoundedUnder_le
  filter_upwards [u] with h hh
  exact Real.rpow_le_rpow (f0 h) hh (by positivity)

end Kol.Lp
