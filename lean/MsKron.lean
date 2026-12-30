import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! structure/mean-square-gaps §10: an integer sequence that grows like β^h with square summable errors
satisfies an integer recurrence, and β is an algebraic integer (Hadamard, Kronecker, Fatou). -/
namespace Kol.Kron
open Finset Filter Topology Matrix

/-! ### Hadamard's inequality -/

/-- Hadamard: |det B| is at most the product of the lengths of the columns. -/
theorem hadamard {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : |B.det| ≤ ∏ j, √(∑ i, B i j^2) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨finrank_euclideanSpace_fin⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun j => WithLp.toLp 2 fun i => B i j
  have h := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [b.toBasis.orientation.volumeForm_robust b rfl,Module.Basis.det_apply] at h
  have e : b.toBasis.toMatrix v = B := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp [b,v]
  rw [e] at h
  refine h.trans (le_of_eq (prod_congr rfl fun j _ => ?_))
  rw [EuclideanSpace.norm_eq]
  simp [v]

/-! ### Kronecker's criterion -/
variable {a : ℕ → ℤ} {n r : ℕ}

/-- The Hankel determinant of size n. -/
def Hk (a : ℕ → ℤ) (n : ℕ) : ℤ := (Matrix.of fun i j : Fin n => a (i+j)).det

lemma hk_zero : Hk a 0 = 1 := by simp [Hk]

lemma hk_iff : Hk a n = 0 ↔ ∃ v : ℕ → ℤ, (∃ j < n, v j ≠ 0) ∧ ∀ i < n, ∑ j ∈ range n, v j*a (i+j) = 0 := by
  unfold Hk
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v,hv,e⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.1 hv
    refine ⟨fun i => if h : i < n then v ⟨i,h⟩ else 0,⟨j,j.2,by simpa using hj⟩,fun i hi => ?_⟩
    have := congrFun e ⟨i,hi⟩
    rw [← Fin.sum_univ_eq_sum_range fun j => (if h : j < n then v ⟨j,h⟩ else 0)*a (i+j)]
    simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.zero_apply] at this
    rw [← this]
    refine sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  · rintro ⟨v,⟨j,hj,h0⟩,e⟩
    refine ⟨fun i => v i,fun h => h0 (congrFun h ⟨j,hj⟩),funext fun i => ?_⟩
    have := e i i.2
    rw [← Fin.sum_univ_eq_sum_range fun j => v j*a (i+j)] at this
    simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.zero_apply]
    rw [← this]
    exact sum_congr rfl fun j _ => mul_comm _ _

/-- Kronecker: if the Hankel determinants vanish from some size on, there is a linear recurrence. -/
theorem kronecker (h : ∀ᶠ n in atTop, Hk a n = 0) :
    ∃ r, ∃ c : ℕ → ℤ, c r ≠ 0 ∧ ∀ i, ∑ j ∈ range (r+1), c j*a (i+j) = 0 := by
  classical
  have ex : ∃ m, ∀ n ≥ m, Hk a n = 0 := eventually_atTop.1 h
  have h1 := Nat.find_spec ex
  have h2 := fun m (hm : m < Nat.find ex) => Nat.find_min ex hm
  generalize Nat.find ex = m at h1 h2
  rcases m with _ | r
  · have := h1 0 le_rfl
    rw [hk_zero] at this; exact absurd this one_ne_zero
  have hr : Hk a r ≠ 0 := fun h => h2 r (Nat.lt_succ_self r) fun n hn => by
    rcases Nat.eq_or_lt_of_le hn with rfl | l
    · exact h
    · exact h1 n l
  obtain ⟨c,⟨j,hj,h0⟩,e⟩ := hk_iff.1 (h1 (r+1) le_rfl)
  have cr : c r ≠ 0 := fun z => hr (hk_iff.2 ⟨c,⟨j,by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with l | rfl
      · exact l
      · exact absurd z h0,h0⟩,fun i hi => by
      have := e i (by omega)
      rwa [sum_range_succ,z,zero_mul,add_zero] at this⟩)
  refine ⟨r,c,cr,fun i => ?_⟩
  set u : ℕ → ℤ := fun i => ∑ j ∈ range (r+1), c j*a (i+j) with hu
  change u i = 0
  induction i using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m ≤ r
    · exact e m (by omega)
    by_contra um
    obtain ⟨v,⟨j,hj,h0⟩,ev⟩ := hk_iff.1 (h1 (m+1) (by omega))
    have sw : ∀ t ≤ m-r, ∑ j ∈ range (m+1), v j*u (t+j) = 0 := fun t ht => by
      have : ∑ j ∈ range (m+1), v j*u (t+j) = ∑ i ∈ range (r+1), c i*∑ j ∈ range (m+1), v j*a (t+i+j) := by
        simp only [hu,mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [show t+j+i = t+i+j by omega]; ring
      rw [this]
      refine sum_eq_zero fun i hi => ?_
      rw [ev (t+i) (by have := mem_range.1 hi; omega),mul_zero]
    have vz : ∀ t ≤ m-r, ∀ j, m-t ≤ j → j ≤ m → v j = 0 := by
      intro t
      induction t with
      | zero =>
        intro _ j j1 j2
        obtain rfl : j = m := by omega
        have := sw 0 (Nat.zero_le _)
        rw [sum_eq_single j (fun i hi ne => by
          rw [Nat.zero_add,ih i (by have := mem_range.1 hi; omega),mul_zero]) (by simp),Nat.zero_add] at this
        exact (mul_eq_zero.1 this).resolve_right um
      | succ t it =>
        intro ht j j1 j2
        by_cases q : m-t ≤ j
        · exact it (by omega) j q j2
        obtain rfl : j = m-(t+1) := by omega
        have := sw (t+1) ht
        rw [sum_eq_single (m-(t+1)) (fun i hi ne => by
          have := mem_range.1 hi
          by_cases q : m-t ≤ i
          · rw [it (by omega) i q (by omega),zero_mul]
          · rw [ih (t+1+i) (by omega),mul_zero]) (fun h => absurd (mem_range.2 (by omega)) h),
          show t+1+(m-(t+1)) = m by omega] at this
        exact (mul_eq_zero.1 this).resolve_right um
    have jr : j < r := by
      by_contra q
      exact h0 (vz (m-r) le_rfl j (by omega) (by omega))
    refine hr (hk_iff.2 ⟨v,⟨j,jr,h0⟩,fun i hi => ?_⟩)
    rw [← ev i (by omega)]
    refine sum_subset (range_subset_range.2 (by omega)) fun j hj nj => ?_
    rw [vz (m-r) le_rfl j (by have : ¬ j < r := fun h => nj (mem_range.2 h); omega)
      (by have := mem_range.1 hj; omega),zero_mul]

/-! ### Fatou's lemma, as a recurrence with leading coefficient 1 -/

/-- The sequences with a given recurrence. -/
def Rc (r : ℕ) (c : ℕ → ℤ) : Submodule ℤ (ℕ → ℤ) where
  carrier := {x | ∀ i, ∑ j ∈ range (r+1), c j*x (i+j) = 0}
  add_mem' := fun {x y} hx hy i => by
    simp only [Pi.add_apply,mul_add,sum_add_distrib]; rw [hx i,hy i,add_zero]
  zero_mem' := fun i => by simp
  smul_mem' := fun k x hx i => by
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ k]; rw [← mul_sum,hx i,mul_zero]

lemma rc_noeth {c : ℕ → ℤ} (h : c r ≠ 0) : IsNoetherian ℤ (Rc r c) := by
  let f : Rc r c →ₗ[ℤ] Fin r → ℤ :=
    { toFun := fun x i => x.1 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine isNoetherian_of_injective f ((injective_iff_map_eq_zero f).2 fun x hx => Subtype.ext (funext fun i => ?_))
  change x.1 i = 0
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases q : i < r
    · exact congrFun hx ⟨i,q⟩
    have := x.2 (i-r)
    rw [sum_range_succ,sum_eq_zero fun j hj => by
      rw [ih _ (by have := mem_range.1 hj; omega),mul_zero],zero_add,Nat.sub_add_cancel (by omega)] at this
    exact (mul_eq_zero.1 this).resolve_left h

theorem fatou {c : ℕ → ℤ} (h : c r ≠ 0) (e : ∀ i, ∑ j ∈ range (r+1), c j*a (i+j) = 0) :
    ∃ n, ∃ b : Fin n → ℤ, ∀ k, a (k+n) = ∑ i : Fin n, b i*a (k+i) := by
  have := rc_noeth h
  let s : ℕ → Rc r c := fun n => ⟨fun k => a (k+n),fun i => by
    rw [← e (i+n)]; exact sum_congr rfl fun j _ => by rw [Nat.add_right_comm]⟩
  let g : ℕ →o Submodule ℤ (Rc r c) :=
    { toFun := fun n => Submodule.span ℤ (Set.range fun i : Fin n => s i)
      monotone' := fun m n hmn => Submodule.span_mono (by
        rintro _ ⟨i,rfl⟩; exact ⟨⟨i,i.2.trans_le hmn⟩,rfl⟩) }
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.2 this g
  have m1 : s n ∈ g (n+1) := Submodule.subset_span ⟨⟨n,Nat.lt_succ_self n⟩,rfl⟩
  rw [← hn (n+1) (Nat.le_succ n)] at m1
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 m1
  refine ⟨n,b,fun k => ?_⟩
  have := congrFun (congrArg Subtype.val hb) k
  simp only [s,Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at this
  exact this.symm

/-! ### β is an algebraic integer -/

lemma integral_of_rec {β : ℝ} {b : Fin n → ℤ} (h : ∀ k, a (k+n) = ∑ i : Fin n, b i*a (k+i))
    (he : Tendsto (fun k => (a (k+1):ℝ)-β*a k) atTop (𝓝 0))
    (hi : Tendsto (fun k => (a k:ℝ)) atTop atTop) : IsIntegral ℤ β := by
  have sh : ∀ i : ℕ, Tendsto (fun k => (a (k+i):ℝ)-β^i*a k) atTop (𝓝 0) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := (he.comp (tendsto_add_atTop_nat i)).add (ih.const_mul β)
      rw [mul_zero,add_zero] at this
      refine this.congr fun k => ?_
      simp only [Function.comp_apply]
      rw [pow_succ,← Nat.add_assoc]; ring
  have t : Tendsto (fun k => (β^n-∑ i : Fin n, b i*β^(i:ℕ))*(a k:ℝ)) atTop (𝓝 0) := by
    have := (tendsto_finsetSum (univ : Finset (Fin n)) fun i _ => (sh i).const_mul (b i:ℝ)).sub (sh n)
    simp only [mul_zero,sum_const_zero,sub_zero] at this
    refine this.congr fun k => ?_
    rw [h k]; push_cast
    rw [sub_mul,sum_mul]
    simp only [mul_sub,sum_sub_distrib]
    simp only [mul_assoc]; ring
  have z : β^n-∑ i : Fin n, b i*β^(i:ℕ) = 0 := by
    by_contra q
    have := t.div_atTop hi
    refine q (tendsto_nhds_unique (Tendsto.congr' ?_ tendsto_const_nhds) this)
    filter_upwards [hi.eventually_gt_atTop 0] with k hk
    rw [mul_div_assoc,div_self hk.ne',mul_one]
  refine ⟨Polynomial.X^n-∑ i : Fin n, Polynomial.C (b i)*Polynomial.X^(i:ℕ),
    Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt b),?_⟩
  rw [Polynomial.eval₂_sub,Polynomial.eval₂_X_pow,Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X_pow]
  exact z

lemma prod_small {f : ℕ → ℝ} (h0 : ∀ i, 0 ≤ f i) (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => ∏ i ∈ range n, f i) atTop (𝓝 0) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (h.eventually_le_const (show (0:ℝ) < 1/2 by norm_num))
  rw [← tendsto_add_atTop_iff_nat J]
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul
    (∏ i ∈ range J, f i)
  rw [mul_zero] at t
  refine squeeze_zero (fun n => prod_nonneg fun i _ => h0 i) (fun n => ?_) t
  rw [Nat.add_comm n J,prod_range_add]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => h0 i)
  calc ∏ i ∈ range n, f (J+i) ≤ ∏ _i ∈ range n, (1/2:ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => h0 _) fun i _ => hJ _ (Nat.le_add_right _ _)
    _ = _ := by rw [prod_const,card_range]

/-- The determinants vanish. -/
lemma hk_vanish {β C : ℝ} (hb : 1 ≤ β) (ha : ∀ i, |(a i:ℝ)| ≤ C*β^i)
    (hs : Summable fun i => ((a (i+1):ℝ)-β*a i)^2) : ∀ᶠ n in atTop, Hk a n = 0 := by
  set η : ℕ → ℝ := fun i => (a (i+1):ℝ)-β*a i with hη
  have C0 : 0 ≤ C := by have := (abs_nonneg _).trans (ha 0); simpa using this
  let R : ℕ → ℝ := fun j => ∑' i, η (i+j)^2
  have R0 : ∀ j, 0 ≤ R j := fun j => tsum_nonneg fun i => sq_nonneg _
  have Rl : Tendsto R atTop (𝓝 0) := tendsto_sum_nat_add fun i => η i^2
  have f0 : ∀ j, 0 ≤ 2*β*√(R j) := fun j => by positivity
  have fl : Tendsto (fun j => 2*β*√(R j)) atTop (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto _).comp Rl).const_mul (2*β)
    rwa [Real.sqrt_zero,mul_zero] at this
  have key : ∀ n, |(Hk a (n+1):ℝ)| ≤ C*∏ j ∈ range n, (2*β*√(R j)) := fun n => by
    let U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j => (a (i+j):ℝ)
    let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j =>
      Fin.cases (a i:ℝ) (fun j : Fin n => η (i+j)) j
    have e1 : (Hk a (n+1):ℝ) = U.det := by
      have := Int.cast_det (R := ℝ) (Matrix.of fun i j : Fin (n+1) => a (i+j))
      exact this
    have e2 : U.det = B.det := Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => β)
      (fun i => by simp [U,B]) fun i j => by
        simp only [U,B,Matrix.of_apply,Fin.cases_succ,Fin.val_succ,Fin.val_castSucc,hη]
        rw [← Nat.add_assoc]; ring
    rw [e1,e2]
    refine (hadamard B).trans ?_
    rw [Fin.prod_univ_succ]
    have c0 : √(∑ i, B i 0^2) ≤ C*(2*β)^n := by
      refine Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
      have : ∀ i : Fin (n+1), B i 0^2 ≤ (C*β^n)^2 := fun i => by
        have h1 : B i 0 = a i := by simp [B]
        rw [h1,← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((ha i).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hb (by omega)) C0)) 2
      refine (sum_le_sum fun i _ => this i).trans ?_
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have h2 : ((n+1:ℕ):ℝ) ≤ (2^n)^2 := by
        have h3 : n+1 ≤ 2^n := Nat.lt_two_pow_self
        have h4 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
        have h5 : ((n+1:ℕ):ℝ) ≤ 2^n := by exact_mod_cast h3
        nlinarith
      calc ((n+1:ℕ):ℝ)*(C*β^n)^2 ≤ (2^n)^2*(C*β^n)^2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = _ := by rw [mul_pow 2 β]; ring
    have cj : ∀ j : Fin n, √(∑ i, B i j.succ^2) ≤ √(R j) := fun j => by
      refine Real.sqrt_le_sqrt ?_
      have : ∀ i : Fin (n+1), B i j.succ^2 = η (i+j)^2 := fun i => by simp [B]
      simp only [this]
      rw [Fin.sum_univ_eq_sum_range fun i => η (i+j)^2]
      exact ((summable_nat_add_iff (f := fun i => η i^2) (j:ℕ)).2 hs).sum_le_tsum _ fun i _ => sq_nonneg _
    calc √(∑ i, B i 0^2)*∏ j : Fin n, √(∑ i, B i j.succ^2) ≤ C*(2*β)^n*∏ j : Fin n, √(R j) :=
          mul_le_mul c0 (Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun j _ => cj j)
            (prod_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)
      _ = _ := by
          rw [Fin.prod_univ_eq_prod_range fun j => √(R j),prod_mul_distrib,prod_const,card_range]; ring
  have lim := (prod_small f0 fl).const_mul C
  rw [mul_zero] at lim
  obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually_lt_const one_pos)
  refine eventually_atTop.2 ⟨N+1,fun n hn => ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have := (key m).trans_lt (hN m (by omega))
  have : |Hk a (m+1)| < 1 := by exact_mod_cast this
  exact Int.abs_lt_one_iff.1 this

/-- An integer sequence that tends to infinity, is O(β^i), and has square summable errors
a(i+1) - βa(i): then β is an algebraic integer. -/
theorem integral {β C : ℝ} (hb : 1 ≤ β) (ha : ∀ i, |(a i:ℝ)| ≤ C*β^i)
    (hs : Summable fun i => ((a (i+1):ℝ)-β*a i)^2) (hi : Tendsto (fun k => (a k:ℝ)) atTop atTop) :
    IsIntegral ℤ β := by
  obtain ⟨r,c,cr,e⟩ := kronecker (hk_vanish hb ha hs)
  obtain ⟨n,b,h⟩ := fatou cr e
  refine integral_of_rec h ?_ hi
  have := (Real.continuous_sqrt.tendsto _).comp hs.tendsto_atTop_zero
  rw [Real.sqrt_zero] at this
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 (this.congr fun k => ?_)
  simp only [Function.comp_apply,Real.sqrt_sq_eq_abs]

end Kol.Kron
