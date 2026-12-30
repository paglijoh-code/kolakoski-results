import FcMix
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! results/structure/finite-covers, Section 5, first part: cycles as factors, their orders, and
eigenvalues of covers. -/
namespace Kol.Fc
open Set MeasureTheory

/-- The cycle (ℤ/k,+1) is a factor of T: there is a continuous c with c∘T = c+1. -/
def Cyc {E : Type*} [TopologicalSpace E] (T : E ≃ₜ E) (k : ℕ) : Prop :=
  ∃ c : E → ZMod k, Continuous c ∧ ∀ y, c (T y) = c y+1

/-- Hypothesis (ii) of Theorem 3: an invariant probability that gives rational mass to every clopen
set. -/
def RatLaw {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] (S : Y ≃ₜ Y) : Prop :=
  ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ MeasurePreserving S ν ν ∧
    ∀ A : Set Y, IsClopen A → ∃ r : ℚ, ν.real A = r

lemma hpow {E : Type*} [TopologicalSpace E] (T : E ≃ₜ E) (n : ℕ) (y : E) :
    (T^n) y = T^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Homeomorph.mul_apply,ih,Function.iterate_succ_apply']

/-- A permutation all of whose cycles have lengths divisible by L maps to the cycle of order L. -/
lemma orb {P : Type*} (σ : Equiv.Perm P) (L : ℕ) (h : ∀ x (n : ℤ), (σ^n) x = x → (L:ℤ) ∣ n) :
    ∃ g : P → ZMod L, ∀ x, g (σ x) = g x+1 := by
  let s := Equiv.Perm.SameCycle.setoid σ
  let ρ (x : P) : P := (Quotient.mk s x).out
  have a (x : P) : ∃ n : ℤ, (σ^n) (ρ x) = x := Quotient.exact (s := s) (Quotient.out_eq _)
  have e (x : P) : ρ (σ x) = ρ x := by
    have : Quotient.mk s (σ x) = Quotient.mk s x :=
      Quotient.sound (s := s) (show σ.SameCycle (σ x) x from ⟨-1,by simp⟩)
    exact congrArg Quotient.out this
  choose n hn using a
  refine ⟨fun x => (n x : ZMod L),fun x => ?_⟩
  have h1 := hn (σ x)
  rw [e] at h1
  have h2 : (σ^(n x+1)) (ρ x) = σ x := by
    rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply,hn]
  have h3 := h (ρ x) (n (σ x)-(n x+1)) (by
    rw [sub_eq_neg_add,zpow_add,Equiv.Perm.mul_apply,h1,← h2,← Equiv.Perm.mul_apply,← zpow_add]
    simp)
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h3
  dsimp only
  rw [Int.cast_sub,Int.cast_add,Int.cast_one,sub_eq_zero] at h4
  exact h4

section
variable {E : Type*} [TopologicalSpace E] {T : E ≃ₜ E}

lemma Cyc.map {F : Type*} [TopologicalSpace F] {R : F ≃ₜ F} {k : ℕ} (h : Cyc R k) {π : E → F}
    (hπ : Continuous π) (e : ∀ y, π (T y) = R (π y)) : Cyc T k := by
  obtain ⟨c,h1,h2⟩ := h
  exact ⟨fun y => c (π y),h1.comp hπ,fun y => by dsimp only; rw [e,h2]⟩

lemma cyc_one : Cyc T 1 := ⟨fun _ => 0,continuous_const,fun _ => Subsingleton.elim _ _⟩

lemma Cyc.dvd {k l : ℕ} (h : Cyc T k) (d : l ∣ k) : Cyc T l := by
  obtain ⟨c,h1,h2⟩ := h
  exact ⟨fun y => ZMod.castHom d (ZMod l) (c y),continuous_of_discreteTopology.comp h1,
    fun y => by dsimp only; rw [h2,map_add,map_one]⟩

lemma Cyc.lcm {k l : ℕ} (h : Cyc T k) (g : Cyc T l) : Cyc T (k.lcm l) := by
  obtain ⟨c,h1,h2⟩ := h
  obtain ⟨d,g1,g2⟩ := g
  have pw (n : ℤ) (x : ZMod k × ZMod l) : ((Equiv.addRight (1 : ZMod k × ZMod l))^n) x =
      (x.1+n,x.2+n) := by
    ext <;> simp
  obtain ⟨u,hu⟩ := orb (Equiv.addRight (1 : ZMod k × ZMod l)) (k.lcm l) fun x n e => by
    rw [pw,Prod.ext_iff] at e
    have a : (n : ZMod k) = 0 := by simpa using e.1
    have b : (n : ZMod l) = 0 := by simpa using e.2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at a b
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact Nat.lcm_dvd (Int.natCast_dvd.1 a) (Int.natCast_dvd.1 b)
  refine ⟨fun y => u (c y,d y),continuous_of_discreteTopology.comp (h1.prodMk g1),fun y => ?_⟩
  dsimp only
  rw [h2,g2]
  exact hu (c y,d y)

/-- A nonempty compact system has no factor ℤ. -/
lemma cyc_zero [CompactSpace E] [Nonempty E] : ¬ Cyc T 0 := by
  rintro ⟨c,h1,h2⟩
  let g : E → ℤ := c
  have hg : Continuous g := (continuous_of_discreteTopology (f := (id : ZMod 0 → ℤ))).comp h1
  obtain ⟨y,-,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hg.continuousOn
  have a : g (T y) ≤ g y := hy (mem_univ _)
  have b : g (T y) = g y+1 := h2 y
  omega

/-- If all orders divide m, they are the divisors of one number. -/
lemma orders {m : ℕ} (m1 : 1 ≤ m) (h : ∀ k, Cyc T k → k ∣ m) :
    ∃ r, 1 ≤ r ∧ r ∣ m ∧ ∀ k, Cyc T k ↔ k ∣ r := by
  classical
  have c := Nat.findGreatest_spec (P := Cyc T) m1 cyc_one
  have p := Nat.le_findGreatest (P := Cyc T) m1 cyc_one
  refine ⟨Nat.findGreatest (Cyc T) m,p,h _ c,fun k => ⟨fun g => ?_,fun g => c.dvd g⟩⟩
  have a := g.lcm c
  have b := Nat.le_findGreatest (Nat.le_of_dvd m1 (h _ a)) a
  have d := Nat.dvd_lcm_right k (Nat.findGreatest (Cyc T) m)
  have e := Nat.le_antisymm b (Nat.le_of_dvd (by
    exact Nat.pos_of_dvd_of_pos (h _ a) m1) d)
  rw [← e]
  exact Nat.dvd_lcm_left _ _

end

/-! ### The order divides the number of sheets -/

section
variable {Y I : Type*} [TopologicalSpace Y] [TopologicalSpace I] [DiscreteTopology I] [Finite I]

/-- **(1)** of Section 5: the order of a cycle that is a factor of the cover divides m. -/
theorem order_dvd [CompactSpace Y] [Nonempty Y] [Nonempty I] {S : Y ≃ₜ Y} (hS : NoClopen S)
    {d : ℕ} (d1 : 1 ≤ d) {φ : Y → Equiv.Perm I} (h : IsLocallyConstant φ) {k : ℕ}
    (hc : Cyc (cov (S^d) φ h) k) : k ∣ Nat.card I := by
  classical
  have := Fintype.ofFinite I
  have k1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | g
    · exact absurd hc cyc_zero
    · exact g
  have nz : NeZero k := ⟨by omega⟩
  obtain ⟨c,h1,h2⟩ := hc
  let m (y : Y) (j : ZMod k) : ℕ := (Finset.univ.filter fun i => c (y,i) = j).card
  have st (y : Y) (j : ZMod k) : m ((S^d) y) (j+1) = m y j := by
    refine (Finset.card_equiv (φ y) fun i => ?_).symm
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    have : c ((S^d) y,φ y i) = c (y,i)+1 := h2 (y,i)
    rw [this,add_left_inj]
  have sts (n : ℕ) (y : Y) (j : ZMod k) : m ((S^d)^[n] y) (j+n) = m y j := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',Nat.cast_succ,← add_assoc,st,ih]
  have mc (j : ZMod k) : Continuous fun y => m y j := by
    have a : Continuous fun y => fun i => c (y,i) :=
      continuous_pi fun i => h1.comp (Continuous.prodMk_left i)
    exact (continuous_of_discreteTopology
      (f := fun v : I → ZMod k => (Finset.univ.filter fun i => v i = j).card)).comp a
  obtain ⟨y⟩ := ‹Nonempty Y›
  have co (z : Y) (j : ZMod k) : m z j = m y j := by
    have g := hS (d*k) (Nat.mul_pos d1 k1) {z | m z j = m y j}
      ((isClopen_discrete {m y j}).preimage (mc j)) (by
        ext z
        change m (S^[d*k] z) j = m y j ↔ m z j = m y j
        have a : S^[d*k] z = (S^d)^[k] z := by
          rw [← hpow,pow_mul,hpow]
        have b := sts k z j
        rw [ZMod.natCast_self,add_zero] at b
        rw [a,b])
    rcases g with g | g
    · have : y ∈ {z | m z j = m y j} := rfl
      rw [g] at this
      exact this.elim
    · have : z ∈ {z | m z j = m y j} := by rw [g]; trivial
      exact this
  have eq (j : ZMod k) : m y j = m y 0 := by
    have a := sts j.val y 0
    rwa [co,ZMod.natCast_zmod_val,zero_add] at a
  have tot : ∑ j : ZMod k, m y j = Fintype.card I :=
    (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := fun i => c (y,i)) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)).symm
  rw [Finset.sum_congr rfl fun j _ => eq j,Finset.sum_const,Finset.card_univ,ZMod.card,
    smul_eq_mul] at tot
  rw [Nat.card_eq_fintype_card,← tot]
  exact Nat.dvd_mul_right _ _
end

/-! ### Eigenvalues are roots of unity -/

lemma slit {w : ℂ} (h : ‖w‖ = 1) (g : w ≠ -1) : w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun a => g ?_,fun a => by simp [a] at h⟩
  have := Complex.norm_mul_exp_arg_mul_I w
  rw [h,a,Complex.exp_pi_mul_I] at this
  rw [← this]; simp

/-- A continuous function into the unit circle on a zero-dimensional compact space has a continuous
argument. -/
lemma lift_arg {E : Type*} [TopologicalSpace E] [CompactSpace E] [ZeroDimensionalSpace E] {f : E → ℂ}
    (hf : Continuous f) (h : ∀ y, ‖f y‖ = 1) :
    ∃ θ : E → ℝ, Continuous θ ∧ ∀ y, f y = Complex.exp (θ y*Complex.I) := by
  classical
  obtain ⟨A,hA,a1,a2⟩ := exists_clopen_of_closed_subset_open (Z := f⁻¹' {-1}) (U := f⁻¹' {1}ᶜ)
    (isClosed_singleton.preimage hf) (isClosed_singleton.isOpen_compl.preimage hf) (by
      intro y hy
      have : f y = -1 := hy
      change f y ≠ 1
      rw [this]; norm_num)
  refine ⟨fun y => if y ∈ A then Complex.arg (-f y)+Real.pi else Complex.arg (f y),?_,fun y => ?_⟩
  · refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ A
    · have s : -f y ∈ Complex.slitPlane := slit (by rw [norm_neg,h]) fun e => a2 hy (neg_inj.1 e)
      have c : ContinuousAt (fun y => Complex.arg (-f y)+Real.pi) y :=
        ((Complex.continuousAt_arg s).comp (f := fun y => -f y) hf.neg.continuousAt).add
          continuousAt_const
      refine c.congr ?_
      filter_upwards [hA.isOpen.mem_nhds hy] with z hz
      exact (ite_eq_left hz).symm
    · have s : f y ∈ Complex.slitPlane := slit (h y) fun e => hy (a1 e)
      have c : ContinuousAt (fun y => Complex.arg (f y)) y :=
        (Complex.continuousAt_arg s).comp hf.continuousAt
      refine c.congr ?_
      filter_upwards [hA.compl.isOpen.mem_nhds hy] with z hz
      exact (ite_eq_right hz).symm
  · have n (w : ℂ) (hw : ‖w‖ = 1) : Complex.exp (Complex.arg w*Complex.I) = w := by
      have := Complex.norm_mul_exp_arg_mul_I w
      rwa [hw,Complex.ofReal_one,one_mul] at this
    dsimp only
    split_ifs
    · rw [Complex.ofReal_add,add_mul,Complex.exp_add,n _ (by rw [norm_neg,h]),
        Complex.exp_pi_mul_I]
      ring
    · exact (n _ (h y)).symm

section
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {ν : Measure Y} [IsProbabilityMeasure ν]

lemma int_cont {f : Y → ℝ} (h : Continuous f) : Integrable f ν :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- An integer valued continuous function has a rational integral. -/
lemma int_rat (rat : ∀ A : Set Y, IsClopen A → ∃ r : ℚ, ν.real A = r) {N : Y → ℤ}
    (h : Continuous N) : ∃ r : ℚ, ∫ y, (N y : ℝ) ∂ν = r := by
  classical
  have fin : (range N).Finite := isCompact_iff_finite.1 (isCompact_range h)
  have cl (n : ℤ) : IsClopen (N⁻¹' {n}) := (isClopen_discrete {n}).preimage h
  choose r hr using fun n => rat _ (cl n)
  refine ⟨∑ n ∈ fin.toFinset, r n*n,?_⟩
  have e : (fun y => (N y : ℝ)) =
      fun y => ∑ n ∈ fin.toFinset, (N⁻¹' {n}).indicator (fun _ => (n:ℝ)) y := by
    funext y
    rw [Finset.sum_eq_single (N y)]
    · rw [indicator_of_mem (show y ∈ N⁻¹' {N y} from rfl)]
    · intro n _ hn
      exact indicator_of_notMem (fun g : N y = n => hn g.symm) _
    · intro g
      exact absurd (fin.mem_toFinset.2 (mem_range_self y)) g
  have ii (n : ℤ) : Integrable ((N⁻¹' {n}).indicator fun _ => (n:ℝ)) ν :=
    (integrable_const (n:ℝ)).indicator (cl n).isOpen.measurableSet
  rw [e,integral_finsetSum _ fun n _ => ii n]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_indicator_const _ (cl n).isOpen.measurableSet,hr,smul_eq_mul]

variable {I : Type*} [TopologicalSpace I] [DiscreteTopology I] [Finite I] [Nonempty I]

/-- The first step of Section 5: the eigenvalue of a continuous eigenfunction without zeros on a
cover is a root of unity. -/
theorem eigen_root [ZeroDimensionalSpace (Y × I)] {S : Y ≃ₜ Y} (inv : MeasurePreserving S ν ν)
    (rat : ∀ A : Set Y, IsClopen A → ∃ r : ℚ, ν.real A = r) {φ : Y → Equiv.Perm I}
    (h : IsLocallyConstant φ) {f : Y × I → ℂ} (hf : Continuous f) (f0 : ∀ z, f z ≠ 0) {l : ℂ}
    (hl : ∀ z, f (cov S φ h z) = l*f z) : ∃ k, 1 ≤ k ∧ l^k = 1 := by
  have := Fintype.ofFinite I
  have ne : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  set T := cov S φ h
  have pos (z : Y × I) : 0 < ‖f z‖ := norm_pos_iff.2 (f0 z)
  have l1 : ‖l‖ = 1 := by
    obtain ⟨a,-,ha⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.norm.continuousOn
    obtain ⟨b,-,hb⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.norm.continuousOn
    have h1 : ‖f (T a)‖ ≤ ‖f a‖ := ha (mem_univ _)
    have h2 : ‖f b‖ ≤ ‖f (T b)‖ := hb (mem_univ _)
    rw [hl,norm_mul] at h1 h2
    have := pos a
    have := pos b
    apply le_antisymm <;> nlinarith
  have hg : Continuous fun z => f z/(‖f z‖:ℂ) :=
    hf.div (Complex.continuous_ofReal.comp hf.norm) fun z => by
      exact_mod_cast (pos z).ne'
  obtain ⟨θ,t1,t2⟩ := lift_arg hg fun z => by
    rw [norm_div,Complex.norm_real,norm_norm,div_self (pos z).ne']
  set β := Complex.arg l
  have lb : l = Complex.exp (β*Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I l
    rw [l1,Complex.ofReal_one,one_mul] at this
    exact this.symm
  have pi0 : (2*Real.pi) ≠ 0 := by positivity
  have ex (z : Y × I) : ∃ n : ℤ, θ (T z) = θ z+β+n*(2*Real.pi) := by
    have a : Complex.exp (θ (T z)*Complex.I) = Complex.exp ((θ z+β)*Complex.I) := by
      rw [← t2,hl,norm_mul,l1,one_mul,add_mul,Complex.exp_add,← t2,← lb]
      ring
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 a
    refine ⟨n,?_⟩
    have b : ((θ (T z) : ℝ) : ℂ) = ((θ z+β+n*(2*Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hn]; push_cast; ring
    exact Complex.ofReal_injective b
  choose N hN using ex
  have cN : Continuous N := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    have : ((fun n : ℤ => (n:ℝ)) ∘ N) = fun z => (θ (T z)-θ z-β)/(2*Real.pi) := by
      funext z
      rw [eq_div_iff pi0]
      change (N z:ℝ)*_ = _
      rw [hN]; ring
    rw [this]
    exact (((t1.comp T.continuous).sub t1).sub continuous_const).div_const _
  choose r hr using fun i : I => int_rat (ν := ν) rat (cN.comp (Continuous.prodMk_left i))
  have ci (i : I) : Continuous fun y => θ (y,i) := t1.comp (Continuous.prodMk_left i)
  have key : ∑ i, ∫ y, θ (T (y,i)) ∂ν = ∑ i, ∫ y, θ (y,i) ∂ν := by
    have a : ∑ i, ∫ y, θ (T (y,i)) ∂ν = ∫ y, ∑ i, θ (S y,i) ∂ν := by
      have b (i : I) : Integrable (fun y => θ (T (y,i))) ν :=
        int_cont ((t1.comp T.continuous).comp (Continuous.prodMk_left i))
      rw [← integral_finsetSum _ fun i _ => b i]
      congr 1
      funext y
      exact Equiv.sum_comp (φ y) fun i => θ (S y,i)
    rw [a,inv.integral_comp S.measurableEmbedding fun y => ∑ i, θ (y,i),
      integral_finsetSum _ fun i _ => int_cont (ci i)]
  have key2 : ∑ i, ∫ y, θ (T (y,i)) ∂ν =
      ∑ i, ∫ y, θ (y,i) ∂ν+(Fintype.card I*β+(∑ i, (r i:ℝ))*(2*Real.pi)) := by
    have a (i : I) : ∫ y, θ (T (y,i)) ∂ν = ∫ y, θ (y,i) ∂ν+(β+r i*(2*Real.pi)) := by
      have b : (fun y => θ (T (y,i))) = fun y => θ (y,i)+(β+(N (y,i):ℝ)*(2*Real.pi)) := by
        funext y; rw [hN]; ring
      have c : Continuous fun y => (N (y,i):ℝ) :=
        Int.isClosedEmbedding_coe_real.continuous.comp (cN.comp (Continuous.prodMk_left i))
      have c1 : Integrable (fun y => (N (y,i):ℝ)*(2*Real.pi)) ν :=
        int_cont (c.mul continuous_const)
      have c2 : Integrable (fun y => β+(N (y,i):ℝ)*(2*Real.pi)) ν := (integrable_const β).add c1
      rw [b,integral_add (int_cont (ci i)) c2,integral_add (integrable_const _) c1,
        integral_mul_const,integral_const]
      have := hr i
      simp only [Function.comp_apply] at this
      rw [this]; simp
    rw [Finset.sum_congr rfl fun i _ => a i,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ← Finset.sum_mul]
    simp
  have m0 : (Fintype.card I:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let q : ℚ := -(∑ i, r i)/Fintype.card I
  have bq : β = q*(2*Real.pi) := by
    have a : Fintype.card I*β+(∑ i, (r i:ℝ))*(2*Real.pi) = 0 := by linarith
    simp only [q]
    push_cast
    field_simp
    linarith
  refine ⟨q.den,q.pos,?_⟩
  rw [lb,← Complex.exp_nat_mul,Complex.exp_eq_one_iff]
  refine ⟨q.num,?_⟩
  have nd : (q:ℂ)*q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  rw [bq]
  push_cast
  linear_combination (2*Real.pi*Complex.I)*nd
end

end Kol.Fc
#print axioms Kol.Fc.order_dvd
#print axioms Kol.Fc.eigen_root
