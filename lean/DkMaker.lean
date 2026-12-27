import Foundations.Dynamics.Ergodic.Birkhoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! dekking-law: Birkhoff averages along a triangular array (Maker's theorem). -/
namespace Kol.Dk
open Filter Topology MeasureTheory Finset
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

omit [MeasurableSpace X] in
lemma birk_eq (T : X → X) (g : X → ℝ) (n : ℕ) (x : X) :
    birkhoffAverage ℝ T g n x = (∑ i ∈ range n, g (T^[i] x))/n := by
  rw [birkhoffAverage,birkhoffSum,smul_eq_mul,div_eq_inv_mul]

/-- The average over the last N places tends to 0. -/
lemma tail_avg {c : ℕ → ℝ} {I : ℝ} (h : Tendsto (fun n : ℕ => (∑ i ∈ range n, c i)/n) atTop (𝓝 I))
    (N : ℕ) : Tendsto (fun n : ℕ => (∑ i ∈ Ico (n-N) n, c i)/n) atTop (𝓝 0) := by
  have a := h.comp (tendsto_sub_atTop_nat N)
  have b : Tendsto (fun n : ℕ => 1-(N:ℝ)/n) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (N:ℝ)).const_sub 1
  have k := h.sub (a.mul b)
  rw [mul_one,sub_self] at k
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop N] with n hn
  have n0 : (n:ℝ) ≠ 0 := by have : n ≠ 0 := by omega
                            exact_mod_cast this
  have q : ((n-N : ℕ):ℝ) = n-N := Nat.cast_sub hn.le
  have q0 : ((n-N : ℕ):ℝ) ≠ 0 := by have : n-N ≠ 0 := by omega
                                    exact_mod_cast this
  rw [sum_Ico_eq_sub _ (Nat.sub_le n N)]
  simp only [Function.comp]
  rw [show 1-(N:ℝ)/n = ((n-N : ℕ):ℝ)/n by rw [q]; field_simp]
  field_simp

/-- **Maker's theorem.** If g_j → g almost everywhere with an integrable bound, then the averages of
g_{h-1-i}(Tⁱx) over i < h tend to the mean of g. -/
theorem maker [IsProbabilityMeasure μ] (hT : Ergodic T μ) {g : ℕ → X → ℝ} {g0 G : X → ℝ}
    (hg : ∀ j, Measurable (g j)) (h0 : Measurable g0) (hG : Integrable G μ)
    (hb : ∀ᵐ x ∂μ, ∀ j, |g j x| ≤ G x) (hl : ∀ᵐ x ∂μ, Tendsto (fun j => g j x) atTop (𝓝 (g0 x))) :
    ∀ᵐ x ∂μ, Tendsto (fun h : ℕ => (∑ i ∈ range h, g (h-1-i) (T^[i] x))/h) atTop (𝓝 (∫ x, g0 x ∂μ)) := by
  let E : ℕ → ℕ → Set X := fun k N => {x | ∃ j ≥ N, 1/((k:ℝ)+1) < |g j x-g0 x|}
  have hE (k N : ℕ) : MeasurableSet (E k N) := by
    have : E k N = ⋃ j, ⋃ (_ : j ≥ N), {x | 1/((k:ℝ)+1) < |g j x-g0 x|} := by ext x; simp [E]
    rw [this]
    exact .iUnion fun j => .iUnion fun _ => measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hg j).sub h0))
  let F : ℕ → ℕ → X → ℝ := fun k N => (E k N).indicator fun x => 2*G x
  have both : ∀ᵐ x ∂μ, (∀ j, |g j x| ≤ G x) ∧ |g0 x| ≤ G x ∧
      Tendsto (fun j => g j x) atTop (𝓝 (g0 x)) := by
    filter_upwards [hb,hl] with x a b
    exact ⟨a,le_of_tendsto' b.abs a,b⟩
  have hF (k N : ℕ) : Integrable (F k N) μ := (hG.const_mul 2).indicator (hE k N)
  have small (k : ℕ) : Tendsto (fun N => ∫ x, F k N x ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ) (F := F k) (f := fun _ => (0:ℝ))
      (fun x => 2*G x) (fun N => (hF k N).aestronglyMeasurable) (hG.const_mul 2)
      (fun N => by
        filter_upwards [both] with x hx
        have p : 0 ≤ G x := (abs_nonneg _).trans hx.2.1
        by_cases q : x ∈ E k N
        · rw [show F k N x = 2*G x from Set.indicator_of_mem q _,Real.norm_eq_abs,
            abs_of_nonneg (by linarith)]
        · rw [show F k N x = 0 from Set.indicator_of_notMem q _,norm_zero]; linarith)
      (by
        filter_upwards [both] with x hx
        obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hx.2.2 (1/((k:ℝ)+1)) (by positivity)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        refine (Set.indicator_of_notMem ?_ _).symm
        rintro ⟨j,hj,q⟩
        have := hN j (hn.trans hj)
        rw [Real.dist_eq] at this; linarith)
    simpa using this
  have i0 : Integrable g0 μ := hG.mono' h0.aestronglyMeasurable (by
    filter_upwards [both] with x hx; exact hx.2.1)
  have orb : ∀ᵐ x ∂μ, ∀ i, (∀ j, |g j (T^[i] x)| ≤ G (T^[i] x)) ∧ |g0 (T^[i] x)| ≤ G (T^[i] x) :=
    ae_all_iff.2 fun i => (hT.toMeasurePreserving.iterate i).quasiMeasurePreserving.ae
      (p := fun y => (∀ j, |g j y| ≤ G y) ∧ |g0 y| ≤ G y)
      (both.mono fun x hx => ⟨hx.1,hx.2.1⟩)
  have BF : ∀ᵐ x ∂μ, ∀ k N, Tendsto (fun n => birkhoffAverage ℝ T (F k N) n x) atTop
      (𝓝 (∫ y, F k N y ∂μ)) :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun N => hT.ae_tendsto_birkhoffAverage (hF k N)
  filter_upwards [orb,BF,hT.ae_tendsto_birkhoffAverage hG,hT.ae_tendsto_birkhoffAverage i0]
    with x o bF bG b0
  simp only [birk_eq] at bF bG b0
  have key : Tendsto (fun h : ℕ => (∑ i ∈ range h, (g (h-1-i) (T^[i] x)-g0 (T^[i] x)))/h) atTop
      (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < ε/4 by linarith)
    obtain ⟨N,hN⟩ := ((small k).eventually_lt_const (show 0 < ε/4 by linarith)).exists
    have t1 := (bF k N).eventually_lt_const hN
    have t2 := (tail_avg bG N).eventually_lt_const (show 0 < ε/8 by linarith)
    obtain ⟨H,hH⟩ := eventually_atTop.1 (t1.and (t2.and (eventually_gt_atTop 0)))
    refine ⟨H,fun h hh => ?_⟩
    obtain ⟨a,b,p⟩ := hH h hh
    have p' : (0:ℝ) < h := by exact_mod_cast p
    rw [div_lt_iff₀ p'] at a b
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos p',div_lt_iff₀ p']
    have term : ∀ i ∈ range h, |g (h-1-i) (T^[i] x)-g0 (T^[i] x)| ≤
        ε/4+F k N (T^[i] x)+(if h-N ≤ i then 2*G (T^[i] x) else 0) := by
      intro i hi
      have hi := mem_range.1 hi
      have o1 := (o i).1 (h-1-i)
      have o2 := (o i).2
      have G0 : 0 ≤ G (T^[i] x) := (abs_nonneg _).trans o2
      have two : |g (h-1-i) (T^[i] x)-g0 (T^[i] x)| ≤ 2*G (T^[i] x) :=
        (abs_sub _ _).trans (by linarith)
      have F0 : 0 ≤ F k N (T^[i] x) := Set.indicator_apply_nonneg fun _ => by linarith
      by_cases q : h-N ≤ i
      · rw [ite_eq_left q]; linarith
      rw [ite_eq_right q]
      by_cases e : T^[i] x ∈ E k N
      · rw [show F k N (T^[i] x) = 2*G (T^[i] x) from Set.indicator_of_mem e _]; linarith
      · have : ¬(1/((k:ℝ)+1) < |g (h-1-i) (T^[i] x)-g0 (T^[i] x)|) :=
          fun z => e ⟨h-1-i,by omega,z⟩
        linarith
    refine (abs_sum_le_sum_abs _ _).trans_lt ((sum_le_sum term).trans_lt ?_)
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    have last : ∑ i ∈ range h, (if h-N ≤ i then 2*G (T^[i] x) else 0) =
        2*∑ i ∈ Ico (h-N) h, G (T^[i] x) := by
      rw [← sum_filter,mul_sum]
      refine sum_congr ?_ fun _ _ => rfl
      ext i; simp only [mem_filter,mem_range,mem_Ico]; omega
    rw [last]
    nlinarith
  have s := key.add b0
  rw [zero_add] at s
  refine s.congr fun h => ?_
  rw [← add_div,← sum_add_distrib]
  exact congrArg (·/(h:ℝ)) (sum_congr rfl fun i _ => by ring)

/-- Averages that converge deviate by at most εn + C. -/
lemma dev {s : ℕ → ℝ} {c : ℝ} (h : Tendsto (fun n : ℕ => (∑ i ∈ range n, s i)/n) atTop (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) : ∃ C, 0 ≤ C ∧ ∀ n : ℕ, |∑ i ∈ range n, s i-n*c| ≤ ε*n+C := by
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 h ε hε
  refine ⟨∑ n ∈ range N, |∑ i ∈ range n, s i-n*c|,sum_nonneg fun _ _ => abs_nonneg _,fun n => ?_⟩
  by_cases q : n < N
  · have := single_le_sum (f := fun n : ℕ => |∑ i ∈ range n, s i-n*c|)
      (fun _ _ => abs_nonneg _) (mem_range.2 q)
    have : 0 ≤ ε*n := by positivity
    linarith
  · have k := hN n (by omega)
    have C0 : 0 ≤ ∑ n ∈ range N, |∑ i ∈ range n, s i-n*c| := sum_nonneg fun _ _ => abs_nonneg _
    rcases Nat.eq_zero_or_pos n with rfl | p
    · simpa using C0
    have p' : (0:ℝ) < n := by exact_mod_cast p
    have e : ∑ i ∈ range n, s i-n*c = ((∑ i ∈ range n, s i)/n-c)*n := by field_simp
    rw [Real.dist_eq] at k
    rw [e,abs_mul,abs_of_pos p']
    nlinarith

/-- A sum over an interval around 0, split at 0. -/
lemma split_sum (f : ℤ → ℝ) (m n : ℕ) : ∑ z ∈ Ico (-(m:ℤ)) n, f z =
    ∑ i ∈ range n, f i+(∑ i ∈ range (m+1), f (-(i:ℤ))-f 0) := by
  have z0 : ∑ z ∈ Ico (-(m:ℤ)) (0:ℕ), f z = ∑ i ∈ range (m+1), f (-(i:ℤ))-f 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have : Ico (-((m+1:ℕ):ℤ)) ((0:ℕ):ℤ) = insert (-((m+1:ℕ):ℤ)) (Ico (-(m:ℤ)) ((0:ℕ):ℤ)) := by
        ext z; simp only [mem_insert,mem_Ico]; omega
      rw [this,sum_insert (by simp only [mem_Ico]; omega),ih,sum_range_succ _ (m+1)]; ring
  induction n with
  | zero => rw [z0]; simp
  | succ n ih =>
    have : Ico (-(m:ℤ)) ((n+1:ℕ):ℤ) = insert (n:ℤ) (Ico (-(m:ℤ)) (n:ℤ)) := by
      ext z; simp only [mem_insert,mem_Ico]; omega
    rw [this,sum_insert (by simp),ih,sum_range_succ (fun i : ℕ => f i) n]; ring

/-- Two one-sided averages give the averages over intervals around 0 whose length grows. -/
theorem ends_avg {s : ℤ → ℝ} {c : ℝ}
    (hf : Tendsto (fun n : ℕ => (∑ i ∈ range n, s i)/n) atTop (𝓝 c))
    (hb : Tendsto (fun n : ℕ => (∑ i ∈ range n, s (-(i:ℤ)))/n) atTop (𝓝 c))
    {a b : ℕ → ℤ} (ha : ∀ j, a j ≤ 0) (hb0 : ∀ j, 0 ≤ b j)
    (hL : Tendsto (fun j => ((b j-a j : ℤ):ℝ)) atTop atTop) :
    Tendsto (fun j => (∑ z ∈ Ico (a j) (b j), s z)/((b j-a j : ℤ):ℝ)) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C,C0,hC⟩ := dev hf (show 0 < ε/2 by linarith)
  obtain ⟨D,D0,hD⟩ := dev hb (show 0 < ε/2 by linarith)
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hL.eventually_gt_atTop ((C+D+ε+|s 0|+|c|)*(2/ε)))
  refine ⟨J,fun j hj => ?_⟩
  have big := hJ j hj
  obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 (ha j))
  obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (hb0 j)
  have am : a j = -(m:ℤ) := by omega
  rw [am,hn] at big ⊢
  have cs : (((n:ℤ)- -(m:ℤ) : ℤ):ℝ) = n+m := by push_cast; ring
  rw [cs] at big ⊢
  have K : 0 ≤ C+D+ε+|s 0|+|c| := by positivity
  have L0 : (0:ℝ) < n+m := lt_of_le_of_lt (by positivity) big
  rw [mul_div_assoc',div_lt_iff₀ hε] at big
  have x1 := hC n
  have x2 := hD (m+1)
  push_cast at x2
  have e : (∑ z ∈ Ico (-(m:ℤ)) n, s z)/((n:ℝ)+m)-c =
      ((∑ i ∈ range n, s i-n*c)+(∑ i ∈ range (m+1), s (-(i:ℤ))-(m+1)*c)-s 0+c)/((n:ℝ)+m) := by
    rw [split_sum]; field_simp; ring
  rw [Real.dist_eq,e,abs_div,abs_of_pos L0,div_lt_iff₀ L0]
  have t := abs_le.1 x1
  have t' := abs_le.1 x2
  have t2 := abs_le.1 (le_refl |s 0|)
  have t3 := abs_le.1 (le_refl |c|)
  rw [abs_lt]
  constructor <;> nlinarith [t.1,t.2,t'.1,t'.2,t2.1,t2.2,t3.1,t3.2]

end Kol.Dk
#print axioms Kol.Dk.maker
#print axioms Kol.Dk.ends_avg
