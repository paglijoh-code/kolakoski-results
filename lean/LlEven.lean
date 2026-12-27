import LlMain

/-! limit-laws, change of law: on a subshift all of whose laws have the mean letter m, the mean
letter of long words tends to m uniformly. And a race lemma for growth along cycles. -/
namespace Kol.Ll
open List Set MeasureTheory Filter Topology Kol.TT Kol.TZ Kol.FG Kol.DZ
open Kol.OM (MinSub Lg wd_mem_Lg)

variable {Y : Sh BX} {f b : ℝ} {p : ℕ}

/-- **Change of law**, from the laws on Y to the single words of Y. -/
theorem even_mean (h : ∀ μ ∈ DZ.Law Y.1, mb μ = f) {r : ℝ} (r0 : 0 < r) :
    ∃ N : ℕ, ∀ w ∈ Lg Y.1, N ≤ w.length → |(valsum w : ℝ)-f*w.length| ≤ r*w.length := by
  classical
  by_contra! H
  have pick (k : ℕ) : ∃ x ∈ Y.1, ∃ n ≥ k,
      r ≤ |(valsum (wd x 0 (n+1)) : ℝ)/(n+1 : ℕ)-f| := by
    obtain ⟨w,⟨x,hx,a,e⟩,l,big⟩ := H (k+1)
    obtain ⟨n,hn⟩ : ∃ n, w.length = n+1 := ⟨w.length-1,by omega⟩
    refine ⟨zsh a x,(OM.inv_all Y.2.inv a x).2 hx,n,by omega,?_⟩
    rw [wd_zsh,zero_add,← hn,e]
    have p : (0 : ℝ) < w.length := by rw [hn]; positivity
    rw [div_sub' p.ne',abs_div,abs_of_pos p,le_div_iff₀ p,mul_comm (w.length : ℝ) f]
    exact big.le
  choose x hx n hn far using pick
  have nt : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have ht : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨ν,-,hν⟩ := isCompact_univ.ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun k => BD.em (x k) (n k)) (by simp)
  have hν : Tendsto (fun k => BD.em (x k) (n k)) (hyperfilter ℕ) (𝓝 ν) := hν
  have law : (ν : Measure (ℤ → Bool)) ∈ DZ.Law Y.1 := by
    refine ⟨inferInstance,BD.inv_of_varying nt ht hν,?_⟩
    have sub : Y.1ᶜ ⊆ ⋃ (m : ℕ), {y | wd y (-m) (2*m) ∉ Lg Y.1} := fun y hy => by
      by_contra q
      simp only [mem_iUnion,Set.mem_ofPred_eq,not_exists,not_not] at q
      exact hy (mem_of_words Y.2.closed Y.2.inv q)
    refine measure_mono_null sub (measure_iUnion_null fun m => ?_)
    have cl : IsClopen {y : ℤ → Bool | wd y (-m) (2*m) ∉ Lg Y.1} :=
      (isClopen_discrete {w : Fin (2*m) → Bool | List.ofFn w ∉ Lg Y.1}).preimage
        (continuous_pi fun i => continuous_apply (-(m : ℤ)+(i : ℤ)))
    refine (measureReal_eq_zero_iff).1 (tendsto_nhds_unique (BD.tendsto_real hν cl)
      (tendsto_const_nhds.congr fun k => ?_))
    have z (i : ℕ) : ¬ zsh (i : ℤ) (x k) ∈ {y : ℤ → Bool | wd y (-m) (2*m) ∉ Lg Y.1} :=
      fun q => q (wd_mem_Lg ((OM.inv_all Y.2.inv i _).2 (hx k)) _ _)
    rw [BD.em_real _ _ cl.isOpen.measurableSet]
    simp only [z,Finset.filter_false,Finset.card_empty,Nat.cast_zero,zero_div]
  have cl : IsClopen {y : ℤ → Bool | y 0 = true} :=
    (isClopen_discrete {true}).preimage (continuous_apply (0 : ℤ))
  have a := (((BD.tendsto_real hν cl).const_add 1).sub_const f).abs
  have b := ge_of_tendsto' a (b := r) fun k => by rw [← BD.valsum_wd]; exact far k
  have c : 1+(ν : Measure (ℤ → Bool)).real {y | y 0 = true} = f := h ν law
  rw [c,sub_self,abs_zero] at b
  linarith

lemma steps {x g : ℕ → ℝ} {K : ℕ} (g0 : ∀ i, 0 ≤ g i) (h : ∀ k ≥ K, g k*x k ≤ x (k+1)) {n : ℕ}
    (hn : K ≤ n) (q : ℕ) : (∏ i ∈ Finset.range q, g (n+i))*x n ≤ x (n+q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.prod_range_succ,mul_comm _ (g (n+q)),mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (g0 _)).trans (h (n+q) (by omega))

/-- If x stays below y, the growth of x over a cycle is at most that of y. -/
theorem race {x y m : ℕ → ℝ} (hp : 1 ≤ p) (per : ∀ i, m (i+p) = m i) (m1 : ∀ i, 1 ≤ m i)
    (b0 : 0 ≤ b) (pos : ∀ k, 0 < x k) (le : ∀ k, x k ≤ y k)
    (lo : ∀ r > 0, ∃ K : ℕ, ∀ k ≥ K, (m k-r)*x k ≤ x (k+1))
    (hi : ∀ r > 0, ∃ K : ℕ, ∀ k ≥ K, y (k+1) ≤ (b+r)*y k) :
    ∏ i ∈ Finset.range p, m i ≤ b^p := by
  have per' (k i : ℕ) : m (p*k+i) = m i := by
    induction k with
    | zero => rw [mul_zero,zero_add]
    | succ k ih => rw [show p*(k+1)+i = p*k+i+p by ring,per,ih]
  have key (r : ℝ) (r0 : 0 < r) (r1 : r < 1) :
      ∏ i ∈ Finset.range p, (m i-r) ≤ (b+r)^p := by
    obtain ⟨K,hK⟩ := lo r r0
    obtain ⟨K',hK'⟩ := hi r r0
    set F := ∏ i ∈ Finset.range p, (m i-r)
    set G := (b+r)^p
    have F0 : 0 < F := Finset.prod_pos fun i _ => by linarith [m1 i]
    have G0 : 0 < G := by positivity
    set M := K+K'
    have big (j : ℕ) : M ≤ p*(M+j) :=
      (Nat.le_add_right M j).trans (Nat.le_mul_of_pos_left _ hp)
    have up (j : ℕ) : F^j*x (p*M) ≤ x (p*(M+j)) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have s := steps (g := fun i => m i-r) (fun i => by linarith [m1 i]) hK
          (n := p*(M+j)) (by have := big j; omega) p
        rw [Finset.prod_congr rfl fun i _ => by rw [per']] at s
        rw [pow_succ',mul_assoc,show p*(M+(j+1)) = p*(M+j)+p by ring]
        exact (mul_le_mul_of_nonneg_left ih F0.le).trans s
    have down (n : ℕ) (hn : K' ≤ n) (q : ℕ) : y (n+q) ≤ (b+r)^q*y n := by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [pow_succ',mul_assoc]
        exact (hK' (n+q) (by omega)).trans (mul_le_mul_of_nonneg_left ih (by linarith))
    by_contra! l
    have q1 : 1 < F/G := (one_lt_div G0).2 l
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (y (p*M)/x (p*M)) q1
    rw [div_pow,div_lt_div_iff₀ (pos _) (by positivity)] at hj
    have d := down (p*M) (by have := big 0; rw [add_zero] at this; omega) (p*j)
    rw [pow_mul,← Nat.mul_add] at d
    have := (up j).trans ((le _).trans d)
    rw [mul_comm (G^j)] at this
    linarith
  have a : Tendsto (fun r : ℝ => ∏ i ∈ Finset.range p, (m i-r)) (𝓝[>] 0)
      (𝓝 (∏ i ∈ Finset.range p, m i)) := by
    have : Continuous fun r : ℝ => ∏ i ∈ Finset.range p, (m i-r) := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [sub_zero] using this
  have c : Tendsto (fun r : ℝ => (b+r)^p) (𝓝[>] 0) (𝓝 (b^p)) := by
    have : Continuous fun r : ℝ => (b+r)^p := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [add_zero] using this
  refine le_of_tendsto_of_tendsto a c ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
  exact key r hr.1 hr.2

end Kol.Ll
#print axioms Kol.Ll.even_mean
#print axioms Kol.Ll.race
