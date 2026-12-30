import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Normed

/-! The renewal theorem for a probability law on the positive integers with finite mean. -/
namespace Kol.Ren
open Filter Topology Finset

/-- g is the law of a first return, u the renewal sequence. -/
structure Rn (g u : ℕ → ℝ) : Prop where
  nn : ∀ n, 0 ≤ g n
  z : g 0 = 0
  one : HasSum g 1
  mean : Summable fun n : ℕ => n*g n
  u0 : u 0 = 1
  rr : ∀ n, u (n+1) = ∑ k ∈ range (n+2), g k*u (n+1-k)

variable {g u : ℕ → ℝ}

/-- u, set to 0 below 0. -/
noncomputable def sf (u : ℕ → ℝ) (n k : ℕ) : ℝ := if k ≤ n then u (n-k) else 0
/-- The tail of g. -/
noncomputable def tl (g : ℕ → ℝ) (n : ℕ) : ℝ := ∑' k, g (k+(n+1))

lemma Rn.le_one (h : Rn g u) (n : ℕ) : 0 ≤ u n ∧ u n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [h.u0]; norm_num
    rw [h.rr]
    have a : ∀ k ∈ range (n+2), 0 ≤ g k*u (n+1-k) ∧ g k*u (n+1-k) ≤ g k := fun k _ => by
      rcases Nat.eq_zero_or_pos k with rfl | p
      · rw [h.z]; simp
      · have := ih (n+1-k) (by omega)
        exact ⟨mul_nonneg (h.nn k) this.1,mul_le_of_le_one_right (h.nn k) this.2⟩
    exact ⟨sum_nonneg fun k hk => (a k hk).1,(sum_le_sum fun k hk => (a k hk).2).trans
      (sum_le_hasSum _ (fun k _ => h.nn k) h.one)⟩

lemma Rn.sf_le (h : Rn g u) (n k : ℕ) : |sf u n k| ≤ 1 := by
  unfold sf; split_ifs
  · rw [abs_of_nonneg (h.le_one _).1]; exact (h.le_one _).2
  · norm_num

lemma Rn.tl_nonneg (h : Rn g u) (n : ℕ) : 0 ≤ tl g n := tsum_nonneg fun _ => h.nn _

lemma Rn.tl_eq (h : Rn g u) (n : ℕ) : tl g n = 1-∑ k ∈ range (n+1), g k := by
  have := h.one.summable.sum_add_tsum_nat_add (n+1)
  rw [h.one.tsum_eq] at this
  unfold tl; linarith

lemma Rn.tl_succ (h : Rn g u) (n : ℕ) : tl g n = g (n+1)+tl g (n+1) := by
  rw [h.tl_eq,h.tl_eq,sum_range_succ _ (n+1)]; ring

lemma Rn.tl_sum (h : Rn g u) (n : ℕ) : ∑ k ∈ range n, tl g k ≤ ∑' k : ℕ, k*g k := by
  have e : ∀ n, ∑ k ∈ range n, tl g k = ∑ k ∈ range (n+1), k*g k+n*tl g n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,sum_range_succ _ (n+1),h.tl_succ n]; push_cast; ring
  have a : n*tl g n ≤ ∑' k : ℕ, ((k+(n+1):ℕ):ℝ)*g (k+(n+1)) := by
    unfold tl; rw [← tsum_mul_left]
    have s := (summable_nat_add_iff (n+1)).2 h.mean
    refine Summable.tsum_le_tsum (fun k => ?_) (((summable_nat_add_iff (n+1)).2 h.one.summable).mul_left _) s
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (h.nn _)
  rw [e,← h.mean.sum_add_tsum_nat_add (n+1)]
  linarith

lemma Rn.tl_summable (h : Rn g u) : Summable (tl g) := summable_of_sum_range_le h.tl_nonneg h.tl_sum

/-- Σ_k ρ_k u_{n−k} = 1. -/
lemma Rn.conv (h : Rn g u) (n : ℕ) : ∑ k ∈ range (n+1), tl g k*u (n-k) = 1 := by
  have t0 : tl g 0 = 1 := by rw [h.tl_eq]; simp [h.z]
  induction n with
  | zero => simp [h.u0,t0]
  | succ n ih =>
    rw [sum_range_succ']
    have r := h.rr n
    rw [sum_range_succ',h.z,zero_mul,add_zero] at r
    rw [t0,one_mul,Nat.sub_zero,r,← sum_add_distrib,← ih]
    refine sum_congr rfl fun k _ => ?_
    rw [h.tl_succ k,show n+1-(k+1) = n-k by omega]; ring

/-- The limit of k ↦ u(n−k) along an ultrafilter. -/
lemma Rn.lims (h : Rn g u) (U : Ultrafilter ℕ) : ∃ q : ℕ → ℝ, ∀ k, Tendsto (fun n => sf u n k) U (𝓝 (q k)) := by
  have : ∀ k, ∃ x, Tendsto (fun n => sf u n k) U (𝓝 x) := fun k => by
    obtain ⟨x,-,hx⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).ultrafilter_le_nhds
      (U.map fun n => sf u n k) (le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun n => abs_le.1 (h.sf_le n k))))
    exact ⟨x,hx⟩
  exact ⟨_,fun k => (this k).choose_spec⟩

lemma tann {c : ℕ → ℝ} (hc : Summable c) (h0 : ∀ n, 0 ≤ c n) (h : Rn g u) {U : Ultrafilter ℕ} {q : ℕ → ℝ} (m : ℕ)
    (hq : ∀ k, Tendsto (fun n => sf u n k) U (𝓝 (q k))) :
    Tendsto (fun n => ∑' k, c k*sf u n (m+k)) U (𝓝 (∑' k, c k*q (m+k))) :=
  tendsto_tsum_of_dominated_convergence hc (fun k => (hq (m+k)).const_mul _)
    (Eventually.of_forall fun n k => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h0 k)]
      exact mul_le_of_le_one_right (h0 k) (h.sf_le _ _))

lemma tsum_sf (c : ℕ → ℝ) {n m : ℕ} (l : m ≤ n) :
    ∑' k, c k*sf u n (m+k) = ∑ k ∈ range (n-m+1), c k*u (n-m-k) := by
  rw [tsum_eq_sum (s := range (n-m+1)) fun k hk => by
    unfold sf; rw [ite_eq_right (by have := mt mem_range.2 hk; omega),mul_zero]]
  refine sum_congr rfl fun k hk => ?_
  unfold sf
  rw [ite_eq_left (by have := mem_range.1 hk; omega),Nat.sub_sub]

lemma Rn.eq (h : Rn g u) {U : Ultrafilter ℕ} (hU : (U:Filter ℕ) ≤ atTop) {q : ℕ → ℝ}
    (hq : ∀ k, Tendsto (fun n => sf u n k) U (𝓝 (q k))) (m : ℕ) : q m = ∑' k, g k*q (m+k) := by
  refine tendsto_nhds_unique (hq m) ((tann h.one.summable h.nn h m hq).congr' ?_)
  filter_upwards [hU (eventually_gt_atTop m)] with n hn
  rw [tsum_sf _ hn.le]; unfold sf
  rw [ite_eq_left hn.le]
  obtain ⟨t,ht⟩ : ∃ t, n-m = t+1 := ⟨n-m-1,by omega⟩
  rw [ht,h.rr]

lemma Rn.val (h : Rn g u) {U : Ultrafilter ℕ} {q : ℕ → ℝ}
    (hq : ∀ k, Tendsto (fun n => sf u n k) U (𝓝 (q k))) (c : ∀ m, q m = q 0) : (∑' k, tl g k)*q 0 = 1 := by
  have a := tann h.tl_summable h.tl_nonneg h 0 hq
  simp_rw [Nat.zero_add,c] at a
  rw [tsum_mul_right] at a
  refine tendsto_nhds_unique a (tendsto_const_nhds.congr fun n => ?_)
  have := tsum_sf (u := u) (tl g) (Nat.zero_le n)
  simp only [Nat.zero_add,Nat.sub_zero] at this
  rw [this,h.conv]

/-- An extremal solution is constant. -/
lemma Rn.const (h : Rn g u) (gc : Nat.setGcd {n | 0 < g n} = 1) {q : ℕ → ℝ} (b : ∀ k, |q k| ≤ 1)
    (e : ∀ m, q m = ∑' k, g k*q (m+k)) (mx : ∀ k, q k ≤ q 0) (m : ℕ) : q m = q 0 := by
  have sm : ∀ m, Summable fun k => g k*q (m+k) := fun m =>
    Summable.of_norm_bounded h.one.summable fun k => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.nn k)]
      exact mul_le_of_le_one_right (h.nn k) (b _)
  have up : ∀ m, q m = q 0 → ∀ k, 0 < g k → q (m+k) = q 0 := fun m hm k hk => by
    by_contra ne
    have lt := lt_of_le_of_ne (mx (m+k)) ne
    have := Summable.tsum_lt_tsum (f := fun k => g k*q (m+k)) (g := fun k => g k*q 0) (i := k)
      (fun j => mul_le_mul_of_nonneg_left (mx _) (h.nn j)) (mul_lt_mul_of_pos_left lt hk) (sm m)
      (h.one.summable.mul_right _)
    rw [← e m,tsum_mul_right,h.one.tsum_eq,one_mul,hm] at this
    exact this.false
  have cl : ∀ s ∈ AddSubmonoid.closure {n | 0 < g n}, q s = q 0 := fun s hs => by
    have : ∀ m, q m = q 0 → q (m+s) = q 0 := by
      refine AddSubmonoid.closure_induction (motive := fun s _ => ∀ m, q m = q 0 → q (m+s) = q 0)
        (fun k hk m hm => up m hm k hk) (fun m hm => hm) (fun x y _ _ hx hy m hm => ?_) hs
      rw [← Nat.add_assoc]; exact hy _ (hx m hm)
    simpa using this 0 rfl
  obtain ⟨N,hN⟩ := Nat.exists_mem_closure_of_ge {n | 0 < g n}
  have big : ∀ m ≥ N, q m = q 0 := fun m hm => cl m (hN m hm (by rw [gc]; exact one_dvd _))
  have down : ∀ i, ∀ m, N ≤ m+i → q m = q 0 := fun i => by
    induction i with
    | zero => exact big
    | succ i ih =>
      intro m hm
      rw [e m]
      have : ∀ k, g k*q (m+k) = g k*q 0 := fun k => by
        rcases Nat.eq_zero_or_pos k with rfl | p
        · rw [h.z,zero_mul,zero_mul]
        · rw [ih (m+k) (by omega)]
      simp_rw [this]
      rw [tsum_mul_right,h.one.tsum_eq,one_mul]
  exact down N m (by omega)

/-- The renewal theorem. -/
theorem Rn.limit (h : Rn g u) (gc : Nat.setGcd {n | 0 < g n} = 1) :
    0 < ∑' k, tl g k ∧ Tendsto u atTop (𝓝 (∑' k, tl g k)⁻¹) := by
  set I : Set ℝ := Set.Icc (-1) 1
  let K : Set ℝ := {x | MapClusterPt x atTop u}
  have mem : ∀ n, u n ∈ I := fun n => ⟨by linarith [(h.le_one n).1],(h.le_one n).2⟩
  have cK : IsCompact K := isCompact_Icc.of_isClosed_subset isClosed_setOfPred_clusterPt fun x hx =>
    isClosed_Icc.mem_of_mapClusterPt hx (Eventually.of_forall mem)
  have neK : K.Nonempty := by
    obtain ⟨x,-,hx⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_mapClusterPt (f := atTop) (u := u)
      (le_principal_iff.2 (Eventually.of_forall (f := atTop) mem))
    exact ⟨x,hx⟩
  have ev : ∀ (U : Ultrafilter ℕ), (U:Filter ℕ) ≤ atTop → ∀ k x, Tendsto (fun n => sf u n k) U (𝓝 x) → x ∈ K := by
    intro U hU k x hx
    have a : Tendsto (fun n => u (n-k)) U (𝓝 x) := hx.congr' (by
      filter_upwards [hU (eventually_ge_atTop k)] with n hn
      unfold sf; rw [ite_eq_left hn])
    have : MapClusterPt x (map (fun n => n-k) (U:Filter ℕ)) u := by
      have : Tendsto u (map (fun n => n-k) (U:Filter ℕ)) (𝓝 x) := a
      exact this.mapClusterPt
    exact this.mono ((map_mono hU).trans (tendsto_sub_atTop_nat k))
  have key : ∀ x ∈ K, ((∀ y ∈ K, y ≤ x) ∨ ∀ y ∈ K, x ≤ y) → (∑' k, tl g k)*x = 1 := by
    intro x hx ex
    obtain ⟨U,hU,hx⟩ := mapClusterPt_iff_ultrafilter.1 hx
    obtain ⟨q,hq⟩ := h.lims U
    have q0 : q 0 = x := tendsto_nhds_unique (hq 0) (by simpa [sf] using hx)
    have b : ∀ k, |q k| ≤ 1 := fun k => le_of_tendsto (hq k).abs (Eventually.of_forall fun n => h.sf_le n k)
    have e := h.eq hU hq
    rw [← q0]
    refine h.val hq ?_
    rcases ex with ex | ex
    · exact h.const gc b e fun k => by rw [q0]; exact ex _ (ev U hU k _ (hq k))
    · intro m
      have := h.const gc (q := fun k => -q k) (fun k => by rw [abs_neg]; exact b k)
        (fun m => by simp_rw [mul_neg]; rw [tsum_neg,← e m]) (fun k => by
          rw [q0]; exact neg_le_neg (ex _ (ev U hU k _ (hq k)))) m
      exact neg_injective this
  have a := key _ (cK.sSup_mem neK) (Or.inl fun y hy => le_csSup cK.bddAbove hy)
  have b := key _ (cK.sInf_mem neK) (Or.inr fun y hy => csInf_le cK.bddBelow hy)
  have T0 : 0 ≤ ∑' k, tl g k := tsum_nonneg h.tl_nonneg
  have Tp : 0 < ∑' k, tl g k := lt_of_le_of_ne T0 fun e => by rw [← e] at a; simp at a
  refine ⟨Tp,isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall mem) fun y _ hy => ?_⟩
  have a1 := le_csSup cK.bddAbove (show y ∈ K from hy)
  have b1 := csInf_le cK.bddBelow (show y ∈ K from hy)
  rw [← eq_inv_of_mul_eq_one_right a] at *
  have : sInf K = sSup K := mul_left_cancel₀ Tp.ne' (b.trans a.symm)
  linarith

/-- Without the condition on the common divisor: u does not tend to 0. -/
theorem Rn.not_zero (h : Rn g u) : ¬ Tendsto u atTop (𝓝 0) := fun t => by
  let U := hyperfilter ℕ
  have hU : (U:Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hq : ∀ k, Tendsto (fun n => sf u n k) U (𝓝 0) := fun k => by
    refine Tendsto.congr' ?_ ((t.comp (tendsto_sub_atTop_nat k)).mono_left hU)
    filter_upwards [hU (eventually_ge_atTop k)] with n hn
    unfold sf; rw [ite_eq_left hn]; rfl
  have := h.val (q := fun _ => 0) hq fun _ => rfl
  simp at this

end Kol.Ren
