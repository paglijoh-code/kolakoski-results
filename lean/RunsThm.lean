import RunsRun
import RunsLimit
import DensityRun.Main

/-! column-match-runs: the theorem with both thresholds. -/
namespace Kol.Runs
open Filter Topology

lemma table_low : ∀ m < 17, low m [] = v m := by
  intro m hm
  have := congrArg (fun l => l.getD m 0) run
  rwa [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hm] at this

/-- The share of ordered pairs with equal t-bit histories. -/
noncomputable def e (t : ℕ) : ℝ := limsup (fun N : ℕ => ((Et t N).card : ℝ)/(N : ℝ)^2) atTop
/-- The largest limiting imbalance. -/
noncomputable def h (t : ℕ) : ℝ := limsup (fun N : ℕ => (Qt t N : ℝ)/(Et t N).card) atTop

lemma pair_bdd (t N : ℕ) : 0 ≤ ((Et t N).card : ℝ)/(N : ℝ)^2 ∧
    ((Et t N).card : ℝ)/(N : ℝ)^2 ≤ 1 := by
  refine ⟨by positivity,div_le_one_of_le₀ ?_ (by positivity)⟩
  rw [sq]; exact_mod_cast card_Et t N

lemma Et_pos (t : ℕ) {N : ℕ} (hN : 0 < N) : 0 < (Et t N).card :=
  Finset.card_pos.2 ⟨(0,0),mem_Et.2 ⟨⟨hN,hN⟩,rfl⟩⟩

lemma Q_bdd (t N : ℕ) : -1 ≤ (Qt t N : ℝ)/(Et t N).card ∧ (Qt t N : ℝ)/(Et t N).card ≤ 1 := by
  have a : ((R t N).card : ℝ) ≤ (Et t N).card := by exact_mod_cast Finset.card_le_card (R_sub t N)
  have b : (0 : ℝ) ≤ (R t N).card := Nat.cast_nonneg _
  have q : (Qt t N : ℝ) = (Et t N).card-2*(R t N).card := by unfold Qt; push_cast; ring
  rcases (Nat.cast_nonneg (α := ℝ) (Et t N).card).eq_or_lt with z|p
  · rw [← z,div_zero]; constructor <;> norm_num
  · rw [le_div_iff₀ p,div_le_iff₀ p,q]; constructor <;> linarith

/-- The share of agreeing next letters is (1+Q/E)/2. -/
theorem agreement (t : ℕ) {N : ℕ} (hN : 0 < N) :
    (((Et t N).filter fun z => k z.1 = k z.2).card : ℝ)/(Et t N).card =
      (1+(Qt t N : ℝ)/(Et t N).card)/2 := by
  have p : (0 : ℝ) < (Et t N).card := by exact_mod_cast Et_pos t hN
  have s := Finset.card_filter_add_card_filter_not (s := Et t N) (fun z => k z.1 = k z.2)
  have s' : (((Et t N).filter fun z => k z.1 = k z.2).card : ℝ)+(R t N).card = (Et t N).card := by
    exact_mod_cast s
  have q : (Qt t N : ℝ) = (Et t N).card-2*(R t N).card := by unfold Qt; push_cast; ring
  rw [q]
  field_simp
  linarith

theorem general {η l1 l : ℝ} (hl : ∀ᶠ N : ℕ in atTop, (P N : ℝ)+1 ≤ l1*N) (l0 : 0 < l1)
    (ll : l1 < l) (e1 : η < 1)
    (big : 1 < (1-η)/2*∑ m ∈ Finset.range 17, (wt m : ℝ)/(l^2)^m)
    (H : liminf h atTop < η) : Tendsto e atTop (𝓝 0) := by
  have co : IsCoboundedUnder (· ≥ ·) atTop h := by
    refine IsBoundedUnder.isCoboundedUnder_ge ⟨1,?_⟩
    rw [eventually_map]
    refine Eventually.of_forall fun t => ?_
    exact limsup_le_of_le ⟨-1,fun a ha => by
      obtain ⟨N,hN⟩ := (eventually_map.1 ha).exists
      exact (Q_bdd t N).1.trans hN⟩ (Eventually.of_forall fun N => (Q_bdd t N).2)
  have fr : ∃ᶠ t in atTop, h t < η := frequently_lt_of_liminf_lt co H
  have hyp : ∃ᶠ t in atTop, ∀ᶠ N : ℕ in atTop,
      (1-η)/2*((Et t N).card : ℝ) ≤ (R t N).card := by
    refine fr.mono fun t ht => ?_
    have ev := eventually_lt_of_limsup_lt ht ⟨1,eventually_map.2 (Eventually.of_forall fun N =>
      (Q_bdd t N).2)⟩
    filter_upwards [ev,eventually_gt_atTop 0] with N a hN
    have p : (0 : ℝ) < (Et t N).card := by exact_mod_cast Et_pos t hN
    rw [div_lt_iff₀ p] at a
    have q : (Qt t N : ℝ) = (Et t N).card-2*(R t N).card := by unfold Qt; push_cast; ring
    linarith
  rw [Metric.tendsto_atTop]
  intro ε e0
  obtain ⟨t,ht⟩ := criterion table_low hl l0 ll (by linarith) big hyp (half_pos e0)
  refine ⟨t,fun s hs => ?_⟩
  have up : e s ≤ ε/2 := by
    refine limsup_le_of_le ⟨0,fun a ha => ?_⟩ ?_
    · obtain ⟨N,hN⟩ := (eventually_map.1 ha).exists
      exact (pair_bdd s N).1.trans hN
    · filter_upwards [ht,eventually_gt_atTop 0] with N a hN
      have p : (0 : ℝ) < N := by exact_mod_cast hN
      rw [div_le_iff₀ (pow_pos p 2)]
      refine le_trans ?_ a
      exact_mod_cast Finset.card_le_card (Et_anti hs N)
  have dn : 0 ≤ e s := by
    refine le_limsup_of_frequently_le (Frequently.of_forall fun N => (pair_bdd s N).1)
      ⟨1,eventually_map.2 (Eventually.of_forall fun N => (pair_bdd s N).2)⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dn]
  linarith

/-- The theorem with the kernel-checked growth bound 14/9. -/
theorem threshold (H : liminf h atTop < 0.34996) : Tendsto e atTop (𝓝 0) := by
  refine general (η := 0.34996) (l1 := 1.5555557) (l := 1.555556) ?_ (by norm_num) (by norm_num)
    (by norm_num) ?_ H
  · have big : ∀ᶠ N : ℕ in atTop, (10^9 : ℝ) ≤ N := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [big] with N hN
    have a : 9*(P N : ℝ) ≤ 14*N+180 := by exact_mod_cast prefix_sum N
    linarith
  · simp only [Finset.sum_range_succ,Finset.sum_range_zero,wt,v,lo,table,List.getD_cons_succ,
      List.getD_cons_zero]
    norm_num

/-- The theorem with the computer-assisted density bound. -/
theorem threshold' (H : liminf h atTop < 0.43253) : Tendsto e atTop (𝓝 0) := by
  refine general (η := 0.43253) (l1 := 1.5000255) (l := 1.500026) ?_ (by norm_num) (by norm_num)
    (by norm_num) ?_ H
  · have big : ∀ᶠ N : ℕ in atTop, (10^8 : ℝ) ≤ N := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [big,DS.density_bound (ε := 1/10^7) (by norm_num)] with N hN hq
    have p : (0 : ℝ) < N := by linarith
    have q := hq.2
    unfold DB.q at q
    rw [div_le_iff₀ (by linarith)] at q
    have s : 2*(P N : ℤ) = 3*N+d (pre N) := by
      have a := valsum_eq (pre N)
      have b := List.count_true_add_count_false (pre N)
      rw [length_pre] at a b
      unfold P d
      omega
    have s' : 2*(P N : ℝ) = 3*N+d (pre N) := by exact_mod_cast s
    linarith
  · simp only [Finset.sum_range_succ,Finset.sum_range_zero,wt,v,lo,table,List.getD_cons_succ,
      List.getD_cons_zero]
    norm_num

end Kol.Runs
#print axioms Kol.Runs.threshold
#print axioms Kol.Runs.threshold'
#print axioms Kol.Runs.agreement
