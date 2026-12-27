import SeedTail

/-! The limiting fraction is zero or the mass of the shortest exact hit. -/
namespace Kol.Seeds
open Filter Topology
open scoped Classical
noncomputable section

def core (n : ℕ) : Finset Word :=
  if h : ∃ j, Depth j then cylinder n (Nat.find h) (truth n) else ∅

def price : ℝ := if h : ∃ j, Depth j then (2:ℝ)⁻¹ ^ Nat.find h else 0

lemma nested {n i j : ℕ} (le : i ≤ j) : cylinder n j (truth n) ⊆ cylinder n i (truth n) := by
  intro u hu
  obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hu
  refine Finset.mem_filter.mpr ⟨mem,?_⟩
  simpa only [List.take_take,min_eq_left le] using congrArg (List.take i) eq

lemma core_mass : ∀ᶠ n in atTop, core n ⊆ above n 0 ∧ mass n (core n) = price := by
  by_cases h : ∃ j, Depth j
  · filter_upwards [eventually_ge_atTop (Nat.find h)] with n le
    rw [core,price,dite_eq_left h,dite_eq_left h]
    refine ⟨certain (Nat.find_spec h) le,?_⟩
    rw [mass,truth,cylinder_size le (length_phs n _),Nat.cast_pow,Nat.cast_ofNat,inv_pow]
    apply (div_eq_iff (by positivity)).mpr
    conv => rhs; rhs; rw [← Nat.add_sub_of_le le,pow_add]
    rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  · exact Eventually.of_forall fun n => by simp [core,price,h,mass]

lemma bounded (m : ℕ) : ∀ᶠ n in atTop, above n 0 ⊆ core n ∪ above n m := by
  filter_upwards [shallow m] with n h
  intro u hu
  obtain ⟨j,hj,t⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨jp,jn⟩ := Finset.mem_Ioc.mp hj
  by_cases jm : j ≤ m
  · obtain ⟨d,mem⟩ := h j (Finset.mem_Ioc.mpr ⟨jp,jm⟩) u t
    have ex : ∃ k, Depth k := ⟨j,d⟩
    apply Finset.mem_union_left
    rw [core,dite_eq_left ex]
    exact nested (Nat.find_min' ex d) mem
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_Ioc.mpr ⟨by omega,jn⟩,t⟩)

lemma error_bound (m : ℕ) :
    ∀ᶠ n in atTop, dist (fraction n) price ≤ 200 * (5/6:ℝ)^m := by
  filter_upwards [core_mass,bounded m] with n hw he
  have lb : price ≤ fraction n := by
    rw [← hw.2]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hw.1)) (by positivity)
  have ub : fraction n ≤ price + mass n (above n m) := by
    rw [← hw.2,fraction,mass,mass,mass,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (Finset.card_le_card he).trans (Finset.card_union_le _ _)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr lb)]
  linarith [uniform_tail n m]

theorem limit_fraction : Tendsto fraction atTop (𝓝 price) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε pos
  have vanish : Tendsto (fun m : ℕ => 200 * (5/6:ℝ)^m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 5/6)
      (by norm_num : (5/6:ℝ) < 1)).const_mul 200
  obtain ⟨m,small⟩ := (vanish.eventually (gt_mem_nhds pos)).exists
  exact (error_bound m).mono fun _ h => lt_of_le_of_lt h small

theorem positive_iff : 0 < limsup fraction atTop ↔
    ∃ p : Path, 0 < p.length ∧ ∃ f ∈ signedFamily,
      ∀ i, follow (phs (i+p.length) 9) p = f i := by
  rw [limit_fraction.limsup_eq,← fixed_path,price]
  split
  · rename_i h
    exact iff_of_true (by positivity) h
  · rename_i h
    exact iff_of_false (by simp) h

#print axioms limit_fraction
#print axioms positive_iff
end
end Kol.Seeds
