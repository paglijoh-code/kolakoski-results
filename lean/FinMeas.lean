import FinOcc
import KolakoskiCore.DZTransfer
import KolakoskiCore.AddressTile

/-! finitely-many-subsystems, Theorem 3(a), invariant probabilities: they give measure 1 to the
union of the minimal subsystems. -/
namespace Kol.FS
open List Set TT TZ OM FG DZ Function Filter Topology MeasureTheory
variable {u w : List Bool} {μ : Measure (ℤ → Bool)}

/-- Occurrences at the first n places. -/
lemma sum_occ (h : u ≠ []) (w : List Bool) (n : ℕ) :
    ∑ i ∈ Finset.range n, (if u <+: w.drop i then 1 else 0) ≤ occ u w := by
  induction w generalizing n with
  | nil => simp [h]
  | cons c w ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ',occ_cons]
      exact Nat.add_le_add_right (ih n) _

/-- C(n+L)^α ≤ εn for some n. -/
lemma small {α C r : ℝ} (a0 : 0 < α) (a1 : α < 1) (C0 : 0 ≤ C) (r0 : 0 < r) (L : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ C*((n+L : ℕ) : ℝ)^α ≤ r*n := by
  have t := (tendsto_rpow_atTop (show 0 < 1-α by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n,hn,h1⟩ := ((t.eventually_ge_atTop (2*C/r)).and (eventually_ge_atTop (L+1))).exists
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨n,by omega,?_⟩
  have e : (n : ℝ)^(1-α)*(n : ℝ)^α = n := by
    rw [← Real.rpow_add n0,sub_add_cancel,Real.rpow_one]
  have a : ((n+L : ℕ) : ℝ)^α ≤ (2*(n : ℝ))^α := Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast (by omega : n+L ≤ 2*n)) a0.le
  have b : (2*(n : ℝ))^α ≤ 2*(n : ℝ)^α := by
    rw [Real.mul_rpow (by norm_num) n0.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) a1.le).trans_eq (Real.rpow_one 2)
  change 2*C/r ≤ (n : ℝ)^(1-α) at hn
  rw [div_le_iff₀ r0] at hn
  have c := mul_le_mul_of_nonneg_left (a.trans b) C0
  have d := mul_le_mul_of_nonneg_right hn (show 0 ≤ (n : ℝ)^α by positivity)
  calc _ ≤ C*(2*(n : ℝ)^α) := c
    _ = 2*C*(n : ℝ)^α := by ring
    _ ≤ (n : ℝ)^(1-α)*r*(n : ℝ)^α := d
    _ = r*((n : ℝ)^(1-α)*(n : ℝ)^α) := by ring
    _ = r*n := by rw [e]

/-- A word with a sublinear number of occurrences has measure 0. -/
lemma null_word {α C : ℝ} (a0 : 0 < α) (a1 : α < 1) (C0 : 0 ≤ C) (hμ : μ ∈ DZ.Law FC.Yh)
    (h : u ≠ []) (hC : ∀ w ∈ Lg FC.Yh, (occ u w : ℝ) ≤ C*(w.length : ℝ)^α) (z : ℤ) :
    μ {x | wd x z u.length = u} = 0 := by
  have M : μ ∈ MX := ⟨hμ.1,hμ.2.1,measure_mono_null (compl_subset_compl.2 Yh_sub_Xs) hμ.2.2⟩
  have := hμ.1
  set U : Set (ℤ → Bool) := {x | wd x 0 u.length = u}
  have mU : MeasurableSet U := (isClosed_wd 0 u.length (· = u)).1.measurableSet
  have shift (z : ℤ) : zsh z ⁻¹' U = {x | wd x z u.length = u} := by
    ext x; change wd (zsh z x) 0 _ = u ↔ _; rw [wd_zsh,zero_add]; rfl
  have z0 : μ.real U = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun r r0 => ?_) measureReal_nonneg
    rw [zero_add]
    obtain ⟨n,n1,hn⟩ := small a0 a1 C0 r0 u.length
    have int (i : ℕ) : Integrable ((zsh (i : ℤ) ⁻¹' U).indicator (1 : (ℤ → Bool) → ℝ)) μ :=
      int_ind (measurable_zsh _ mU)
    have e : ∫ x, ∑ i ∈ Finset.range n, (zsh (i : ℤ) ⁻¹' U).indicator (1 : (ℤ → Bool) → ℝ) x ∂μ =
        n*μ.real U := by
      rw [integral_finsetSum _ fun i _ => int i,Finset.sum_congr rfl fun i _ => by
        rw [integral_indicator_one (measurable_zsh _ mU),
          (mp_zsh M i).measureReal_preimage mU.nullMeasurableSet]]
      simp
    have le : ∫ x, ∑ i ∈ Finset.range n, (zsh (i : ℤ) ⁻¹' U).indicator (1 : (ℤ → Bool) → ℝ) x ∂μ ≤
        ∫ _, r*n ∂μ := by
      refine integral_mono_ae (integrable_finsetSum _ fun i _ => int i) (integrable_const _) ?_
      have ae : ∀ᵐ x ∂μ, x ∈ FC.Yh := by rw [ae_iff]; exact hμ.2.2
      filter_upwards [ae] with x hx
      have a := sum_occ h (wd x 0 (n+u.length)) n
      have b := hC _ (wd_mem_Lg hx 0 (n+u.length))
      rw [length_wd] at b
      refine le_trans ?_ (b.trans hn)
      refine le_trans ?_ (Nat.cast_le.2 a)
      push_cast
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases q : x ∈ zsh (i : ℤ) ⁻¹' U
      · have q' : wd x i u.length = u := by rwa [shift] at q
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range.1 hi).le
        have : u <+: (wd x 0 (i+j+u.length)).drop i := by
          rw [Nat.add_assoc,wd_drop,Nat.add_comm j,wd_add,zero_add,q']
          exact prefix_append _ _
        rw [indicator_of_mem q,ite_eq_left (by simpa using this)]; simp
      · rw [indicator_of_notMem q]; split_ifs <;> simp
    rw [e,integral_const,probReal_univ,one_smul] at le
    exact le_of_mul_le_mul_left (by linarith) (by exact_mod_cast n1 : (0 : ℝ) < n)
  rw [← shift,(mp_zsh M z).measure_preimage mU.nullMeasurableSet]
  exact (measureReal_eq_zero_iff).1 z0

lemma word_ne (hu : ∀ Y : Ms FC.Yh, u ∉ Lg Y.1) : u ≠ [] := by
  rintro rfl
  obtain ⟨A,sub,hA⟩ := exists_minSub BY.ne BY.closed BY.inv
  obtain ⟨w,hw,l⟩ := some_word hA.ne 0
  rw [length_eq_zero_iff] at l
  exact hu ⟨A,sub,hA⟩ (l ▸ hw)

/-- Theorem 3(a), last sentence. -/
theorem theorem_three_measure (fin : Finite (Ms FC.Yh)) (h : CRK) (hμ : μ ∈ DZ.Law FC.Yh) :
    ∀ᵐ x ∂μ, ∃ Y : Ms FC.Yh, x ∈ Y.1 := by
  obtain ⟨α,a0,a1,H⟩ := theorem_three_count fin h
  have none : ∀ᵐ x ∂μ, ∀ (u : List Bool) (z : ℤ), (∀ Y : Ms FC.Yh, u ∉ Lg Y.1) →
      wd x z u.length ≠ u := by
    rw [ae_all_iff]; intro u
    rw [ae_all_iff]; intro z
    by_cases hu : ∀ Y : Ms FC.Yh, u ∉ Lg Y.1
    · obtain ⟨C,C0,hC⟩ := H u hu
      have := null_word a0 a1 C0 hμ (word_ne hu) hC z
      rw [ae_iff]
      refine measure_mono_null (fun x hx => ?_) this
      by_contra q
      exact hx fun _ => q
    · exact Filter.Eventually.of_forall fun x q => absurd q hu
  filter_upwards [none] with x hx
  by_contra! out
  have one (Y : Ms FC.Yh) : ∃ n : ℕ, wd x (-n) (2*n) ∉ Lg Y.1 := by
    by_contra! q
    exact out Y (mem_of_words Y.2.2.closed Y.2.2.inv q)
  choose f hf using one
  have := fin
  obtain ⟨N,hN⟩ := (Set.finite_range f).bddAbove
  have some : ∃ Y : Ms FC.Yh, wd x (-N) (2*N) ∈ Lg Y.1 := by
    by_contra! q
    exact hx _ (-N) q (by rw [length_wd])
  obtain ⟨Y,hY⟩ := some
  have b := hN (mem_range_self Y)
  exact hf Y (Lg_infix (wd_sub x (by omega) (by push_cast; omega)) hY)

end Kol.FS
#print axioms Kol.FS.theorem_three_measure
