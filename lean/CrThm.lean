import CrHold

/-! critical-order, Theorems 1 and 2. -/
namespace Kol.Cr
open Kol.Dk hiding Y
open Kol.CX Filter Topology Finset MeasureTheory
open Kol.DZ.Ray hiding EX

lemma gi_mm_pos (a : Option Bool) : 0 < gi a*mm (rt a) := mul_pos (gi_pos a) (mm_pos _)

lemma log_shift {n : ℕ} (hn : 1 ≤ n) : 0 ≤ Real.log ((n:ℝ)+3)-Real.log n ∧
    Real.log ((n:ℝ)+3)-Real.log n ≤ 3 := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨sub_nonneg.2 (Real.log_le_log (by linarith) (by linarith)),?_⟩
  rw [← Real.log_div (by positivity) (by positivity)]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ (by linarith)]; linarith

/-- **Theorem 1**, the first half: if λ ~ β, then H(n) = ρ log n + O(1). -/
theorem one_a (h : nm ≪ fm) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |ent n-rh*Real.log n| ≤ C := by
  obtain ⟨C,hC⟩ := prop_52 h
  have L0 : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  set B : ℝ := 3*rh+1/Real.log (3/2)*∑ a, gi a*mm (rt a)*C+4.68
  have big (n : ℕ) (hn : 6 ≤ n) : |ent n-rh*Real.log n| ≤ B := by
    obtain ⟨e,l,u⟩ := theorem_three hn
    rw [← rh_eq] at e
    obtain ⟨s1,s2⟩ := log_shift (by omega : 1 ≤ n)
    have k1 : 0 ≤ 1/Real.log (3/2)*∑ a, gi a*mm (rt a)*KK a n :=
      mul_nonneg (by positivity) (sum_nonneg fun a _ => mul_nonneg (gi_mm_pos a).le (KK_nonneg a n))
    have k2 : 1/Real.log (3/2)*∑ a, gi a*mm (rt a)*KK a n ≤ 1/Real.log (3/2)*∑ a, gi a*mm (rt a)*C :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left ((KK_le a n).trans (hC a n)) (gi_mm_pos a).le) (by positivity)
    have r1 := mul_nonneg rh_pos.le s1
    have r2 := mul_le_mul_of_nonneg_left s2 rh_pos.le
    rw [e,abs_le]; constructor <;> simp only [B] <;> linarith
  refine ⟨|B|+∑ i ∈ range 6, |ent i-rh*Real.log i|,fun n _ => ?_⟩
  by_cases hn : 6 ≤ n
  · have := sum_nonneg (s := range 6) (f := fun i => |ent i-rh*Real.log (i:ℕ)|) fun i _ => abs_nonneg _
    linarith [big n hn,le_abs_self B]
  · have := single_le_sum (s := range 6) (f := fun i => |ent i-rh*Real.log (i:ℕ)|)
      (fun i _ => abs_nonneg _) (mem_range.2 (not_le.1 hn))
    linarith [abs_nonneg B]

lemma KK_inf (h : nm ⟂ₘ fm) : Tendsto (KK none) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨j,hj⟩ := ((prop_51_ph h).eventually_ge_atTop M).exists
  obtain ⟨n,hn⟩ := le_KK none j
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hj.trans (hn.trans (KK_mono none hm))

/-- **Theorem 1**, the second half: if λ ⊥ β, then ρ log n − H(n) → ∞. -/
theorem one_b (h : nm ⟂ₘ fm) : Tendsto (fun n : ℕ => rh*Real.log n-ent n) atTop atTop := by
  have L0 : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have T := ((KK_inf h).const_mul_atTop (show 0 < 1/Real.log (3/2)*(gi none*mm (rt none)) from
    mul_pos (by positivity) (gi_mm_pos none)))
  have T2 := tendsto_atTop_add_const_right _ (-(3*rh)) T
  refine tendsto_atTop_mono' _ ?_ T2
  filter_upwards [eventually_ge_atTop 6] with n hn
  obtain ⟨e,_,u⟩ := theorem_three hn
  rw [← rh_eq] at e
  have r2 := mul_le_mul_of_nonneg_left (log_shift (by omega : 1 ≤ n)).2 rh_pos.le
  have k := single_le_sum (s := univ) (f := fun a => gi a*mm (rt a)*KK a n)
    (fun a _ => mul_nonneg (gi_mm_pos a).le (KK_nonneg a n)) (mem_univ none)
  have k2 := mul_le_mul_of_nonneg_left k (show 0 ≤ 1/Real.log (3/2) by positivity)
  rw [e]; linarith

lemma not_both (h : nm ≪ fm) (h' : nm ⟂ₘ fm) : False := by
  obtain ⟨C,hC⟩ := one_a h
  obtain ⟨n,hn,h1⟩ := ((((one_b h').eventually_gt_atTop C)).and (eventually_ge_atTop 1)).exists
  have := (abs_le.1 (hC n h1)).1
  linarith

/-- **Theorem 1**: either λ ~ β and H(n) = ρ log n + O(1), or λ ⊥ β and ρ log n − H(n) → +∞. -/
theorem theorem_one :
    ((nm ≪ fm ∧ fm ≪ nm) ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |ent n-rh*Real.log n| ≤ C) ∨
    (nm ⟂ₘ fm ∧ Tendsto (fun n : ℕ => rh*Real.log n-ent n) atTop atTop) :=
  ray_dich.imp (fun h => ⟨h,one_a h.1⟩) fun h => ⟨h,one_b h⟩

/-- **Theorem 1**, as an equivalence: H(n) = ρ log n + O(1) if and only if λ ~ β. -/
theorem one_iff : (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |ent n-rh*Real.log n| ≤ C) ↔ nm ≪ fm ∧ fm ≪ nm := by
  constructor
  · rintro ⟨C,hC⟩
    refine ray_dich.resolve_right fun h' => ?_
    obtain ⟨n,hn,h1⟩ := ((((one_b h').eventually_gt_atTop C)).and (eventually_ge_atTop 1)).exists
    have := (abs_le.1 (hC n h1)).1
    linarith
  · exact fun h => one_a h.1

/-- **Theorem 2**: if p(n) = O(n^ρ), then λ ~ β and H(n) = ρ log n + O(1). -/
theorem two_a (h : ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ps n/(n:ℝ)^rh ≤ B) :
    (nm ≪ fm ∧ fm ≪ nm) ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |ent n-rh*Real.log n| ≤ C := by
  have b := order_iff.1 h
  have q := ray_dich.resolve_right fun h' => by
    obtain ⟨M,hM⟩ := b
    obtain ⟨k,hk⟩ := ((prop_51_EX h').eventually_gt_atTop M).exists
    exact absurd (hM ⟨k,rfl⟩) (not_le.2 hk)
  exact ⟨q,one_a q.1⟩

/-- **Theorem 2**, the other direction: if ρ log n − H(n) is unbounded, then p(n)/n^ρ → ∞. -/
theorem two_b (h : ∀ C : ℝ, ∃ n : ℕ, 1 ≤ n ∧ C < rh*Real.log n-ent n) :
    Tendsto (fun n : ℕ => ps n/(n:ℝ)^rh) atTop atTop := by
  refine order_infinite fun b => ?_
  obtain ⟨C,hC⟩ := (two_a (order_iff.2 b)).2
  obtain ⟨n,h1,hn⟩ := h C
  have := (abs_le.1 (hC n h1)).1
  linarith

end Kol.Cr
