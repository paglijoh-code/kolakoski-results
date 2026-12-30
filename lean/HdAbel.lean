import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# measures/history-density, Theorem 2: sums with the weight 1/j

* `abel`: summation by parts.
* `cut_null`: if the means of f tend to 0, so do its sums with weight 1/j over a ≤ j < b, j ≥ δb, as b → ∞.
* `cut_log`: the sum of 1/j over the same range is −log max(a/b, δ) + o(1).
* `ratio_near`: if u(k)/k → c > 0, then u(a)/u(b) − a/b → 0 for a ≤ b, b → ∞.
-/

namespace Kol.Hd
open Filter Topology Finset

lemma abel (f : ℕ → ℝ) {m b : ℕ} (m1 : 1 ≤ m) (h : m ≤ b) : ∑ j ∈ Ico m b, f j/j =
    (∑ j ∈ range b, f j)/b-(∑ j ∈ range m, f j)/m+∑ j ∈ Ico m b, (∑ i ∈ range (j+1), f i)/((j:ℝ)*(j+1)) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have b0 : (b:ℝ) ≠ 0 := by have : 0 < b := by omega
                              positivity
    have b1 : (b:ℝ)+1 ≠ 0 := by positivity
    rw [sum_Ico_succ_top h,sum_Ico_succ_top h,ih,sum_range_succ]
    push_cast; field_simp; ring

lemma harm {m b : ℕ} (m1 : 1 ≤ m) (h : m ≤ b) : 0 ≤ ∑ j ∈ Ico m b, (1:ℝ)/j-Real.log ((b:ℝ)/m) ∧
    ∑ j ∈ Ico m b, (1:ℝ)/j-Real.log ((b:ℝ)/m) ≤ 1/m-1/b := by
  have m0 : (0:ℝ) < m := by exact_mod_cast m1
  induction b, h using Nat.le_induction with
  | base => simp [m0.ne']
  | succ b h ih =>
    have b0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have e : Real.log (((b+1:ℕ):ℝ)/m) = Real.log ((b:ℝ)/m)+Real.log (1+1/b) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; push_cast; field_simp
    have u := Real.log_le_sub_one_of_pos (show 0 < 1+1/(b:ℝ) by positivity)
    have l := Real.one_sub_inv_le_log_of_pos (show 0 < 1+1/(b:ℝ) by positivity)
    have q : 1-(1+1/(b:ℝ))⁻¹ = 1/((b+1:ℕ):ℝ) := by push_cast; field_simp; ring
    rw [q] at l
    rw [sum_Ico_succ_top h,e]
    constructor <;> linarith [ih.1,ih.2]

lemma cut_eq {δ : ℝ} (a b : ℕ) : (Ico a b).filter (fun j : ℕ => δ*b ≤ j) = Ico (max a ⌈δ*b⌉₊) b := by
  ext j
  simp only [mem_filter,mem_Ico,max_le_iff,Nat.ceil_le]
  tauto

lemma harm_bd {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) {a b : ℕ} (a1 : 1 ≤ a) (h : a ≤ b) :
    ∑ j ∈ (Ico a b).filter (fun j : ℕ => δ*b ≤ j), (1:ℝ)/j ≤ 1-Real.log δ := by
  have b0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [cut_eq]
  have mb : max a ⌈δ*b⌉₊ ≤ b := max_le h (Nat.ceil_le.2 (mul_le_of_le_one_left b0.le h1))
  have m1 : 1 ≤ max a ⌈δ*b⌉₊ := a1.trans (le_max_left _ _)
  have m1' : (1:ℝ) ≤ (max a ⌈δ*b⌉₊:ℕ) := by exact_mod_cast m1
  have q := (harm m1 mb).2
  have c : δ*b ≤ (max a ⌈δ*b⌉₊:ℕ) := (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  have l : Real.log ((b:ℝ)/(max a ⌈δ*b⌉₊:ℕ)) ≤ -Real.log δ := by
    rw [← Real.log_inv]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by positivity),← div_eq_inv_mul,le_div_iff₀ h0]; linarith
  have r : 1/((max a ⌈δ*b⌉₊:ℕ):ℝ) ≤ 1 := div_le_one_of_le₀ m1' (by positivity)
  have : 0 ≤ 1/(b:ℝ) := by positivity
  linarith

/-- **Partial summation.** -/
theorem cut_null {f : ℕ → ℝ} (hf : Tendsto (fun N : ℕ => (∑ j ∈ range N, f j)/N) atTop (𝓝 0)) {δ : ℝ} (h0 : 0 < δ)
    (h1 : δ ≤ 1) {a b : ℕ → ℕ} (a1 : ∀ h, 1 ≤ a h) (ab : ∀ h, a h ≤ b h) (hb : Tendsto b atTop atTop) :
    Tendsto (fun h => ∑ j ∈ (Ico (a h) (b h)).filter (fun j : ℕ => δ*b h ≤ j), f j/j) atTop (𝓝 0) := by
  have C0 : 0 < 3-Real.log δ := by have := Real.log_nonpos h0.le h1; linarith
  refine Metric.tendsto_atTop.2 fun ε e0 => ?_
  set η := ε/(2*(3-Real.log δ)) with hη
  have η0 : 0 < η := by positivity
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hf η η0
  have R (n : ℕ) (n0 : 0 < n) (hn : N ≤ n) : |∑ j ∈ range n, f j| ≤ η*n := by
    have := hN n hn
    rw [Real.dist_eq,sub_zero,abs_div,Nat.abs_cast,div_lt_iff₀ (by positivity)] at this
    exact this.le
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hb |>.eventually_ge_atTop (N/δ))
  refine ⟨M,fun h hh => ?_⟩
  have big : (N:ℝ)/δ ≤ b h := hM h hh
  rw [div_le_iff₀ h0,mul_comm] at big
  have b0 : (0:ℝ) < b h := by exact_mod_cast (by have := a1 h; have := ab h; omega : 0 < b h)
  have hb1 := harm_bd h0 h1 (a1 h) (ab h)
  rw [cut_eq] at hb1 ⊢
  set m := max (a h) ⌈δ*b h⌉₊
  have mb : m ≤ b h := max_le (ab h) (Nat.ceil_le.2 (mul_le_of_le_one_left b0.le h1))
  have m1 : 1 ≤ m := (a1 h).trans (le_max_left _ _)
  have Nm : N ≤ m := by
    have : (N:ℝ) ≤ m := big.trans ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _)))
    exact_mod_cast this
  have m0 : (0:ℝ) < m := by exact_mod_cast m1
  have t1 : |(∑ j ∈ range (b h), f j)/b h| ≤ η := by
    rw [abs_div,Nat.abs_cast,div_le_iff₀ b0]; exact R _ (by omega) (by omega)
  have t2 : |(∑ j ∈ range m, f j)/m| ≤ η := by
    rw [abs_div,Nat.abs_cast,div_le_iff₀ m0]; exact R _ (by omega) (by omega)
  have t3 : |∑ j ∈ Ico m (b h), (∑ i ∈ range (j+1), f i)/((j:ℝ)*(j+1))| ≤ η*∑ j ∈ Ico m (b h), (1:ℝ)/j := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj := mem_Ico.1 hj
    have j0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have := R (j+1) (by omega) (by omega)
    push_cast at this
    rw [abs_div,abs_of_pos (show (0:ℝ) < j*(j+1) by positivity),div_le_iff₀ (by positivity)]
    refine this.trans_eq ?_
    field_simp
  rw [Real.dist_eq,sub_zero,abel f m1 mb]
  have t4 : η*∑ j ∈ Ico m (b h), (1:ℝ)/j ≤ η*(1-Real.log δ) := mul_le_mul_of_nonneg_left hb1 η0.le
  have t5 : η*(3-Real.log δ) = ε/2 := by rw [hη]; field_simp
  have := abs_le.1 t1; have := abs_le.1 t2; have := abs_le.1 t3
  refine (abs_le.2 ⟨?_,?_⟩ : |_| ≤ ε/2).trans_lt (by linarith) <;> linarith

lemma log_max {δ u v : ℝ} (h0 : 0 < δ) : |Real.log (max u δ)-Real.log (max v δ)| ≤ |u-v|/δ := by
  have key (x y : ℝ) (hx : δ ≤ x) (hy : δ ≤ y) : Real.log x-Real.log y ≤ |x-y|/δ := by
    have x0 := h0.trans_le hx
    have y0 := h0.trans_le hy
    rw [← Real.log_div x0.ne' y0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [show x/y-1 = (x-y)/y by field_simp]
    exact (div_le_div_of_nonneg_right (le_abs_self _) y0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) h0 hy)
  have m : |max u δ-max v δ| ≤ |u-v| := abs_max_sub_max_le_abs u v δ
  have m := div_le_div_of_nonneg_right m h0.le
  have a := key _ _ (le_max_right u δ) (le_max_right v δ)
  have b := key _ _ (le_max_right v δ) (le_max_right u δ)
  rw [abs_sub_comm] at b
  exact abs_le.2 ⟨by linarith,by linarith⟩

/-- **The weight 1/j alone.** -/
theorem cut_log {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) {a b : ℕ → ℕ} (a1 : ∀ h, 1 ≤ a h) (ab : ∀ h, a h ≤ b h)
    (hb : Tendsto b atTop atTop) :
    Tendsto (fun h => ∑ j ∈ (Ico (a h) (b h)).filter (fun j : ℕ => δ*b h ≤ j), (1:ℝ)/j-
      -Real.log (max ((a h:ℝ)/b h) δ)) atTop (𝓝 0) := by
  have t : Tendsto (fun h => 2/δ*(1/(b h:ℝ))) atTop (𝓝 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hb |>.const_mul (2/δ)
    rwa [mul_zero] at this
  refine squeeze_zero_norm (fun h => ?_) t
  have b0 : (0:ℝ) < b h := by exact_mod_cast (by have := a1 h; have := ab h; omega : 0 < b h)
  rw [cut_eq,Real.norm_eq_abs]
  set m := max (a h) ⌈δ*b h⌉₊ with hm
  have mb : m ≤ b h := max_le (ab h) (Nat.ceil_le.2 (mul_le_of_le_one_left b0.le h1))
  have m1 : 1 ≤ m := (a1 h).trans (le_max_left _ _)
  have m0 : (0:ℝ) < m := by exact_mod_cast m1
  have md : δ*b h ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  obtain ⟨x,y⟩ := harm m1 mb
  have e1 : 1/(m:ℝ) ≤ 1/δ*(1/b h) := by
    rw [one_div_mul_one_div]; exact one_div_le_one_div_of_le (by positivity) md
  have e2 : Real.log ((b h:ℝ)/m) = -Real.log (max ((m:ℝ)/b h) δ) := by
    rw [max_eq_left ((le_div_iff₀ b0).2 md),← Real.log_inv,inv_div]
  have e3 : |(m:ℝ)/b h-max ((a h:ℝ)/b h) δ| ≤ 1/b h := by
    have q : max ((a h:ℝ)/b h) δ = max (a h:ℝ) (δ*b h)/b h := by
      rw [← max_div_div_right b0.le (a h:ℝ) (δ*b h),mul_div_cancel_right₀ _ b0.ne']
    rw [q,← sub_div,abs_div,abs_of_pos b0]
    refine div_le_div_of_nonneg_right ?_ b0.le
    have c := (Nat.ceil_lt_add_one (show 0 ≤ δ*b h by positivity)).le
    have : (m:ℝ) = max (a h:ℝ) (⌈δ*b h⌉₊:ℝ) := by rw [hm,Nat.cast_max]
    rw [this]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    rw [abs_of_nonneg (sub_nonneg.2 (Nat.le_ceil _))]; linarith
  have e4 := log_max (u := (m:ℝ)/b h) (v := max ((a h:ℝ)/b h) δ) h0
  rw [max_assoc,max_self] at e4
  have e5 := e4.trans (div_le_div_of_nonneg_right e3 h0.le)
  have e6 : 1/(b h:ℝ)/δ = 1/δ*(1/b h) := by ring
  have e7 : 2/δ*(1/(b h:ℝ)) = 1/δ*(1/b h)+1/δ*(1/b h) := by ring
  have : 0 ≤ 1/(b h:ℝ) := by positivity
  rw [e6] at e5
  rw [e2] at x y
  have := abs_le.1 e5
  rw [e7]
  exact abs_le.2 ⟨by linarith,by linarith⟩

/-- **Ratios of positions.** -/
theorem ratio_near {u : ℕ → ℝ} {c : ℝ} (c0 : 0 < c) (hu : Tendsto (fun k : ℕ => u k/k) atTop (𝓝 c)) {a b : ℕ → ℕ}
    (a1 : ∀ h, 1 ≤ a h) (ab : ∀ h, a h ≤ b h) (hb : Tendsto b atTop atTop) :
    Tendsto (fun h => u (a h)/u (b h)-(a h:ℝ)/b h) atTop (𝓝 0) := by
  have t1 : Tendsto (fun h => (u (a h)-c*a h)/b h) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε e0 => ?_
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hu ε e0
    let C := ∑ k ∈ range N, |u k-c*k|
    have hC (k) (hk : k < N) : |u k-c*k| ≤ C := single_le_sum (f := fun k : ℕ => |u k-c*k|)
      (fun _ _ => abs_nonneg _) (mem_range.2 hk)
    obtain ⟨M,hM⟩ := eventually_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hb |>.eventually_gt_atTop (C/ε))
    refine ⟨M,fun h hh => ?_⟩
    have big : C/ε < b h := hM h hh
    rw [div_lt_iff₀ e0,mul_comm] at big
    have a0 : (0:ℝ) < a h := by exact_mod_cast a1 h
    have b0 : (0:ℝ) < b h := a0.trans_le (Nat.cast_le.2 (ab h))
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos b0,div_lt_iff₀ b0]
    by_cases q : a h < N
    · exact (hC _ q).trans_lt big
    · have := hN (a h) (not_lt.1 q)
      rw [Real.dist_eq,show u (a h)/a h-c = (u (a h)-c*a h)/a h by field_simp,abs_div,abs_of_pos a0,
        div_lt_iff₀ a0] at this
      exact this.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (ab h)) e0.le)
  have t2 := hu.comp hb
  have bd : ∀ h, ‖(a h:ℝ)/b h‖ ≤ 1 := fun h => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (Nat.cast_le.2 (ab h)) (Nat.cast_nonneg _)
  have t3 : Tendsto (fun h => (a h:ℝ)/b h*(c-u (b h)/b h)) atTop (𝓝 0) := by
    have q : Tendsto (fun h => c-u (b h)/b h) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := c)).sub t2
      rwa [sub_self] at this
    refine squeeze_zero_norm (fun h => ?_) (tendsto_norm_zero.comp q)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (bd h)
  have t4 := (t1.add t3).div t2 c0.ne'
  rw [add_zero,zero_div] at t4
  refine t4.congr' ?_
  filter_upwards [t2.eventually_const_lt c0] with h hh
  have hh : 0 < u (b h)/b h := hh
  have b0 : (0:ℝ) < b h := by exact_mod_cast (by have := a1 h; have := ab h; omega : 0 < b h)
  have u0 : u (b h) ≠ 0 := fun q => by rw [q,zero_div] at hh; exact lt_irrefl _ hh
  show ((u (a h)-c*a h)/b h+(a h:ℝ)/b h*(c-u (b h)/b h))/(u (b h)/b h) = _
  field_simp; ring
end Kol.Hd
