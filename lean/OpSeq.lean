import OpCost
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.PSeries

/-! structure/one-path, Section 8: the condition A(h; x) → 0 beside four other conditions on a
sequence x ≥ 0, with the examples; and the closure properties of the condition used in Section 7. -/
namespace Kol.Op
open Finset Filter Topology
open scoped ENNReal
variable {x y : ℕ → ℝ} {h : ℕ}

/-- A(h; x) → 0. -/
def Ac (x : ℕ → ℝ) : Prop := Tendsto (fun h => AA h x) atTop (𝓝 0)

/-- Σ_{t ≥ k} x_t², possibly infinite. -/
noncomputable def Tl (x : ℕ → ℝ) (k : ℕ) : ℝ≥0∞ := ∑' t, ENNReal.ofReal (x (k+t)^2)

/-! ### The inequalities -/

lemma AA_le_of {A : ℝ≥0∞} (H : ∀ n, ENNReal.ofReal (∑ b ∈ range n, zb h x (b+1)^2) ≤ A) : AA h x ≤ A := by
  unfold AA
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact H n

lemma part_le {f : ℕ → ℝ} (f0 : ∀ t, 0 ≤ f t) (h T : ℕ) :
    ENNReal.ofReal (∑ t ∈ Ico h T, f t) ≤ ∑' t, ENNReal.ofReal (f (h+t)) := by
  rw [sum_Ico_eq_sum_range,ENNReal.ofReal_sum_of_nonneg fun _ _ => f0 _]
  exact sum_le_tsum _

/-- A(k; x) ≤ k·Σ_{t ≥ k} x_t². -/
theorem AA_le_tail (x : ℕ → ℝ) (h : ℕ) : AA h x ≤ h*Tl x h := by
  refine AA_le_of fun n => ?_
  have a : ∑ b ∈ range n, zb h x (b+1)^2 ≤ h*∑ t ∈ Ico (1*h) ((1+n)*h), x t^2 := by
    rw [blocks (fun t => x t^2),mul_sum]
    refine sum_le_sum fun b _ => ?_
    have := sq_sum_le_card_mul_sum_sq (s := range h) (f := fun i => x ((b+1)*h+i))
    rw [card_range] at this
    rw [Nat.add_comm 1 b]; exact this
  refine (ENNReal.ofReal_le_ofReal a).trans ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg h),ENNReal.ofReal_natCast,one_mul]
  exact mul_le_mul_right (part_le (fun t => sq_nonneg (x t)) h _) _

/-- Σ_{t ≥ k} x_t² ≤ A(k; x). -/
theorem tail_le_AA (x0 : ∀ t, 0 ≤ x t) (h0 : 1 ≤ h) : Tl x h ≤ AA h x := by
  by_cases f : AA h x = ⊤
  · rw [f]; exact le_top
  unfold Tl
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  have := squares x0 h0 (bd_self f) (h+n)
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at this
  exact (ENNReal.ofReal_le_ofReal this).trans (ENNReal.ofReal_toReal f).le

/-- A(k; x) ≤ (Σ_{t ≥ k} x_t)². -/
theorem AA_le_sum (x0 : ∀ t, 0 ≤ x t) (h : ℕ) : AA h x ≤ (∑' t, ENNReal.ofReal (x (h+t)))^2 := by
  refine AA_le_of fun n => ?_
  have a : ∑ b ∈ range n, zb h x (b+1)^2 ≤ (∑ t ∈ Ico (1*h) ((1+n)*h), x t)^2 := by
    rw [blocks]
    refine (sum_sq_le_sq_sum_of_nonneg fun b _ => zb_nonneg x0 h (b+1)).trans (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun b _ => ?_
    rw [Nat.add_comm 1 b]; rfl
  refine (ENNReal.ofReal_le_ofReal a).trans ?_
  rw [ENNReal.ofReal_pow (sum_nonneg fun _ _ => x0 _),one_mul]
  exact pow_le_pow_left' (part_le x0 h _) 2

/-- (Σ_{k ≤ t < 2k} x_t)² ≤ A(k; x). -/
theorem first_le_AA (x : ℕ → ℝ) (h : ℕ) : ENNReal.ofReal ((∑ t ∈ Ico h (2*h), x t)^2) ≤ AA h x := by
  have e := blocks x h 1 1
  rw [sum_range_one,one_mul] at e
  rw [e]
  exact le_tsum (fun b => ENNReal.ofReal (zb h x (b+1)^2)) 0

/-! ### The implications -/

lemma Ac.fin (H : Ac x) : ∃ h ≥ 1, AA h x ≠ ⊤ := by
  obtain ⟨h,a,b⟩ := ((H.eventually_lt_const zero_lt_one).and (eventually_ge_atTop 1)).exists
  exact ⟨h,b,(a.trans ENNReal.one_lt_top).ne⟩

theorem of_tail (H : Tendsto (fun h : ℕ => (h:ℝ≥0∞)*Tl x h) atTop (𝓝 0)) : Ac x :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => zero_le) (AA_le_tail x)

theorem of_summable (x0 : ∀ t, 0 ≤ x t) (H : Summable x) : Ac x := by
  have a := ENNReal.tendsto_sum_nat_add (fun t => ENNReal.ofReal (x t)) H.tsum_ofReal_ne_top
  have b := ENNReal.Tendsto.pow (n := 2) a
  rw [zero_pow two_ne_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b (fun _ => zero_le) fun h => ?_
  have := AA_le_sum x0 h
  simpa only [Nat.add_comm h] using this

lemma sq_summable (x0 : ∀ t, 0 ≤ x t) (h0 : 1 ≤ h) (f : AA h x ≠ ⊤) : Summable fun t => x t^2 := by
  rw [← summable_nat_add_iff h]
  refine summable_of_sum_range_le (c := (AA h x).toReal) (fun _ => sq_nonneg _) fun n => ?_
  have := squares x0 h0 (bd_self f) (h+n)
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at this
  simpa only [Nat.add_comm h] using this

theorem Ac.squares (x0 : ∀ t, 0 ≤ x t) (H : Ac x) : Summable fun t => x t^2 := by
  obtain ⟨h,h0,f⟩ := H.fin
  exact sq_summable x0 h0 f

lemma Ac.zero (x0 : ∀ t, 0 ≤ x t) (H : Ac x) : Tendsto x atTop (𝓝 0) := by
  have := (H.squares x0).tendsto_atTop_zero.sqrt
  rw [Real.sqrt_zero] at this
  exact this.congr fun t => Real.sqrt_sq (x0 t)

theorem Ac.first (x0 : ∀ t, 0 ≤ x t) (H : Ac x) :
    Tendsto (fun h => ∑ t ∈ Ico h (2*h), x t) atTop (𝓝 0) := by
  have a := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp H).sqrt
  rw [ENNReal.toReal_zero,Real.sqrt_zero] at a
  refine squeeze_zero' (.of_forall fun h => sum_nonneg fun _ _ => x0 _) ?_ a
  filter_upwards [H.eventually_lt_const zero_lt_one] with h f
  exact first_block (bd_self (f.trans ENNReal.one_lt_top).ne)

/-! ### Nonincreasing sequences -/

theorem Ac.rate (x0 : ∀ t, 0 ≤ x t) (m : Antitone x) (H : Ac x) :
    Tendsto (fun t : ℕ => (t:ℝ)*x t) atTop (𝓝 0) := by
  have a := (H.first x0).comp (Filter.tendsto_atTop_mono (fun t : ℕ => (by omega : t/2 ≤ (t+1)/2))
    (Nat.tendsto_div_const_atTop two_ne_zero))
  have b := a.const_mul 2
  rw [mul_zero] at b
  refine squeeze_zero (fun t => mul_nonneg (Nat.cast_nonneg t) (x0 t)) (fun t => ?_) b
  have c : (((t+1)/2:ℕ):ℝ)*x t ≤ ∑ s ∈ Ico ((t+1)/2) (2*((t+1)/2)), x s := by
    have := card_nsmul_le_sum (Ico ((t+1)/2) (2*((t+1)/2))) x (x t) fun s hs => m (by
      rw [mem_Ico] at hs; omega)
    rwa [Nat.card_Ico,show 2*((t+1)/2)-(t+1)/2 = (t+1)/2 by omega,nsmul_eq_mul] at this
  have d : (t:ℝ) ≤ 2*(((t+1)/2:ℕ):ℝ) := by exact_mod_cast (by omega : t ≤ 2*((t+1)/2))
  have := mul_le_mul_of_nonneg_right d (x0 t)
  change _ ≤ 2*∑ s ∈ Ico ((t+1)/2) (2*((t+1)/2)), x s
  linarith

lemma inv_sq {h : ℕ} (h0 : 1 ≤ h) (n : ℕ) :
    ∑ t ∈ range n, 1/((h+t:ℕ):ℝ)^2 ≤ 2/h-2/((h+n:ℕ):ℝ) := by
  have p : (1:ℝ) ≤ h := by exact_mod_cast h0
  induction n with
  | zero => rw [range_zero,sum_empty,Nat.add_zero,sub_self]
  | succ n ih =>
    rw [sum_range_succ]
    have q : (1:ℝ) ≤ (h+n:ℕ) := by exact_mod_cast (by omega : 1 ≤ h+n)
    rw [show h+(n+1) = h+n+1 by omega,Nat.cast_add_one (h+n)]
    generalize ((h+n:ℕ):ℝ) = m at *
    have e : 2/m-2/(m+1) = 2/(m*(m+1)) := by
      have : m+1 ≠ 0 := by positivity
      field_simp; ring
    have : 1/m^2 ≤ 2/(m*(m+1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

theorem tail_of_rate (x0 : ∀ t, 0 ≤ x t) (H : Tendsto (fun t : ℕ => (t:ℝ)*x t) atTop (𝓝 0)) :
    Tendsto (fun h : ℕ => (h:ℝ≥0∞)*Tl x h) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro e e0
  obtain ⟨r,r0,re⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 e0
  have r0 : (0:ℝ) < r := by exact_mod_cast r0
  have s0 : 0 < √((r:ℝ)/2) := by positivity
  filter_upwards [eventually_forall_ge_atTop.2 (Tendsto.eventually_le_const s0 H),eventually_ge_atTop 1] with h f h0
  have p : (0:ℝ) < h := by exact_mod_cast h0
  have g : ∀ t, x (h+t)^2 ≤ r/2*(1/((h+t:ℕ):ℝ)^2) := by
    intro t
    have a := f (h+t) (Nat.le_add_right h t)
    have q : (0:ℝ) < (h+t:ℕ) := by exact_mod_cast (by omega : 0 < h+t)
    have b := pow_le_pow_left₀ (mul_nonneg q.le (x0 _)) a 2
    rw [Real.sq_sqrt (by positivity),mul_pow] at b
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    linarith
  have t : Tl x h ≤ ENNReal.ofReal (r/h) := by
    unfold Tl
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine ENNReal.ofReal_le_ofReal ((sum_le_sum fun t _ => g t).trans ?_)
    rw [← mul_sum]
    have i := inv_sq h0 n
    have : (0:ℝ) ≤ 2/((h+n:ℕ):ℝ) := by positivity
    refine (mul_le_mul_of_nonneg_left (i.trans (sub_le_self _ this)) (by positivity)).trans (le_of_eq ?_)
    ring
  calc (h:ℝ≥0∞)*Tl x h ≤ h*ENNReal.ofReal (r/h) := mul_le_mul_right t _
    _ = ENNReal.ofReal (h*(r/h)) := by rw [ENNReal.ofReal_mul p.le,ENNReal.ofReal_natCast]
    _ = r := by rw [mul_div_cancel₀ _ p.ne',ENNReal.ofReal_coe_nnreal]
    _ ≤ e := re.le

/-- Section 8, last row. For a nonincreasing sequence x ≥ 0 the three conditions A(k; x) → 0,
t·x_t → 0 and k·Σ_{t ≥ k} x_t² → 0 are equivalent. -/
theorem nonincreasing (x0 : ∀ t, 0 ≤ x t) (m : Antitone x) :
    [Ac x,Tendsto (fun t : ℕ => (t:ℝ)*x t) atTop (𝓝 0),
      Tendsto (fun h : ℕ => (h:ℝ≥0∞)*Tl x h) atTop (𝓝 0)].TFAE := by
  tfae_have 1 → 2 := Ac.rate x0 m
  tfae_have 2 → 3 := tail_of_rate x0
  tfae_have 3 → 1 := of_tail
  tfae_finish

/-! ### The examples -/

/-- The sequence with the value a_j at the place e_j, and 0 elsewhere. -/
noncomputable def sp (e : ℕ → ℕ) (a : ℕ → ℝ) : ℕ → ℝ := Function.extend e a 0

section
variable {e : ℕ → ℕ} {a : ℕ → ℝ}

lemma sp_at (i : Function.Injective e) (j : ℕ) : sp e a (e j) = a j := i.extend_apply _ _ _
lemma sp_off {t : ℕ} (n : ¬∃ j, e j = t) : sp e a t = 0 := Function.extend_apply' _ _ _ n
lemma sp_nonneg (i : Function.Injective e) (a0 : ∀ j, 0 ≤ a j) (t : ℕ) : 0 ≤ sp e a t := by
  by_cases c : ∃ j, e j = t
  · obtain ⟨j,rfl⟩ := c; rw [sp_at i]; exact a0 j
  · rw [sp_off c]

lemma sp_summable (i : Function.Injective e) (p : ℕ) (p0 : p ≠ 0) :
    (Summable fun t => sp e a t^p) ↔ Summable fun j => a j^p := by
  rw [← i.summable_iff (f := fun t => sp e a t^p) fun t n => by
    rw [sp_off fun ⟨j,h⟩ => n ⟨j,h⟩,zero_pow p0]]
  refine summable_congr fun j => ?_
  rw [Function.comp_apply,sp_at i]

/-- At most one nonzero term in a set of places within a factor 2. -/
lemma sp_one (g : ∀ i j, i < j → 2*e i ≤ e j) {S : Finset ℕ} (hS : ∀ s ∈ S, ∀ t ∈ S, t < 2*s) :
    (∀ t ∈ S, sp e a t = 0) ∨ ∃ s ∈ S, ∀ t ∈ S, t ≠ s → sp e a t = 0 := by
  by_cases c : ∃ j, e j ∈ S
  · obtain ⟨j,hj⟩ := c
    refine .inr ⟨_,hj,fun t ht n => sp_off fun ⟨i,hi⟩ => ?_⟩
    subst hi
    rcases lt_trichotomy i j with l | l | l
    · have := g _ _ l; have := hS _ ht _ hj; omega
    · exact n (by rw [l])
    · have := g _ _ l; have := hS _ hj _ ht; omega
  · exact .inl fun t ht => sp_off fun ⟨i,hi⟩ => c ⟨i,hi ▸ ht⟩

lemma sp_AA (g : ∀ i j, i < j → 2*e i ≤ e j) (h : ℕ) : AA h (sp e a) ≤ Tl (sp e a) h := by
  refine AA_le_of fun n => ?_
  have b : ∑ b ∈ range n, zb h (sp e a) (b+1)^2 ≤ ∑ t ∈ Ico (1*h) ((1+n)*h), sp e a t^2 := by
    rw [blocks (fun t => sp e a t^2)]
    refine sum_le_sum fun b _ => ?_
    rw [Nat.add_comm 1 b]
    have key := sp_one (a := a) g (S := (range h).image fun i => (b+1)*h+i) fun s hs t ht => by
      obtain ⟨i,hi,rfl⟩ := mem_image.1 hs
      obtain ⟨j,hj,rfl⟩ := mem_image.1 ht
      rw [mem_range] at hj
      have : (b+1)*h = b*h+h := by ring
      omega
    rcases key with z | ⟨s,hs,z⟩
    · rw [zb,sum_eq_zero fun i hi => z _ (mem_image_of_mem _ hi),zero_pow two_ne_zero]
      exact sum_nonneg fun _ _ => sq_nonneg _
    · obtain ⟨i,hi,rfl⟩ := mem_image.1 hs
      rw [zb,sum_eq_single_of_mem i hi fun j hj n => z _ (mem_image_of_mem _ hj) (by omega)]
      exact single_le_sum (f := fun i => sp e a ((b+1)*h+i)^2) (fun _ _ => sq_nonneg _) hi
  refine (ENNReal.ofReal_le_ofReal b).trans ?_
  rw [one_mul]
  exact part_le (fun t => sq_nonneg (sp e a t)) h _

lemma tl_zero (H : Summable fun t => x t^2) : Tendsto (Tl x) atTop (𝓝 0) := by
  have := ENNReal.tendsto_sum_nat_add (fun t => ENNReal.ofReal (x t^2)) H.tsum_ofReal_ne_top
  refine this.congr fun h => ?_
  simp only [Tl,Nat.add_comm h]

lemma sp_first (i : StrictMono e) (g : ∀ i j, i < j → 2*e i ≤ e j) (a0 : ∀ j, 0 ≤ a j)
    (z : Tendsto a atTop (𝓝 0)) : Tendsto (fun h => ∑ t ∈ Ico h (2*h), sp e a t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at z ⊢
  intro δ δ0
  obtain ⟨N,hN⟩ := z δ δ0
  refine ⟨e N,fun h hh => ?_⟩
  rw [Real.dist_0_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => sp_nonneg i.injective a0 _)]
  rcases sp_one (a := a) g (S := Ico h (2*h)) fun s hs t ht => by rw [mem_Ico] at hs ht; omega with
    w | ⟨s,hs,w⟩
  · rw [sum_eq_zero w]; exact δ0
  rw [sum_eq_single_of_mem s hs w]
  by_cases c : ∃ j, e j = s
  · obtain ⟨j,rfl⟩ := c
    rw [sp_at i.injective]
    have := hN j (i.le_iff_le.1 (hh.trans (mem_Ico.1 hs).1))
    rwa [Real.dist_0_eq_abs,abs_of_nonneg (a0 j)] at this
  · rw [sp_off c]; exact δ0
end

lemma pw_gap {c : ℕ} (hc : 2 ≤ c) : StrictMono (fun j => c^(j+1)) ∧
    ∀ i j, i < j → 2*c^(i+1) ≤ c^(j+1) := by
  refine ⟨fun i j l => Nat.pow_lt_pow_right (by omega) (by omega),fun i j l => ?_⟩
  calc 2*c^(i+1) ≤ c*c^(i+1) := Nat.mul_le_mul_right _ hc
    _ = c^(i+2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

/-- x_t = j^{-2/3} at t = 2^j, j ≥ 1, and 0 elsewhere. -/
noncomputable def ex1 : ℕ → ℝ := sp (fun j => 2^(j+1)) fun j => ((j+1:ℕ):ℝ)^(-(2/3):ℝ)
/-- x_t = n^{-1/2} at t = 4^n, n ≥ 1, and 0 elsewhere. -/
noncomputable def ex3 : ℕ → ℝ := sp (fun j => 4^(j+1)) fun j => ((j+1:ℕ):ℝ)^(-(1/2):ℝ)

lemma rp_sum (p : ℝ) : (Summable fun j : ℕ => ((j+1:ℕ):ℝ)^p) ↔ p < -1 := by
  rw [summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^p) 1,Real.summable_nat_rpow]

lemma rp_sq (p : ℝ) (j : ℕ) : (((j+1:ℕ):ℝ)^p)^2 = ((j+1:ℕ):ℝ)^(p*2) := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _),Nat.cast_ofNat]

lemma ex1_nonneg (t : ℕ) : 0 ≤ ex1 t := sp_nonneg (pw_gap le_rfl).1.injective (fun _ => by positivity) t
lemma ex3_nonneg (t : ℕ) : 0 ≤ ex3 t :=
  sp_nonneg (pw_gap (by norm_num)).1.injective (fun _ => by positivity) t

/-- The first example: A(k; x) → 0, but Σx_t = ∞ and k·Σ_{t ≥ k} x_t² does not tend to 0. -/
theorem example_one : Ac ex1 ∧ ¬Summable ex1 ∧ ¬Tendsto (fun h : ℕ => (h:ℝ≥0∞)*Tl ex1 h) atTop (𝓝 0) := by
  obtain ⟨m,g⟩ := pw_gap (c := 2) le_rfl
  refine ⟨?_,fun s => ?_,fun H => ?_⟩
  · have s : Summable fun t => ex1 t^2 := by
      unfold ex1
      rw [sp_summable m.injective 2 two_ne_zero]
      simp only [rp_sq]
      rw [rp_sum]; norm_num
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tl_zero s) (fun _ => zero_le)
      (sp_AA g)
  · have := (sp_summable (a := fun j => ((j+1:ℕ):ℝ)^(-(2/3):ℝ)) m.injective 1 one_ne_zero).1
      (by simp only [pow_one]; exact s)
    simp only [pow_one] at this
    rw [rp_sum] at this; norm_num at this
  · have a := H.comp m.tendsto_atTop
    have b := (a.eventually_lt_const (show (0:ℝ≥0∞) < ENNReal.ofReal (1/2) by simp)).exists
    obtain ⟨j,hj⟩ := b
    refine absurd hj (not_lt.2 ?_)
    change _ ≤ ((2^(j+1):ℕ):ℝ≥0∞)*Tl ex1 (2^(j+1))
    have t : ENNReal.ofReal (ex1 (2^(j+1))^2) ≤ Tl ex1 (2^(j+1)) :=
      le_tsum (fun t => ENNReal.ofReal (ex1 (2^(j+1)+t)^2)) 0
    refine le_trans ?_ (mul_le_mul_right t _)
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ex1,sp_at m.injective,rp_sq]
    have p : (1:ℝ) ≤ (j+1:ℕ) := by exact_mod_cast Nat.le_add_left 1 j
    have q : ((j+1:ℕ):ℝ)^(-2:ℝ) ≤ ((j+1:ℕ):ℝ)^(-(2/3)*2:ℝ) := Real.rpow_le_rpow_of_exponent_le p (by norm_num)
    rw [Real.rpow_neg (by linarith),Real.rpow_ofNat] at q
    have n : (j+1)^2 ≤ 2*2^(j+1) := by
      clear hj t q p
      induction j with
      | zero => norm_num
      | succ j ih =>
        rcases Nat.lt_or_ge j 2 with l | l
        · interval_cases j <;> norm_num
        · rw [pow_succ 2 (j+1)]; nlinarith
    have n' : ((j+1:ℕ):ℝ)^2 ≤ 2*(2^(j+1):ℕ) := by exact_mod_cast n
    have p2 : (0:ℝ) < ((j+1:ℕ):ℝ)^2 := by positivity
    have := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) (2^(j+1)))
    refine le_trans ?_ this
    rw [← div_eq_mul_inv,div_le_div_iff₀ two_pos p2]
    linarith

/-- The second example, x_t = 1/t: Σx_t² < ∞, but A(k; x) does not tend to 0. -/
theorem example_two : (Summable fun t : ℕ => (1/(t:ℝ))^2) ∧ ¬Ac fun t => 1/(t:ℝ) := by
  refine ⟨?_,fun H => ?_⟩
  · simp only [one_div,inv_pow]; exact Real.summable_nat_pow_inv.2 one_lt_two
  have a := H.first fun t => by positivity
  obtain ⟨h,b,h0⟩ := ((a.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)).and
    (eventually_ge_atTop 1)).exists
  refine absurd b (not_lt.2 ?_)
  have p : (0:ℝ) < h := by exact_mod_cast h0
  have := card_nsmul_le_sum (Ico h (2*h)) (fun t : ℕ => 1/(t:ℝ)) (1/(2*h)) fun t ht => by
    rw [mem_Ico] at ht
    refine one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < t)) ?_
    exact_mod_cast ht.2.le
  rw [Nat.card_Ico,show 2*h-h = h by omega,nsmul_eq_mul] at this
  refine le_trans (le_of_eq ?_) this
  field_simp

/-- The third example: the first blocks tend to 0, but A(k; x) = ∞ for every k ≥ 1. -/
theorem example_three : Tendsto (fun h => ∑ t ∈ Ico h (2*h), ex3 t) atTop (𝓝 0) ∧
    ∀ h, 1 ≤ h → AA h ex3 = ⊤ := by
  obtain ⟨m,g⟩ := pw_gap (c := 4) (by norm_num)
  refine ⟨sp_first m g (fun _ => by positivity) ?_,fun h h0 => ?_⟩
  · exact ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp tendsto_natCast_atTop_atTop).comp
      (tendsto_add_atTop_nat 1)
  · by_contra f
    have s := sq_summable ex3_nonneg h0 f
    unfold ex3 at s
    rw [sp_summable m.injective 2 two_ne_zero] at s
    simp only [rp_sq] at s
    rw [rp_sum] at s; norm_num at s

/-! ### Closure properties -/

lemma two_sq (p q : ℝ) : ENNReal.ofReal ((p+q)^2) ≤ 2*ENNReal.ofReal (p^2)+2*ENNReal.ofReal (q^2) := by
  have t : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [t,← ENNReal.ofReal_mul zero_le_two,← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [sq_nonneg (p-q)]

/-- Block sums bounded by two others. -/
lemma AA_two {u v : ℕ → ℝ} (x0 : ∀ b, 0 ≤ zb h x (b+1)) (H : ∀ b, zb h x (b+1) ≤ u b+v b) :
    AA h x ≤ 2*(∑' b, ENNReal.ofReal (u b^2))+2*∑' b, ENNReal.ofReal (v b^2) := by
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← tsum_add]
  refine tsum_le_tsum fun b => le_trans ?_ (two_sq _ _)
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (x0 b) (H b) 2)

lemma tend_two {f g : ℕ → ℝ≥0∞} (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n => 2*f n+2*g n) atTop (𝓝 0) := by
  have a := (ENNReal.Tendsto.const_mul (a := 2) hf (.inr ENNReal.ofNat_ne_top)).add
    (ENNReal.Tendsto.const_mul (a := 2) hg (.inr ENNReal.ofNat_ne_top))
  rwa [mul_zero,add_zero] at a

theorem Ac.mono (x0 : ∀ t, 0 ≤ x t) (H : Ac y) (l : ∀ᶠ t in atTop, x t ≤ y t) : Ac x := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop T] with h hh
  refine tsum_le_tsum fun b => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (zb_nonneg x0 _ _) ?_ 2)
  refine sum_le_sum fun i _ => hT _ ?_
  have : (b+1)*h = b*h+h := by ring
  omega

theorem Ac.add (x0 : ∀ t, 0 ≤ x t) (y0 : ∀ t, 0 ≤ y t) (H : Ac x) (H' : Ac y) : Ac fun t => x t+y t := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tend_two H H') (fun _ => zero_le)
    fun h => AA_two (fun b => zb_nonneg (fun t => add_nonneg (x0 t) (y0 t)) _ _) fun b => ?_
  exact sum_add_distrib.le

theorem Ac.smul (c : ℝ) (H : Ac x) : Ac fun t => c*x t := by
  have a := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (c^2)) H (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at a
  refine a.congr fun h => ?_
  unfold AA
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg c),← mul_pow]
  congr 2
  exact mul_sum _ _ _

lemma shift_le (h : ℕ) : ∑' b, ENNReal.ofReal (zb h x (b+1+1)^2) ≤ AA h x :=
  tsum_comp_le_tsum_of_injective (f := fun b : ℕ => b+1) (fun _ _ => Nat.add_right_cancel)
    fun b => ENNReal.ofReal (zb h x (b+1)^2)

theorem Ac.up (x0 : ∀ t, 0 ≤ x t) (H : Ac x) : Ac fun t => x (t+1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tend_two H H)
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with h h0
  refine (AA_two (u := fun b => zb h x (b+1)) (v := fun b => zb h x (b+1+1))
    (fun b => zb_nonneg (fun t => x0 (t+1)) _ _) fun b => ?_).trans ?_
  · have e := sum_range_succ' (fun i => x ((b+1)*h+i)) h
    rw [sum_range_succ] at e
    have p : x ((b+1)*h+h) ≤ zb h x (b+1+1) := by
      have := single_le_sum (f := fun i => x ((b+1+1)*h+i)) (fun _ _ => x0 _) (mem_range.2 h0)
      rwa [show (b+1+1)*h+0 = (b+1)*h+h by ring] at this
    have q := x0 ((b+1)*h+0)
    change ∑ i ∈ range h, x ((b+1)*h+(i+1)) ≤ ∑ i ∈ range h, x ((b+1)*h+i)+_
    linarith
  · exact add_le_add le_rfl (mul_le_mul_right (shift_le h) _)

theorem Ac.down (x0 : ∀ t, 0 ≤ x t) (H : Ac x) : Ac fun t => x (t-1) := by
  have z : Tendsto (fun h => ENNReal.ofReal (x (h-1)^2)+AA h x) atTop (𝓝 0) := by
    have a := ((H.zero x0).comp (tendsto_sub_atTop_nat 1)).pow 2
    have b := (ENNReal.tendsto_ofReal a).add H
    rwa [zero_pow two_ne_zero,ENNReal.ofReal_zero,add_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tend_two H z)
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with h h0
  let v : ℕ → ℝ := fun b => b.casesOn (x (h-1)) fun b => zb h x (b+1)
  refine (AA_two (u := fun b => zb h x (b+1)) (v := v)
    (fun b => zb_nonneg (fun t => x0 (t-1)) _ _) fun b => ?_).trans ?_
  · obtain ⟨n,rfl⟩ : ∃ n, h = n+1 := ⟨h-1,by omega⟩
    have p : x ((b+1)*(n+1)-1) ≤ v b := by
      cases b with
      | zero => rw [zero_add,one_mul]; exact le_rfl
      | succ b =>
        have := single_le_sum (f := fun i => x ((b+1)*(n+1)+i)) (fun _ _ => x0 _) (mem_range.2 n.lt_succ_self)
        rwa [show (b+1)*(n+1)+n = (b+1+1)*(n+1)-1 by
          rw [show (b+1+1)*(n+1) = (b+1)*(n+1)+n+1 by ring]; rfl] at this
    have q := x0 ((b+1)*(n+1)+n)
    change ∑ i ∈ range (n+1), x ((b+1)*(n+1)+i-1) ≤ ∑ i ∈ range (n+1), x ((b+1)*(n+1)+i)+_
    rw [sum_range_succ',sum_range_succ]
    change ∑ i ∈ range n, x ((b+1)*(n+1)+i)+_ ≤ _
    rw [Nat.add_zero]
    exact add_le_add (le_add_of_nonneg_right q) p
  · refine add_le_add le_rfl (mul_le_mul_right ?_ _)
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    exact le_rfl

theorem Ac.ups (x0 : ∀ t, 0 ≤ x t) (H : Ac x) (i : ℕ) : Ac fun t => x (t+i) := by
  induction i with
  | zero => exact H
  | succ i ih =>
    have := ih.up fun t => x0 _
    refine this.mono (fun _ => x0 _) (.of_forall fun t => le_of_eq ?_)
    rw [Nat.add_assoc,Nat.add_comm 1 i]

theorem Ac.downs (x0 : ∀ t, 0 ≤ x t) (H : Ac x) (i : ℕ) : Ac fun t => x (t-i) := by
  induction i with
  | zero => exact H
  | succ i ih =>
    have := ih.down fun t => x0 _
    refine this.mono (fun _ => x0 _) (.of_forall fun t => le_of_eq ?_)
    rw [Nat.sub_sub,Nat.add_comm 1 i]

theorem Ac.sum {f : ℕ → ℕ → ℝ} (f0 : ∀ i t, 0 ≤ f i t) (H : ∀ i, Ac (f i)) (n : ℕ) :
    Ac fun t => ∑ i ∈ range n, f i t := by
  induction n with
  | zero => exact of_summable (fun _ => by rw [range_zero,sum_empty]) (by simp)
  | succ n ih =>
    simp only [sum_range_succ]
    exact ih.add (fun t => sum_nonneg fun _ _ => f0 _ _) (f0 n) (H n)

end Kol.Op
