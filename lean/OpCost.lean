import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! structure/one-path, Section 3: the block sums A(h; x) and Lemma 3, the cost of the later heights. -/
namespace Kol.Op
open Finset
open scoped ENNReal
variable {x : ℕ → ℝ} {a : ℝ} {h j n r t : ℕ}

/-- The sum of z over the block bh ≤ t < (b+1)h. -/
def zb (h : ℕ) (z : ℕ → ℝ) (b : ℕ) : ℝ := ∑ i ∈ range h, z (b*h+i)

/-- A(h; z) = Σ_{b≥1} (Σ_{bh ≤ t < (b+1)h} z_t)², possibly infinite. -/
noncomputable def AA (h : ℕ) (z : ℕ → ℝ) : ℝ≥0∞ := ∑' b, ENNReal.ofReal (zb h z (b+1)^2)

/-- The finite sums of A(h; z) are at most a. -/
def Bd (h : ℕ) (z : ℕ → ℝ) (a : ℝ) : Prop := ∀ n, ∑ b ∈ range n, zb h z (b+1)^2 ≤ a

lemma bd_iff (a0 : 0 ≤ a) : Bd h x a ↔ AA h x ≤ ENNReal.ofReal a := by
  unfold Bd AA
  rw [ENNReal.tsum_eq_iSup_nat,iSup_le_iff]
  refine forall_congr' fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,ENNReal.ofReal_le_ofReal_iff a0]

lemma bd_self (f : AA h x ≠ ⊤) : Bd h x (AA h x).toReal := by
  rw [bd_iff ENNReal.toReal_nonneg,ENNReal.ofReal_toReal f]

/-- B_j(t) = Σ_{t-j ≤ s ≤ t} x_s. -/
def Bb (x : ℕ → ℝ) (j t : ℕ) : ℝ := ∑ s ∈ Icc (t-j) t, x s

lemma blocks (f : ℕ → ℝ) (h c n : ℕ) :
    ∑ t ∈ Ico (c*h) ((c+n)*h), f t = ∑ b ∈ range n, ∑ i ∈ range h, f ((c+b)*h+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,← ih,← sum_Ico_consecutive f (Nat.mul_le_mul_right h (Nat.le_add_right c n))
      (Nat.mul_le_mul_right h (show c+n ≤ c+(n+1) by omega))]
    congr 1
    rw [sum_Ico_eq_sum_range]
    refine sum_congr ?_ fun _ _ => rfl
    congr 1
    rw [← Nat.sub_mul,show c+(n+1)-(c+n) = 1 by omega,one_mul]

lemma zb_nonneg (x0 : ∀ t, 0 ≤ x t) (h b : ℕ) : 0 ≤ zb h x b := sum_nonneg fun _ _ => x0 _

/-- Terms bounded block by block. -/
lemma by_blocks {f : ℕ → ℝ} (h0 : 1 ≤ h) (f0 : ∀ t, 0 ≤ f t) (c T : ℕ) {g : ℕ → ℝ}
    (hf : ∀ b, ∀ i < h, f ((c+b)*h+i) ≤ x ((c+b)*h+i)*g b) :
    ∑ t ∈ Ico (c*h) T, f t ≤ ∑ b ∈ range T, zb h x (c+b)*g b := by
  have sub : Ico (c*h) T ⊆ Ico (c*h) ((c+T)*h) := Ico_subset_Ico le_rfl (by nlinarith)
  refine (sum_le_sum_of_subset_of_nonneg sub fun t _ _ => f0 t).trans ?_
  rw [blocks]
  refine sum_le_sum fun b _ => ?_
  rw [zb,sum_mul]
  exact sum_le_sum fun i hi => hf b i (mem_range.1 hi)

/-- (3.2). -/
theorem three_two (x0 : ∀ t, 0 ≤ x t) (h0 : 1 ≤ h) (B : Bd h x a) (T : ℕ) :
    ∑ t ∈ Ico (2*h) T, x t*Bb x h t ≤ 2*a := by
  have B0 : ∀ t, 0 ≤ Bb x h t := fun t => sum_nonneg fun _ _ => x0 _
  have := by_blocks (x := x) (f := fun t => x t*Bb x h t) h0 (fun t => mul_nonneg (x0 t) (B0 t)) 2 T
    (g := fun b => zb h x (b+1)+zb h x (b+2)) (fun b i hi => by
      refine mul_le_mul_of_nonneg_left ?_ (x0 _)
      have e := blocks x h (b+1) 2
      rw [sum_range_succ,sum_range_one] at e
      change _ = zb h x (b+1)+zb h x (b+2) at e
      rw [← e]
      refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun _ _ _ => x0 _
      rw [mem_Icc] at hs
      rw [mem_Ico]
      have e1 : (2+b)*h = (b+1)*h+h := by ring
      have e2 : (b+1+2)*h = (b+1)*h+h+h := by ring
      omega)
  refine this.trans ?_
  have c : ∀ b, zb h x (2+b)*(zb h x (b+1)+zb h x (b+2)) ≤ 1/2*zb h x (b+1)^2+3/2*zb h x (b+1+1)^2 := by
    intro b
    rw [Nat.add_comm 2 b]
    change zb h x (b+2)*_ ≤ 1/2*zb h x (b+1)^2+3/2*zb h x (b+2)^2
    nlinarith [sq_nonneg (zb h x (b+1)-zb h x (b+2))]
  refine (sum_le_sum fun b _ => c b).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have a1 := B T
  have a2 := B (T+1)
  rw [sum_range_succ'] at a2
  have := sq_nonneg (zb h x (0+1))
  linarith

/-- The squares from h on have the sum at most A(h). -/
lemma squares (x0 : ∀ t, 0 ≤ x t) (h0 : 1 ≤ h) (B : Bd h x a) (T : ℕ) : ∑ t ∈ Ico h T, x t^2 ≤ a := by
  have := by_blocks (x := x) (f := fun t => x t^2) h0 (fun t => sq_nonneg _) 1 T
    (g := fun b => zb h x (1+b)) (fun b i hi => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => x ((1+b)*h+i)) (fun _ _ => x0 _)
        (mem_range.2 hi)) (x0 _))
  rw [one_mul] at this
  refine this.trans (le_trans (sum_le_sum fun b _ => ?_) (B T))
  rw [Nat.add_comm 1 b,pow_two]

/-- n(h, t) = ⌊log₂(B_h(t)/x_t)⌋. -/
noncomputable def nn (x : ℕ → ℝ) (h t : ℕ) : ℕ := Nat.log 2 ⌊Bb x h t/x t⌋₊

lemma le_Bb (x0 : ∀ t, 0 ≤ x t) (h t : ℕ) : x t ≤ Bb x h t :=
  single_le_sum (f := x) (fun _ _ => x0 _) (mem_Icc.2 ⟨Nat.sub_le _ _,le_rfl⟩)

lemma nn_le (x0 : ∀ t, 0 ≤ x t) (h t : ℕ) : 2^nn x h t*x t ≤ Bb x h t := by
  rcases (x0 t).eq_or_lt with e | p
  · rw [← e,mul_zero]; exact (x0 t).trans (le_Bb x0 h t)
  have one : 1 ≤ Bb x h t/x t := by rw [le_div_iff₀ p,one_mul]; exact le_Bb x0 h t
  have f : ⌊Bb x h t/x t⌋₊ ≠ 0 := (Nat.floor_pos.2 one).ne'
  have a := Nat.pow_log_le_self 2 f
  have b : ((2^nn x h t:ℕ):ℝ) ≤ Bb x h t/x t := (Nat.cast_le.2 a).trans (Nat.floor_le (by linarith))
  rw [Nat.cast_pow,Nat.cast_ofNat,le_div_iff₀ p] at b
  exact b

lemma lt_nn (p : 0 < x t) (h : ℕ) : Bb x h t < 2^(nn x h t+1)*x t := by
  have a := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ⌊Bb x h t/x t⌋₊
  have b := Nat.lt_of_floor_lt a
  rw [Nat.cast_pow,Nat.cast_ofNat,div_lt_iff₀ p] at b
  exact b

/-- (3.3). -/
theorem three_three (x0 : ∀ t, 0 ≤ x t) (h0 : 1 ≤ h) (B : Bd h x a) (n T : ℕ) :
    ∑ t ∈ Ico (2*h) T with nn x h t = n, x t^2 ≤ 2*a/2^n := by
  rw [le_div_iff₀ (by positivity),sum_mul]
  refine le_trans ?_ (three_two x0 h0 B T)
  refine (sum_le_sum (g := fun t => x t*Bb x h t) fun t ht => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ =>
      mul_nonneg (x0 t) ((x0 t).trans (le_Bb x0 h t)))
  have := nn_le x0 h t
  rw [(mem_filter.1 ht).2] at this
  have := mul_le_mul_of_nonneg_left this (x0 t)
  linarith

/-- W_r = Σ_{1≤j≤r} x_{r+j}(x_{r+j}/B_j(r+j))². -/
noncomputable def Wr (x : ℕ → ℝ) (r : ℕ) : ℝ := ∑ j ∈ Icc 1 r, x (r+j)*(x (r+j)/Bb x j (r+j))^2

lemma quot_le (x0 : ∀ t, 0 ≤ x t) (j t : ℕ) : 0 ≤ x t/Bb x j t ∧ x t/Bb x j t ≤ 1 :=
  ⟨div_nonneg (x0 t) ((x0 t).trans (le_Bb x0 j t)),div_le_one_of_le₀ (le_Bb x0 j t) ((x0 t).trans (le_Bb x0 j t))⟩

/-- The telescoping sum in the proof of (3.4). -/
lemma telescope (x0 : ∀ t, 0 ≤ x t) (p : 0 < x t) (n : ℕ) : ∀ c, c+n = t →
    ∑ s ∈ Ico c t, x s/(∑ i ∈ Icc s t, x i)^2 ≤ 1/x t-1/∑ i ∈ Icc c t, x i := by
  induction n with
  | zero => intro c hc; obtain rfl : c = t := hc; simp
  | succ n ih =>
    intro c hc
    have a := ih (c+1) (by omega)
    have l : 0 < ∑ i ∈ Icc (c+1) t, x i :=
      p.trans_le (single_le_sum (f := x) (fun _ _ => x0 _) (mem_Icc.2 ⟨by omega,le_rfl⟩))
    have e : ∑ i ∈ Icc c t, x i = x c+∑ i ∈ Icc (c+1) t, x i := by
      rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : c ≤ t),sum_insert (by simp)]
    rw [sum_eq_sum_Ico_succ_bot (by omega)]
    have b : x c/(∑ i ∈ Icc c t, x i)^2 ≤ 1/(∑ i ∈ Icc (c+1) t, x i)-1/∑ i ∈ Icc c t, x i := by
      rw [e]
      have := x0 c
      generalize ∑ i ∈ Icc (c+1) t, x i = L at *
      generalize x c = y at *
      have e : 1/L-1/(y+L) = y/(L*(y+L)) := by
        have : y+L ≠ 0 := by positivity
        field_simp; ring
      rw [e]
      refine div_le_div_of_nonneg_left this (by positivity) ?_
      nlinarith
    linarith

/-- (3.4). -/
theorem three_four (x0 : ∀ t, 0 ≤ x t) (h0 : 1 ≤ h) (B : Bd h x a) (R : ℕ) :
    ∑ r ∈ Ico h R, x (r+h)*Wr x r ≤ 3*a := by
  let f : ℕ → ℕ → ℝ := fun r t => x (r+h)*(x t*(x t/Bb x (t-r) t)^2)
  have f0 : ∀ r t, 0 ≤ f r t := fun r t => mul_nonneg (x0 _) (mul_nonneg (x0 _) (sq_nonneg _))
  have split : ∀ r ∈ Ico h R, x (r+h)*Wr x r ≤
      x (r+h)*Bb x h (r+h)+∑ t ∈ Ico h (2*R) with r+h < t, f r t := by
    intro r hr
    rw [mem_Ico] at hr
    have e : Icc 1 r = Icc 1 h ∪ Icc (h+1) r := by ext j; simp only [mem_Icc,mem_union]; omega
    have dj : Disjoint (Icc 1 h) (Icc (h+1) r) := Finset.disjoint_left.2 fun j a b => by
      rw [mem_Icc] at a b; omega
    unfold Wr
    rw [e,sum_union dj,mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (x0 _)) ?_
    · refine (sum_le_sum (g := fun j => x (r+j)) fun j _ => ?_).trans ?_
      · obtain ⟨q0,q1⟩ := quot_le x0 j (r+j)
        exact mul_le_of_le_one_right (x0 _) (pow_le_one₀ q0 q1)
      · rw [Bb,show r+h-h = r by omega,← sum_image (s := Icc 1 h) (g := fun j => r+j) (f := x)
          fun a _ b _ h => Nat.add_left_cancel h]
        refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun _ _ _ => x0 _
        obtain ⟨j,hj,rfl⟩ := mem_image.1 hs
        rw [mem_Icc] at hj ⊢; omega
    · rw [mul_sum]
      have : ∀ j ∈ Icc (h+1) r, x (r+h)*(x (r+j)*(x (r+j)/Bb x j (r+j))^2) = f r (r+j) := fun j _ => by
        simp only [f]; rw [show r+j-r = j by omega]
      rw [sum_congr rfl this,← sum_image (s := Icc (h+1) r) (g := fun j => r+j) (f := f r)
          fun a _ b _ h => Nat.add_left_cancel h]
      refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun _ _ _ => f0 _ _
      obtain ⟨j,hj,rfl⟩ := mem_image.1 hs
      rw [mem_Icc] at hj
      rw [mem_filter,mem_Ico]; omega
  refine (sum_le_sum split).trans ?_
  rw [sum_add_distrib]
  have one : ∑ r ∈ Ico h R, x (r+h)*Bb x h (r+h) ≤ 2*a := by
    have := three_two x0 h0 B (R+h)
    rwa [two_mul,← Finset.sum_Ico_add' (fun t => x t*Bb x h t) h R h] at this
  have two : ∑ r ∈ Ico h R, ∑ t ∈ Ico h (2*R) with r+h < t, f r t ≤ ∑ t ∈ Ico h (2*R), x t^2 := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun t _ => ?_
    rw [← sum_filter]
    rcases (x0 t).eq_or_lt with e | p
    · refine (sum_eq_zero fun r _ => ?_).le.trans (sq_nonneg _)
      simp only [f]; rw [← e]; ring
    have key : ∀ r ∈ (Ico h R).filter (fun r => r+h < t), f r t ≤
        x t^3*(x (r+h)/(∑ i ∈ Icc (r+h) t, x i)^2) := by
      intro r hr
      have lt := (mem_filter.1 hr).2
      have l : 0 < ∑ i ∈ Icc (r+h) t, x i :=
        p.trans_le (single_le_sum (f := x) (fun _ _ => x0 _) (mem_Icc.2 ⟨by omega,le_rfl⟩))
      have le : ∑ i ∈ Icc (r+h) t, x i ≤ Bb x (t-r) t :=
        sum_le_sum_of_subset_of_nonneg (fun i hi => by rw [mem_Icc] at hi ⊢; omega) fun _ _ _ => x0 _
      have e1 : f r t = x (r+h)*x t^3*(1/Bb x (t-r) t^2) := by simp only [f]; ring
      have e2 : x t^3*(x (r+h)/(∑ i ∈ Icc (r+h) t, x i)^2) =
          x (r+h)*x t^3*(1/(∑ i ∈ Icc (r+h) t, x i)^2) := by ring
      rw [e1,e2]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (x0 _) (by positivity))
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ l.le le 2)
    refine (sum_le_sum key).trans ?_
    rw [← mul_sum]
    have g0 : ∀ s, 0 ≤ x s/(∑ i ∈ Icc s t, x i)^2 := fun s => div_nonneg (x0 s) (sq_nonneg _)
    have im : ∑ r ∈ Ico h R with r+h < t, x (r+h)/(∑ i ∈ Icc (r+h) t, x i)^2 ≤ 1/x t := by
      rw [← sum_image (g := fun r => r+h) (f := fun s => x s/(∑ i ∈ Icc s t, x i)^2)
        fun a _ b _ h => Nat.add_right_cancel h]
      refine (sum_le_sum_of_subset_of_nonneg (t := Ico 0 t) (fun s hs => ?_) fun _ _ _ => g0 _).trans
        ((telescope x0 p t 0 (by omega)).trans (sub_le_self _ (one_div_nonneg.2 (sum_nonneg fun _ _ => x0 _))))
      obtain ⟨r,hr,rfl⟩ := mem_image.1 hs
      have := (mem_filter.1 hr).2
      rw [mem_Ico]; omega
    refine (mul_le_mul_of_nonneg_left im (by positivity)).trans (le_of_eq ?_)
    field_simp
  linarith [squares x0 h0 B (2*R)]

/-- W_r ≤ √2 if A(r) ≤ 1. -/
lemma Wr_le (x0 : ∀ t, 0 ≤ x t) (B : Bd r x 1) : Wr x r ≤ √2 := by
  have a : Wr x r ≤ zb r x 1+zb r x 2 := by
    have e := blocks x r 1 2
    rw [sum_range_succ,sum_range_one] at e
    change _ = zb r x 1+zb r x 2 at e
    rw [← e,one_mul]
    refine (sum_le_sum (g := fun j => x (r+j)) fun j _ => ?_).trans ?_
    · obtain ⟨q0,q1⟩ := quot_le x0 j (r+j)
      exact mul_le_of_le_one_right (x0 _) (pow_le_one₀ q0 q1)
    · rw [← sum_image (s := Icc 1 r) (g := fun j => r+j) (f := x) fun a _ b _ h => Nat.add_left_cancel h]
      refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun _ _ _ => x0 _
      obtain ⟨j,hj,rfl⟩ := mem_image.1 hs
      rw [mem_Icc] at hj
      rw [mem_Ico]; omega
  have b := B 2
  rw [sum_range_succ,sum_range_one] at b
  refine a.trans (Real.le_sqrt_of_sq_le ?_)
  nlinarith [sq_nonneg (zb r x 1-zb r x 2)]

/-- The first block. -/
lemma first_block (B : Bd h x a) : ∑ t ∈ Ico h (2*h), x t ≤ √a := by
  have e := blocks x h 1 1
  rw [sum_range_one] at e
  change _ = zb h x 1 at e
  rw [one_mul] at e
  rw [e]
  have b := B 1
  rw [sum_range_one] at b
  exact Real.le_sqrt_of_sq_le b

end Kol.Op
