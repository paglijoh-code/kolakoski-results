import OpLem
import OpCost
import Mathlib.Analysis.Complex.ExponentialBounds

/-! structure/one-path, Theorem 2: one path of a finite binary tree is good for all heights. -/
namespace Kol.Op
open Finset
open scoped ENNReal

/-- The value of A(h; x) as a real number. -/
noncomputable def aa (x : ℕ → ℝ) (h : ℕ) : ℝ := (AA h x).toReal

lemma aa_nonneg (x : ℕ → ℝ) (h : ℕ) : 0 ≤ aa x h := ENNReal.toReal_nonneg

lemma aa_le {x : ℕ → ℝ} {h : ℕ} (a : AA h x ≤ 1) : aa x h ≤ 1 := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top a
  rwa [ENNReal.toReal_one] at this

/-- ε_h = √A·(2620+110·log(1/A)); this is 0 for A = 0. -/
noncomputable def eps (x : ℕ → ℝ) (h : ℕ) : ℝ := √(aa x h)*(2620+110*Real.log (1/aa x h))

lemma log_inv_nonneg {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) : 0 ≤ Real.log (1/a) := by
  rw [one_div,Real.log_inv]
  linarith [Real.log_nonpos a0 a1]

lemma eps_nonneg {x : ℕ → ℝ} {h : ℕ} (a : AA h x ≤ 1) : 0 ≤ eps x h := by
  have := log_inv_nonneg (aa_nonneg x h) (aa_le a)
  unfold eps; positivity

/-! ### Two sums -/

lemma root_two : 1.41421 < √2 ∧ √2 < 1.41422 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num),(Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- Σ 2^{-m/2} < 3.41422. -/
lemma sum_a (M : ℕ) : ∑ m ∈ range M, (1/√2)^m ≤ 3.41422 := by
  have s : √2^2 = 2 := Real.sq_sqrt (by norm_num)
  have e : ∑ m ∈ range M, (1/√2)^m = (2+√2)*(1-(1/√2)^M) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ,ih,pow_succ]
      have : 1/√2 = √2/2 := by field_simp; linarith
      rw [this]
      linear_combination ((√2/2)^M/2)*s
  rw [e]
  have p : 0 ≤ (1/√2)^M := by positivity
  nlinarith [root_two.2,root_two.1]

/-- Σ m·2^{-m/2} < 8.24266. -/
lemma sum_b (M : ℕ) : ∑ m ∈ range M, (m:ℝ)*(1/√2)^m ≤ 8.24266 := by
  have s : √2^2 = 2 := Real.sq_sqrt (by norm_num)
  have e : ∑ m ∈ range M, (m:ℝ)*(1/√2)^m = (4+3*√2)-(1/√2)^M*(M*(2+√2)+(4+3*√2)) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ,ih,pow_succ]
      have : 1/√2 = √2/2 := by field_simp; linarith
      rw [this]
      push_cast
      linear_combination ((√2/2)^M*((M:ℝ)/2+1/2+3/2))*s
  rw [e]
  have p : 0 ≤ (1/√2)^M*(M*(2+√2)+(4+3*√2)) := by positivity
  linarith [root_two.2]

/-! ### Paths -/

variable {α β : Type*}

lemma BT.Path.mem {P : α → Prop} {lab : α → ℕ} : ∀ {t : BT α β} {n : ℕ} {q : List (α × Bool)} {c : β},
    t.Path q c → t.Ok P lab n → ∀ v ∈ q, P v.1 ∧ lab v.1 < n
  | .leaf _, _, _, _, h, _, v, hv => by rw [h.1] at hv; simp at hv
  | .node a l r, n, q, c, h, o, v, hv => by
    obtain ⟨o0,o1,o2,o3⟩ := o
    rcases h with ⟨q',rfl,h⟩ | ⟨q',rfl,h⟩ <;> rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨o0,o1⟩
    · exact h.mem (o2.mono o1.le) v hv
    · exact ⟨o0,o1⟩
    · exact h.mem (o3.mono o1.le) v hv

lemma map_sum {γ κ : Type*} (q : List γ) (s : Finset κ) (f : κ → γ → ℝ) :
    (q.map fun v => ∑ m ∈ s, f m v).sum = ∑ m ∈ s, (q.map (f m)).sum := by
  induction q with
  | nil => simp
  | cons a q ih => simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]

/-! ### The tests -/

variable {x : ℕ → ℝ} {H : ℕ}

/-- The label r is in the class of (h, m). -/
def In (x : ℕ → ℝ) (H h m r : ℕ) : Prop := H ≤ h ∧ 0 < aa x h ∧ h ≤ r ∧ 0 < x (r+h) ∧ nn x h (r+h) = m

/-- λ_{h,m} = 2^{m/2}/(64√A(h)). -/
noncomputable def lm (x : ℕ → ℝ) (h m : ℕ) : ℝ := √2^m/(64*√(aa x h))

open Classical in
/-- The numbers b. -/
noncomputable def bt (x : ℕ → ℝ) (H h m r : ℕ) : ℝ := if In x H h m r then lm x h m*x (r+h) else 0

open Classical in
/-- The numbers ρ. -/
noncomputable def rh (x : ℕ → ℝ) (h m : ℕ) : ℝ := if 0 < aa x h then √(aa x h)/2^(10+3*m) else 1/8

lemma pow_root (m : ℕ) : (√2^m)^2 = 2^m := by rw [← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by norm_num)]

section
variable (x0 : ∀ t, 0 ≤ x t) (H0 : 1 ≤ H) (hA : ∀ h, H ≤ h → AA h x ≤ 1)
include x0 H0 hA

omit x0 H0 in
lemma bd {h : ℕ} (hh : H ≤ h) : Bd h x (aa x h) := bd_self (ne_top_of_le_ne_top ENNReal.one_ne_top (hA h hh))

/-- In a class 2^m·x² ≤ 2A(h). -/
lemma class_sq {h m r : ℕ} (c : In x H h m r) : 2^m*x (r+h)^2 ≤ 2*aa x h := by
  obtain ⟨c1,c2,c3,c4,c5⟩ := c
  have a := three_two x0 (H0.trans c1) (bd hA c1) (r+h+1)
  have b := single_le_sum (f := fun t => x t*Bb x h t) (s := Ico (2*h) (r+h+1))
    (fun t _ => mul_nonneg (x0 t) ((x0 t).trans (le_Bb x0 h t))) (mem_Ico.2 ⟨by omega,Nat.lt_succ_self _⟩)
  have c := nn_le x0 h (r+h)
  rw [c5] at c
  have := mul_le_mul_of_nonneg_left c (x0 (r+h))
  linarith

omit H0 hA in
lemma bt_nonneg (h m r : ℕ) : 0 ≤ bt x H h m r := by
  unfold bt lm; split_ifs
  · exact mul_nonneg (by positivity) (x0 _)
  · exact le_rfl

lemma bt_le (h m r : ℕ) : 16*bt x H h m r ≤ 1 := by
  unfold bt; split_ifs with c
  · have a := class_sq x0 H0 hA c
    have p := Real.sqrt_pos.2 c.2.1
    have e : 16*(lm x h m*x (r+h)) = √2^m*x (r+h)/(4*√(aa x h)) := by unfold lm; field_simp; ring
    rw [e,div_le_one (by positivity)]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow,mul_pow,pow_root,Real.sq_sqrt c.2.1.le]
    linarith [c.2.1]
  · norm_num

omit x0 H0 hA in
lemma rh_pos (h m : ℕ) : 0 < rh x h m := by
  unfold rh; split_ifs with c
  · have := Real.sqrt_pos.2 c; positivity
  · norm_num

omit hA in
/-- One height contributes to U_r at most 2^{-10}·x(x/B)² for each sign. -/
lemma one_height (h m r : ℕ) : rh x h m*(16*bt x H h m r) ≤
    if h ∈ Icc 1 r ∧ nn x h (r+h) = m then 1/2^10*(x (r+h)*(x (r+h)/Bb x h (r+h))^2) else 0 := by
  by_cases c : In x H h m r
  · have c' := c
    obtain ⟨c1,c2,c3,c4,c5⟩ := c'
    rw [ite_eq_left ⟨mem_Icc.2 ⟨H0.trans c1,c3⟩,c5⟩]
    unfold bt rh
    rw [ite_eq_left c,ite_eq_left c2]
    have p := Real.sqrt_pos.2 c2
    have B0 : 0 < Bb x h (r+h) := c4.trans_le (le_Bb x0 h _)
    have l := lt_nn (x := x) c4 h
    rw [c5,pow_succ] at l
    have one : 1/(2^m)^2 ≤ 4*(x (r+h)/Bb x h (r+h))^2 := by
      have : 1/2^m ≤ 2*(x (r+h)/Bb x h (r+h)) := by
        rw [div_le_iff₀ (by positivity)]
        have : 2*(x (r+h)/Bb x h (r+h))*2^m = 2^m*2*x (r+h)/Bb x h (r+h) := by ring
        rw [this,le_div_iff₀ B0]; linarith
      have := pow_le_pow_left₀ (by positivity) this 2
      rw [div_pow,one_pow] at this
      linarith
    have two : √2^m ≤ 2^m := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith [root_two.2]) m
    have e : √(aa x h)/2^(10+3*m)*(16*(lm x h m*x (r+h))) = 1/2^12*x (r+h)*(√2^m/2^m*(1/(2^m)^2)) := by
      unfold lm
      rw [pow_add,pow_mul']
      field_simp
      ring
    rw [e]
    have three : √2^m/2^m*(1/(2^m)^2) ≤ 4*(x (r+h)/Bb x h (r+h))^2 :=
      (mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ two (by positivity))).trans one
    have := mul_le_mul_of_nonneg_left three (by positivity : 0 ≤ 1/2^12*x (r+h))
    linarith
  · unfold bt
    rw [ite_eq_right c,mul_zero,mul_zero]
    split_ifs
    · exact mul_nonneg (by positivity) (mul_nonneg (x0 _) (sq_nonneg _))
    · exact le_rfl

omit hA in
/-- U_r ≤ 2^{-9}·W_r. -/
lemma U_le (n M r : ℕ) : Ur (fun r (i : Fin n × Fin M × Bool) => 16*bt x H i.1 i.2.1 r)
    (fun i => rh x i.1 i.2.1) r ≤ 1/2^9*Wr x r := by
  unfold Ur
  simp only [Fintype.sum_prod_type]
  let f : ℕ → ℝ := fun h => 1/2^9*(x (r+h)*(x (r+h)/Bb x h (r+h))^2)
  have f0 : ∀ h, 0 ≤ f h := fun h => mul_nonneg (by positivity) (mul_nonneg (x0 _) (sq_nonneg _))
  have key : ∀ h : Fin n, ∑ m : Fin M, ∑ _ : Bool, rh x h m*(16*bt x H h m r) ≤
      if (h:ℕ) ∈ Icc 1 r then f h else 0 := by
    intro h
    have : ∀ m : Fin M, ∑ _ : Bool, rh x h m*(16*bt x H h m r) ≤
        if nn x h (r+h) = m then (if (h:ℕ) ∈ Icc 1 r then f h else 0) else 0 := by
      intro m
      have a := one_height x0 H0 h m r
      rw [Fintype.sum_bool]
      split_ifs with c1 c2
      · rw [ite_eq_left ⟨c2,c1⟩] at a
        simp only [f]; linarith
      · rw [ite_eq_right fun e => c2 e.1] at a; linarith
      · rw [ite_eq_right fun e => c1 e.2] at a; linarith
    refine (sum_le_sum fun m _ => this m).trans ?_
    have z : 0 ≤ if (h:ℕ) ∈ Icc 1 r then f h else 0 := by
      split_ifs
      · exact f0 _
      · exact le_rfl
    rw [Fin.sum_univ_eq_sum_range (fun m => if nn x h (r+h) = m then
      (if (h:ℕ) ∈ Icc 1 r then f h else 0) else 0) M,sum_ite_eq]
    by_cases d : nn x h (r+h) ∈ range M
    · rw [ite_eq_left d]
    · rw [ite_eq_right d]; exact z
  refine (sum_le_sum fun h _ => key h).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun h => if h ∈ Icc 1 r then f h else 0) n,← sum_filter,Wr,mul_sum]
  exact sum_le_sum_of_subset_of_nonneg (fun h hh => (mem_filter.1 hh).2) fun h _ _ => f0 h

lemma U_small (n M r : ℕ) : Ur (fun r (i : Fin n × Fin M × Bool) => 16*bt x H i.1 i.2.1 r)
    (fun i => rh x i.1 i.2.1) r ≤ 1/100 := by
  by_cases hr : H ≤ r
  · have a := U_le x0 H0 n M r
    have b := Wr_le x0 (r := r) fun n => (bd hA hr n).trans (aa_le (hA r hr))
    linarith [root_two.2]
  · unfold Ur
    rw [sum_eq_zero fun i _ => ?_]
    · norm_num
    · have : bt x H i.1 i.2.1 r = 0 := ite_eq_right fun c => hr (c.1.trans c.2.2.1)
      dsimp only
      rw [this]; ring

/-- **Theorem 2.** One path is good for all h ≥ H. -/
theorem theorem_two {lab : α → ℕ} {p : α → ℝ} {g : α → ℕ → ℝ} {n : ℕ} (t : BT α β)
    (ok : t.Ok (fun a => 0 < p a ∧ p a < 1 ∧ ∀ h, 1 ≤ h → h ≤ lab a → |g a h| ≤ x (lab a+h)) lab n) :
    ∃ q c, t.Path q c ∧ ∀ h, H ≤ h →
      |(q.map fun v => if h ≤ lab v.1 then turn p v*g v.1 h else 0).sum| ≤ eps x h := by
  classical
  let M := (range n).sup (fun h => (range n).sup fun r => nn x h (r+h))+1
  have hM : ∀ h r, h < n → r < n → nn x h (r+h) < M := fun h r a b =>
    Nat.lt_succ_of_le ((le_sup (f := fun r => nn x h (r+h)) (mem_range.2 b)).trans
      (le_sup (f := fun h => (range n).sup fun r => nn x h (r+h)) (mem_range.2 a)))
  let sg : Bool → ℝ := fun s => if s then 1 else -1
  have sg1 : ∀ s, |sg s| = 1 := by intro s; cases s <;> simp [sg]
  let u : α → Fin n × Fin M × Bool → ℝ := fun a i =>
    if In x H i.1 i.2.1 (lab a) then sg i.2.2*(lm x i.1 i.2.1*g a i.1) else 0
  have lm0 : ∀ h m, 0 ≤ lm x h m := fun h m => by unfold lm; positivity
  have up : ∀ (t : BT α β) (n : ℕ),
      t.Ok (fun a => 0 < p a ∧ p a < 1 ∧ ∀ h, 1 ≤ h → h ≤ lab a → |g a h| ≤ x (lab a+h)) lab n →
      t.Ok (fun a => 0 < p a ∧ p a < 1 ∧ ∀ i, |u a i| ≤ bt x H i.1 i.2.1 (lab a)) lab n := by
    intro t
    induction t with
    | leaf => exact fun _ _ => trivial
    | node a l r il ir =>
      rintro n ⟨⟨o1,o2,o3⟩,o4,o5,o6⟩
      refine ⟨⟨o1,o2,fun i => ?_⟩,o4,il _ o5,ir _ o6⟩
      simp only [u,bt]
      split_ifs with c
      · rw [abs_mul,sg1,one_mul,abs_mul,abs_of_nonneg (lm0 _ _)]
        exact mul_le_mul_of_nonneg_left (o3 _ (H0.trans c.1) c.2.2.1) (lm0 _ _)
      · rw [abs_zero]
  -- heights below H get the number 1/8
  let ρ : Fin n × Fin M × Bool → ℝ := fun i => if H ≤ i.1 then rh x i.1 i.2.1 else 1/8
  have ρe : ∀ r, Ur (fun r (i : Fin n × Fin M × Bool) => 16*bt x H i.1 i.2.1 r) ρ r =
      Ur (fun r (i : Fin n × Fin M × Bool) => 16*bt x H i.1 i.2.1 r) (fun i => rh x i.1 i.2.1) r := by
    intro r
    refine sum_congr rfl fun i _ => ?_
    simp only [ρ]
    split_ifs with c
    · rfl
    · have : bt x H i.1 i.2.1 r = 0 := ite_eq_right fun e => c e.1
      rw [this]; ring
  obtain ⟨q,c,hq,hs⟩ := lemma_five (ρ := ρ) (b := fun r i => bt x H i.1 i.2.1 r) (p := p) (u := u) (lab := lab) (n := n)
    (fun r i => bt_nonneg x0 _ _ _) (fun r i => bt_le x0 H0 hA _ _ _)
    (fun i => by
      simp only [ρ]; split_ifs
      · exact rh_pos _ _
      · norm_num)
    (fun i => by
      simp only [ρ]; split_ifs with c
      · unfold rh; split_ifs
        · rw [div_le_iff₀ (by positivity)]
          have a : √(aa x i.1) ≤ 1 := Real.sqrt_le_one.2 (aa_le (hA _ c))
          have b : (1:ℝ) ≤ 2^(3*(i.2.1:ℕ)) := one_le_pow₀ (by norm_num)
          rw [pow_add]; linarith
        · exact le_rfl
      · exact le_rfl)
    (fun r => (ρe r).le.trans (U_small x0 H0 hA n M r)) t (up t n ok)
  refine ⟨q,c,hq,fun h hh => ?_⟩
  have info := hq.mem ok
  have e0 := eps_nonneg (hA h hh)
  by_cases hn : h < n
  swap
  · have : (q.map fun v => if h ≤ lab v.1 then turn p v*g v.1 h else 0) = q.map fun _ => 0 :=
      List.map_congr_left fun v hv => ite_eq_right fun e => hn (e.trans_lt (info v hv).2)
    rw [this]; simpa using e0
  rcases (aa_nonneg x h).eq_or_lt with a0 | a0
  · -- all numbers are 0
    have z : ∀ r, h ≤ r → x (r+h) = 0 := by
      intro r hr
      have a := three_two x0 (H0.trans hh) (bd hA hh) (r+h+1)
      have b := single_le_sum (f := fun t => x t*Bb x h t) (s := Ico (2*h) (r+h+1))
        (fun t _ => mul_nonneg (x0 t) ((x0 t).trans (le_Bb x0 h t))) (mem_Ico.2 ⟨by omega,Nat.lt_succ_self _⟩)
      have c := mul_le_mul_of_nonneg_left (le_Bb x0 h (r+h)) (x0 (r+h))
      rw [← a0] at a
      nlinarith [x0 (r+h)]
    have : (q.map fun v => if h ≤ lab v.1 then turn p v*g v.1 h else 0) = q.map fun _ => 0 := by
      refine List.map_congr_left fun v hv => ?_
      split_ifs with c
      · have := (info v hv).1.2.2 h (H0.trans hh) c
        rw [z _ c] at this
        rw [abs_nonpos_iff.1 this,mul_zero]
      · rfl
    rw [this]; simpa using e0
  set a := aa x h with ha
  have a1 : a ≤ 1 := aa_le (hA h hh)
  have ap := Real.sqrt_pos.2 a0
  have sq : √a*√a = a := Real.mul_self_sqrt a0.le
  let T : ℕ → ℝ := fun m => (q.map fun v => if In x H h m (lab v.1) then turn p v*g v.1 h else 0).sum
  have split : (q.map fun v => if h ≤ lab v.1 then turn p v*g v.1 h else 0).sum = ∑ m ∈ range M, T m := by
    rw [← map_sum]
    congr 1
    refine List.map_congr_left fun v hv => ?_
    obtain ⟨⟨-,-,gv⟩,lv⟩ := info v hv
    by_cases c : h ≤ lab v.1
    · rw [ite_eq_left c]
      rcases (x0 (lab v.1+h)).eq_or_lt with e | e
      · have := gv h (H0.trans hh) c
        rw [← e] at this
        rw [abs_nonpos_iff.1 this,mul_zero]
        simp
      · rw [sum_eq_single (nn x h (lab v.1+h))]
        · exact (ite_eq_left ⟨hh,a0,c,e,rfl⟩).symm
        · exact fun m _ hm => ite_eq_right fun d => hm d.2.2.2.2.symm
        · exact fun d => absurd (mem_range.2 (hM h _ hn lv)) d
    · rw [ite_eq_right c]
      exact (sum_eq_zero fun m _ => ite_eq_right fun d => c d.2.2.1).symm
  let W : ℕ → ℝ := fun r => Ur (fun r (i : Fin n × Fin M × Bool) => 16*bt x H i.1 i.2.1 r) ρ r
  have W0 : ∀ r, 0 ≤ W r := fun r => by
    simp only [W]
    rw [ρe]
    exact sum_nonneg fun i _ => mul_nonneg (rh_pos _ _).le (by linarith [bt_nonneg (H := H) x0 i.1 i.2.1 r])
  have Wle : ∀ r, W r ≤ 1/2^9*Wr x r := fun r => (ρe r).le.trans (U_le x0 H0 n M r)
  -- one class
  have cls : ∀ m < M, |T m| ≤ 64*√a*(1/√2)^m*Real.log (1/rh x h m)+
      64*∑ r ∈ range n, (if In x H h m r then x (r+h)*W r else 0)+1/32*√a*(1/√2)^m := by
    intro m hm
    have lp : 0 < lm x h m := by unfold lm; positivity
    have test : ∀ s, sg s*(lm x h m*T m) ≤ Real.log (1/rh x h m)+
        4*∑ r ∈ range n, 16*bt x H h m r*W r+∑ r ∈ range n, bt x H h m r^2 := by
      intro s
      have := hs (⟨h,hn⟩,⟨m,hm⟩,s)
      have e : ps p u q (⟨h,hn⟩,⟨m,hm⟩,s) = sg s*(lm x h m*T m) := by
        simp only [ps,T]
        rw [← List.sum_map_mul_left,← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun v _ => ?_
        simp only [u]
        split_ifs <;> ring
      rw [e] at this
      simp only [ρ,ite_eq_left hh] at this
      exact this
    have ab : lm x h m*|T m| ≤ Real.log (1/rh x h m)+
        4*∑ r ∈ range n, 16*bt x H h m r*W r+∑ r ∈ range n, bt x H h m r^2 := by
      have a1 := test true
      have a2 := test false
      simp only [sg,ite_true,Bool.false_eq_true,ite_false] at a1 a2
      rcases abs_cases (T m) with e | e <;> rw [e.1] <;> linarith
    have e1 : 4*∑ r ∈ range n, 16*bt x H h m r*W r =
        lm x h m*(64*∑ r ∈ range n, (if In x H h m r then x (r+h)*W r else 0)) := by
      simp only [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      unfold bt; split_ifs <;> ring
    have e2 : ∑ r ∈ range n, bt x H h m r^2 ≤ lm x h m*(lm x h m*(2*a/2^m)) := by
      have t3 := three_three x0 (H0.trans hh) (bd hA hh) m (n+h)
      have : ∑ r ∈ range n, bt x H h m r^2 ≤ lm x h m^2*∑ t ∈ Ico (2*h) (n+h) with nn x h t = m, x t^2 := by
        have : ∀ r ∈ range n, bt x H h m r^2 = if In x H h m r then lm x h m^2*x (r+h)^2 else 0 := fun r _ => by
          unfold bt; split_ifs <;> ring
        rw [sum_congr rfl this,← sum_filter,mul_sum,
          ← sum_image (g := fun r => r+h) (f := fun t => lm x h m^2*x t^2) fun a _ b _ h => Nat.add_right_cancel h]
        refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun _ _ _ => by positivity
        obtain ⟨r,hr,rfl⟩ := mem_image.1 ht
        obtain ⟨hr,d⟩ := mem_filter.1 hr
        have := d.2.2.1
        rw [mem_range] at hr
        exact mem_filter.2 ⟨mem_Ico.2 ⟨by omega,by omega⟩,d.2.2.2.2⟩
      refine this.trans ?_
      have := mul_le_mul_of_nonneg_left t3 (sq_nonneg (lm x h m))
      rw [← ha] at this
      linarith
    have e3 : lm x h m*(64*√a*(1/√2)^m) = 1 := by
      unfold lm; rw [← ha,one_div,inv_pow]; field_simp
    have e4 : lm x h m*(2*a/2^m) = 1/32*√a*(1/√2)^m := by
      unfold lm
      rw [← ha,div_pow 1 √2,one_pow,← pow_root m]
      have : 0 < √2^m := by positivity
      generalize √2^m = s at *
      have e : 2*a = 2*(√a*√a) := by rw [sq]
      rw [e]
      field_simp
      norm_num
    rw [e4] at e2
    refine le_of_mul_le_mul_left ?_ lp
    refine ab.trans ?_
    rw [e1]
    have : lm x h m*(64*√a*(1/√2)^m*Real.log (1/rh x h m)) = Real.log (1/rh x h m) := by
      rw [← mul_assoc,e3,one_mul]
    linarith
  have lg : ∀ m, Real.log (1/rh x h m) = (10+3*m)*Real.log 2+1/2*Real.log (1/a) := by
    intro m
    unfold rh
    rw [ite_eq_left a0,← ha,one_div_div,Real.log_div (by positivity) ap.ne',Real.log_pow,Real.log_sqrt a0.le,
      one_div a,Real.log_inv]
    push_cast; ring
  have second : ∑ m ∈ range M, ∑ r ∈ range n, (if In x H h m r then x (r+h)*W r else 0) ≤ 1/2^9*(3*a) := by
    rw [sum_comm]
    have : ∀ r ∈ range n, ∑ m ∈ range M, (if In x H h m r then x (r+h)*W r else 0) ≤
        if h ≤ r then 1/2^9*(x (r+h)*Wr x r) else 0 := by
      intro r _
      have xW := mul_nonneg (x0 (r+h)) (W0 r)
      have le : ∑ m ∈ range M, (if In x H h m r then x (r+h)*W r else 0) ≤
          ∑ m ∈ range M, (if nn x h (r+h) = m then (if h ≤ r then x (r+h)*W r else 0) else 0) := by
        refine sum_le_sum fun m _ => ?_
        by_cases c : In x H h m r
        · rw [ite_eq_left c,ite_eq_left c.2.2.2.2,ite_eq_left c.2.2.1]
        · rw [ite_eq_right c]; split_ifs
          all_goals first | exact xW | exact le_rfl
      refine le.trans ?_
      rw [sum_ite_eq]
      have := mul_le_mul_of_nonneg_left (Wle r) (x0 (r+h))
      split_ifs <;> linarith
    refine (sum_le_sum this).trans ?_
    rw [← sum_filter,← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e : (range n).filter (fun r => h ≤ r) = Ico h n := by
      ext r; simp only [mem_filter,mem_range,mem_Ico]; omega
    rw [e]
    exact three_four x0 (H0.trans hh) (bd hA hh) n
  rw [split]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun m hm => cls m (mem_range.1 hm)).trans ?_)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
  have s1 := sum_a M
  have s2 := sum_b M
  have l0 := log_inv_nonneg a0.le a1
  have l2 := Real.log_two_lt_d9
  have l3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have first : ∑ m ∈ range M, 64*√a*(1/√2)^m*Real.log (1/rh x h m) =
      √a*(64*((10*∑ m ∈ range M, (1/√2)^m+3*∑ m ∈ range M, (m:ℝ)*(1/√2)^m)*Real.log 2+
        1/2*(∑ m ∈ range M, (1/√2)^m)*Real.log (1/a))) := by
    simp only [lg,mul_sum,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun m _ => by ring
  rw [first]
  have b1 : (10*∑ m ∈ range M, (1/√2)^m+3*∑ m ∈ range M, (m:ℝ)*(1/√2)^m)*Real.log 2 ≤ 58.87018*0.6931471808 :=
    mul_le_mul (by linarith) l2.le l3.le (by norm_num)
  have b2 := mul_le_mul_of_nonneg_right s1 l0
  have b3 := mul_le_mul_of_nonneg_left (by linarith :
    64*((10*∑ m ∈ range M, (1/√2)^m+3*∑ m ∈ range M, (m:ℝ)*(1/√2)^m)*Real.log 2+
        1/2*(∑ m ∈ range M, (1/√2)^m)*Real.log (1/a)) ≤ 2612+110*Real.log (1/a)) ap.le
  have b4 := mul_le_mul_of_nonneg_left s1 ap.le
  have b5 : a ≤ √a := by nlinarith [Real.sqrt_le_one.2 a1]
  unfold eps
  rw [← ha]
  linarith
end
end Kol.Op
